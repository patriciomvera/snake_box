import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s40653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 1107966880112738324) (lf 57349)) (node (lf 1324087980348203014) (lf 1144052854756982908) (lf 1062958370958917674) (lf 1324087980348203014)) (node (lf 44535120453701) (lf 9372062982216054931510) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 107762944999492) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1269899) (lf 3285391) (lf 7231871356900223533078) (lf 1269899)) (node (lf 3288719405) (lf 6420178592157042720796) (lf 1071965570750857286) (lf 3288719405)) (node (lf 15906611405) (lf 88519813136392) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 666607519426314248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252850312) (lf 954852741401444376) (lf 1071941381091835930) (lf 7674638256168252850312)) (node (lf 1107986675685179542) (lf 6862972508620426952734) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 64327135043605) (lf 891801246838079508) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114833131) (lf 9076689871766028861448) (lf 17114833131) (lf 17114833131))) (node (node (lf 102814874558603) (lf 981880387217866798) (lf 108859436351524) (lf 102814874558603)) (node (lf 8523341871) (lf 9372062974519473537064) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 17247928356) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 891790796242894862) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 1107966880112787476) (lf 10000343173)) (node (lf 89464347826477860678565896) (lf 7379481334988652527632) (lf 1044942872669356082) (lf 89464347826477860678565896)) (node (lf 114912455614601) (lf 9298077857433082495048) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020815994978472) (lf 1157554860163170378) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11611119749) (lf 3449251) (lf 882787994900512790) (lf 11611119749)) (node (lf 16174686381) (lf 8043537106642709839900) (lf 1071986461471785068) (lf 16174686381)) (node (lf 114912858300615) (lf 1071945231127920648) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279994892218925104) (lf 7305604282303086018568) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117110136316053) (lf 1080953531236483100) (lf 8707755000186771390490) (lf 117110136316053)) (node (lf 12416639129) (lf 7822257243650597011486) (lf 12416639129) (lf 12416639129)) (node (lf 2023623) (lf 82466727796758) (lf 2023623) (lf 2023623)) (node (lf 14020102025498287898684) (lf 6124985643284297842702) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10537361557) (lf 837769597188259894) (lf 1062940778772643878) (lf 10537361557)) (node (lf 1056831) (lf 8855364991469339918380) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 141298385190950) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 7453367389375915655182) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3244363) (lf 8560181044298291658772) (lf 1122313)) (node (lf 1342097980676988938) (lf 8043483061248158040088) (lf 1062977062656868402) (lf 1342097980676988938)) (node (lf 50033081294923) (lf 9298276018015710412876) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057873101) (lf 1157560360003092588) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603750411) (lf 3441023) (lf 8560181045397803286550) (lf 25840603750411)) (node (lf 64324987412501) (lf 8043600157037493141532) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781587041621250719886) (lf 141296773971982) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389599349) (lf 7305658325498614562824) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282175639) (lf 1134996726899245086) (lf 909818389160312868) (lf 12282175639)) (node (lf 12819325083) (lf 8855419026968287068190) (lf 12819325083) (lf 12819325083)) (node (lf 1777865) (lf 88521021210650) (lf 1777865) (lf 1777865)) (node (lf 17114718399) (lf 7305586271203111387150) (lf 17114718399) (lf 17114718399))) (node (node (lf 86441664369572614550798358) (lf 1116994973108994106) (lf 8560181054193896308774) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 8855355985369596788782) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 130852689133610) (lf 761937) (lf 761937)) (node (lf 3473693) (lf 8781695092272004923406) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110511187435657) (lf 3375457) (lf 7305604289999667413014) (lf 110511187435657)) (node (lf 61026049777679) (lf 9297969744653746339864) (lf 909834884653596740) (lf 61026049777679)) (node (lf 12249124504285802504266) (lf 9372081032898448162936) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007368016167084) (lf 8559928836122088685576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1187857) (lf 981874338628845584) (lf 9076870023447705403414) (lf 1187857)) (node (lf 34638307680279) (lf 9371864809538799108124) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448521) (lf 141296774578190) (lf 14027448521) (lf 14027448521)) (node (lf 16712130743) (lf 891787497708077064) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822190145161576596) (lf 783720904101576748) (lf 111055640870948) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 9371765736944066543656) (lf 16980091067) (lf 16980091067)) (node (lf 14967070923) (lf 141298384551972) (lf 14967070923) (lf 14967070923)) (node (lf 3227907) (lf 909805195020763150) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 1080977171206242382) (lf 107756703334442) (lf 1319071)) (node (lf 125908377247941) (lf 9371864822732938641460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 141303082745906) (lf 1777825) (lf 1777825)) (node (lf 3227943) (lf 8707538824106122330132) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 7305658332095684329492) (lf 1138821)) (node (lf 100066833784994) (lf 6862891436130552741904) (lf 1071967769371164714) (lf 100066833784994)) (node (lf 57729796874311) (lf 8855355991966666555450) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 909835987185123398) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3441009) (lf 8781397859094644441110) (lf 13624369291)) (node (lf 3288703017) (lf 7526983236581629083676) (lf 1044946172009840714) (lf 3288703017)) (node (lf 61028331806735) (lf 88519813185544) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407411798191) (lf 6124994647185017716744) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46731190542357) (lf 1144003925751349272) (lf 909811792090644506) (lf 46731190542357)) (node (lf 3825655861) (lf 9297942726354516951070) (lf 3825655861) (lf 3825655861)) (node (lf 14832803989) (lf 1044923634168954900) (lf 14832803989) (lf 14832803989)) (node (lf 17114554555) (lf 9076707886164538376200) (lf 17114554555) (lf 17114554555))) (node (node (lf 981871590655615114) (lf 1144009973803499566) (lf 1107996566926999588) (lf 981871590655615114)) (node (lf 12819325087) (lf 9297942734051098345516) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 141298384650278) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 1071934784022069262) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 1044916484390141972) (lf 13221666949)) (node (lf 128105521160359) (lf 7379535378184181071888) (lf 1107993268392067122) (lf 128105521160359)) (node (lf 128107668906181) (lf 8855419050058031251528) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 141300801110090) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907479498884) (lf 3187075) (lf 1062931982679687190) (lf 774704907479498884)) (node (lf 8855234388183685070992) (lf 8043555121041219354652) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858267791) (lf 141296371925000) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 747672307484622856) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 810733705035423876) (lf 774708756708950046) (lf 909811794909413402) (lf 810733705035423876)) (node (lf 16711622837) (lf 9297996769550045495326) (lf 16711622837) (lf 16711622837)) (node (lf 14966907031) (lf 1157532866440626198) (lf 14966907031) (lf 14966907031)) (node (lf 1153060608667254972) (lf 7453151216593801478158) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14832345237) (lf 954863187500105782) (lf 909818389160411174) (lf 14832345237)) (node (lf 96718788214909369626001440) (lf 9298239971626505338924) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 1157560355305472038) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 9076680867865308987406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40133852274697) (lf 3375437) (lf 8707773011286746021908) (lf 40133852274697)) (node (lf 26941055131685) (lf 7379409281792660979736) (lf 1071986461069115442) (lf 26941055131685)) (node (lf 1486237360290619402) (lf 9150666037728258162766) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 130307900154029) (lf 135250735710324) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81605370723237347941498886) (lf 734170311808974864) (lf 8560199059796312801302) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 7600896313666168111132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 882794047180668942) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 747672312719130632) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 810740302842593320) (lf 91267250044964) (lf 13745439023113)) (node (lf 4094124077) (lf 9298239963929923944478) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 891801247240732698) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 675618017215954958) (lf 1056895) (lf 1056895))) (node (node (lf 105014032031887) (lf 954873083104755784) (lf 8781559997477323096102) (lf 105014032031887)) (node (lf 9445588753034933305504) (lf 9150512897748741242926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 141303753916458) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440927) (lf 9076861011850404134926) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900803498022609028) (lf 3490145) (lf 747680004066017302) (lf 900803498022609028)) (node (lf 131403519221927) (lf 7822320290746845429784) (lf 1071964471239229508) (lf 131403519221927)) (node (lf 14027432139) (lf 88520619204628) (lf 14027432139) (lf 14027432139)) (node (lf 9298240007367613317292) (lf 9076437670186895654920) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10035389090458612408334) (lf 1144003925214478352) (lf 882790193923653658) (lf 10035389090458612408334)) (node (lf 65424633258007) (lf 8855419025868775440412) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948557) (lf 1157507577538592788) (lf 16174948557) (lf 16174948557)) (node (lf 66528440393817) (lf 1071931485487251464) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 17044376608779) (lf 918828892922937388) (lf 7785037860) (lf 17044376608779)) (node (lf 12684992669) (lf 9150485872852442087464) (lf 12684992669) (lf 12684992669)) (node (lf 1794251) (lf 141300398063652) (lf 1794251) (lf 1794251)) (node (lf 3293443) (lf 1107963581577854990) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1080980469741125716) (lf 129749620244522) (lf 1368227)) (node (lf 1026932878649892996) (lf 9150666023434607001652) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925349) (lf 10805477426) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 693635709831168020) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 9076545763175022510100) (lf 1089541)) (node (lf 22542605918217) (lf 6862900443329807499280) (lf 127551134302250) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 8855419042361449857082) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 1157554859894734918) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11611119755) (lf 3539313) (lf 882787994900447254) (lf 11611119755)) (node (lf 7583703081) (lf 8855148809891132719132) (lf 9076861044835752968266) (lf 7583703081)) (node (lf 61029271330891) (lf 891801246032773128) (lf 61029271330891) (lf 61029271330891)) (node (lf 1080995317913600174) (lf 7305586267904576503816) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10182836931263069331460) (lf 810737553593761820) (lf 84670180376602) (lf 10182836931263069331460)) (node (lf 3825639465) (lf 7822230222052832739358) (lf 3825639465) (lf 3825639465)) (node (lf 2023641) (lf 88520619098132) (lf 2023641) (lf 2023641)) (node (lf 139654889947322) (lf 9076842994153359736840) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1286173) (lf 918833290969448500) (lf 129750157590564) (lf 1286173)) (node (lf 17114325175) (lf 7527109346167288709164) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 909818394999078950) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 891790796242960398) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 1107966880112853012) (lf 4764803079)) (node (lf 828759099802173576) (lf 9150485859658302554128) (lf 1071965570347876402) (lf 828759099802173576)) (node (lf 128107668906121) (lf 9372081006510169096264) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1157554862176436328) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453683332) (lf 3416479) (lf 7305793441184017317910) (lf 918828892453683332)) (node (lf 3959873587) (lf 7600842270470639566876) (lf 3959873587) (lf 3959873587)) (node (lf 113813078204559) (lf 1157506477624295438) (lf 113813078204559) (lf 113813078204559)) (node (lf 132506789224625) (lf 891787497707962376) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 837759151492251678) (lf 8781713113267584204826) (lf 1237015)) (node (lf 9150418326558640242840) (lf 9150485867354883948574) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 1157554856673509398) (lf 1777753) (lf 1777753)) (node (lf 14093889002893308969022) (lf 666610817961197582) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 34636696870935) (lf 1135007172595253302) (lf 91267250143270) (lf 34636696870935)) (node (lf 1564833) (lf 7379508373079091216430) (lf 1564833) (lf 1564833)) (node (lf 1826975) (lf 141300398063658) (lf 1826975) (lf 1826975)) (node (lf 3473689) (lf 8781541969884674048014) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760533807327459983364) (lf 3359055) (lf 1044916485195890708) (lf 79791760533807327459983364)) (node (lf 11068532865974057410596) (lf 6641584554839210524696) (lf 1108016358136594482) (lf 11068532865974057410596)) (node (lf 1053955576194228362) (lf 9372026969911710318676) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104396091597) (lf 5682236760618164142088) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113810124972175) (lf 783715955024183312) (lf 9076707893861119770646) (lf 113810124972175)) (node (lf 12349513876) (lf 9150422815860589019164) (lf 12349513876) (lf 12349513876)) (node (lf 5436465169) (lf 909815644944941070) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 891787497708011528) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 918826693899681832) (lf 108856349114404) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 8855211866882985787432) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1062938033081122842) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 693632410759413774) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843104918) (lf 1144024267454660680) (lf 8781695105466144456742) (lf 8191210140627843104918)) (node (lf 46734412128261) (lf 9298239972726016966702) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105567) (lf 141300532297778) (lf 2105567) (lf 2105567)) (node (lf 3178789) (lf 675621310382129172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3211625) (lf 891795194289356822) (lf 1138699)) (node (lf 131403384938639) (lf 9298077831044803428376) (lf 8707773038774536716358) (lf 131403384938639)) (node (lf 130306960629963) (lf 10805583988) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129856700463) (lf 6124985639985762959368) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11879456911) (lf 774708756306296856) (lf 84670180261914) (lf 11879456911)) (node (lf 101717107859607) (lf 9372026939125384740892) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948497) (lf 747686058761961492) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955257345633878072) (lf 7453367386077380771848) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738724379) (lf 1116987276527599660) (lf 1044942872669356068) (lf 50031738724379)) (node (lf 4228341815) (lf 8855364989270316662824) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 141300800765988) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 7305658328797149446158) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681179164676) (lf 1080983768276009050) (lf 891820483057057834) (lf 1315079681179164676)) (node (lf 43435608825863) (lf 8855337975369133785142) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906709733) (lf 141303753916466) (lf 15906709733) (lf 15906709733)) (node (lf 3162411) (lf 81367216193556) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 2483200005) (lf 3473729) (lf 909808493555695636) (lf 2483200005)) (node (lf 26940786647049) (lf 7379454313390888255504) (lf 130849669234730) (lf 26940786647049)) (node (lf 119310502125765) (lf 9372026955618059157562) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835670185) (lf 141300532674630) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13758505093) (lf 3252619) (lf 1062931982679621654) (lf 13758505093)) (node (lf 11879702673) (lf 6641584557038233780252) (lf 1062977063193772136) (lf 11879702673)) (node (lf 61028197523471) (lf 1044909887320236040) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 675614718681071624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 918823944650850332) (lf 8707745992987516633114) (lf 99516339658901)) (node (lf 8120639529) (lf 9371765731446508404766) (lf 8120639529) (lf 8120639529)) (node (lf 16577667223) (lf 141297310793750) (lf 16577667223) (lf 16577667223)) (node (lf 68727329366109) (lf 1071931485890396168) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875818004) (lf 1080962877555081268) (lf 135247850012708) (lf 10478164982626875818004)) (node (lf 9371806279240076607646) (lf 7600977387255553949740) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826911) (lf 1157554857747251238) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 1071934784022134798) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617434119) (lf 3490121) (lf 8781532965983954173972) (lf 2617434119)) (node (lf 8560118009301034123400) (lf 9372080975723843518480) (lf 1062960569982206002) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 9371900864724097204300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 1157560359734657128) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17043571204103) (lf 3539325) (lf 8781532967083465801750) (lf 17043571204103)) (node (lf 33538661834789) (lf 7527082315773431414812) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532684431) (lf 88520215789582) (lf 131405532684431) (lf 131405532684431)) (node (lf 974965) (lf 74774575611912) (lf 974965) (lf 974965))) (node (node (lf 1252017190694215686) (lf 954852741804097566) (lf 91262283989028) (lf 1252017190694215686)) (node (lf 32439015923739) (lf 8043708244528061857822) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 1157560354231730198) (lf 8120901705) (lf 8120901705)) (node (lf 17114783983) (lf 6124994650483552600078) (lf 17114783983) (lf 17114783983))) (node (node (lf 52231030431771) (lf 927843788759089210) (lf 8560172046994641551398) (lf 52231030431771)) (node (lf 1548449) (lf 8043618181331607306286) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 141300800765994) (lf 778333) (lf 778333)) (node (lf 3277083) (lf 8707773007988211138574) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110510650499205) (lf 3359067) (lf 1071938082960162836) (lf 110510650499205)) (node (lf 1433647) (lf 8855193843688383250456) (lf 9076689904751377694788) (lf 1433647)) (node (lf 44535388921925) (lf 9372081016405773746266) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590573) (lf 639585917232857096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394321764490) (lf 900809545336029200) (lf 8781713111068560949270) (lf 927828394321764490)) (node (lf 31339772796967) (lf 7822338307344378200092) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 1157554856136638478) (lf 7583965257) (lf 7583965257)) (node (lf 8523800631) (lf 1071931485487185928) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462613) (lf 1080956280485314600) (lf 7784972324) (lf 101715094462613)) (node (lf 8389107741) (lf 7822230227550390878248) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 88521021751322) (lf 14832853195) (lf 14832853195)) (node (lf 3162371) (lf 747675606019506190) (lf 3162371) (lf 3162371))) (node (node (lf 270367) (lf 1135019267223158860) (lf 9076861025044543668262) (lf 270367)) (node (lf 1459212463857246212) (lf 9371765743541136310324) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105565) (lf 141300800766002) (lf 2105565) (lf 2105565)) (node (lf 3309861) (lf 7231799298206673846292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885902347) (lf 3244397) (lf 82471157006358) (lf 2885902347)) (node (lf 1071961176731410574) (lf 9372026936926361485336) (lf 1044943972986585158) (lf 1071961176731410574)) (node (lf 14027432133) (lf 1157506477221642248) (lf 14027432133) (lf 14027432133)) (node (lf 13503584177088541343790) (lf 7305577260705321746440) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 11879456905) (lf 837759151089598488) (lf 882790193923702810) (lf 11879456905)) (node (lf 135801968320663) (lf 6862963501421172195358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 88520618557460) (lf 1744981) (lf 1744981)) (node (lf 1153058410315186392) (lf 7453376393276635529224) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10404369013426501148682) (lf 900815593925050414) (lf 909835981346619428) (lf 10404369013426501148682)) (node (lf 4228309039) (lf 9150666016837537234984) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 141303082745892) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 747675611254013966) (lf 3547567) (lf 3547567))) (node (node (lf 30239724199943) (lf 1135039058432458864) (lf 107759924707370) (lf 30239724199943)) (node (lf 179225630400518) (lf 9371873831031705026614) (lf 179225630400518) (lf 179225630400518)) (node (lf 1908841) (lf 1157536168062566468) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 1044916484390027284) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 747678904822841364) (lf 90117)) (node (lf 100617059377319) (lf 7379382255796850196496) (lf 108859436351530) (lf 100617059377319)) (node (lf 48933166964805) (lf 9372080996614564446262) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361844068098088) (lf 141300398456900) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1663115) (lf 3309935) (lf 7305658333195195957270) (lf 1663115)) (node (lf 3288719401) (lf 6641539521041959993372) (lf 9076870049835984470086) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 141296371269640) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191861423) (lf 9076464691784659927048) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1220629) (lf 1080953530968047640) (lf 84670180311066) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7600842271570151194654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400518164) (lf 1157533965818052628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114833115) (lf 8560199052099731406856) (lf 17114833115) (lf 17114833115))) (node (node (lf 120409073885339) (lf 1080959579020197934) (lf 1044946171204288548) (lf 120409073885339)) (node (lf 8523341855) (lf 9372080988917983051816) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 141303753916452) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 909805195020812302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 882786895388885012) (lf 13221568645)) (node (lf 97318121824393) (lf 7822230214356251344912) (lf 1062957271447273522) (lf 97318121824393)) (node (lf 128106595147913) (lf 9371864833728054919240) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621220008) (lf 1071967772794011722) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 13758603397) (lf 3473785) (lf 891795194289471510) (lf 13758603397)) (node (lf 11879653521) (lf 8855193845887406506012) (lf 9076870070726705397868) (lf 11879653521)) (node (lf 131405666967755) (lf 1071931486762811400) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107241) (lf 8559982879317617229832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 1116982328255512604) (lf 8781541976481743814682) (lf 117108525670533)) (node (lf 16711622839) (lf 8043618172535514284062) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 88520752775190) (lf 1630359) (lf 1630359)) (node (lf 114852675792886373586534460) (lf 666610813532012558) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684861595) (lf 900819991971561526) (lf 91267250077734) (lf 12684861595)) (node (lf 499769) (lf 9298086849239174463532) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 1107976775717404705) (lf 6375989279) (lf 6375989279)) (node (lf 3227927) (lf 8560172033800502018062) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 8781541973183208931348) (lf 13745036271623)) (node (lf 1342104577746755594) (lf 9297861658262689251352) (lf 1071984262045827122) (lf 1342104577746755594)) (node (lf 12175256455500821782538) (lf 9372062994310682837068) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132507057873069) (lf 130852689182830) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863536647) (lf 3473791) (lf 8781541974282720559126) (lf 43433863536647)) (node (lf 33538661720085) (lf 9371765730346996776988) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297806) (lf 78068681285646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131061) (lf 8560036922513145774088) (lf 8121131061) (lf 8121131061))) (node (node (lf 12282224791) (lf 1144003926154002462) (lf 1044926379994693668) (lf 12282224791)) (node (lf 104466222637210) (lf 9150566932148176764958) (lf 104466222637210) (lf 104466222637210)) (node (lf 2040025) (lf 84671052791834) (lf 2040025) (lf 2040025)) (node (lf 140204310388959) (lf 7453160223793056235534) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86441664369572614550798350) (lf 1135009371618508858) (lf 8781541983078813581350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 7822347324439237607470) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 141303216980010) (lf 729169) (lf 729169)) (node (lf 3490077) (lf 1044913186661007374) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261177481) (lf 3408225) (lf 8559982887014198624278) (lf 110512261177481)) (node (lf 91277957943850287122169870) (lf 9371765728147973521432) (lf 9076707919149887209540) (lf 91277957943850287122169870)) (node (lf 12249124504285802504260) (lf 88519813898248) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8855504637150434525356) (lf 8707502788712033533960) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 26939175854089) (lf 1080953530431176720) (lf 1107967979625021462) (lf 26939175854089)) (node (lf 65425170161715) (lf 8043708243428550230044) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948559) (lf 1107974028549603342) (lf 16174948559) (lf 16174948559)) (node (lf 17114783927) (lf 909801896485994504) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969822190145161576584) (lf 810742501865848876) (lf 127550328553508) (lf 7969822190145161576584)) (node (lf 12685058221) (lf 8043618178033072422952) (lf 12685058221) (lf 12685058221)) (node (lf 1827035) (lf 10804871204) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 1044913185855143950) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 1117005968225271886) (lf 108856349179946) (lf 1319069)) (node (lf 117111747289221) (lf 7822347327737772490804) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 130849266090017) (lf 2105553) (lf 2105553)) (node (lf 3260711) (lf 8781325800401094754324) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 8560036929110215540756) (lf 1335429)) (node (lf 100067236438178) (lf 7379400270195359711248) (lf 111058459639850) (lf 100067236438178)) (node (lf 57729259986953) (lf 9298077849736501100602) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 1157536168196784198) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10537279627) (lf 3457393) (lf 747680009300525078) (lf 10537279627)) (node (lf 3288702993) (lf 7600770212876601507868) (lf 9076843030437243453514) (lf 3288702993)) (node (lf 52232104534087) (lf 88519813251080) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203773255855) (lf 675614713715015688) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801155093) (lf 734173611149213724) (lf 1044919782925025306) (lf 46732801155093)) (node (lf 3825655849) (lf 6715425577628246376478) (lf 3825655849) (lf 3825655849)) (node (lf 14295802005) (lf 1157552657516003348) (lf 14295802005) (lf 14295802005)) (node (lf 15772377275) (lf 8707908112678497615880) (lf 15772377275) (lf 15772377275))) (node (node (lf 981886983952629915) (lf 819754099167117364) (lf 1071984262045827108) (lf 981886983952629915)) (node (lf 17114325179) (lf 9371729710346070769708) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 882796797234806822) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 78073110544398) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1062930883168059412) (lf 1006706695)) (node (lf 128104447402121) (lf 8043618164838932889616) (lf 909835981346619442) (lf 128104447402121)) (node (lf 119310502109321) (lf 9298239987019668127816) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958123) (lf 1107996566926999585) (lf 1958123) (lf 1958123))) (node (node (lf 918820095555354756) (lf 3219847) (lf 1071939182068645910) (lf 918820095555354756)) (node (lf 32439284441139) (lf 9297933718055750565916) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 1107974028146950152) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 74769609555976) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954848893111279748) (lf 783715955963707422) (lf 8707908122574102265882) (lf 954848893111279748)) (node (lf 12416524441) (lf 9371783745845017919518) (lf 12416524441) (lf 12416524441)) (node (lf 16577716375) (lf 1157533965952270358) (lf 16577716375) (lf 16577716375)) (node (lf 2089087) (lf 8559955861018387841038) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939732) (lf 981884785264377910) (lf 1044926379994791974) (lf 8117414157133615939732)) (node (lf 1564861) (lf 9372026947921477763116) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 10804936746) (lf 17114587355) (lf 17114587355)) (node (lf 3375385) (lf 7453376396575170412558) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 8781559987581718446100) (lf 40134926016521)) (node (lf 33538124898341) (lf 7600770210677578252312) (lf 129750157590578) (lf 33538124898341)) (node (lf 120410416455883) (lf 9298239990318203011150) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091621) (lf 141303753916532) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81605370723245044522893318) (lf 734173610343907344) (lf 8707773012386257649686) (lf 81605370723245044522893318)) (node (lf 103366442524820) (lf 7822257242551085383708) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436465229) (lf 1157532865903755278) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 9076545756577952743432) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31337759301641) (lf 819747502097350696) (lf 1107976775717404708) (lf 31337759301641)) (node (lf 4094124061) (lf 9372026940224896368670) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 891797397272313882) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 9076473702282449567758) (lf 1056893) (lf 1056893))) (node (node (lf 122606218043535) (lf 1080973872671359048) (lf 909818391979180070) (lf 122606218043535)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 107762944606258) (lf 1827037) (lf 1827037)) (node (lf 3473695) (lf 1071934784425279502) (lf 3473695) (lf 3473695)))) (node (node (node (lf 900812294115631236) (lf 3514795) (lf 82466190950422) (lf 900812294115631236)) (node (lf 131403519221903) (lf 8043681219631762702360) (lf 9076870048736472842308) (lf 131403519221903)) (node (lf 121509793849541) (lf 141302814277665) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 5534689829625983565832) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072136) (lf 734172511369134104) (lf 891797393312612378) (lf 82209907429036952849072136)) (node (lf 65425170161687) (lf 9150566931048665137180) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027432081) (lf 725164212334313492) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393785) (lf 74774575726600) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 32437673631771) (lf 927836092177694764) (lf 135247849472036) (lf 32437673631771)) (node (lf 16980091053) (lf 9371846801737359360040) (lf 16980091053) (lf 16980091053)) (node (lf 14698504347) (lf 108862456250404) (lf 14698504347) (lf 14698504347)) (node (lf 3318163) (lf 747675606287958030) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 1117009266760155220) (lf 130849266090026) (lf 29140078370853)) (node (lf 1026937276696404100) (lf 9372026952319524274228) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876131) (lf 17247928370) (lf 1876131) (lf 1876131)) (node (lf 3457321) (lf 693635714260353044) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 81367216242708) (lf 1409359877)) (node (lf 57727112241189) (lf 7379409277394614468624) (lf 1108013059601661994) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 9150566947541339553850) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 1071965573770756166) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758603403) (lf 3391859) (lf 891795194289405974) (lf 13758603403)) (node (lf 7583703057) (lf 9150296715071022415900) (lf 1071967769774112842) (lf 7583703057)) (node (lf 52232104534031) (lf 1157533965012746248) (lf 52232104534031) (lf 52232104534031)) (node (lf 1144046262788145326) (lf 7453160220494521352200) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10182981046451145187332) (lf 819744752848519196) (lf 1107970178647736346) (lf 10182981046451145187332)) (node (lf 3825639449) (lf 8043591150937750011934) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 141297177231380) (lf 1777815) (lf 1777815)) (node (lf 138554170359994) (lf 8781713103371979554824) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 33537051025429) (lf 927840490224205876) (lf 1108015258624950308) (lf 33537051025429)) (node (lf 12819226783) (lf 8043618180232095678508) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 1044926379994693665) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 909805195020877838) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 7305793440084505690132) (lf 1543626759)) (node (lf 1044936280432255142) (lf 9371846788543219826704) (lf 108859436351538) (lf 1044936280432255142)) (node (lf 8560262142083443769540) (lf 8855365009061525962828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930637) (lf 1157555961688080488) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453732484) (lf 3441021) (lf 7453367393773962166294) (lf 918828892453732484)) (node (lf 1378133375436881971) (lf 8043564128240474112028) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131406606491851) (lf 1157507577135939598) (lf 131406606491851) (lf 131406606491851)) (node (lf 9445818464107209818288) (lf 1044909887320260616) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 17044108140551) (lf 900809546275553310) (lf 1062934182240288794) (lf 17044108140551)) (node (lf 1531963) (lf 8043699237328807100446) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 1157555956185153558) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 9076464695083194810382) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882915351) (lf 1144014371850010678) (lf 1107976775717503014) (lf 52228882915351)) (node (lf 2105535) (lf 7600869301964008489006) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 108862456250410) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 891790799330131982) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 8781713109969049321492) (lf 79791760605864921497911300)) (node (lf 15906250925) (lf 6715371531134182948888) (lf 135247850012722) (lf 15906250925)) (node (lf 1053962173263995018) (lf 9372081013107238862932) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104396091565) (lf 639585916293333000) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113811198713999) (lf 810737552788455440) (lf 8781695096670051434518) (lf 113811198713999)) (node (lf 12617949332) (lf 9297996768450533867548) (lf 12617949332) (lf 12617949332)) (node (lf 5436448841) (lf 1157536164438687758) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 909801896485928968) (lf 8523817079) (lf 8523817079))) (node (node (lf 84628054252200188107210760) (lf 927833893154439208) (lf 111055640805412) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 7600842277067709333544) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 1071941381091762202) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105597) (lf 693632411296284686) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843104910) (lf 954875282128011340) (lf 1044926380800540710) (lf 8191210140627843104910)) (node (lf 1459212463857270853) (lf 9372062977818008420398) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 111055640870945) (lf 1826977) (lf 1826977)) (node (lf 3195173) (lf 6124994653782087483412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812062219) (lf 3309929) (lf 909809593067274262) (lf 1812062219)) (node (lf 855780697969049742) (lf 9371864807339775852568) (lf 909835984165224518) (lf 855780697969049742)) (node (lf 14832738507) (lf 141303753916449) (lf 14832738507) (lf 14832738507)) (node (lf 69826438094895) (lf 666607514460258312) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14026940559) (lf 783715955561054232) (lf 747682203894595610) (lf 14026940559)) (node (lf 135802102669479) (lf 9372080982320913285148) (lf 135802102669479) (lf 135802102669479)) (node (lf 8855378520966094717072) (lf 1157516373631746068) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775456441) (lf 8560172030501967134728) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029859659787) (lf 810743601377476654) (lf 1062957271447273508) (lf 50029859659787)) (node (lf 4228341807) (lf 9150512894450206359592) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 127550328438817) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 7453232281387094294542) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447600132) (lf 1135026963804553306) (lf 909834881834975274) (lf 1315079681447600132)) (node (lf 179225630408775) (lf 9150485880549023481910) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638241477) (lf 891820489163980868) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 882786895388770324) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 4630683653) (lf 3506497) (lf 1044916484390076436) (lf 4630683653)) (node (lf 57727112224777) (lf 8855193839290336739344) (lf 135247850012714) (lf 57727112224777)) (node (lf 128106595147973) (lf 9372080998813587701818) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449416) (lf 1157560357452955718) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11611119761) (lf 3375481) (lf 1071939182068580374) (lf 11611119761)) (node (lf 16174686383) (lf 6715371533333206204444) (lf 1071984262448529512) (lf 16174686383)) (node (lf 61029271330831) (lf 1044923633363648520) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991999184944) (lf 9076473698983914684424) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 117108525703317) (lf 927831143905607708) (lf 8781532969282489057306) (lf 117108525703317)) (node (lf 8120639513) (lf 7379535385880762466334) (lf 8120639513) (lf 8120639513)) (node (lf 1827015) (lf 747686058896179222) (lf 1827015) (lf 1827015)) (node (lf 68727329366077) (lf 1107960283043627016) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 1116991674574110772) (lf 91262820892710) (lf 85837127663781805736280084)) (node (lf 516157) (lf 9150503889449974857772) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 1071947978161569825) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 78073110609934) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3539273) (lf 882786898610257940) (lf 4764917767)) (node (lf 1044936280432255112) (lf 5829873772398985314328) (lf 1071967769371164722) (lf 1044936280432255112)) (node (lf 8560262142083443769480) (lf 9150666036628746534988) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441600868428) (lf 1157555961956515948) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 25840603766799) (lf 3359103) (lf 882787998121885718) (lf 25840603766799)) (node (lf 64325524299827) (lf 8855247889082935050268) (lf 64325524299827) (lf 64325524299827)) (node (lf 131406606491791) (lf 141296773922830) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 1107960283042971656) (lf 958515) (lf 958515))) (node (node (lf 1252030384833748998) (lf 981874339568369694) (lf 91262820859940) (lf 1252030384833748998)) (node (lf 11584834534455804051482) (lf 8855364983772758523934) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973286937) (lf 88521021095962) (lf 5973286937) (lf 5973286937)) (node (lf 17114783967) (lf 675618012249899022) (lf 17114783967) (lf 17114783967))) (node (node (lf 52228882882575) (lf 954865386523361338) (lf 8781532975879558823974) (lf 52228882882575)) (node (lf 2105533) (lf 7600959373956556062766) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 127554154201130) (lf 778329) (lf 778329)) (node (lf 3375389) (lf 909805197839646734) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92919001325701) (lf 3391835) (lf 9076870022348193775636) (lf 92919001325701)) (node (lf 25841409253391) (lf 7600842268271616311320) (lf 8560199085085080240196) (lf 25841409253391)) (node (lf 59928820162635) (lf 9298276037806919712880) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307497500845) (lf 7231763262812585050120) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 927837190414786698) (lf 918823943845543952) (lf 1062931983217033238) (lf 927837190414786698)) (node (lf 31339772698647) (lf 8043699236229295472668) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 1071945231530573838) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 74774575661064) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 101715094446217) (lf 1116985077504344104) (lf 135247849406500) (lf 101715094446217)) (node (lf 12685107381) (lf 7379517376979811090472) (lf 12685107381) (lf 12685107381)) (node (lf 1810651) (lf 141297579884570) (lf 1810651) (lf 1810651)) (node (lf 3187075) (lf 78068144439310) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 1144026466477916236) (lf 1071947978564812838) (lf 270365)) (node (lf 117111747322053) (lf 8043618184630142189620) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 127554154201138) (lf 1810593) (lf 1810593)) (node (lf 3326245) (lf 7305586274501646270484) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033385995) (lf 3162479) (lf 1107967979624366102) (lf 5033385995)) (node (lf 8781505959783715618958) (lf 9372080980121890029592) (lf 9076843028238220197958) (lf 8781505959783715618958)) (node (lf 15906513101) (lf 725162012505718792) (lf 15906513101) (lf 15906513101)) (node (lf 1648386740299874350) (lf 7453151213295266594824) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14026940553) (lf 900809545872900120) (lf 891797393312661530) (lf 14026940553)) (node (lf 855785096552431766) (lf 7527046288075924013086) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 64327403610181) (lf 141297176690708) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315055288) (lf 8560181037701221892104) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 87421711769739) (lf 918829992434565166) (lf 1044943972181000228) (lf 87421711769739)) (node (lf 4228309023) (lf 9298239969427482083368) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 130852689133604) (lf 6241820749) (lf 6241820749)) (node (lf 3358983) (lf 9076545759876487626766) (lf 3358983) (lf 3358983))) (node (node (lf 1324087980348211239) (lf 1144046257687216240) (lf 1107993268392067114) (lf 1324087980348211239)) (node (lf 13893181639) (lf 9371900852629469298742) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 1157552660737228868) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 1062930883167944724) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 747678905359712276) (lf 90119)) (node (lf 819750800968704162) (lf 5829873768000938803216) (lf 1107994367903711274) (lf 819750800968704162)) (node (lf 57729259987013) (lf 8043681238323460374586) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551554600) (lf 1107993271278157892) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10403045515) (lf 3342703) (lf 7453232285785140805654) (lf 10403045515)) (node (lf 3288719377) (lf 6862900449926877265948) (lf 1107994367904088134) (lf 3288719377)) (node (lf 1695823) (lf 747672307484598280) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 5682272789415183171592) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944596496389) (lf 1116982327987077144) (lf 882790193923768346) (lf 15944596496389)) (node (lf 1107989974220062870) (lf 8043564129339985739806) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368581) (lf 909815645347594260) (lf 14564368581) (lf 14564368581)) (node (lf 17114833083) (lf 8707773004689676255240) (lf 17114833083) (lf 17114833083))) (node (node (lf 120409073901723) (lf 1116988376039227438) (lf 1071967769371164708) (lf 120409073901723)) (node (lf 12819325111) (lf 7600842279266732589100) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 91270269976614) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 1044913185855193102) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3227973) (lf 891794094777843732) (lf 1220741)) (node (lf 128104984289447) (lf 7379517363785671557136) (lf 1071964470836232242) (lf 128104984289447)) (node (lf 128107132035269) (lf 8855365006862502707272) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1157555959674814538) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758734469) (lf 3506553) (lf 909809593067388950) (lf 13758734469)) (node (lf 16174686377) (lf 6862963500321660567580) (lf 1108015258625015916) (lf 16174686377)) (node (lf 114912858300559) (lf 1157555955245629448) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 8707556831907562078216) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136348821) (lf 1134996726765027356) (lf 891797396399898650) (lf 117110136348821)) (node (lf 12416622761) (lf 8855274911780210950174) (lf 12416622761) (lf 12416622761)) (node (lf 2023575) (lf 82472029536278) (lf 2023575) (lf 2023575)) (node (lf 16980484317) (lf 7231790287708884205582) (lf 16980484317) (lf 16980484317))) (node (node (lf 14832345243) (lf 918834390481076278) (lf 882796790993535014) (lf 14832345243)) (node (lf 499761) (lf 9371873825534146887724) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 1107976778603741222) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 8781532962685419290638) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852209159) (lf 3293515) (lf 891794097865015316) (lf 40133852209159)) (node (lf 1342104577880973322) (lf 6420178589958019465240) (lf 127551134302258) (lf 1342104577880973322)) (node (lf 1486230763086635018) (lf 9372081008709192351820) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139104127639757) (lf 141303217029230) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863667727) (lf 3506559) (lf 891795197376643094) (lf 43433863667727)) (node (lf 64325524299813) (lf 7379535384781250838556) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092566125265038) (lf 88520215904270) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566517) (lf 8707610875103090622472) (lf 8389566517) (lf 8389566517))) (node (node (lf 100066162573463) (lf 774711505823563816) (lf 1062940778772611108) (lf 100066162573463)) (node (lf 1548349) (lf 9298140884738121613342) (lf 1548349) (lf 1548349)) (node (lf 1777817) (lf 882794047985975322) (lf 1777817) (lf 1777817)) (node (lf 9445881518900173848766) (lf 8707538820807587446798) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 86441664369572614550765582) (lf 1144016570873266234) (lf 891803993469665318) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 8043708253324154880046) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 10805477418) (lf 1056857) (lf 1056857)) (node (lf 3359007) (lf 9076842997451894620174) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 8707556839604143472662) (lf 110512261243017)) (node (lf 91277957943850287122137102) (lf 7379535382582227583000) (lf 1044942873474957380) (lf 91277957943850287122137102)) (node (lf 114912724082885) (lf 141296773898254) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 8781289765007005958152) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10035244966473436872712) (lf 1116982327450206224) (lf 84665214205978) (lf 10035244966473436872712)) (node (lf 30239992635415) (lf 8043735265026314502172) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448465) (lf 1157560353694859278) (lf 14027448465) (lf 14027448465)) (node (lf 139654621749430) (lf 1044909887320375304) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7969822190145161560200) (lf 819749701120606252) (lf 129749620244516) (lf 7969822190145161560200)) (node (lf 12685058205) (lf 7600959370658021179432) (lf 12685058205) (lf 12685058205)) (node (lf 14967070875) (lf 10804936740) (lf 14967070875) (lf 14967070875)) (node (lf 3260675) (lf 1071934784022020110) (lf 3260675) (lf 3260675))) (node (node (lf 1319065) (lf 1135020366734786638) (lf 111055640870954) (lf 1319065)) (node (lf 1026937276964864197) (lf 8855392017465150701620) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1712289) (lf 130852689133618) (lf 1712289) (lf 1712289)) (node (lf 3309863) (lf 675621315750838292) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 8781397857995132813332) (lf 1335435)) (node (lf 1384489) (lf 8043483056850111528976) (lf 1107996566926999594) (lf 1384489)) (node (lf 57729259970569) (lf 8043708259921224646714) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 1044943976006484038) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11611021451) (lf 3482023) (lf 9076545764274534137878) (lf 11611021451)) (node (lf 7583703085) (lf 7822131141761518780444) (lf 8781713139655863271498) (lf 7583703085)) (node (lf 61028197556295) (lf 882794046778015752) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374734) (lf 675614714251886600) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 29139004465157) (lf 756694358065217564) (lf 1062934181702942746) (lf 29139004465157)) (node (lf 3825655833) (lf 6862999530218191224862) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573102740) (lf 1157554856539291668) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 139654890078426) (lf 8781695088973470040072) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 981886983818403978) (lf 837768497676632116) (lf 127551134302244) (lf 981886983818403978)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 1157532867514368038) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 1107963581577904142) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1071938082557018132) (lf 1543577607)) (node (lf 128104984289417) (lf 7822320286348798918672) (lf 1044943972181000242) (lf 128104984289417)) (node (lf 128106595131529) (lf 9372026963314640552008) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1107996567665557578) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648376964) (lf 3375485) (lf 82471157121046) (lf 918828891648376964)) (node (lf 3691421747) (lf 6862972507520915324956) (lf 3691421747) (lf 3691421747)) (node (lf 122609439695047) (lf 1157560353292206088) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057856721) (lf 74770146426888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954862087250813060) (lf 810737553727979550) (lf 8781695098869074690074) (lf 954862087250813060)) (node (lf 16711622825) (lf 7822320294045380313118) (lf 16711622825) (lf 16711622825)) (node (lf 16577519767) (lf 909815645481811990) (lf 16577519767) (lf 16577519767)) (node (lf 69826975227967) (lf 8707529813608332689422) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302559) (lf 1080963977066709046) (lf 1062940778772709414) (lf 1302559)) (node (lf 1564857) (lf 9298276000423524368428) (lf 1564857) (lf 1564857)) (node (lf 1827023) (lf 17247387690) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 8560181040999756775438) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 909808496374530068) (lf 40134926082057)) (node (lf 59926403964965) (lf 7822131139562495524888) (lf 1108015258624950322) (lf 59926403964965)) (node (lf 1053962173398221003) (lf 9372062995410194464846) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507057823949) (lf 5460875831733246869512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365067) (lf 756694357259911184) (lf 8781559988681230073878) (lf 87420906365067)) (node (lf 12617973941) (lf 8043618171436002656284) (lf 12617973941) (lf 12617973941)) (node (lf 5436465225) (lf 891801246435426318) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 74770146476040) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 48929945346057) (lf 837761900606865448) (lf 3355787300) (lf 48929945346057)) (node (lf 8389107771) (lf 9372062969021915398174) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 909815645750247450) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 693632410356760590) (lf 1056889) (lf 1056889))) (node (node (lf 7010483411371519295630) (lf 1117002669690388552) (lf 9076707902657212792870) (lf 7010483411371519295630)) (node (lf 46734412161093) (lf 8855419035764380090414) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 141300398063666) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 9076870019049658892302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900812294652502148) (lf 3539297) (lf 82466727821334) (lf 900812294652502148)) (node (lf 105015105872015) (lf 9298059816646293913624) (lf 1107993268392460356) (lf 105015105872015)) (node (lf 130305886871749) (lf 141303082745889) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 5682263782215928414216) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035389090458612408328) (lf 734173610880778264) (lf 1062934181702828058) (lf 10035389090458612408328)) (node (lf 65424633159703) (lf 9298140883638609985564) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 88520618442772) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 1107960283043086344) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029859676187) (lf 954857689941966892) (lf 891820483057057828) (lf 50029859676187)) (node (lf 16980091037) (lf 8855355982071061905448) (lf 16980091037) (lf 16980091037)) (node (lf 1794203) (lf 141300532297764) (lf 1794203) (lf 1794203)) (node (lf 3326211) (lf 747675606824828942) (lf 3326211) (lf 3326211))) (node (node (lf 24741763391493) (lf 1135023665269669972) (lf 7785037866) (lf 24741763391493)) (node (lf 1026937276964839556) (lf 9372080995515052818484) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925283) (lf 135250735710258) (lf 1925283) (lf 1925283)) (node (lf 3506473) (lf 747678904554389524) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 882786895388819476) (lf 2483101701)) (node (lf 57727649128487) (lf 8043492064049366286352) (lf 129750157590570) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 9298140900131284402234) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803241) (lf 1157555959406379078) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13758734475) (lf 3473779) (lf 909809593067323414) (lf 13758734475)) (node (lf 11879702701) (lf 9297870667660967264284) (lf 9076870052035007725642) (lf 11879702701)) (node (lf 61028197556239) (lf 909815644542287880) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144045712696787118) (lf 8559964864919107715080) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10182981059645284720644) (lf 837759151358033948) (lf 7305793443383040573466) (lf 10182981059645284720644)) (node (lf 8120639541) (lf 6863008537417445982238) (lf 8120639541) (lf 8120639541)) (node (lf 16577667271) (lf 1107974028952256532) (lf 16577667271) (lf 16577667271)) (node (lf 139653681987770) (lf 1062924286635638792) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 51129237069845) (lf 954862087988478004) (lf 130849669234724) (lf 51129237069845)) (node (lf 17114325167) (lf 8855274919476792344620) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 1044926383820439590) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 1044913185855258638) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 7453367392674450538516) (lf 2617368583)) (node (lf 1044931881915957384) (lf 9371864802941729341456) (lf 1107994367903711282) (lf 1044931881915957384)) (node (lf 7969930299079227113608) (lf 9298086866831360507980) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930605) (lf 127554154299496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3473789) (lf 8560172038198548529174) (lf 1171471)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 725164211931660302) (lf 131405532717199) (lf 131405532717199)) (node (lf 9445818464106941382832) (lf 1062924286098178056) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 30238650343447) (lf 918823944785068062) (lf 1071941381495046170) (lf 30238650343447)) (node (lf 34638576115755) (lf 8855355976573503766558) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 88520753315862) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002892771967038) (lf 5682272792713718054926) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 34636696870927) (lf 900822190994817082) (lf 7305793449980110340134) (lf 34636696870927)) (node (lf 1548473) (lf 7600878309163263246382) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 141300532297770) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 9076689875064563744782) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 1062930883705405460) (lf 79791760605869319544422404)) (node (lf 15906349229) (lf 7379454317788934766616) (lf 7453376426261984362564) (lf 15906349229)) (node (lf 1053962173398212746) (lf 9150666044325327929434) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507057627309) (lf 6124958618387998687240) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198697611) (lf 819744752043212816) (lf 1044917584707518486) (lf 113811198697611)) (node (lf 103366442524820) (lf 9371783744745506291740) (lf 103366442524820) (lf 103366442524820)) (node (lf 7583965261) (lf 1157552657113350158) (lf 7583965261) (lf 7583965261)) (node (lf 8121147447) (lf 1044909887320309768) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107194376) (lf 954855490918711336) (lf 127550328487972) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 6715425583125804515368) (lf 4094009373) (lf 4094009373)) (node (lf 1558297154291458074) (lf 1071945232335880218) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 2105593) (lf 8781343811501069385742) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843072142) (lf 1080976071694614604) (lf 9076843010646034153510) (lf 8191210140627843072142)) (node (lf 1459208065542299652) (lf 9372080992216517935150) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810649) (lf 111061479538738) (lf 1810649) (lf 1810649)) (node (lf 3227941) (lf 675621310784782356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2885804043) (lf 3342697) (lf 1044917583901655062) (lf 2885804043)) (node (lf 1071961176731410598) (lf 8043735262827291246616) (lf 9076707920249398837318) (lf 1071961176731410598)) (node (lf 15906480331) (lf 725157614459142152) (lf 15906480331) (lf 15906480331)) (node (lf 1648386740367253582) (lf 666607514997129224) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 114908697059465) (lf 810737553325326360) (lf 747682208323780634) (lf 114908697059465)) (node (lf 105015642742935) (lf 6862945487022662680606) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794261) (lf 88520618491924) (lf 1794261) (lf 1794261)) (node (lf 136905775325369) (lf 882780301540491272) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738740763) (lf 819750800632234030) (lf 107759924707364) (lf 50031738740763)) (node (lf 4228341791) (lf 8855419032465845207080) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 127554154201124) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 8560036925811680657422) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 1144034163059310682) (lf 1062957271447273514) (lf 1368103)) (node (lf 1468216364308684806) (lf 9371846809433940754486) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 15906676933) (lf 1157533969039278148) (lf 15906676933) (lf 15906676933)) (node (lf 3244331) (lf 891794094777729044) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 4630814725) (lf 3522881) (lf 1071938082556952596) (lf 4630814725)) (node (lf 89464347826477860678582308) (lf 6862963493724590800912) (lf 891820483057057842) (lf 89464347826477860678582308)) (node (lf 110514274869385) (lf 7600977402648716738632) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621449384) (lf 1044946175029739594) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13758603409) (lf 3408249) (lf 82471157055510) (lf 13758603409)) (node (lf 11879686313) (lf 6862945485923151052828) (lf 9076870068527682142312) (lf 11879686313)) (node (lf 100949364644900102929465358) (lf 1157552656710696968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991998988336) (lf 693629112761401352) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 99516071190661) (lf 954852741669879836) (lf 882790197145141274) (lf 99516071190661)) (node (lf 12416639157) (lf 7527109338470707314718) (lf 12416639157) (lf 12416639157)) (node (lf 2023647) (lf 1157516373765963798) (lf 2023647) (lf 2023647)) (node (lf 14020102025498824900668) (lf 5534689832924518449166) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10478164998020239958042) (lf 1135006073083625524) (lf 882796790993469478) (lf 10478164998020239958042)) (node (lf 516153) (lf 9298077842039919706156) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 1071947981584711718) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 1107963581577969678) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 9076680871163843870740) (lf 4765048839)) (node (lf 32438747504683) (lf 6862891440528599253016) (lf 111058459639858) (lf 32438747504683)) (node (lf 8560262142083443753096) (lf 9298239989218691383372) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639378441600868396) (lf 129753177555052) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 43432789811215) (lf 3383707) (lf 9076680872263355498518) (lf 43432789811215)) (node (lf 29140480991253) (lf 6863008536317934354460) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 747686058359308302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 747672308289945608) (lf 974899) (lf 974899))) (node (node (lf 1252030385236402182) (lf 1080953531370700830) (lf 882796790993436708) (lf 1252030385236402182)) (node (lf 11584834534455803985946) (lf 9298086841542593069086) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120901657) (lf 88521021145114) (lf 8120901657) (lf 8120901657)) (node (lf 17114783935) (lf 675618012786769934) (lf 17114783935) (lf 17114783935))) (node (node (lf 52231030431767) (lf 981886984287633466) (lf 882796794214907942) (lf 52231030431767)) (node (lf 1515697) (lf 9150485876150976970798) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 141302814277674) (lf 778321) (lf 778321)) (node (lf 3391773) (lf 9076707889463073259534) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261111941) (lf 3539291) (lf 1107966880113393684) (lf 110512261111941)) (node (lf 61026049810471) (lf 7379508360984463310872) (lf 8707773037675025088580) (lf 61026049810471)) (node (lf 51132458688581) (lf 9372063014101892137072) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127393965) (lf 7305550239107557474312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927837191354318991) (lf 927831143100301328) (lf 9076861016248450646038) (lf 927837191354318991)) (node (lf 65424767508503) (lf 8855355975473992138780) (lf 65424767508503) (lf 65424767508503)) (node (lf 7583965201) (lf 1157555955648282638) (lf 7583965201) (lf 7583965201)) (node (lf 17114800375) (lf 1107960283043020808) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307280490633) (lf 1134999476013858856) (lf 107756703334436) (lf 119307280490633)) (node (lf 12685107373) (lf 8855256902879259574312) (lf 12685107373) (lf 12685107373)) (node (lf 14832853147) (lf 1157560354500165658) (lf 14832853147) (lf 14832853147)) (node (lf 3195139) (lf 78068681310222) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 954876381639639118) (lf 9076870032243798425638) (lf 270361)) (node (lf 125907840344261) (lf 8855355988668131672116) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 141302814277682) (lf 1777873) (lf 1777873)) (node (lf 3162407) (lf 7453160227091591118868) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033517067) (lf 3211631) (lf 747680004334469142) (lf 5033517067)) (node (lf 1071961176664227982) (lf 6198817663272125448220) (lf 1062958371496099910) (lf 1071961176664227982)) (node (lf 14832738501) (lf 725164211529007112) (lf 14832738501) (lf 14832738501)) (node (lf 132507192090799) (lf 8559955857719852957704) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14027202705) (lf 918823944382414872) (lf 1044919782924959770) (lf 14027202705)) (node (lf 1107989974287311014) (lf 8043555122140730982430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327672045637) (lf 882794047583322132) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445854497302006923448) (lf 8707754990291166740488) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008792731) (lf 927837191689322542) (lf 1062958370958917668) (lf 102815008792731)) (node (lf 8523341879) (lf 9372026945722454507560) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 141303216980004) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 78068681359374) (lf 3178761) (lf 3178761))) (node (node (lf 1324083581899038726) (lf 1135043456478969976) (lf 909835981346619434) (lf 1324083581899038726)) (node (lf 13826064583) (lf 9150666024534118629430) (lf 13826064583) (lf 13826064583)) (node (lf 66528037642281) (lf 1157554859760517188) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 1071938082556903444) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 141837671120900) (lf 3391797) (lf 7231871355800711905300) (lf 141837671120900)) (node (lf 95668787273890) (lf 6346382602065745772560) (lf 1044946171204288554) (lf 95668787273890)) (node (lf 40136939708425) (lf 8043699252721969889338) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598065704) (lf 1157560357318737988) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 13624270987) (lf 3408241) (lf 8560036930209727168534) (lf 13624270987)) (node (lf 7583703087) (lf 7379409283991684235292) (lf 8781695125257353756746) (lf 7583703087)) (node (lf 44535523139655) (lf 747686057956655112) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773485231) (lf 675614713312362504) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004497941) (lf 1134996726496591896) (lf 891797393312727066) (lf 29139004497941)) (node (lf 1515577) (lf 8855220868584682405918) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 1044916484390002708) (lf 14832804037) (lf 14832804037)) (node (lf 16980336827) (lf 909801899304763400) (lf 16980336827) (lf 16980336827))) (node (node (lf 837756402579759242) (lf 1135002774548742190) (lf 111058459639844) (lf 837756402579759242)) (node (lf 12819325103) (lf 8855220876281263800364) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 141298384584742) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 1062927584633110542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3293509) (lf 909808493555761172) (lf 1613957)) (node (lf 101716168335497) (lf 9371765723749927010320) (lf 107759924707378) (lf 101716168335497)) (node (lf 114912455598217) (lf 9150512912042392404040) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941739) (lf 111061479882826) (lf 1941739) (lf 1941739))) (node (node (lf 13758734493) (lf 3539321) (lf 1044917583901769750) (lf 13758734493)) (node (lf 16174686353) (lf 7527046286976412385308) (lf 1108016358136643694) (lf 16174686353)) (node (lf 131405666967751) (lf 88519813791752) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107185) (lf 693629117190586376) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136283269) (lf 756694358199435294) (lf 8560199061995336056858) (lf 117110136283269)) (node (lf 12416622745) (lf 9150422816960100646942) (lf 12416622745) (lf 12416622745)) (node (lf 16577716423) (lf 882794047717539862) (lf 16577716423) (lf 16577716423)) (node (lf 16980484285) (lf 7305577264003856629774) (lf 16980484285) (lf 16980484285))) (node (node (lf 12684861589) (lf 927841589735833654) (lf 891803990382493734) (lf 12684861589)) (node (lf 466993) (lf 9150666019036560490540) (lf 466993) (lf 466993)) (node (lf 1827035) (lf 1107976776456257574) (lf 1827035) (lf 1827035)) (node (lf 3293463) (lf 882783600075374606) (lf 3293463) (lf 3293463)))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 8560199058696801173524) (lf 22541666230281)) (node (lf 1417261) (lf 6862900447727854010392) (lf 1108013059601662002) (lf 1417261)) (node (lf 1486237360156401674) (lf 8855419053356566134862) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 139104127639725) (lf 1157560360137310318) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81604190059559036492267526) (lf 3539327) (lf 9076689879462610255894) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 7527109337371195686940) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092016033906830) (lf 78073983025166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852433461) (lf 8781397851398063046664) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 783718705078321192) (lf 1071947978161569828) (lf 1253401)) (node (lf 4094124085) (lf 9371927861033094037534) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 891797393312587802) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 8781325797102559870990) (lf 2105473) (lf 2105473))) (node (node (lf 87421577519247) (lf 927851485340483656) (lf 9076689888258703278118) (lf 87421577519247)) (node (lf 2105505) (lf 8855364992568851546158) (lf 2105505) (lf 2105505)) (node (lf 1056849) (lf 17247928362) (lf 1056849) (lf 1056849)) (node (lf 3408159) (lf 1062927585170522126) (lf 3408159) (lf 3408159)))) (node (node (node (lf 756688309946753156) (lf 3473761) (lf 693636813771980822) (lf 756688309946753156)) (node (lf 97318524477583) (lf 8043618169236979400728) (lf 1062957271984472132) (lf 97318524477583)) (node (lf 130306155323595) (lf 88520216551438) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 639585921662042120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035389081661512728584) (lf 1134996725959720976) (lf 84665751076890) (lf 10035389081661512728584)) (node (lf 65424633258023) (lf 9298113862040845713436) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 725162013311025172) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393833) (lf 1062924286098292744) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 900814494413422636) (lf 130849266090020) (lf 1269787)) (node (lf 16980091061) (lf 8043681228427855724584) (lf 16980091061) (lf 16980091061)) (node (lf 14967070923) (lf 107762944606244) (lf 14967070923) (lf 14967070923)) (node (lf 3285391) (lf 78073110495246) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 1144027565989544014) (lf 127550328553514) (lf 1319057)) (node (lf 954875284611965060) (lf 9150539922645040398388) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9445732885817342951584) (lf 141303216980018) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326247) (lf 9076473705580984451092) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 10872766596) (lf 3473723) (lf 747678909788897300) (lf 10872766596)) (node (lf 31338833174565) (lf 6198817656675055681552) (lf 1071984262045827114) (lf 31338833174565)) (node (lf 57729796874249) (lf 8043735281518988918842) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 1157552660871446598) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13758505099) (lf 3506545) (lf 82466727870486) (lf 13758505099)) (node (lf 3288670225) (lf 8043492070646436053020) (lf 1062960570519355466) (lf 3288670225)) (node (lf 43435743043599) (lf 1157532865501102088) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374702) (lf 7231799291609604079624) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 1071941381091901466) (lf 46732801187861)) (node (lf 8120639543) (lf 7379508364282998194206) (lf 8120639543) (lf 8120639543)) (node (lf 1777863) (lf 1157555956050935828) (lf 1777863) (lf 1777863)) (node (lf 139654890078394) (lf 1044909888126124040) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 981886983952621706) (lf 900818892459933748) (lf 1108013059601661988) (lf 981886983952621706)) (node (lf 12819292319) (lf 9371765739143089799212) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 891803996489564198) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 882783596854001678) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 81371645493268) (lf 2617319431)) (node (lf 128105521160329) (lf 8043681215233716191248) (lf 1062958370958917682) (lf 128105521160329)) (node (lf 128107132035209) (lf 9372062992111659581512) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925323) (lf 1157560357721391178) (lf 1925323) (lf 1925323))) (node (node (lf 918828892453732490) (lf 3391869) (lf 1107967979624480790) (lf 918828892453732490)) (node (lf 3959857203) (lf 7379481341585722294300) (lf 3959857203) (lf 3959857203)) (node (lf 131405532717255) (lf 725160913396727822) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057660081) (lf 882780298319003656) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 954862087519248516) (lf 819744752982736926) (lf 1044919783730774042) (lf 954862087519248516)) (node (lf 16711622809) (lf 8043681222930297585694) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568620961942) (lf 1157552657650221078) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 14093889002893308969054) (lf 8781316789903305113614) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 17044242358287) (lf 1116992774085738550) (lf 1071947978161668134) (lf 17044242358287)) (node (lf 1564849) (lf 9372080991117006307372) (lf 1564849) (lf 1564849)) (node (lf 2089183) (lf 107762944606250) (lf 2089183) (lf 2089183)) (node (lf 3424537) (lf 8707754993589701623822) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79790579942186610048679940) (lf 3490125) (lf 9076707892761608142868) (lf 79790579942186610048679940)) (node (lf 11068532865974057410602) (lf 8043492068447412797464) (lf 130849669234738) (lf 11068532865974057410602)) (node (lf 981897982156300426) (lf 9372081009808703979598) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507057823917) (lf 5534662808028219293704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938927759) (lf 774708755769425936) (lf 909809595886157846) (lf 96217938927759)) (node (lf 103366442524820) (lf 8855274910680699322396) (lf 103366442524820) (lf 103366442524820)) (node (lf 7583965263) (lf 1157533965415399438) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 882780298319052808) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84626873552489231146975240) (lf 900812295390167080) (lf 107756703268900) (lf 84626873552489231146975240)) (node (lf 4094074925) (lf 9372080983420424912926) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 1157552657918656538) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 6125012664882062114830) (lf 1056881) (lf 1056881))) (node (node (lf 8191075032088930599054) (lf 1135017068199903304) (lf 8707908129171172032550) (lf 8191075032088930599054)) (node (lf 42336097181701) (lf 9150666020136072118318) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827025) (lf 108862456250418) (lf 1827025) (lf 1827025)) (node (lf 3522847) (lf 1107963581578510350) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900812294652559497) (lf 3178857) (lf 882787994900398102) (lf 900812294652559497)) (node (lf 131404458746023) (lf 9371846792941266337816) (lf 8560199086184591867974) (lf 131404458746023)) (node (lf 13758980293) (lf 17247928353) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574767) (lf 666607514057605128) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731956873) (lf 756694357796782104) (lf 1071941381091786778) (lf 9731956873)) (node (lf 93696104730989123407855654) (lf 9371927859933582409756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 141297176576020) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445145505848) (lf 7305793433487435923464) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50029725442059) (lf 1080958479508570156) (lf 909834881834975268) (lf 50029725442059)) (node (lf 1564735) (lf 9371864816135868874792) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 111061479538724) (lf 14698504347) (lf 14698504347)) (node (lf 3350935) (lf 7231871352502177021966) (lf 3350935) (lf 3350935))) (node (node (lf 1315075283132653572) (lf 1144030864524427348) (lf 135247849472042) (lf 1315075283132653572)) (node (lf 1630279) (lf 8043618185729653817398) (lf 1630279) (lf 1630279)) (node (lf 15705342114) (lf 135248588226610) (lf 15705342114) (lf 15705342114)) (node (lf 3522857) (lf 81366679322644) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 4630585349) (lf 3440961) (lf 891794094777778196) (lf 4630585349)) (node (lf 57727112241161) (lf 9297870661063897497616) (lf 1108015258624950314) (lf 57727112241161)) (node (lf 114912455614661) (lf 9371927876426256826426) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 108862456627270) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10537279621) (lf 3211639) (lf 1044917583901704214) (lf 10537279621)) (node (lf 11879702697) (lf 9371657643955939688476) (lf 1107996566927343690) (lf 11879702697)) (node (lf 52232104501263) (lf 1157536164036034568) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974385) (lf 8707538817509052563464) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645553156100) (lf 900809546141335580) (lf 8560172040397571784730) (lf 10182981059645553156100)) (node (lf 3825541145) (lf 8043600158137004769310) (lf 3825541145) (lf 3825541145)) (node (lf 14564253847) (lf 88520752660502) (lf 14564253847) (lf 14564253847)) (node (lf 2072701) (lf 9076861008551869251592) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962132) (lf 981883685752750132) (lf 1108016358136594468) (lf 10478020867438799962132)) (node (lf 17114325151) (lf 7527172396562072010796) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 1157552658723962918) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 1062927584633176078) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 8560172037099036901396) (lf 4764852231)) (node (lf 1044936279962468488) (lf 8855364976076177129488) (lf 1044946171204288562) (lf 1044936279962468488)) (node (lf 8560226109437932765320) (lf 9298113888429124780108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 141302814376040) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204107) (lf 3506557) (lf 8707745990788493377558) (lf 17043571204107)) (node (lf 31339638579237) (lf 7379508363183486566428) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439662223) (lf 693632416597884942) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818463007429755056) (lf 1071931485487136776) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10256632915856673923078) (lf 927831144039825438) (lf 1107970178648277018) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 9298077834343338311710) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 141297311449110) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711701987074490430) (lf 675618011847245838) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52228882915343) (lf 918836589504331834) (lf 7453367402570055188518) (lf 52228882915343)) (node (lf 1548465) (lf 7600896323561772761134) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 111061479538730) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 8560199055398266290190) (lf 3195163) (lf 3195163)))) (node (node (node (lf 92918464454789) (lf 3391829) (lf 9076861015148939018260) (lf 92918464454789)) (node (lf 129754989985965) (lf 7822176175558769311768) (lf 891820486144081988) (lf 129754989985965)) (node (lf 1679437) (lf 9298239996915272777818) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 639585916695986184) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206245908618) (lf 837759150552727568) (lf 9076843001849941131286) (lf 783713206245908618)) (node (lf 1499191) (lf 8043681221830785957916) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 1062938032275816462) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 1062924286098227208) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84122774184073) (lf 981877088682983464) (lf 130849266024484) (lf 84122774184073)) (node (lf 8389107757) (lf 7379508369780556333096) (lf 8389107757) (lf 8389107757)) (node (lf 12765570287955624935450) (lf 1071941382367461402) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2105585) (lf 693632415725469710) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 1117004868713644108) (lf 1062940779310055462) (lf 1318945)) (node (lf 1459212463588810756) (lf 9150404814656219037748) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810641) (lf 111059332055090) (lf 1810641) (lf 1810641)) (node (lf 3260709) (lf 675621311321653268) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033287691) (lf 3178861) (lf 1062931982679572502) (lf 5033287691)) (node (lf 1071953480082833550) (lf 8855419023669752184856) (lf 8707908146763358076998) (lf 1071953480082833550)) (node (lf 130306155323589) (lf 725160912994074632) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648379043718479918) (lf 7231790284410349322248) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 114910844559503) (lf 819744752580083736) (lf 84665751126042) (lf 114910844559503)) (node (lf 135802505322663) (lf 8043537107742221467678) (lf 135802505322663) (lf 135802505322663)) (node (lf 1786068) (lf 141297176625172) (lf 1786068) (lf 1786068)) (node (lf 136904835801273) (lf 9076680864566774104072) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10404368998033204142090) (lf 837765199141748782) (lf 1107993268392067108) (lf 10404368998033204142090)) (node (lf 8523341883) (lf 9150566937645734903848) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 141302814277668) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 8781397854696597929998) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 1117024659922944112) (lf 1071964470836232234) (lf 30239724216359)) (node (lf 179225227747334) (lf 9371864823832450269238) (lf 179225227747334) (lf 179225227747334)) (node (lf 129757943210180) (lf 909834887673495620) (lf 129757943210180) (lf 129757943210180)) (node (lf 3309867) (lf 909808493555646484) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1122437) (lf 3547567) (lf 81371645427732) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 8043555114444149587984) (lf 909834881834975282) (lf 89464347826477860678582280)) (node (lf 128107132035271) (lf 8855355999663247949896) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992018976014504) (lf 1157552661139882058) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13758734481) (lf 3424633) (lf 1107967979624415254) (lf 13758734481)) (node (lf 11879686289) (lf 7379454319987958022172) (lf 1108013059601760360) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 1157554855733985288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 7231817306008113594376) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117108257235077) (lf 981874339434151964) (lf 8560181047596826542106) (lf 117108257235077)) (node (lf 12416639145) (lf 7600896314765679738910) (lf 12416639145) (lf 12416639145)) (node (lf 1826967) (lf 141297310842902) (lf 1826967) (lf 1826967)) (node (lf 14020102025498824769596) (lf 666610812592488462) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10478164998020239958036) (lf 1144013272338382900) (lf 891803990382428198) (lf 10478164998020239958036)) (node (lf 516145) (lf 9371864818334892130348) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 1157555957258895398) (lf 6376087583) (lf 6376087583)) (node (lf 3326229) (lf 7305793436785970806798) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79187223900077411688054791) (lf 3195211) (lf 7453376399873705295892) (lf 79187223900077411688054791)) (node (lf 10994520702001000833034) (lf 7379400274593406222360) (lf 1107996566926999602) (lf 10994520702001000833034)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 1639371844329504812) (lf 141303082811500) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43433863553039) (lf 3408255) (lf 7453376400973216923670) (lf 43433863553039)) (node (lf 64324987412517) (lf 7379517370382741323804) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 88520215838734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 203417570934834) (lf 7231871349203642138632) (lf 203417570934834) (lf 203417570934834))) (node (node (lf 10671562903) (lf 1116982328389730334) (lf 891803990382395428) (lf 10671562903)) (node (lf 12685107355) (lf 8043735266125826129950) (lf 12685107355) (lf 12685107355)) (node (lf 1777877) (lf 84665751052314) (lf 1777877) (lf 1777877)) (node (lf 17114718431) (lf 7231799294908138962958) (lf 17114718431) (lf 17114718431))) (node (node (lf 86440483642843358226989070) (lf 1080966176089964602) (lf 9076680881059448520742) (lf 86440483642843358226989070)) (node (lf 1515681) (lf 7600977388355065577518) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 141303082745898) (lf 761945) (lf 761945)) (node (lf 3440925) (lf 8707908115977032499214) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 693636809342795798) (lf 92919001391241)) (node (lf 61026049810447) (lf 7822230218754297856024) (lf 8781560013969997512772) (lf 61026049810447)) (node (lf 59928551710789) (lf 9372081028500401651824) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 7453124191697502322696) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 927837191354310794) (lf 954852740864573456) (lf 1071939182471790614) (lf 927837191354310794)) (node (lf 34638307680295) (lf 9298077833243826683932) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448525) (lf 88520216444942) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672183) (lf 882780298319118344) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969714099905612644488) (lf 1144006675268616232) (lf 108856349179940) (lf 7969714099905612644488)) (node (lf 12685107357) (lf 9150404808059149271080) (lf 12685107357) (lf 12685107357)) (node (lf 14832853195) (lf 91270269943844) (lf 14832853195) (lf 14832853195)) (node (lf 3219847) (lf 882783596853886990) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 981897979403911246) (lf 1107976775718043686) (lf 270353)) (node (lf 117111478853765) (lf 9298077846437966217268) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105561) (lf 129753177489458) (lf 2105561) (lf 2105561)) (node (lf 3211559) (lf 8559964871516177481748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171595) (lf 3244399) (lf 747680004871340054) (lf 1171595)) (node (lf 1450033) (lf 6346391615862070296604) (lf 9076861042636729712710) (lf 1450033)) (node (lf 15906480325) (lf 74769206878216) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735759) (lf 8707529810309797806088) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114910844559497) (lf 927831143637172248) (lf 1062934181702877210) (lf 114910844559497)) (node (lf 1107989974287310998) (lf 6715398556030482104350) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327672045589) (lf 1157532866306408468) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058409375531192) (lf 891787500795248648) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120407194837147) (lf 954858789453594670) (lf 1071965570347876388) (lf 120407194837147)) (node (lf 4228243487) (lf 9298275998224501112872) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 10805477412) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 882783596853936142) (lf 3211529) (lf 3211529))) (node (node (lf 1324087979945549830) (lf 1144050655733727352) (lf 1044943972181000234) (lf 1324087979945549830)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 1157555959272161348) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506477) (lf 81371645378580) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p40653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87c110803d003a4ffe1fb93fd87ae4fee410882aa7f30c6418d8b6100ca298a9f9d3cf193e38c4211842d0ea21d5c5ff93f527ee22243b9889f0f5e31b43aa8c010ea6300c3a385df0bb21bc437786cb27e614345ec81530242298a9fbc7510eae2ffc3a385e30ba21a8434d84cf09ba19ac5fc8a2701de13129fac29105262d840318a26a7e704c436893cf0bbe174471884230a5d4fc69e787510eae2ffc3a98c0307b62fdc3198c9f085a38c29f7c5df0bb24f76081850ca7b3137407653cf8ea21d54600875318060f041dd93d927ba17c49e78e36a7db0a4c26e86a0a7d70d4c39153e9814e2b0a9f3c3590b0a1bc439193e5913a4f8e45888aea7c320a499181f2a7bf4cec0ff530b8fb2209e42f88268fb700743ed930b07b14f763138751136617ba9edd37117b14f663a88627136617bc3a8875717fe1d5460085fb17ea17f45b085f90ea6300c2f185df07820eec2fa843d059a0104031806517b2289c53186cb062a077c14984dd0a7a37ac6c082bd27af05543d787730f1e03b29eac7790f694f4e1dd83c1059d4f461e083bb05994f363658d81279a344a9e7c6cb059a2f629e6c2bd1bd54f2e9828da0a79301dc22253c79b7e38ec12e8d98a78b071c0c453c38bc6177c013801f08794cbe3ee877d91521df23f3c7e7265e0fda96dd2db1c814f06042800ea5970b1c96545b38ea216cc2f353bf8c2a1bfa9dec37906120ea29ddc29d04612aae9dd834d06922aaa9ddcaa506ae2b4a9d7c4e7275d4ee69c7819ea73b17443a8939ca76f0ecc2e881d28303060400746578cae17ba9c6c5c9271a140a9dac5c90e6622ec430537d8eaa4df29d9c38d27294ab61de83ad2559291605f80bd14894ec61ad8342a75f0f6c21a53a78102003a20cc4e10b524e9c20c85e70896151c1f653ad8d1217ba35bc75709da1ada9d5c6110bdd4ea63ab86b6a74f161c2c483eca74b33bc67683c894b7112c25f4a4b949602ec52d53a3902a0ea29d0c6990ced106627084190bcd4e169c283a8a73f07a41184419883212fa9cec4bf098a18b4347539b83d2003a808c2e520214e6604080a8a72f1de4436539584060bea9c9c7490e9a2e029c8c773113d4e3e2e487bd1162218a3fdc8b10ff54e3643188b110ad21a63bb88690b914e1e1ab9386a717173425f538987b614329c3c5810c72094423187ff109f21ac4275385902622ee45e88ba8f6f1edc3d0c8ab0f414e0e118820b83d2082a9c0cd691ace0f229bfc5f307d54d7e9af87a0a6fb186437f537b8c5e120a9bcc1e526c2177c1e453778c4e4d8a9bac62726e717c42f7537186c60b329b7c363053a0f229b6c3db08794dae31385ee9b5b02540074cf3891e0fd2678ccf119e60f226d5cdad1b560f226c3d19b0d76468a6c2cd851b0e0f229b4c38506854d9e3a985950e514d9635c918899ef33d467b83c8a5df11149778242a6c717d42f7454d83ca15340b1536183ca058a0e6c1e1071207329afc8ab107d4d760659357105d4d6e06593598fc24d5e44c87868ebf20b43af883f0889202e45e880aa6ab18ac2f747378e92168439b53538e921cda9a8c8b10f794d3e3a7869f269b0ea4445888d1031210e28584f68ecf000c0bc87b90ece210c224534b8b92216445e886090a322f44284877915221da9a4d2f70fe54d1e3ad88770c751f8e3f187a591021e929a2c7570ea61d44627866f18954d0e00f800ea6834cac1fa483190be20c297dd2fb08911d863b08006a67f01f422492ef04894cf603a825b04894cee98087dca673055c297533780fe4c323fcc1ad02f11dbe3b787f8a6171dbc41453098fee1dae00387698ed61da2982c1f526164c149845333a5ce0fd2982d33326094cd63b787e6a66707d498553318fce0fe4997c76f10654cb60d7817901961edc3c2c8ab0f094cae418885f0fc94ca61ff84050816381c656932780460fa25fec7570eaa17fc3008bfc908322644205325803a07ca3fac01d0ec71fd40f787630fa94c8e3b787daa6431d5c3a983c50776020c013846f0cbe095c058531f849a4c760f9931ba6021fc2969c00725a607ca3cbc8a90f2d4c6620d861aa62f00f40ff531584ba0902989c03504c20802988ce47091a386a982c6bb26094c3e20283f4a61b009c007530b8eaa1d441e083b30dca149417d52c9a5921c3a984cdf10d7237aa983c10b1a2534e61728d38a60b1af472553038d7638a2980c8a90fa14bfe012800ea5fb00a4285812e9007220440152fb800e210497cc8990ec14bde3ef81fca5eb01f422352f3803a07ba978c6c118952f46422844897131d5c3a98bd117114bbe3fb884590be2112976c48d25d71124974c3f925cf4b0441f52e5907a20864548820a57f148495f52e380fe03bc06d52e18d720bb469b52df999e4b446494bd18eae1d4c31b863917a12e265c48633170d4b7671786b91c514b6e35c8e3ea57f4afc72252c3a586371a96cc03905da07fa96bc1f125ab001c969c7d111521d62968c01f0bda4b3e03f800ea59b117c1ec52cb803207ca964c3bb07660d0a963c201256e0912962c07904894b0e35c8dc8a58322ac41652bf8d72391a95ec8990fe94aee12e92b32573080495bc7f30fbf22ac3ef52b5891a0fe2959c07904ba0912958c03d04014abe1e283b3255b07a413952ab89b20a442ff869ea553178c2ef83fb0865) (ReplayFast.packedGroup 6 0x187261cc02907d9308e0aa87ad033d225e455889697f702049db4bf98a0610345fc4b9f8eae1d4c3a88b9f17f6317a600d30b07ad2df63008b7c97ff381c22f8e2e96d717f45b54bfb8c6e2eba5cfc7570ea22e7a5fcc4071c1d2fde6f88d391b512e7e319863917552b0e3ab87550bc6177c21a861a900f1b2c98342c98d960d4c16486f1100e22c444e46698ea21d4c62286690eae30fc561863516322e7a561c6690eaa1d446218753188a0f041dd82cd158638fa5fac42d07d12f861ec8bd9a61607c25c7c7570eaa08ac30e4b6f8ef21e525b0c1af19a92b8645186f095871b2c5f04a73a782338251ac3d5115f4c2c0f746698ea61d5c31887510eaa310c6228c3f0e8e19a40208a7315864f445f083531c6e31bc2fd85fd18462dbc0318a3505261374076878d0ee222bc38e4a738eaa1d446218753188a0f041dd86cb0d922f8461c82d5020604940908ae114e6076c2c28359033e14f418d81550f5b1ef445887ac8cd31d543a88c430ea631145b086cb0cd22f825b0c7570eaa1d446218c3f078a0f04561823b16de17f471b4ac38ea61d5c2f886270cbd1dde3ba888a8cd31d443a98c450eaa310c3648c3907820eec16a812515c20d6431885850e8e076c081819f0f861ddc45b87208ccb19a42f4866494c7017421e45039926323c2028c9c87bf1bc420a88a3111a20da0dec023047504763a8875717fe04745fa84d90eaa30042fd875318062d845c786350e8e0a34350888b0eea219c40c88890ee61ebc44387710f7a4f3c71f86cb17b2140c531831b03ba0f7c29c83c107760b54081812502a206f45614b61a79e2c661e283bb04ad289e1e593dc90af1de43f7450387be1d443aa8c01144e215c58c812102362f6456183150a052c663a8875717fe1d4c60193cf10ae38fc3198bf7144e0f7c4d985df0bb214340138dac90af0f7c3a8875518021d4c60183c10776215a513c3df0ea21d5c5ff875518024f3c3a98c0307820eec5c786351c7e215e3658bd902420b52281c7510eae2ffc3aa8c01023a2fd42fd85390ea6300c3a393e7255218cc513809f17ed0f7e3a8875717fe1d54600811d17ea17ec3a98c0317f61b241ef802726fe38da1efc7530ea2300c3aa8c0117f61b243ab8bff023a2fd42fd93cf07820f7c5fb8e3f0c6a2e3c04f80a7144e2b0c9f4831527b50f7e31983cd1bf904769e787510eaa30043ab8bff0ea6300c08e8bf70c660f7c5fd84918d9238fa1efc5e3092201042ef83df087617e428183cb0ea21d5c5ff811d17ee13543a98c030c6616044d98747078e0f14231884b0ee2221c3508293144e4cdc08043df8a060f7c42b93ee8a072c6424880410bbe178c21a88570a052c6624880410bbe178c21a87510eae2ffc3a98c03023a2fdc31993cf078e0f04686816514c605242918d3090af1d443ab8bff0ea6300c08e8bf70c66124402093cf0bc60f1c1e2808100fe4edc0808cd91632289c05e83fb17f1140e01293ee823b4f3c3a889b30bc6177c2ec93f70ea21d5c5ff8755180204745b085fd0632124402093cf0ea6300c4d987470bc6177c2ec83c707822fec36485350afa1bc444e877110ae4fe431a8b8f013e289c0238a6302ca040c28183cb27e14fe63a9875118061d546008bfb0d924f3c71f411da79e047471f93cf0ea21d546008753180626cc2f185df0bb21b245fd93f787b61434241802527eb020c007411da79e1d443ab8bff0ea6300c4d985e30bb218d45c7811d27e3120c04180a5001d4fbe3a889b3001d4aa63a9875118060d642c2875717fe137414981df0eaa30043a383c725514fa63a9875118060d642c2875717fe137414981df0eaa30043a383c70d9214d4954c6f1113a227c3b887730f7a1e3c432819d01d217240b381b7016a4edc58c411d8ea21d5c5ff8753180618d45c7811d092201043aa8c010e8e177c1e383c107960f6c5fd86c90a6a15f495485f90de222743b888570a06040c0b28a6302124fa2954c49100820f141e0823a89231d443aa8c010eae2ffc1e283c127de17e42fe8b6104761d443ab8bff0eaa30049f785fd16c217e43a98c030e8e4fd4032806314c6289c0ee853d09ba4fc45fb85810c6603b43c687910f261dc43ba87771096219c447846308c2172434e83cb09224aa45fc53f18ea21d5c5ff875518024fbc2fe8b6100c6289c0328a6300ba4fe49fa93f0a7e7022400753f18ea21d5c5ff84dd0eaa300429e81dd136603b43c6878f0f221dc43b987750f7a1ebc40c886702a606f45618093001d06f609887530ea2300c3a385d1078e0ecc2c283590b9206741d481bd02ce074458c53ef8ea21d5c5ff875318064fcc31a8633171e2fdc08e940127e2027c0538a271586077c149858506b24fdc3c687710f7a4fbc0cf411d8ea21d5c5ff8753180618cc5fb8635171e1d5460089b30bbe0f1c1e0831b062a4fe45318bd902ca04746d654018ea21d546008bfb0ea6300c3648ca90ea21d546008bfb0a6a1d4c60186c90e8e1bc444f87730f1e1d5c5ff93f30c662fdc31a8b8f27ea4fde04f8a2727b3077c9ec53f3a79e1d443aa8c010eae2ffc3a98c030e8e327c718842327ea4fdc4448773113e4fe49f98bfb0d9214d437853f38ea21d5460093cf193e4fe47188423085a1d5c5ff93f527ee22243b987e91bfa38441ff84f927e614f4531806516c2)) (q (ReplayFast.packedGroup 6 0x1d4c3a887470bc6177c2e88cd50866383c57087b50d3e133c26a8c4f188a11bc25f47b58bc6177c1ef8433004638dc24b80410ea61d443aa8c6107820eec4458891111a207c3f787b514f601945c183190442227c0ab8c179a160b541638bec8f6b1ec44518c6b0ea61d443aa8c610e8e177c2e8831b0a7a1bbc0a986d1026214ba24bc11d0ea61d4414882931706018c51c43df80821d4c3a8875518c204743a38c3109b214e41ef849714f6055c3da8e3719aa383c68587d1082a20e4435888f15c21a7c95582931706017c51c4ae18ea61d442f185d10cd612642628c4e8fa31d4c3a885df0bb20f2c2808c5e8f6b0f7c3a88753092e29ec0ab875518c230c429c811d09b21d5c3a383c10776188c115805f05aa28e45f68293062a1ecc335869f0c36222c2f9888d09fe2b823d9c5e30ba20f141d98c16892f0f7c09887530ea21d546308c310a72047426c804114021d5c3a3814703ba0c6c0a987b30f6a21ac40f88a510761bc420a83cb092e188c11587d109ff1d4c3a8875518c2177c2ec83c107760b542868bed0d9a314a24bc7530ea21d546308747063630c429c804107be04c40ee8153023a13643da881f1076104c4368a01078e178c2e883b319aa13fc2e48c5d092e2d3c62781d3097e02249a14c5d99aa1d4c3a885e30ba2168c2cf81b7189e31646a7856b097d13fe08e87530ea230c426c80410eaa318429c813103ba0c6c0a987b5103e20ec20a83cb0e8e1ecc43588a50de2051c50085df0bb213f4629850d004201a4007808f0106311422e8e1e87bf1d4c3a88c3100820f1c2e883b303aa2d3c62e8a7b07be38dc66a84ff1a5d0f7e3a8875318ba29ec618804114021d5c3aa8623045632ec1ef87d1804201a43e8800e87bf1d4c3a8875518c20c6c08e87470bbe17641e083bb05aa2fb467483df1a260f2c0858c5e99771d443a98c5d14f617441d983c703aa2d3c61880411b02346427f8cba99d31d4c3a885d107660f1c0ea8b4f058e33a465884ff837613fa3e8c5e3078a1d5c3a987510ba20ecc047808d010631143e884bf04e62e7c5ea8693278d31763a987510ba20ecc1e381d5169e076408e8c3109b201043ab87550e8e177c1e081610042227c311822b00be28e41498c5d01d61e4c435888f198218c49f64cc199761d4c3a88b19175e33641268cc098bb1d4c3a883c5076602ec1398bd4913f1d4c3a885d107660f1c0ea8b4f1402178c66a8e0f1a5e06bc6a7800f0112317227fc1d90ea61d443aa8c610a7204742fd84d90e8e177c2ec85d1063614bc36886ef113e228c45288a1111a21ac43288370f66172420a815509fe0f2c983c10318bf14346294c17898a09ec60b4c5d9c3e12fc2478c4e982f1d4c3a88c4f023a2f5433887530ea2313c3ab8bd50d2602fc66e4beb911e2d8643587928f8b0a4c26e80e88f231d4c3a88bfb010201fc5a78b611a9d0f7e26c85fb0a720f7a0cbc1df017a168c074878b0f2222f444687c50f82070c1cd8196965709346bb4af1804610741f44aef916e1f0e43587c295ab10740364815a7c62052093c127001d2a5e5788aef15aa05d454b4af195e22cac0b68c16968f4d343504af182e205ac5a34a79883a01a2403c10305951ef6010800e8ee302f466c449186b2161438f93e50dd904763a987510eae317c3aa8c5d092229e40ee853d06364f445f5811d100e4e7208ec7530ea21d5c62f875518ba4f445f586cb276e2d2c2488a79063614f43a383c1076604c409a811d05fe1b44376889d0ee21ef45d5880715e12eae0ee8585020e2fe2403c7510eae201c4fd800f0ea61d443ab8c5f0eaa31749e88beb0d9602440498bab0cca4c1c3344d5d9a9e1b9c6ae47eb911a1faa611c1dd18454f5e1d48153102e1ebe45087aea79f178c1e383c501a604029dbcbfb0eae1d444fd875318be1d5462e83c10776003c01282cb279a2faa698cd311c314e765788585020e2fe43d6815098a3205c1d44bfb878e01fc5fd48078ea21d5c2488a790ea6317c3aa8c5d0bbe17641e083bb004a009c28682d518a2201c5f5538f8be6186a99cc7570ea2178c9ce8692a61707749eb4c198f5e22843c74491a6161d5c3a889fb001e4ce403f808109222bc460c87530ea21d5c62f875518ba1b243658c5102422faa99cd30b0eae1d444fd800f00fe02042488af1267230663a88757078e4edc5a583bb0766356c0b5834318314ce63a887570ea6317c3aa8c5d07820eec36582cf17d54c2e2ef83c70782009400f816489231d4c3a8875718be1d5462e85d9078e0eec0408093012206ac33486651756046c31c849118a14c1e31c8e3ea5534e3c0ce4e07914a34e643587b29a6332a42038e0298df021c0074c6d8eae1d44138868e9887102c2468c96987f383c70f848d1c6530b60a0936097f30d640cf4b7d8d964faa5b5c3150de1140e5fc85031bea102c6fd485d8eae1d4442e85fb16f921763ab875116d630b23e8c7570eaa17c430d47798c2221823bac5c90f5e228443247738eea1e423adc77910b9184645e87c487a31d4c3a8875518c2314c29a84d518da040c3a385e30bbe17446fe83cd07a230c421984350bf201043ad861117060a4418c86a111121dcc3d7889f02aa1bbc53d86d126711d6e3a987511c7e1d546308c530d9a38443ab8b8f1b3200f46bc83f710561d6c3e881f1041a) (q (ReplayFast.packedGroup 6 0x2e063ab87550ea62e0a42ec7550ea2047442e8b810bfe30ba5cfc56b08a92dce1fc882d800e20b4455875c96b71d5c3aa8b5b17fa2fc42fe8bf296bb4b845fb4b5b8eae1d545ae8b5f0bf62d6a5b8cb7116e617ec5b24b818eaa1d4442e8b809733071c06f487d915621f25c3c48508912e1699882009707316c5bd860118552dae71d848d1c212d3e03e92ee95e72e1c3368b8495c319cc338811c94f702f405f8b04946f19b45cc8635186902365fd87570ea62f1c59d8c4b017628dc047808d186618e45d04a5b835e00cc3c3c0cb000e4be43c34a3983b6042418b815494030124145930a915f19dc2228845110516ae2d58744913f056c096443989e20a9c0804437886e177421c483b89be296a41bc4e70b12179a34fc74f0d3d20560f2813f03a91fbe143869c8fa30d6439047cf804617cc5fa414182820c840cb47b58bea0fa23d9c5410b5a13842f347958c4a1a523c9c6130c2a01aa3c8c3cd09a6118a3bcc5c90ef207123b8c3530e960a0431c93bd102a11ba208c533079a10423adc1c10aaa1d6c3e744ff83be160c0cf449783b60d540cf446f8e9615f43678722878f0afc1639024832f15140b04059832e0f1c02c419788de007c012819688df016401383c780fe1d4c3a88a01001d06ee3f381fe82c700a400740658eae1d5420d938e80b3019402c87530ea21d5463083c70bc60f1429080a1037628e408080410846058a0ddc06518ca04743a385f9198218c43e28beb27d9028e45783d680cb01643a9875114020f1c2e883b301460194211841b032e06ec0e983d1804a4e9a0ddc7530ea22d3c05180590bc60f141e380650846040451c80bd07f6313a0cbc7530ea20f1c2ef85d907820eec16a816509fe14345f68a7b07a2344a032c0a300b21d4c3a8875518c204742ef85d9078a0f041dd81bb05aa065c5f685fd170608ec20e80650f26143453d83d18216314a0ddc0a30ea61d443aa8c61023a06ec2fe8b83078a0f0411d8059083a1d443a980631472040c24b87ef00821d54630806514f614f418d930a837738dc6bb87530ea20f041dd82cd1bba0afc5f640a380b20fbc3a987510eaa318408e8c3109b217ec29c80a3082620dc44687b102c631ac0cb8103037629ec18d815483771d443a983d117da04743aa8c61186217ec0518163032e31ac64e84d90a7201641f78413106a22844328747078e17441d98157024204640ea8d2f18a62bcc5a781bb0afe17221e8c0a3023a1d4c3a8875518c230c42fd8163193a065c010810318d6136429c805907de104c41b888d0f62280418a815514f6055c00787911a5d065e71b8d770ea61d441e083bb182d058e08e87530ea230c426c875518c214e402c83ef0bf6104c41c886b114a1d5c3a383c10776186c2f9816305aa13fc5b58bec82c71d543ab80590c3617c43a987510c46047461884d918c214e41f785fb082620dc44687b1107221ac447881b078e177c2e883c10766040c0cb81d5169e076429083d11952058c6568a7b0dd605521e8c7530ea217441d983c703aa2d3c0ec875518c2280408e874707820084115800f16320c0c5d78c03051a0c3c1bd86a107522e7c1aa8c4501262bca0cbc52300b1028e3a98751186201641e385e30bbe0f141e08041020228e40248a7b0a46058a050cce119aa1b9c672405980b21d4c3a88a01078e17441d980a1169e074c5fd93a725fe028a050c7530ea228041e8802527ea0f4408187530ea20284579811d0bc60f141e38059020228e426e82930eae174425f8c4f017a065c669816d02d6316460d8ccf091a1c2c3468cdc87bf11bc04180aa87a31d4c3a880a115e6178c1e283c700b2040451c875518c204742ef85d10782059453d83d107961dc4618843b0be60f7c6588d03017602f45708bd5189e343c25f868926411dc629e84dd0526077c2fd804901da10543ca881f10750f463a88753078e0f042ef816514f6178c2ec84350a1a30c46298049021231e2051c7530ea2178c2ef8027086a13fc6988c3081431d4c3a88a010bbe17640518b4f0ee2003c01380250141028e3a9875114020f1c2ef85d90ba20ecc0e98bfb274e4bfc01380a18146028428683d1175d1dc63a887530bc60f141e38059020228e408e87570ba2020c0488093097e2ebc3328c45189e18dc3b840598ea61d443aa8c61140204741e385d90776010402c85fb0bfa30c45c1849700ca018c02e8a7b14720c6c29e84dd2616040c1ef93a703550f7e08187530ea20f041dd83de8f271d4c3a883c10776344c16a8cef17da0afc67d43df85aa2bcc0838bec80b30f7c24b87b5085a1fbc3a8875300b228e40ef80410f6621ac3c980ec8f671d443a9805914720f7c3da842d0fde125c020875518c204743a387ed111e1a7c33587b303ea08ac5c18319043d01661ef87b5085a01043a987510eaa318402c806300c22e0c53d83190a7a227c62e8c5307a22ebc04d8af311160d449e88bec87a31d443a98c45023a1d5c12386370cca38fc6fe83d10fa2343262ec7510ea6227c622875518c214f450085df0bb21434081800f011602345798baf0b060d54611489f8ea61d44500808f001d222e084857f18451fbe02087530ea21d54630811d0bbe17642e185c109ba135451c8c4500c6018404f809d170629ec5d78af306320d546118109260d1ed61ef8497023a) (ReplayFast.packedGroup 6 0x138c1fe5385a70a1cd2a29c40d1a1d51464208446a7df4fbc423544f888a18dc33b544d802e3aa2a25c24128931dbc44253db885a4f6aa23c017005a1d82a22c761281a210456a5443a886005c0098ff2a8873abc00d8e6e816702cc00480aea883096452d543f89ee143ca09543d894e4fb2a1dd2d503dd50e61c68278a86f16bc3a254358e2a1c34a19c3610e5150c600f806ca85f00541018c64a85b0d9c394542b86461beaa14c4a7284f107c1fe541589ee0f9c2b194149497123c525430588ae0f9a180c305075a0c02525ca4b07e9509600d8ff0a84705d4065475b8b3e1d6aa10c4f9283f4c841ec541d8a1213daa0dc50b09ee0f9c287841728252b561ff8ad4a8330b9c74654178c3e186c19686faa82b150429754138ab6158c2f35411804e0fa2a07c7130e520eac3a2540da6420f52a05c22905e20822a04c02d00261d92a03c4e30d65501634c8604a8070894103540180563cfa9fcc18903c606942f353f78f121fda9f8c2ed007208029f7c76f04814fb620b83fca7d7106c1fe53e9842233029f3c25f04814f6e011937ea78f12341f953bf802a32c29dec7cd07514eee2a88448a773096c01a8200a76f00f41fb53b390aa21829d7c5f3004e4dfc1f4853f0b1e179a9cec61f0c364e5e19693958a861bea9c7d31b04814dbe2f985eea69b055c9a2c02100d94d0e00e80151d7d4c864108006a60f09340f952ff84b6090297cc40b07ed4bbe1068208a5d700dc24792e908894b860a48013005a4aae09d87a50ec936c6015876a9b13071c06b4d4f8416081c0e4831f05fd34c619f8341079134762a7812c9a3322749f1871e9a1f117c00b83d49a1b09346674d0b80760fda677ce87002e41ba674c4e319d12b5656a83fc99d30a949d44ccf8436330600a81ee99770b5c1054cb1805a1daa64ec271040d31e61b5872898cb082c1048259041a3192635c48507f931963b18240985709045fcc20d04b2081a5c3c08126192df643488c484cb0994400875895ab12142224a4b888a0ffc22b83e8948b1d7496083f6917b00dc45e4a39810206840c64a018d2a15445c348bd891e0fe2458c77710c122ae03081008eb707643ad48a983b64ee2450c4db140112463a5849085931d2c164489f8e964f9a44cc31f276522563358c2a911714dc4454893948a292a446c53714711fbe3a787ee9103008444f441189a6104243cc02315a91e462bd87908fa31d2c3e848718e9a2df2437c1db17f121ae3aa93be90bf0c949b74839863e4e52378c74d0de11bbe3a686ee833b076c0ce419b83b6066a0ccc1db0331067e0ed819e8e671d2439947358e921cd2397c7490e5d1cc63a4873081cb077c07240e783be039a376c74d0dd91c763a5871c81db077c07640e983be03a234dc74f0d351a863a786a082ab07740aa415183ba05420a7c1dd029d054e0ee81528e3f1d2c38f47238e961c8a390c74b0e411a763a7869c902321ac41c47cd90d61f323b6c8110ed91ea640887a88f3f20443cf478390221e0a3d3c85f0f4d1e7642f879c8f03217c3c04855911a2152426c88d1099200644688008ffb22343fe4835914220d2431c8b110c5216e458885a909722c4425480d9162203201fc8bd007d216645e88588f7322043dc479b91021e6a436c89910f1219e45588708eff22ac3bf4865915221ba35fc8950d7d218e44986be8b9321b42e4486190ce172240dc8650b91206643185c88ef721842e443a990360ea23acc819075100fe3bd803e800f1d64003476d8eda001a3aec75d000d07060ec81c0838707640e141bf83b206fa075c1df01d507160ec81c4902b16c440a483b8b5220ea2d5c7510b550f7e01383de832f07940cb446f86a611ba3e2c1df0f8931863a793ec98bf151c9d74c5d864a4eea62cc32526e1315657093448203079c08041ab83c606aa0eac1e103a907460f081d08d6b1d5c35a46b38eae1aca629c74f255505960f2816482bf07940af416183ca0582103c1e9040d1ca63a987288dff1d5437f420983d20822102c1e904091d163a887448dfb1d5437e46fb8eaa1bea37cc7550df1073e0f081ce83a707840e9443983ce10e20a0c1e50281205e10f83a9102e1fa645087e8989f1a5c2428690903b0ea42e493971039204e1d4833b1016204a5ccc8130751207e1d4881f1039131e00081ee898302145cc427d898e173c260427784ee0ebc13e4a5b80e6296a626c6bd1ba12b0e5c78ac2960706bc5814c458d7a391a61ad2c10fa506ee01e81ba986310cc011843a985f00dc9754c2b96621234669405780ae035a3b2c765000d30a69fe83f4984f00741eb4c1b8ea61d443874c17803e4e9a3c4c85f0f112f8600e8be0980736d46de84051b612ebe3a98751175d2dc63ab8b71180618042fe8c2498071d5c3aa8c490bfe309a5fec21703fd2fd63a987510ad21c325bbc01d07b12dd635d8de696e31d5c3aa8b7096cf1d545b34b3196622fd470a4b6796ea2ddc2fd8b6697f71d5c3a98bc70c6a2f2a5fbc3f9177b4b043f94b31892a12647054a3196622ef405d8a3097eb123c7124bf387f219dc43f882e97db2fb4417487f913221fa5bac7570eaa30a462a860116e92fc61008769800e1da43f24b85807a2e125f6c89910fe19ea5eacc4d179219bc6244baf8e1a1c3c5c1c3bb076615b41a14b5d96ba34745fb82e91b11)))) (q (q (ReplayFast.packedGroup 6 0xf141e083bb076636aa048c62b296e0242181c521258614841818df129510c0e35c8e290d720f8c1ff872f060608341ff805b07c631ac2fc93cb03d217bc3158e450d32180c4398845292e115c22f94bd1c050c0e29083c10766217436c8b5b0a46081c181472f80fa096495783fd0bde1214315872f048209346c0472f8fe621f49d08e4487c72e0c29092da81231d5c3a8862b01221a3202dc05b07c61d543a883c107661cbca4f86e48e5f4c146d486e7279502463ab8751078a0ecc25c862b04e61a3a02dc3e30bf60474048859d0a7218041ff85f917061d5c3a385e30ba20f141e083bb07fa016c11d825716fe081c5a8857706ae4f3c50d81df09b60a2c40c85c910d24f8c5b788c50e3e03a437380b50e5e19ac2614181a8fe074202dc05b07fe0f8c1fe87570ea2178c2e88181003e01a407784c3081318ac3474181803e016c1ff85f90bf61804a6183e307fa178c2e8806901a64eb4261405b9136082402f805b07760f145c18257012215442fc85fb0c02530c2048a7703024e6253bc7530ea21c42204c3bb0ea61d441d9840891370ffc2fc85fb0c02530c1f183fd0122050401087530bde15443a885e30ba20eec1d9800f0c56130c042840986861c421f1c7550ea2102437287530122154453987110776149444d83e328fe4da2539cb831c4236fc03e8cd89137178c2e887510ea602442a8870d0c5612f42fd8e291c32391469b840b091a00ec6548bf3112b09649718ce087c710243a887550a4a178c2e8875301221544386862b097a1b9416b85fb07c6382c695889510721d5c3a98441264d22567058db500fa178c2e884bd1706176424188390a162cc468192e125bd0f8e2f185d10ea21d4c04885510e1a18ac25e86010bf60ffc2fc8757078a0ecc202840b07c636e47128c9725a2334c13c889504be2f1a1f1cb830eae1d4c1e283bb07c6226c2208c4b0c72095c5d0489b8eae2db461994bd297d0f8ea618b830bc6176422b848307c6226c038800e91374bac44d848d1071226e99b8cdc90731d5c3a992f088131d4c04885510ea217ec08e870d0c561b4c2f185d1097a17ec08e80910b3a14e43ab87530e8e31cc7178dc91c36391c988807d08124ca462584570aee22bc4348381118a1cca048c5f90bf61804a61811d0bc617443698bff012238bc6e48e1b00fa102c65685ef265218ac22b8e47097a4c44457825904be4b8c67240918bf217ec30094c30bde18ac3a887550a4a1b945ff811d0da637f41ff87570ea60f141e083bb076620e40a0937900424f44007889b09ea15b43859481025e300c0488b949137178c2e884bd0eae1d4c3a883bb07661c4462b8c4706861b045988a729073178c5ff85d10bf217ec30094c30bde18ac25e87510eaa1494372811d0da637f429c83ff0eae1d4c1d98ba916ce315c53b8c4710721b0418d85a1179a1bb41c0889b11761cca5d4c3ff17061d5c3a983c5077613d42b6870b2902300c12b8b95a70209345d48b950d8237aa5ffc5fb023a1b4c6fe83ff0a422ffca608e4aa9871d5c1e283c103d208cc4ac54c18eae1d4c36084f518ad2ffe08e86d317061d5c3a985e30bb252042418bff1c964c9e3608c3c9bfb2e0c3aa87511c4239043728dbf00fa148466ccb831c420ffc708840508164c9c6fe8c9f08ae520401392eb19b203bc034850b028152fe2468dfea553076c1aa92a8a64f0ffc5c18405081637f49938c9ea97b0fa40dec3c5078206f29b1c62526c52e063a98751170152ee10981fc97031c34387855106664cfa5bfc3ff0eaa1d4c5c085ff0bf62dfaa5cc3ff07f952de0f485eea95f11fca574c1b858e07c251ac01d14692e0e3138c1b0ea61d445c1870c9837189c60d4c318bc6177c61854b589860ff29f7c07d27dd52ce99a8874a96318942f753efa7de1112957c7570ea20f141d985ed03d24abc13a84b90d1935766ae8d5aa95f009c3da54ad9c66101470a54ab835e032a9f0d3e107a952a62908e4aa94f0bfc10454a58426515aa51c261006a07f2a50c0730ed5527e29682fa9be31aec6f8549d92b2257c3378946a937262433689828feb1fd412142c9862a0b22a4cd3e310312f566308beb0f892f465e887f6979f2f3c3ab87550ea22f52a4bc07d088937ae6e38deb0672356a9c1c20b0eae1d541e283c104664e0c211861a99c3371c12f8ce0a92b0f2c00e94429c3f1da40ff4df9958607a499b478387ea1e0c4194af38eae1d445794bd383d24daa5e7cae10eae1d543a88bcf0cda2f4a6cfce1f1c1610146fc4bc18cda2f025c5c2071b3d2bce5d28af317154e061e283c107760ecc6bb9381080a35b25d2cae10eae1d445d0866f1749524e314808308ea1142a48c03128f9523e20283d5291b4fec1fa548b8c4a1a32a44c62908a1521e3458744966f2cdc0b58adea90b09dc13c82970411520e1c981d2a903009c1f54ccb9992332c2f3547f8ada13daa3ec82d07e951ee1ff861ea8f300bc01c8e909977096465d5477891a1112a3ac87f10824af403e849504be513c120547388be0f6422384f928e3154427b546f87120d0aa36c3430e2951ae0199444a8d315b438a54678e2a1c3c2c5942ca8cb4c24120546389d24ea2a30c00710424b32a2fc2a10d6551767c784071cb14d2e9a58554a8b71a5c3025459835a04f2525c0371495515e01c81fea8ab) (q (ReplayFast.packedGroup 6 0x178c2ec933709052ae6334875707820eec16a8abb0c662ae25b5c6690eae1d543a883c10766003c56181e905f61b945ae89650c6a26b2057c1310ba20ecc0e8816703aa02143aa87510bbe0f141e083bb0b0a02bc9bc81610042040c0cd800f0f8607a445b82fb0e3e1b943658b5d059a262a057c585032204c42e883b303a2059c02c83c1077606743dd87c310a222dc38f86c90d9602bc01282cd025102be09885d1076607440ea80850cd2016c1f78b830eae178c2ec83c107762b0c0578483004e02a406883fd07b60b3c595cb8d17c902be05a87570bbe17641e083bb016202bc01380d10a1a0b545f18be50b42133c336849e95872e0c58c4a778b0a067a08ec19d0f8a1dcc3e0405980b21b0402d85e30bb22e0c33485030906019408e8c031836024434c8e448cd32e0c96d852100b5140e5cb866888b71214420949687c71a7c5f580ea80b74c14601805b0bc617441f184bf1bf2016c30183c507820eec1d9845a80b70f8c601805b1b2e178c2e884bd14ee12fa1f1cc0300b60f8c6cb8ac316562dac5c18c0300b638c46de86030eae178c2ef85d9090610cc6fd845f0cd24fbc6198c1d04b219bca56850325c64ce25b5cb2b158607a45c18c0300b638c46de86030eae1d4c1e283bb04ae2e8c5d0863327de09645d29337267238ca595cc0300b6383c30187570ea230fc247869304e23352561cc0300b62caa1f1c603078a0f041dd83b307c6116e6c28b831b32300c3ab87550c360ffc30e820d078a0f046b08231049a10b46108d8c87c729cc1dd83c51706095c6018b8f0eae1d5430e860307c601f422d8b6b15862fa4246824d192650bc5794ac388b62e0c3018b6b18061d5c3aa8b8f07c601f430e820d1c2a32946be8031049a0054a1d445b98061d5c3aa8b8f07c6180c1dd83c51706095c30e820d0ea6116c6528e3b1afa093400a8ba1174607bc3198c1e88b7180c60187570eaa186c1ff8b8f07c601f45c1845b1af2327c70880152921116e6018ac307962e3c3aa87570c3a083422d882f0faa311c6498d6d049a3302623cc03171e1d5c3aa861b07fe187410683f5000200c4641824d03dd116e03e87530ea24af442094970892116c2a88c4706661c42623c24504860a0462a824d270d0f8e1f18dc6988b0bb40dd4c4387fe0fd25d7cb83175d31066018090987b30540b58aec98632e6c61d4b8d8c6a2e32612c24d1843117c51a4c1fa92e2e7642287d891371d543a9889b17392e6e3aa8753188218d45cd4bdd8eae1d543a98c3d18761b2c5ee4c1b9c6e1aec6ee4c0b8032306a601c5e90ea61d44386856d0ea21d4c2f492c897ff00741ea4be99ae212346b64b2b965636f25e6c3ff07ad2f1e04081a101612cae5c18b2b1c61032603a80c8975f39041268d82975300940d0812e972f04743198058972b08440dd4b818f12032a5bfc5eb001d2dd612b80b296e301cc019932c96db15ac2294b51a7ee032a598c0732819286e31b8635181522be024930a912b095c054485d8bc6115c2e884c3279220fc43e885d0d324e8441cc83919c121762f185d91706120c1e283b304f2174426183bb10ba17cc6de8d7704ae0934579485d8bc617645c1848308ae0f141d982790ba2130c3ab875510ba2fec12f8dbd00ca186c6da83ff060521762f18b83078a0ecc13c85d109860eec12b8af28e5f1484723471b8e36207202dc89500b629ca181c48f006e4ccc9e4405b86061cbc42e860300b617e42f185d1090a12fc50d8457115d286e03f80271706178c2ef83c507760fa45b6843a860722543ab87511436225430184850eae1d44315868f04b20c0a457c8af07c71aec1f148afa92e20fc96083f291371b045cd48958bc6174425e872f0c06226c44a86bb1ba120e63ab8755107122565ba87570eaa1a64246883990723122397c6031136016c2fc85e30bbe174470c8dc700fa2d4421d872f166212f47228699091a2254457472f8bf2178c2ef8b51087630c43018dc700fa386444d87570ea6174422b8b71097a391434c848d189618e4397944b27412dc65c185e30ba20f141dd8a73097e01fc5b6c0ef16cf095c0564b5190ba180c44d805b16a22cc422b941096a338643ab85e30ba212f47228699091a3092598cdc71c32178c2e88a73090a12fca4b883f25820fd401e8da114ef18ac6364a738eae1d4450dc62b0d19217602d889b0bc617645c184830bbe17e421986031436217422f86bb1b9921765c183c50776217250dc5df0bc617e42198b83078a0eec701845f10bb217412b8b9691372e0c71f8b830d76378242ec7570ea6307c31a8c208e5f2e0c1e283bb04ae2e92301d3031bb1016e02d862b175d0c0e5c08db480b70c0c02d83ff17061d5c3aa87510bc617642e883c5076612f43018bcf04ea1cbc3728a7304061a645b8885d091a226c2418df508be30ea44dcdd10eae1d541e083bb2902142c1678e191a060b045f4485d8606174439787510eaa0f141d9805b0bc612f43018bcf04ea1b941ff820316e217e46cf8e0b2902142c6218141004601b2397c30300b6178c2e884bd0c064b743979311091a31323a3c63904811cbe5c187570eaa312434c92da8c07178c18185d1097a0ffc2fc8e15295a38946ff8de70816329401183e908ae31146e1807d0eaa1d441e283b30dca4bac66e92e301de09d4101806a87c7) (ReplayFast.packedGroup 6 0x12649874c4b8526137434f4c19863614f40a98c1901d5312626b857b103508e618f8297040608e2623c31b0dd931062db81d4839b07341c4851f03a530fe1c885af18771b8c3a24c39810e12c42284c338c561a425f1cbe328aa1ad235bc6b728aa4ea2618cbe30d6a13c40354c218c5a12d42284c1f8a861be260ec2f504151e7e3cf882897032e044414c1b864208225fdcbfb1813302424a84992455302691d848f2461300e1cb85b703a52fee7cc8f91091a3e4a5fac68d0d2a0a6c9d445038b4e140a5f4c32105f52f962d8948297c713b435a4bdf84e2082a5eed22d080e48825ecc58f07812f3e26f84c29783017c0b24bbf8dca2ebe2a186fe975b101c1ea4ba7829201525d2c22b040d2e8e9ab87a297431b8c2d545038a82140a5cdc49508912e5e19186fe97230e3c0a18b8f8b6207525c6c29d06ba0b4a5c5c0750ed92e260f381e101ad2e0e014812a96d7101430283f516bb20c44394b5b804217d42858c3907d613dc21585a70a052d662d881ce8f5304f41fc87a910652cde29f8b358b5a0f02595c68f0d2a33a41034b198ad2114a57ec45f292d2bee96093b6814700740514af985ca387a579c36903552bbe34680d30d1d2b86043862f08a52b7619193750dfd2b6e370942a9577150c37e4a99865a4df2539c857103e0b7c10e4a6386e20c249d14a618b0a4f8c3904a51833a2bbc3904a37862a1b2c3764a1b81ba036c2d88143071e02140e8489b88da522242fc02f042e181ca5981fe8cfb190c33e86b2834f069c42ec02502511eb63d68150906f153c37f47b394a22d640848a988eaf17ac30e47558ad213da3a9c6a30ea20e5434647518d461a42397c5890b1e13da385c0b101560a7c08046d38baa06a4284812f02560c9c9b0466980661e8409e463984520bcc104405980b2506a301c059275d179e02c93f88bc70164a1f45d980b2504a2e8c0591a61140e02c8836883301643d943c980b210621e2c05910bd0f0602c85e685a701641e442d185a60ed4168405980b218bc5fa43bb806e0fd21d9c457037b121422840af987a2d12050c16d15a5024698081ee80cb007402dcbd907ad016602c86030cd2016c0de806508be148c69440658cd20194057805b07760f145c18257014214840488502837b009c03240af9706178c2ec8027090502863ab87551861019602d852300c902364ae89590c6a2512032c0590cd2180c1e087510e5e34cc03280a1157606f4659406580b21cbc699866900b6180c1e283b308be34a403f8065015e32cc13c8d2f092a1a6404640a180b21d443978d331a3e180c2f185d1078a0ecc03f8cb3098609e424a825f177d01663348b830eae1d543a983c507760164050863918b618dc12b8bac8c7319a4050805917061d5c3aa83c5077618cc31c8257174d1a262d283832769177e1c18734837b125442e40a18262178c2ec8b830142120c01383c100b606f41fe80af8bc6174405743c1801a1d420dec3c100b6178c2ec8b830142120c03283c5083a08ec02c83fb14e60f141d9933704f24c145e78b8a815f4cdc39784c2814301643348b830eae1d541e283bb1876095c5cd40918da637247258b83078a0eec12b8baf1135016602d8521026202bc5ae80a107660f0417f805900b6300c3ab8755078a0ecc0488275270618740de86d31c7106f63aa8757180618749e18b5a815f0284012805b01420ecc1e081310a420bfc10481bd1806002c2f787570eaa177c2ec83bb059e143427b85510d12186c1fd80a10bbe176428684f70bc62e0c2418c030016016c2f780af00b219a43a983c507760244a3f870b171a095c0d58a61146e286c5ee8d5a94c3177c2ec850d014219a4301875708be298470186cb0d922caa344c05b041206f410582590a42180c3348a6307fa1214344947f171a357403d8449107e21f49d08c1a94c7178c2ef8a62837b01940de40a1826202843a8c7550ea61d441e083b316d6003c0f482fb13621b945ae4ac395b62ccc0b58c06954f15b40c44a1b8eae1d4c5538ac314363022561c7570ea62cdc31a8b3502d62b72553cb91154e05ac57d40a18e5e028241cca7f15fa05c457c472f9882016a050c05900b60284369872e814301fc02c8b8316320f141d982790bc61744261866900b6180c5c185d915e620e456184950906019429080a090730f141d982790bc61744261866917f619bc41c4ac395c22e245614b8da57e016a561c75715c22f0255cc0bd01764fba057c1310ea61d442e883b303a22e3409885d1076607440ea80af266e1d4c3a88a718bda1c340c2870e948703bc03440af948604c42e883b303a207540428b830bc617642418a71004a02ba538cac3016102be2ef83c1026205842f185d91706120c057875314c229c43a983c507820eec1d98ab9274a4f4c5ef8cfb057e344a55cc75307820eec08382cb17bd29862ef83c10262058433486030ea60eec22f8cff003e35a464781491b9a0b3c15e8a60948702bc09885d1076607440ea80850cd2180c5c187530bc6177c2ec83c1124a2ae42418adf08be0f44007816119fe007c5218149191d2ae605781310ba20ecc0e881d5010a1d4c492930c815f02bc1ac8ab8815f02bc55cc1310ba20ecc0e887530ea22ae45c6c17d02fe1c4255cc1310ba20ecc0ea81d1010a2dac0058abb004a4f3455c4abb9706))) (q (ReplayFast.packedGroup 6 0x78c593816d15a102860f081e30141339e0f381e1142213742688b250cfe2c7a51ec1e103c6079451e816d148d3396575816b168533860b585851689293e0f081e303ca293c0b58a4099bb17941e18615275133660758cd58ee61d62669c135061a4ef40e240a181422ca2665c3b90786095a660c02701551d7e24683eb07da0ffc22b875f278d32ce35e86bb233122561e183b903c6079c44a4cad8b1a06aa579c58d15e5326603a92fe990b32b464c8213190932b6108821b1b2532a612f8676994b00742314c93828616c40e84c69a8620402621c3290dfd2ec6039876c975b11b42294ba180f21db25a8c03d0ed92cde98e8242965b15140af42cb86c60b2a587c6270e292afe5a88244956f114c26f8454955f01f4a304a9f80460f9a537c40d0436333c30288670fa529b627186b494d7005c5d64a69908e1122532c0092789297631794349493137c3978b3709ed28fe282937e946718b422a4a2f8f361f5a516c01f259d28a62d48452944b106c2f9861e944309d406b4a198e721a32509c5db0bca174c2f08ccb003e10f463a840d007d282e0f381e101b1280e4188c4290df079c0f087c7896203623d6d33b03dd1cb61088a348db735242038c7c843315a410c413383c2078c03886db19a201cc09946db83c2078c038807b00ee2a9c65a421980e203040ccc1e103c62a9a0b4c407007d04ce5538d4c818303046db80791a99030603d807d1a7902de6d984071911010e00e93e0807f17840f381e30bb607940138025007e282c50180430212324a021c1e703c200fc50981e51406078c505801f004a009c0048011077e0ee41e183b118ee31a467e93a5018213d40218a2d0afe14dc0998199016e070467585a5030e1c2451940b783ce078450981e51406078c50581d702d205ac5148709146616940e2802b016e1b6c18b821906a205441cdc7af18a106663e387c926a21ebc0cf83a302a104ce1cd839d0f5a067a060c1e703c2284c0f18a0b031228bc0b68cea80870efc01283b907620f0c9d2801f18ee0044004803f004e33f4021821119e2083410382590432079c0f08a1303ca280c099814b18d2078c50581d709ea28b42bf80c10ec21b6c95e835103d6067c3e183a906ea08fc67a40c183c6079c01f8a0b004e009427a8a2d0afe0efc1dc83b107864e9400f8c770022002467e8043042233c4106820703c2284c0f28a03026a28940b481990f7618440608caf04e22e84519816f8b4a0e0c0e140c1804a28fa021c1e703c2284c0f28a03026a289409983b9077e0f0c1d893a5143202dc118820301ae28840608cae807f0024012801f007e1cb44378c77008e010c1dc83bf07860ec49d2802719fa00440f081e314ba29240c48b2f19d605bc05b4a5d8012009400f803f0e5a21bc63b80470086009c67e83b9077e0f0c1d893a5002207840f18a49031202dc0b48cea90df31dc02383bf03c2078c1e181e5150e2a7c118886f0406051455f813519cd21be0f181e1150e079c06b886f155d2926012801f007e31dc396804700860ee41df83c307624e940138cfd002202dc1df83b907860ec467b807900fa33ac2b58d04947f01d467a40b783ce078c003940d2602115c05b81ee8e5b07840f181e5147e292452e816d14d629942bf872c94cb079427a8a688e5b00fc52e81e503c229240f18a3f02da05ac3968a6490df02ec657472d83ca29ac0f08a4903c628fc384870714de29b42d2838310de1eec3e188bb116e1ccc35c872c94bb07840f18009004a00fc5538cea8e5b1c1c53683590e3d00fe01f8027004a07940f18a3f0bc2176c396810f0a1a29a244bc77d000d1cb61df83b903ca0b5452e46db800e4c040f381e3281a07cc1f9c457016f091c059403f803e009c0f081e5007e32340a480471a4e051416b80b7191a05246938d8b0376148c6f940b783ca07840a282f91b961af4702403f8012009400f8bb10022079c0f18ab7008e3294084810707ae208c41492c1112e4c8c0f9824706aa02cc596803f016e32a201fc1e503c2011c00f8c7b028a0b5c0128009077e0ee401f80b9161d00fe0238c7b18c60a3c18b81e703c2075c63a80e501b21e2c3c78b61090a1ebc1d481530a7a00fc01e8c910a5a12e46558ca10e5a1b6a01fc3f3007d2cb60f381e30012009400f8bb1194a041c008810907ae20a499181f3048e02cc55b8047004e17840f085db016e32a4099850d165902de0f381e103c602dc63a80d9191201e403e8c7d192a112c0c440b7877e07841dc80b7161f0b2c5874ca580220024012801f156e011c5d883bf03c60ee46528c8a9953079c0f1876d000e5034414930108ae0f5c059810b048e07ca55bcbb1077e07840f183b90786079402d8a87153e08c46548203028a2afc09a82cb03c62adc15e8d229953078c0f08a8717620efc0f383b901ae2abc05d8cc5194b0b2c15e8ab697630efc0f381e103c60f0c0f28c810292011c68b814517622a1c54f82310406035c6528aae976307940f08c810292345c0a28047077e079c1e18107193e2d5c58782310406035c5d88ca5817632e264fc3bf07720b2a64bc82126020f5c08581f080b70424083805a992714345164c8f881a10146484c83844e306c0374c73864a0c741044c6d880e3112635c42307f9316e01b8c57891e2dca62ac06d00ce150427783c0989b) (q (ReplayFast.packedGroup 6 0x1ba433e8a3d0e3633a429e81e3150a15e40eb86850b9221a444781e714220efc1e186ea9a5319ac374867d147a1c6c674853d03c2078c1cf8a850af2075c34285c910d2223c0f38a11077e0f0c53b86eb964a33c4375869f0bfa2bd4693ccd71a3f010411d4cd796de03b2342c67d03c20e7c2cd8b1f19ae1a145694ce38c6a095c41c4cdd83c20fec2578b1b0bf63872569c3b90bb62b4a66bc5d30772176c1d88b0d8e8a2c3461ec5d30bca148425e4b0d8c5e2b4e39487128dd717e41cf81e1164a19f451e871b19d214f418d81e3150a15e40f38a110cd633f462580a1111e0d643e18d190d961bac5864a778bca0f0c33f86b28e371ba40f0839f0cfa078c53b8ad30e36167453d8a968dd307841cf83b90bb61d2c3744ad383c20e7c0f1867d147a17841df853b163629ec54b86ff118e33c40f08b2514ee079c50883c3076217e430c8af5008e0c5c076878f16c21fa4447821f0d3e07d4335866f04ea2c02463c5e50786231a53bc1e103ce28442f283c309ba136c5928b1b118f184c9d4471b8cfa07840f1839f150a15e40eb881926a219f40f081e3073e2a1451e83b90bb61ca405086eb17562c32375c1e103c62a141ac83bf0772201c53b46e98e522ca2344c62b0e290e7e1cf868799fa1c421cfc39f03ce078c33e816d1412167c2f083bf03c2075c2f283c30d0e2b3c3598aed0cfe33f45568ac901ba1a2405082850176134466b874b0e72338c37d8cdf19d21ba4375871a8d0f19f40b681e30772176c53d8ce90d0e19f451e853d0636079c0f1816d14121374149874f073e167c0eb83b90bb60f0c40e872904ae2aaa344c1e30772176c343c5770e522b4a1cfc1e703c619f40b68a09147a07841cf8383036a06c41bf837b152e2ab455e8aed0dbe2b3c67484dd1832011c3438a9c8cfb07840f1867d16463374608868907060dfc54b8aed17711a260f1867d159a078459185e50786337460886b319fa30f41ac85850cd607945338689182614f418d8d1f03ce28ac0eb8d27152e169439a88c5118e21a440f84d1050a30343418bb89a4f17941e186b303ce28ac0f08b2303ae2bb433f8bb9181a0a142d184d11039177e2d285de9a3334643784cdd83ca19f453386891826347c0f18acd03ce28ac0f08b2303ae0ee42ed87191a4d06e60dc84dd052620741d4819516c234e43e281af02a106e614981b88e330a4c18d83590e3206e60dc81b707522d843e2471986b2161426e82930a7a0c6c40e85c9036a2dbc3e246899a3e19f40f28a6703c62b340f38a2b03c22c8c2f083bf03ae0ee42ed8719062e0c345b18bef19ba1b7c6088a9709ba1ca437d8a99187a1b4460285850a761a2268fc67d03c22c8c0f183b90bb61d2c69347198cfa34ac694871903ca299c0f38a2b0bc20efc0eb83a916c22d0c6028d1f16c6011c37f861327b2304268fc67d1a5634a438c8d1e9a57078459181e307060dec54b86df17dd34a60f1867d159a078459183b90bb60d64693c7291879347e0f28a6703ce28ac2f081d707522d0c54c8c0496872d84623471983ce28ac147829316c63374608467d83ce07840eb81e3149e1c640b5834b142a19f42dd85c50a7614f45978b430dc229ec54b8d031a26207c147829315ee33ec5a04d138bc2078418b8a9915ed340e2f083bf118e2c4e39986d10df529ee2f083bf0dba1bea370c1e103c60dc41bb8b170dbe2a5a33ec1e10e3205ac0f38a150696293c1df81e3077219f457b8047051e0c5c3708a9714f62d0426e930b0206041c16a8b1299b30c5c14780470752319e5b080ec94f7079c0f08a1503ae17941e186b30cfe2bb459c80dd160a134453d837318ce3362370ca4f062e079c0f0816b142a0a3c023834b03ae17941e1874906ee207c1d488c716c203b42de84dd0e6a2d0433586b28cfb078438c816b149e19f4186831b162e2d0c37085e128551b7e2f086df285519f638c816b03c2078c33e837306e20ddc5828b17152e1a1e1018cfd19fe1a1c3894cff87860ec413a4cfd8772176c3944aed8bca0f0c34086b28cfb1c640b581e703c228540f185e507862bb41458285052620e45828b410cfa1acc340871495db1c640b58aed03ce078450a834b149e17840eb83a916c2311c5978cfd15322d0a67ec71902d6078452781e7142a075c576834b07522d846238b2f19f62d0440f88b90772176c3948719069605ac0f081e319c22d143e8871f0d9618d45898c59107133ee2f283c30c2e4ea2623c04909b603b2576c1e10e9e1d345a08cdd16852bae31785ee8e33078c1dc85db0e321ca45764a33808e0a3c1cd81548e3b010421d471983c2078c547837503ce283452785e50e2e0d3467d8aeb0e221c642fc871d05160a141498aa915662ba4340945e8e3b14f418d874b03ae207c45386c10de11c6638b831b0a7a1c443a581e303ce28342e981d70bca0f0c1d893a915d20a4c26e881f114e1c64377934f0da219ac3a247199172078c1e185e527522ba438b871103c2176c2fd8ad70e321c7439086c90b022b9456183db26f61c4a38cc1e3078617949d48ae90bf62b5c45c88a703c218cc56187190d821c7a38cc53d0bc2174c0f185e50bb60ec438c857d188e2b9436883db0e8a120c2198083095e28ca67dc7170e221c5c2e983b10dba1d1467ac62b0e2533c60f381e114220a4c5924ce983c2) (ReplayFast.packedGroup 6 0x301c26b84ff0ee621340748461016a02ec05e843f1772303434184c289ff079c51580d5074602bc1d28c110caa301c0c981e514ce0efc1dc87c109fe2eac0818719859e2f6a1d2c5850e96064c0f38a2b03ca299c0f08b23073e035431885e1077e075c0f1871909ba1d1c37f8d2b0bf2318444788910eee2d8440f87c7061a2d8c38f8a990dbe301454b853b0b4a21821d1c19303ca299c06a86530cba3044603858307461f040cf8103193e041c5ed43a383ce28ac26e829301aa18c42e985e50ee621343bb87c508c21a7405a8495087e19ac2618c0c83270e7c06a83a3074a0d541a8819306b22e4c5ed8c150ca6304445281e7145613740f28a6701aa18c42f080ed26162d8429e888f0e8e1a842fc8c42914b2e4c06a864703ce28ac0f28a67137a0efc1e18041008e01245b18c0511174eac11d487b852613745a3481b89ba22c4630480783c2078c574816b16811f1e02380ec8e8f0e7c3a38c12815f0e7c0f081e3015d1d1e0f081e319c91c7e1cf81e103c62fbc58a816d15791c6e19c82e713411c063a287108dd70354313871303d2195e31386568dd31944346439f83c2078c0c5839e8d131894351868e8cfb18949b9463b85261a721c0c629010611d422940d583c603540f0818b070235443448d3c81ab0ee41e182570c760e040f180d503ce287450f8a070b3e15e41a5819d0f7621642aa463b8c76115c33e463b83c2078c0c583811aa234f431d8689849a34ea31dc38103c2078c0c58d3d01aa079c3448d4d157218ea36dc6c104811a261e183b904ae07840f1818b070234f406a81e703c2078c1ef80830152004400f86890f8e32d405d807501725192344cd450bc2179436d8687886a00fa33ec1e703c60ee41e18b748cf30c5c5194675803233aa1cfcd590d76350208ec313111503562ed83b90e52035206ec25b27dd035633e80dd069603540f081e303160e046a881e719ea3554389862f1a9a34f41cf811d0c660fcc31dccb500fe282c24286c127dd0fce24a825f27dd04762e981e703c217945a28a170af2047405a849509862cf21cfc34b03ce07841e183b10c6a08f45a28a17161215e408e80b504f103761dc85db0e5233d433e81e1164615e40f38a110d0e03540f1818b070235446aa8ad30c5e1c046a68d3d16520d643198635169e125408e40d583c2078c0c583811aa2037406a872b073e09645768b3b0d1635541f987170cf21c4c44188850c5e21143b780c11a9a34f43a38444873f035406e81e10772176c31d839f0dd6078433f8cfd167918ee06a80dd070207840f1818b0ba6079c2f283c30d662cec1f987170e2618bc37484c287e735446aa81e70e56078c33a887b10ee18ec1f9863c81ab03741c081e103c6062c2e981e70bca0f0c34487150e221acc31787171676030426180d50dd301fc06b40d59a9a35440f381e301aa1ba422b845f19823512374c445268e20f206ec38103c2078c0c585e507860ec424286e901ba1a243598d55169619cc583868504f1037624281e703c21c6c57680dd196a33f450b80bf16111c6e2ed83b903c21bae3948b488dd312141c081e103c6062c38b839f1aaa1c4c3178d4d092a32d4342c07f141519f61c081e103c6062c0f385e5078628143428a910d6633f43888aed0cfe19f2342c1e103c6062c1c08d510d0a355467e8a950c6618d45448a7f0e2618bc6a68d3d012a1ba42428495141632d2374c5d303ce07840f185e515164fbc26186c184b2035a342c1e303c20e7c67e8a948cfb2a0406e8a8b017e32d21cfc71719e90e061dc85db0e521c440f1867d070205d40f081710bb60ee43948a95069a15dc34281e7140a0e7c54884dd0e9e075c1e186c110324f8c67187208d83078c0f081e5147614f453d8a928d0b19f41c0817503c607840b885d30772176c1d8859d0b362a5c5458b0d03c619f41c0817102ea07841dc85db0d0a0d343948a948d0b0e0433e817502e207840f1859d152e166c545868b15020dcc33581e5147629ec549831b03ce28141cf8a9109ba0a4c3a785e103ae17949a783a90bf217ec5b08a8707f610ec02080ec873f19f41c0817102ea07840f185e507861acc1cf859d0b362a5c33f8a8a873f19f41c0817502e21a141cf81e103c617941e186b3275233f454a834d0aee1d2c2fc81e7140a079451d85e1077e075c43485c9103622dc9ea88350e3e1b045438049082a0f2c3748a930df61ce438846e983c207940f18a3b0bc2176c18d86c902aa4f7454646c18d0a07840f18cfd152a079c50281e514760efc1dc88c719f62a4c53e831b0d96011c541880702a91a160f081e503c628ec29d853d150e231c549439f8702078433e817502e2078c2f283c30d6633f454a834d0e9619ac0f38a0503ca28ec0eb85bd09a2136c5458a8714ee1a0c4638a9715022a4c1bb828506364e121c0c67d03ce07840eb81e3077217942ed83c3147a0e7c5428a110dd21c6c674831b0d0a16f426e84d1164a2c7c3598a770d061ca43358a97160202841c0828506b24e12342c6870cfa28f438d8ce90a7a0c6c37481e103c60e7c54285790ba6075c1dc85db07621a1443488a50dd61d1436886ed0e521b0405046eb8dd219f451e871b19d214f40f081e3073e2a142bc81d70d0a17245b781e7142234a458f86eb15da2c0414280bf01d11bae0f0839f0cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec5488a8706970a4c128c4dd18c2012411ccc67111d06de0f081e319d205d454941b38bc20efc37d40af8bc20efc0f180af10d62b42057c05b073e17841df81e103c605d44358a9280b7035402d80af073e078c56681e7141a0a4c403828b1552193c321891f0bdd064e0d781b70eea054a057c1e300b602bc05a81e1151e079c50680bb156602f457180e50329041629e831b27ad03961e183b10d1609e2057c1e503c6016c52081e7141a02bc0238aa100922b5c020891f01aa0efc1e18627111502be2f083bf015e04140f181e700b6283407281e1151e079452083bf07623064098813505fe2b02057c1e303ce016c50680e501d61e2c45d8b61159a0784547837503ca29041cf86d1015e1d1c60c813503662b0439986e3152d02be05781e300b62b340f08a8f06ea247c06a81d7032608e41d483491552191c32c85ee8473078c02d8acd123e0e7c06a874f100e080e313864b0bdd064e0f281e300b629041868251158102be0578710820b1bec3a340af83c607841cf80af020a1604561805b151e079c506819315c6080c05d8ab30d161bac67f420380b6078c0c98ae3015e04142be8ae503c20e7c2c08ac30b722b341a6874b01ca2a3c1ba81e51482079c50681d719a62b0436f874706361d643b980eb0082012456b83fb18bd064e0f1805b015e04140f085b9159a0d343a580e5151e0dd40f28a4103ce28340eb80bd19a62b0436f874706360e8a082c0af03c6016c566834d0e960784547837503ca29041cf80d50c6217841df81d70e4222b445c88bb103e0c3418d8ac10e8e1b7c54b85a5162503960f1805b159a0784547837503ca29040f38a0d073e035431885e103ae171c2e084d709ba2b0c40386550ca202bc55587211172207c18b830d06362a8456087470c2a2e5a02dc39f01aa18c40f381e10326293c0b58a15074e13fc02d839d06e61b843a3853d040602bc67087d1116622d445c87af0ee608e40aa8cd702a604142688a5b01c908e61cf819302d607840f38a15149e0e9c27f805b01aa18c41018ce1015e1f4445b8b43165e22d43bb8373160a0dc458b8041008e2bdc11c85f90c2e31844034203873e064c527816b074e13fc02d86e10e8e14f40f081e306ee2a5c1b98b0506e22c5c19b81e7142a0d2c06a86310ba6075c2f28497100e13742df88390cba2ccc2c18203111e2d84427886901d2118424980b5087e2ce434584c28407079c0f08a1509ba0f0c1d886a10c7617f43358af7040609d22dfc4dd049e1ffc3fd8b61110e03b43508041008e17e411c8af6892f079c0f1849689ff079c0f0839f032605ac06a81e30e9e1d2c4038b45092f194432980b2874f079c0f0839f032605ac50a8293100e03540f1828b1072193c321893b0bdd016e0f0839f032605ac1a58a4f03ae078c02d85bb0a7a14ec3a38b2f14f6344c54b881f1a05016e0f0839f032605ac527805b061a0c6c58b874704a31b7c0cacb0f01a9016e0f381e1073e064c0b58a150696293c06a86310bc2075c0f185e50eb2207c9d183a90ffa21343bb88b926a234e45a18b2f074e336427f805b103a33842c181950afe2b0c0aa8b3f0ca201041ed8807087a17e443d405b873e064c1a580d50c6216e42df869d100e016c39080ae80b707841cf819302d60d2c52780d50c62078c329865110722ccc128849708c6329402d45bf8b7202d40f0839f032605ac49d80d50c62174c2f2866b09362ce4261843f0c521c4c32b8461166513fe0eb819306964e8c1d381e703c20e7c0b583a314290e9e0f381e1073e064c0b58a150696035431881e309ae137456188070ca2298405743a38eb206e63b980e88327079453385bf0e8e14f43a684ff0326079c51581e1164626f41cf80d503ae0e8c608829309ba06e40da81b106fe0dec60c8bb90e3e189c020804700922d8c60293ab04710e8e0f08b23137a0e7c06a81e30bca0f0c1d1838306fe2a5c5dc83a58d024dd435a43a383ca299c2df87470a7a1d3427f83a70326079c51580d50c62075c0f185e5078617142fc86b50746207c1d288b90166194405785850e450e8e0f28a670b7e1d1c29e874d074e064c0f38a2b03c22c8c1cf80d50c62075c0f1828b050a2e4c5dc83a30caa1a040578c07152e161439184d70b4a52622e2c74d0c62227c3788c15114e194c40f828b172516fe27f83a70326079c51581e514ce0e7c06a86310bc20efc0eb8d2b18e21bfc2fc887b182221ac3098b6300de011c65344ff83ca299c18d8747061a1c7c4de80d50bc22b721d3c1e514ce26f406a85e1074e0c3418d871f15ba1d1a1d3c3b903ca299c1df83a70206041c38c43a783ce28ac1d38b930516064c0f28a67073e075c27f85c50b7e14f424b87470f8634ac1d444ff81aa189c0f38a2b074e2e4c14581e514ce26f41cf85e103c2078c2f288a1180a13fc2e085830afe4c2c5618c0f0082011c1ed8b63275610f227fc1e71456079453383a717262284602828b03260784591839f0bc2075c24b8c230f7e1f0c02387af16c6054454c81b10e8e1d341d443a78326079c51581e514ce0784591839f01aa17841df83b9074602bc3a58585074a0e9c147829316c6304443586550e8e301c365853d09ae2f6c16a8103033e22a43df81b30f5e05421d2c3a3015e16140f38a2b03c22c8c06a86310ba617941d28c110caa) (q (ReplayFast.packedGroup 6 0x1c8e20293b68e3f0094096471d8a8a04b238cc083094611a422846ef8ada28e2375c569073e292422a46e180f6291236fc25929751b4e2f4868d0c121b92239c473078119e628184548caf0c2c539464f80ee292a323c1dd19a504160ee81048c8b077c43d464383be19e2320c07718b518ee03a8abe8bcf00e457c45c980761ea22e3c5832551171604085e681ab0dc406a45c183be31222dfc027142516f600e8c968ae70d1c5314553804a1b4a02cc02900b113fe03b92ea82e30a4c0b840af850e02ba24fc0371899125e00f8a42814314f4050446389ba18ea11bc629175908d611b83bd046910a63158a18882b10a451f43a7804a2f1a1d2c6250ea10e8e3128752873f18bc58c439d807a07f21a5c395290d0c5e2c287d085870e3c649427b810e21ba128c397188108e6197883683af150c56d41b7802e10341eb41b5865605820d9c6a30c3906c62028bfe832b12641308b8483270ebc1de82fa82e313740748beb0c7505b643f87e081cb0a5413940d5868e0c243ac40af8ce21a7a050c31b0ddd016e06a805b0c4e1c4a02dc1e103c60e7c02d80a102ea05c406a890b03ce189c32b85ef0cb202ca050c1e703c6016c1cf819502da282451e80d5032615dc2ba857301422b1c5658645015e011c0d98a9c815f03541cf805b032615dc050819502da078c2ba8ac70c8a15cc56581e7141206c456780af147a18c40da80b5017602f45568ac901ca1c520d9c1e3158e24540f38a09009206cc9d58ac4836b079c0f18a0909ba0a4c18d853d0bc2176c075878f16c21ebc447815518c2040c2fd850d07b62b120d9c1e703c628242f085e5008201249b68ac48327079c0f1805b073e06540b68a0903622b3c26e82930b3e02bc51e831b0a7a1d3406a8631077e075c1e181b71036172454e85f916de347c0c980ea8363078c02d839f032a05b42cf80af147a14f43a680d50c62075c11c81b1153a06cc2e4886110d22dbc9ea884d116e09ec5528251036a2b1a13dc23903ce078c5048a3d063614f431883bf07720f0c32980a110e22ad416a810302aa0104024823b0c2e2b12128c1e703c628242f085e5051603b4231804100920f2c5628617087906d611c863103c619543288aab0e4202820d9c05b073e06540b681e303622a740f38a09015e28f418d874d01aa078426b84d109b62b1c5648ac50caa185c55281b505162a5c1c181b2836303541cf805b015e28f418d853d0e9a05b40f181e71412075c51e859f047206dc26b8ac70ca2028432a8aab008e0a3c31881b30e4206c445987af02a508e60f185770aea02843288ac6836f011c14781930b922dbc07541b383ce078c504863103ae170426b8ac70caa194455580a1103e22e43904195832a07840d98af503ce2844057805b073e03540db84d709ba2c7459286410ca21c4a0dbca3d03c2079c5088047051e078c5428579126214f43a6863103ae335c44885c90b362c7c0db8b2526ea06d20dbc5fd18c106ce0f0893103ce284406a85e5078606cc678828516020e940ca41b3832a016c0f081e3150a15e449880af073e28f429e874d01aa06cc9ba81e103ce28442f081d70bca0f0c0db8b250d6a06d43358ce70d022c7c3bd85c9160221445b78cd7017e127c623804107de10ec58d41b7877e075c1e184dd1a4e17220d9c1e112620e7c02d8a3d015e035431885d3077e0f0c1d885bd0aa6166c58f81b3036a2c940db8745187a1b8c31387130cae08cc57080e5041506de0f081e7142217842f2866b19ba18ec44788911686335c38e8b1a836b17941e1867f0d6906ce0f0893126e902be02d839f01aa18c42f083bf03ce07840f280af02da05c45088a47164e06cc54c86ff10d62c6c2fc8b2519e209420d9c05b073e02bc0b681e102e22bd41cf805b015e05c40f281e102da291c0f38a11008e0a3c59380d50c6217841df86ff036603b40f081e714220efc2f086ff036617e40f28a47008e0a3c18b85db0f1e2d843d78835111e22343508b21164a184c58d853b082a289c0aa41b389ba136c5928613163502be02d839f01aa18c42f083bf03ce078c0db81b30dfe02bc11c8a3d141206d413d84dd09b62b3c3098ac484f7079c0f18a09153a011c147827b01d506d60f381e314122a74023828f062e078454283bf0bc21bfc2fc863103ae0ee405a81af017a06d4564834b159e1d3c630887b111e224469c8857029e088408182c305aa2ad21a5c5d303ce17940f286130d4601bc262852d18f509ee0f381e314122a74023828f062e0784542859f077e178437f85f903ae176c0f2878f16c22dbc3d78835111e1a84567861300de2b14631853b082a17240aa83cb0ae6040c2868aca84730efc2f0805b0dfe17e41cf80d503ce07840f183b903ca05d45028a3b14fa0c5c147804704722a4430986a300de2a1c6508ca70a76136c1a587ed0442087c13d80eb0f1e1ebc0aa8103058e0b54541427b83ea07840f183c3076202d4130827b15010d2e0f181e703c2281426d81e5147614ec2e985e516c220440758413016a0fbc24c84c5151508e60f081e503c60e7c02d81751476079c5028047051e035431884dd04723182057c39f00b606dc1df85e10dfe17e406a8631015e2a641ce81e703c628f45048acf06962b121cec3bf0bc2016c37f85f9073e035431881e703c2078c0f28175140a) (ReplayFast.packedGroup 6 0x48fc6bbc6b924792fc601c82e517e135c624a8c629adb1aec8834d69858246026b0c6bb24e5357635d90c49883084c01a8c40943f00d450f4d5b8d7a427a178c2f1103d354603c8339006a4c2499e4d4d806a2ec26a4d2030d76478a652cca522b1351635e915a9a6f148435c91ee9a671ae48184d3185da40c2697c6bb224934ae35c8521249934a612d8a5a99f7005c67d4d278d7245aa68fc6bd1ed1340e6818d13a3621af48ef4d038d7633fe35c91b299fb1aec93e4cfb881a00b4a064cf58d723e72678c6bb1ecd33a65a3916099cf1aec7bc4ce5a38a1aec8d34ce38d7648ba670d2730d7648aa66ec6bb20092c8659090e699b3457c66bc6bb2301334e8d486bb2395330680286bb201d32d635d91e8994b1aec8a64c9f8d76480a519c495170118ee0d783390c7511ee23d8a32992f30e45664c93849a090263dcafd25ca4b32638c8350f7d319e03d807923c9318e12f8a5a974f10345d34c5ba42a17c49084c4d80f601e49054c499f8e17c47e14c3988be30e2623c6bd2399310e12f824498831da4a5144b7896e12a41e04c3d8fb22b5a61cc827108a2b545ff4c2f875e095a615c25b2975306603d807d21fd30560c88116959300b47294a1f8ed62b222b3c24d182912b625685670abe287a5d5c03917553056019825f28c92e065c093a0966300cc5984a1b897209c45ef8c9d1436018c1fe4c138f7205e2608c339256512b622a84ad08a5303e1398690981b0e34139467984f619e2603c03317613016172931297e7093454b4bef80662e2a33ccc39096219e41fe4bdb842e07f25e3d11d0bea44ca5dcc01b0a02507a534c07b091e2a745344bad871207425d5c21328752e5e2478c2e97271a640b64ab9957217cc2fa929896ef4a242f9926096eb46442f8918c96df436c2f890d4952f01e454b4b638142381c0a94b5da3ae17c48e94acb80f22b2a5a5c6bb22b12d2635d9210968f1aec8c34b458d76482a5a1c6bb203d2d0635d904c967f41542f89050967b4a242f8928e96774ccc2224b398e721c3a59bc6bb22512cd635d910296671aec8c84b2f8d7645d2594c6bb21a92c9e35d909c964b1aec8284b238d7641e2590c6bb21e12ade00c8ab6963f492c2f8924496334b4c3fb8b17855e090a2dac5b503a12c5624283f896272ab41098b0f8fba4c0456b4b0da25e17c48994b098e721c523d6c2130f5a52ea583c2c7249522b645687209597282419c8aca960b09c459548b9a7aa22e2580c2bf057a407a456c8ad15f321642ab4af78d7647e257ac03726ba0fd23bac77502a92bb68ae801920452ba681d801922e92b9635d91bc95c712641308a5a95c30074a124add803a006c7ff4adb8076126412f81af0c752b5e00c82bd03e12b4e126807906722cda535c40714d5292e00a8a4a950700c45414ad180625032567c45728192b3612687d90fee30ac9794acb8fee090a0dec457037a0fd2564c7f719312b1e24c8b72958b097c24c8bf295874d5c0654ac1849a326255fc48516e52af601b94a09573499c2f89264956f0b1c9694ab5849a4b2a559c019057a4c1a556c2e529492aae16b85c89553082c18f8206954b1cac33d4aa1a07617cc8284a9d806e2ec254cc07328f92a5e19c8242952b0bcc1054a6ba91a29aa549c4051d652a461068066951f081c105831f04752a368b1821722752a2e8ba86bb22b92a261098c0a950f3b7c542c6bb1de92a0e01d8e8c95033ae435d8eac94ff0fd45ae940494e700c4539486d80d2019c1ff820d146918fe436863e94fb3ecc35d8f9094f73d9c35d8f5c94ef49e42f8927c8da71ce43694a73880e0fd23c1c40b0f0629020dac1b500d5299e2e585d709791e7e00c82c70a0204543cf8b7694c729045068c0a94c31014a4681b082db19dc0b694ba949f052452c4a4b805a291e96a8d0c9487005400c8e76948300ec00c840b04362e9a51fc1b7005a4c8251ec39303a11b7e36f869494771014980882110ca4bcc0d886370c0928ce24083c087f731ac11582070412075c1fd4a2b842608447304a27834204aa50fc08308e60f042508450943b117ca224a1985420a9c05644ad895a11ca1b1c36304ad285e16683650255022e01285450a8204ac04580688dc310143704a15849a01e49694065881a086c0324a1383c6079c05448a986ca0d8c45483b706ca0d8c08080a8942314fc2864a0d8f021f62504c03b0ed5281e01d8f48940b0d6c16641a9835204aa436c86d0fa9245661a83f4918f11ec07d80ac916b06a405846e180761b82112c3af077a0894a5348b3803e08ac07d842f00d522c60c1887a915302c4453c4eb015122961c282d288e711a423948a184560822446c42100d1222e41c85c490a30e14428488787560edc1da82ff0476082243dc35f035521be22a8ab7166921ae9b4834310a30e1c105484f8b96173428648398bae177428648378e721c3240fc2270411206e2f4868d0c961c32408c82907ad201e79e8f3b06723cd23ffc4a70d4a30ca311c1e50c451fb67cc82bf1f95188e0f1812887f70fec3f686228ff70a6408047c78f8e3cc415e8f9a8c470fec31184e30d061aca3f6c29b0c451f4612a825305a51f1e15f82c71e451f1639c86e48f534bbc0f8460f85f21ce410486e50a32183c19686fe8ef70974a5d47538b0e163c22947518a921be23a3c07b0ed9))) (q (ReplayFast.packedGroup 6 0x10cc03483f301460f5c10d8823192232549608a0b806e33ca436c24707860ee418182570be20024038808100fe196c36d85e103ce17940f285230a4a10cc03483f30146086c65386b919551b6e6b18d6f1aea32e469d8d7f03c60794436812b09ee33b42a8850114d21b6c2918d6a90db17841df83b90bb6364428646db83ce079468b8a3f17de32044148bcd00d1196e004830303ce079400b801d003632044368cec8c9317842ed81f31af61432181cdcb0d763802052c2c704361eca04ac0dd07860ee412b847f012a029432d864908ae1b6c64694b71bee36bc03e8d8b077e079c1e181e500d2019c1ff8233084637cc01e8303167633242428a0a8db703741e183b904ae11fc6fb8daf00fa359c04a824703ce078400a8dad1b1600bc50f876b19921fdc36d4dad83d202946d64d9d9a0a01ec6754d1b806a00cc68d4d91859a188a3edd2cb0a021f6a6c2c02f1c2935ee15a86229abf1aec6454cbd8436085c6af4ca183120d0a518c5e1077e1bfc0f381e118ea326c6558ca70dce28c2647c1e703ca01a25c4c25b073921b63118c5900cd1cb6553834287e7323c64d84071c190abe00b801b18ed037605280dd08ae0ee41e1825708ea192432d86551b2103761e585e50bb610fc24186490cb652dc06e41338bc2174c0f083b90bca0ec402d85c5068503762ed85e5079610fc04a80a50906195432d8649048e115c1d8813307e603943488485055e357c6b180dd19710abe12383bf07720f0c1d8886d04620abc6c28c890e5a10341ff861f1b750abe00e8b4f292e20f4980882103e60f6436382af1bd10fce04a81e703c2036422b80a5012a04cc123848509722e2412c93ef1ac621b4972413383ce07841e183b104ea035c12383bf07860fcc436823102650fce6b18d7b07e632e2099c5d30bca10fc261813307860ec413a83bf077232846e08c891b0a32fc24a826104222d4a650ccbd07e632846ce93e92636326265eccdb18ea32f412e938f27d14b961df83b907860ec46448d85016e1cb2436c24710d94b7e12e848d27dd36461238d6f10da52dc6c8486d83ce07944364d91992a35bc1df83c30462364439683ff081a187c70e4d1d8a92347296ed2db04160e4c16952db84120a5c10552d19ee63ddc2468f708737076409a830d0736053a964c53f0b220f020b0c3270232058245fc11b032d206622085751032216e42d85568aab22fc42d855482f705ec0e952b383d20bea616c8f9001d2dae499800e916b0d7c1a148a3a7ca1bc2432c20705f51ede3d0813682ef1edc0bb47fd86424aca3f7c321185918de01e8213003a10145308b6b0c6e0fd461484d5105620cc9808865266a07c430381ff03fa0d3c18785350d9a093c45186d50dd9093e14687fd0eee093c12e87ee88e7020c50983c108e622d231bca610c6e2daa961c37f03854afe10b840b1889229618e88a49bb300d46ec478184ba07f2137c26f183901563c0882700aa0f5c0a384f902594aee5fe8217265e2e9a959c54518594abe00a821103e24aa699d839c82f301cc0bc515b8ea6456a94fc65528bd203e3bb880ea1e33d9c83c81af21e116d606b85b501b54a66365889ea3a713c435a51cb823206aa2dec01b0efa08442de8054a367152c37c518d8292004c08a4e118be238428adc53f10dd20de3158836a2b3102ca485129891a05c2873c5870a7e169c1e0508d89ca0ff271dce3b07d5392e0d080aa9c8f188430d82a5273d391600681a1031139060f48d869c7f16bc38a4e3b87da140c27b4e398bd60c94194862097b30fac1f4853f17b138de2f594169c6747dc130919c9c63260c4b08635130d2e5e12d826123d52e562038b948c8f0dec3234ae980ee2e5a562c0371589022e29f808a8f0700c43c146458e9e191256ecadd15d11bae31786ea918f007c46345bf8bf216fa6c1c62f1b0538be0f48c16815f133c05741b38be206ca53cc02314f12db60448b6c973f02245cf47198c5a1c62714c01f01de01aa712c25b1ec9388619382cc8fff30cc64e87ff0d6f0a9435b4e1b86ba0d0a70cc4230c41385696a93e898df07a46374679810e19e26f0cde11be93846351861a9beb00f496087df07ea37d41ce4b6d8c5e2db25cfc62f173d383e1268aca9c170bb49dc4e05a47e524c9264e0385ee09b41054dff839603621d2c2710749081616b820d040937f6314862d0d6520465a888109bf71f94a514a1ba5ee1d723ffc4b904e2286c1fe85410ffe10f2552caa50e2937e6351861e9beb0834a3d4ba780362e9a6f8c31f05f937ae1cb87449bcf01b403482a30465378634b86769bbb1da49894dd98ed24ee257fc1af04c22bfa6e8c2e72625373601a8b8a8cd306bc3344dc9805a052409d4bfd805e2ff2658c017196105e60d781789b8f07e41224dc3a11a1af483f4dbf80e631026dec29f06c536e662391a89b6b1aec8ef463f8c7e07ba6d5c25d049a01e41204ad59052211c56a4da980e600cc0d78da90ec9325e03e8c96943f01d450f4c1380e600cc0d78c130ec936a63d2813c9b43107c3594d9f8d7a413a6ccd2430d7a4a7256ac45f00f62b526cbd2470d7249126c9c6bb0d7a4a7a6c6c38b0e8930ce25c827118652e9e0168ba6895b18bc2564d838c56482256acad507a9360601c8d80963b0ce40d78b1c9b030ce417292ba9afb494435c924e9af3) (q (ReplayFast.packedGroup 6 0x9ec63b81691a0105ce68b83d9043234b46ce83d307b20864696845b0606176c4368d170bc210d42868457179a07840f2850102921e7c53a8a4d02e634ea22dcc7d00f632521ecc303086a0f4c68b82af10da115c5e686c10a022ee41ec802d166220946448c9508b61a12360c5db0bca21b468b830307a60374655848308ae2f3463b8cfb26ea342221ac4350bb617944368081090634b40f081e3030e0ccc0f3830301ba4e6410c83d31a2e0abc6558457179a174c3608c951b6e00b40b48cfb281a33247048e1d07fe096465c46c1886a34b410c855110da115c2238435010234b40f081e3030e0ccc181821907a6345c15786c09973035c66246c1908e1dbc4208bcd03ce0784a23876119121b045984435818210d443683d30606345c1578457179a389c653802d02d2511470b4435818221b468b83d306060abc22b843500fe2cc43b0884119da13e4a388cb899db345c1e98303055e0304436843500fe2cc46764d1787a621b418180dd0bb61794655848303ce078c0f28025086a4e64038807f025613e468b8bcd1c4e37146ac8cdf194e005c51f8d711c6a19f47214d1786060f4c68b80171abd345e1e9886d0606009421a807f166207940f1812b09f201c4676c457283d2cc668b8bcc87a721b4181845703ce078c0f28b11003e01c403483ff02661544598812b09f20f4c412884119721aec2238dd49973389c97a8dc496630c0c588808103ce007c0f2806907fe019c03f8071041a0c0c4368457179a2cc400e8bff281a20a40199323195e302c66f4b31860621b422b8bcd19da32e469d801b166134b62f085d303c217942e2486d944615a4317805b10da114a691d42128fd288e0f381e31445346e1a1805a9a2f00b40198c7499ef00b49694c21810e3082679ccb9190209ec0b48d6a9997097c664d3090489331633e94b4997f2f3401c803b1b1d32f6010939a8d831b041224c8d806e1daa588c01f191a2c42655c00d0016284a647c1e703c6025405985e50bb60f0c1d8862b0c4e09e4241807f004e284a61ec1e103c630f2646c0dd142530f62b5808903112fbe2fa8cca979b00fc5e64be794b634ec6a0803314b61dac61e8cea97a3079c0f28023085a01a25e6cd230d7634d25c1c2e91b492d5e44b80528d0f17842f280270d0d16f62de80068fcf4ac401e87e6967700f43b4839c9623079c0f1801f015500fe01f8132959f096c95c933c94bf32e400c8cae946328c465e8d949463084410b8d748cb7006c3b6423f847e4cf20ccc01d03e100fe2a8865b007e15ac6ea8199198a196c2918ae91b9d05a62f085e507de05a221ac1e703c6284c06e80aa807f196c6b2865b0a46373c2f085e51462322c01f80271b9605a621a8168807f005401882190aa2297c6e58407159e079c0f180b30156020c01f4a5f9a82079c0f183df012a37545098a6900fe3312518c65b0a46373c10c83bf03c2078c1d881e5028a007c647852509ea0ffc17e812b03d233e45168019198a00dc5224199810a0662511c095016521b61dc83b101120d0a42fc1e303ca142c5c147b588da1ed2416c1e926dd1ece00a821125ad1b6e20d937e837708341ff81ba8cb71aec35e85251c91192664a81491a0916fe42293ba887b149417e43f385ca0bb46f6434b8dce217a0dbc34b1c1206dc709434b891e126471142d5993208fe95b93b8814720b41dd409583ce078c1dc83c304ae025401f85f5004e08fa01fc09507860ee412b81e703c6028c01f823f815600349b541b7891a125466640c397a2090205cc2310c3d00fe01f83c30772095c0059374807f009400f8303048e17842f2843d007e02e40db840d1902325463b80c3058e329a061c07d001200440f381e103e61f643ea8845257a090c120833304b2016c06b85510b7e112406192d2836f0efc1e1823b193634246ba85e1077e078c1dc85db03ca143416a823f1c69028e181809507860ee412b85e1077e079c0f185e50bb607942f886ff014602ac00f8025047610f428682d5007e06dc6ba8e351936342411fc2c70a02297c02687b2836f0efc1dc82d503c607942068c81194e31dc1f982c717ce18043d940b99b76103464440a387860ee412b85f10606091c1df81e703c2078c1d881e5001201c4040807f0cb61b6c0518dc5197e06dc0958cf705aa0b1c28080b925a506de2f88dbb03ce079427c864906961f640348827036e3222051c3c30772095c2f880a31c6a1aec6ed40b9962202e451140a3848e0f0c1dc830304ae17c40048071010201fc32d86db0bc2079c0f185e503ca028c27c812b047e21b421e843300ce083497987d5257a28c428085210d723452518cd59152e37a2436c3bf07720b542f086ff03ce0f0c0f2806904760fcc653802b25aa333a1f9c50118ee086c2068b570d9a2da211fccdf0a0232ba051c24707860ee418182570be20024038808100fe196c36d81e703ca0d2c034823f18ea086c20680a2847f0024123830307860ee412b85f100e2020403f865b0db60d2c43683f303ce079403483c30772095c2f886590bd2091c1d8823f0a42039468d8a31081a321c548c25b0f5928c6051821b14610d2e2f081e70bca07941ff843d1522028a11fc5d303ce0f0c0f2806907fa2a3c242852104b20d2c387870d0666154411f933f0fee34b46588c9487e717840f385e503ca) (ReplayFast.packedGroup 6 0x6243b18685062e246c49289190882166c1a988ac862f1d8c3af85910b1e06a42b88351033a1f043e1884d116e0c5c4ec89e50882132c23047638ebe164c2c88587035215c44f9891f06a629421acc2c122c906a63db855b09ee161c3b181a90b2624442c785870bd617b4451863106b2199a451c5930b1e002c00680b1112b002c006835d1129227e00e92cc912b02ac14f8256912747a415f9214911b3fac15e911086b317b41ae870d07160d62438c53706361b2444f486f8656002c00680b101560a7402f939e90db21b415e82c7248921b682882bf2051217e29c8818904b042c0aa4819862a21c436588a28ca70dac32987e38542095a3e8c4d50d411ede2c8858b09ed1e7e3cf82bd160d1e7e81582bf20a90d661a1816706b11e662c387638bda1c4a24ec4cb088212723afc55b09ed1c660f4829504e91b6e00586da86b306a44ce83590ae2294231ac2bf131914264ae863512b104de01c8136835314240d4858d09ed06a639781a88dd705ac1d487c3033506a600581a90db7003405846c1a26609348814687923a0f3448c41a98a12002c1689371064e06a2342c0d10cfe130a33ac59b09962062324c00b001a02ac6de80b08a131424168462386520b32301c389276117960f48fe5201e0b9481745e39d863c441738ee48bc3130c1c094068bb700a4285803e8bb300d49f881af26b5174e8c6802d02921edc3cc4201807208022e8c03905ca080610087e30279165e2cb836d035516ce2a48ead1d720b04737455f9e0e1aec77145498a923bac1638e748a930afc15e8e808a073c3c75982bf1dc912de3158b08884b137c21283e8895b1d8c12142198be60fa423c82188923108c035447b8842423444644738c5e19e222dd3310739111e27084ed085110d638c84198abe053201fc03f1c750fce01f8bd887bf00fc96443dd807e456a1ecc03f10dd0f4e01f90e6879300fc45243c5807e4b721e1c03f08f50f0601f84b6877f00fc25643b9807e1baa1d8c03f0fa10c0e01f8c5485a700fc28142cf807e2922157c03f16b509ee01f8b8c80b300fc02c4219807e180a0f3c03f0bc5079601f85d883c700fc2e841e1807e10620dbc03f079105ce01f85b282d300fc1e2414d807e0f020a5c03f05a502de19685490dfd028e3a4837d18a1025601b80a2807f02dc0f181e707be00fc0408027012a02a2099c7390d2902962478448809f123c9e4403f814a174c02785e1007e14ba052c0b7004e0ee41d88d1b076200fc02783bf05fe079405b81e714f217840f183b90786217c0a586fd059e08ec104813309ea02940a68a9b16be294c5aa810702e505365e683f31705052e05b84f50db504ce5188c9b1902084c64340c18bea1ca2027c0b7009e17a406085f50772176c39483b106862ce2052c3bf078608ec1dc82cd03c607946458d651bb637a40528cf88183013c36883bf016e0ee416680c10266008c0f280b703ce078c03483dd17de02ca099c3c3016e17d42f983bf047604cc35d83bf078608ec2f293a9179a07946458d651bb6377c6f28cf904361a6452741338786179405b85f50be64ea41dc85db0e5217841df86ff179a078c0f28d7f1c7a390c71a8ca70d32086c52c8aa316f62de40a5814d0921030605b80290c45013e05b81e703c60f7c027405b91aa07dc468404f809e02dc0b481b707da0fac22b83ff0a420ee41d8834300b615440608133197e1db4419884707ee36cc97a8e08836f0ee41d8834309ea016a0b4c027016d013e05b81e703c60f7c1dc83b10686016c10c8551016e07a42f7803f10be04cc5e685d3077e07842f281e5012a4d540b480271446284c647807f08ae082c43284c3166208343b6875d108e1dfc2238cd1192a1924449804e82d307a49aa85ef03ca02dc01181e700ce08342e985e514f212f403483b907620d0c02d821910be288c647868507b6082c16b8169199a33443af8cda82d30ee41d8834300b608640998bcd036e36a45f38d5504be34f2099c0b7179a079c0f181e50002000c00883df1446115c15781e907b20b5c0b4827b07a629e403483dd086a020403f830314be04cc0d793550aa206dc221935f027910d600880b703c6079c1ef8a2308fe22521ecc2af002202dc0f181e707be288c0f283d904f601a41ee94b7191e082a1ecc011077e0ee46c843d3816e078c0f383df1ade006468243038cea34ea157c0b7055e217c13d42af802202dc1df81e7078607940338bd1046509ee13d8c81003231da13dc3bf07720f0c1d8801500264e920b9cd091a221b9c68a416990be02de0b98c3d016d037652d8cbb1b5102de18181730bca21b40418b110bc203742e983d9055e05a413d8b31016e115ca06941f07fe13e40b9886d09ee112c1fe4169816e05cc436830301ba115c5e685e10ba6179404183d91622284c15783d3007605a4a0f8c770a02329a1e9cd01192210d46b54111829250243cd8110816f02dc038817310da0c0c06e8457179a17842e985e507b22c446758c7d1a7605243cf8d58816f01c40b9886d0606037422b8bcd00e60f4c5888a1319e602dc63a81490f3e337a05bc30302e601c4588886d01ba284c03c827b016e1a1a21ac30310da115c5e6814902d21e7c70b43d380e601c40b9886d060603742f085d30bca0f4c1ecc02508e50f4e0b9886d060603746578b111426)))) (q (q (ReplayFast.packedGroup 6 0x19cc33688f312ea260c1be84f10c261ab446889790e5214ec4c383530c851cee2f686a90d1911fe0d4800b03d20cb41948323065e0ef41d6894916b611fc2a186f90e76254c3d585cf18960c0c13a8745128e257c33987ed9d6e31dc77447ab865a1cec23f85430df22d6c197832912920c8c0d48307077a05343d5861312b2254c477894b03d217b42d785b112be1a340a289270cda04d4855908905ce31523d5c59911de252c005806d129e16cc29d81030b5e16c40aa895f124e30f43d5837d026a31a430880b503891cee2a1847f065a17ac63a86f58bba1384271861f0df111fe5ad8329065a252419788ef00160c1c37a847f18ea139427084e30992019c466894f12b216cc29d829302064c2a23fc6f5065a06a4005832f0fda31f403684ef029a1cec37a81a90fda0cbc005832d18fa01b4277814d12a61bcc194894911de0c8c4a5800d0bda14ac2d885a7124e11544ab8135191211044a8847f0e1932268679073057e429263ec7ed0dea1bcc5ad8329065a25240d486dd18fa321e28e814c98fb257c2818953001617ac2f684f109d613bc4ac868d07d20ff44a7866d15262d5463bc2bf1e311fb619689530dea1bcc5ad8329129206a400585eb001a17b4191832f077a0eb403385b30a0604b436e87ed187a16c40a684e909da11444a883e907fa253c5498b5509ea0afc4ab84411e0d30f6466800b00ce254c477894b001a051449380d9026a02f47274b5b865a0cbc477832912920c8c1da83bd075a31dc61e8b5b0de631f427784ed0dba1fb2640c3430e12059c33a89568fdb2564466895303d200342f6895f0d1a19b413a894701b602fc3f68f6498fb23bc61e895303ba252c00585eb07fa253c29d8049119a13c4275895912a20fa43a78b09055625341a181670cea15b44ab4b5b865a0cbc4778c77187a254c2e7854306522524191894b0bd607a41de83ad0df2312c13a8745128e257c3398c7d0c3e253c2788b5a98fb251c4a981e9001a17b427784e7083e233406d8451017e2fec7bb82e71f99312e2fc85cf11de07744a585ed076a0eb433594290d521a4429789591c6e4ab40a2874f09de071c46683430526312c4a6877701a931de2a18c770df20cb4197832318ea254c0d4814d0b3223bc4a581e90bda0ef41d685b10b5e0514493895f026a0dec63e894f0c262564346866d21c242ac173908898fb249c02085eb03d200341ff80490c3e233421c80b501be071413a87cd0cd623142ef4c77865e0c8c196854318ea06a40a68599008223bc4a581e9001a0ef41d686d10de6149c36e85b10876257c493894f06fa04d402488cd020202d406f81c504ea1f3433588c526a531d60d485ad02993156857907b057e438a61ec4e509c22334600c049129d2fbe005800d01592f9e5888aa311aa268c4d6828f0a7617fc75982bd26152f7615e8eb297b30ba41728eca97a307a45e88e94970707a45c185e317a33a1c1098e88970707a45468b8320d22f3610d9086970708445c14bb983d23aec7548a9305ce268a5c6c9c709de23725c1c21705ce463a546ca8d0422086c8d54b7b809623ea5bccfed042e3fe25afc4570016003412380ac937b26ac4cb82ab13792d6e02488cc96ab3b7c2028ee08bc707a42f14b3984263afc2028ec09663084c7384a939d622a4c7574aa395463ab2588c047009a2362587c5af0e192a8e0f48aa296132f74583c40b081a4872551cebd04263b9254dc94703d6258253cc2e505ce3f9a53ac94b009a268a52fc10b020e247252cc0d32559294e47781f711e529464b2809b1225293e4b0809b121d11fe1da859509ce152c0a691b30e52149c23f843293cb07a418f89e494930a940d481e90a8a0cac0a686a9046522b60f48df090ef1d3c1488b988c7b16b431e4717849a4fba31eca2313b201f40f4800d0bda169c2d885af01b2037c14c8259115a00e4524916b149e0ccc1c3824504ea1c343f987f10d1a1c5c3ef88770d2e52ec92386a3249a093431e4a4f8bda1c52524c03913b201f42f682e5258e0ccc38a48ad8a3e22b2511c1e90bda169c2d78a23149209da511c5af144627640f485ed0d2a29447da8f9d1f9a14a412e8a4e94a317b42d78695144627640f4825b12fa125494192510a52293e4568301149b0b944ba4a23944607a413b85ed0b4e16bc524c68d053609cc1c3871494631aec7e74a2393b217b4518825b04ba288a518c5ed12fa123c2468a239f9a16bc34a4a13961e07fa4f9c1a90a2e0f024f2c39105f9060629f8513030127668f789258d76486a48fc29704e51ba62f686e90e1923ae0d483fd116f16b4253814c915b42bc452c6bb21c5228e2d384f68e43084400a8b3a8c3307a40208049008e263c4a486190469135e26b858101d21c849f1878c8f83096c12e81708f6f007460081f28f33137c056410f821e042c4754469801600342f6846908a21394055476393fa27b4366899c8ea717ac27384e90c350576005815d02551a160f48fed1fe639bc7fc840d042e253a2c3c4370ae21a147578eb1080a161a342c1e90ae2085c89e840d0b0f27342fe89ca8ae325644ad85fb129d0c5e14e939e8353002c006875f0b1e164c18b81a901610c5e3af85910f3106a62f6800d0ebe1d4c2c985910b1e161c0d485d70b9615c400585eb112a0d74318865f0e1a02ac1c5834302ce) (q (ReplayFast.packedGroup 6 0x26941a881070b06067a0e5c5f9014611fc00581e9065a0ca4191832f060e0ef41d681cb1316269c321806d0c2626b414884cf043e1fa4444869f015e19ac13a89748397016c07581a90dee053437980a3001617b41968323065e0ed41de83ad039601b421685b10b5e169c451850d1c8a51b24cbc97d13c219bc4f347ed8bda003422a89df137a2fea39bc5b10289072e0f481011d7a2f6474481cb0289016e07581a90dee053437980a308fe002c0f4800d065a0ca4191832f00ce016c75e864313162d9c5ec92ad1bfe3a2202dc0eb03521bdc0a6800d00b616c406c461983d22f641768eec80b711fc19192ad00b60c8c23f92ad0cda0cbc19682150016019c07581a90dee05340518329060e134430c86130e6e262c4ba80bf1cce394c15f8e588e6f0a3c5b381f70b6625e4081853b2615186633685ed0d2218644c181f7135919b64d381f712f9186630c898b12ea19c43f6461996ce07dc3f6866d0b5e262210aca5311ed028e075847f03520cb4191832f0082150c0a680a30c3223dc47f88c9009623ec10a86131206265c9568a530e6d265e0f4800d0bda0ef41d680db01b209d42db868c8e6f07a42f692ad0d22315433880bf1eed186607581a90a860534051804108fe07a42f68323065e011c58888d511ba085430988e30b5e16c421d868d11d2051446592ad0cda04d462a81f72111028e1de80eb008204043c780a285770d1c1a989c2814717341de80eb0082040405a861908fe002c0f4800d065a0c8c19783b5075a028c37c8a8d05761b4463a8b61009a29d44e582ab27521ad44cb89b50f2a19ac4e88343019e0df439b8167043a2daa5b0c0b5001600341da83bd075a23dc48182ab0d6a265c616866b121216c41a1837d0e6e23b40b3821d918a1f340b740a38b320ef40758041020202d430c847f035207a40068323065e0c1c1da83ad0bf22d8447b88ff1206265c484874906fa16c406f88ed04ea076433586a30e52095c48388f106a607ac14480a317321fa445d8611043a1cdc17681c496c30ef407580410202186423f832d06460774026843b0c2629d45b081350b6224ca5b0c99713a20df43a48599001a2d842d880de96c302d40d4800b03d2003418383b5077a0eb413a80cf0d462dac3948257038a273c4b3861106a60a245cc499783d200341de83ad0b6e037c34082748c330104075847f03520ca419783bd11ea186402688d3131e04042a5814d05761e3c30989988f1f1a5c21dc1e9001a17b41de83ad0b5e16c4346827501bd0aee2a582158df2149c21d40eb88fe0ca419780eb057623d430c804d11a613bc4c740eb865e0cb439d847f001617ac00685ed065208544c98c4b131e03ac27884eb1332187c22883e9132217fc7798f03079a11044ca84f5132d03ae1978329065a1cec10a88f51896263c29d89930646262c2ee84c908fe07a418383bd075a234c5b3828f255a09d405a866b18ee03ac37c8aa30f161e3c5b086d111761ebc447815318a60b844cc87370d02267a625c32f06520cb439d82150646262c2ee84c908fe07a42f683bd075a13bc27688d313320a3c5b3827507c61a342fc86dd0df12d9e469899303d200344b980db03ee02fc72a43e383d20ef41d692ad04ea02d433583e28e77002c03384ef00d90aee23f800d065a0c8c19783b5075a1cec15d8b67255a312c27784e701b231f43798c8b04220ab4648d16b0d7245a2645c1e919160aac647ccff2361322e6458047191d322e006800b191630b2647c00d0016235c645c34318ff05f40554c7d8bba111c37c4c4b85760cbc196847f0bba31dc62586f898ef17ac354861e989731dc6258b1098ef23ec02588c9189713c42144b67857617742f687ab0d2a1ce437c42bb865e0c8c196847f0e7607a41de83ad04ea0aec5b38c3d189631d463b88f311f619c4025890309e2232263bc04d162225e42788671139531d647f804d138d312e72081e9187a2a3400684ef01b6312c62ac8f3008e2342625c25f19cd30f68e8821b228d2d9e197832d08fe0ef41d681e904ea0c8c39d82bb0b9e00342f686f30e8a2d9c1ff84ef09ce107c06d8451187a2e3447488d117f619cc35d91da987b07a402388ff102e23ca5b3c5eb03d200342f6861f07fa13c42748b1101b6114447f88f31192205e05f92d08e7723dc53a804709de235215dca5303ee0134023897909de234210ac5b3102e085436e8b671dd61ae4776421588fe07a4191832f077a0eb410a82bb13121cec13a4b6786520cbc005812d0bba173c0d485ed06460ed41d686dd0df21d142fc94290d521eac2978e37255a05140e384f509de02d41a187130e5218c45ad82ab137e2f5446b4b5b935a2f5446a481783d2190c2ee85cf08fe0eb412c81f7102e1b7437c87ab0e89205e191821513651eae2f686a90d21190e3d58ebc857726cc0f483b5075a2a8c3d582ab03ee0b944e2898917a20d0c95681c7028908562d9810308fe002c0f4800d0bda0c8c1978307076a0ef41d686430a062a8c3d58213042a31fc75c8eab0576205c3f6868d0d4a13c42748b66902f07a4335827504ba23cc4ba82e501461ebc0a747ab9d920afc75446438e9216cc081847f03d20c8c1978307077a0eb42fc873b04ea1fb4321897d134e23fc1bc828303ee077475e8ec90576205a321c74908fe06a4191832f076a) (ReplayFast.packedGroup 6 0x1a256ccae715b215f42bf8ade95b32b9c56c8585186d2b9e2bd85810b062b9a5d7c0cf17c916562ca8bae9a7b0af416390ac8c470d9c3114baf8ca2120a269c1d909a5080e101805b175d2cc60f5880894af016c37f4869820e04244ca4861854a08ca426ca791fad1d2626687490b422132404c80915261034203917a862714dc18948099d5e45c410b913c8de339f45988e6e89a7134c2bd86f08dfb1d249c2454f8a6614ec52b432f8a9e0cbc37e42ef90d2207440482b905dd21362bd853310c221343c84c3d8422084c76a46098baa30f476345d58422084c78642038c120edc1de86ff0baa080c3944d3b809a055269ac2d30b4e009c23c83f29a5b15042a18e109a3b147421484e90299110e974844296d307d42fc86e704261be411a8b689a371af476e4d1788ca053268aced107963aac72081e91daa08d421b8213080a253a688c21318a5342e2028d0a9a1317cc2ed485d83422172682c0870771340627b8cff8a3633ee283814c95e702ac57980ac99f310149fe872299e71aec76d4ced80721d1a212c5f307fa10942f98cae99d71e9409c489782ae0512028c89700a1034e27280d299bf000c00082e506724b1a66dc6b91dd5334635e86bb1e352a0600e8017150122a645482cc983b09b460e4ccd9db61aec7664cc5973639d265fc439020232ee275866284030bb410044c1962a13025cdc6bb1d012b462ee938a811f08ac047480d80ee2e6a2b9c40715a10d1e1a382ab0ae6203419d49c3870e09ea1dfc5ab098a270c28a8083077d32e61ca827887930d6c1e44cb58c42368430e4caf8b5a0fca578c5f300464f6c5788c6b0a7e163c2d68425029932ae04183b8885b32d490a408f885a008c3e7806b011e4e6a653cef70d723bd264dc3ab076e09ca621c0751885325627b8559177b14440a647fba7ce12645de83ba81a7034c3fd4c8b863a0bf41d582cc96232c440fe4bf58e7218ac2148bf50d56518a48ac40b122a333a63ec6bd0d7644da17acc1d05ea0e4c0a24c758042055c6254c53a7be07c2625c06d00ce13bc219458d82ae008427b812d0256147c1b2858d059a0c941814a17942e04b2616c3650599229635e88a497cf062437b818c96cf209c5b34bd9876e0ef416643d5842606621d9c3b307a92dee285947e96d72dac868852324e92dae2908525217d2d9e422947287bb17a42b5808907ba13da5b0c54502552c4605f80528b6f0e5c2db4a658b2e06ac2c6871088131ce4204419b82d6066a529cc1703a51536030854c862b1b3418a4a2581a209420a9c049061a14ec0a949df87560edc13c49c38b52130a4deca79015e3f4a4dac50709ed226e35d91c491131aec93c4857889a113c2f4800907d920d62f99319272e2892412c38504f51fae6fe844b0ccd1bc629983cd27190c5618a86f08e670a4c2fd934e8aab155439946098c121ad4a5893a88c13182432593a88fd3147437d47b586ea070a3c7c6510d651de60ec84d1017a1d0e2d187788b830cbc2a793608823170441a84108def0e240ea45b78b6e074237aca6527811bce2c784e702991a761f4809d00d5135626a869c8c871b749ca43138626209230cc10b09b60c4c457454b86b611fe1c3814a87c71a8ca454237a852143c28d814c836f226c2fa8237036e1ed2196c5e927390ca6246825d267d0c8e2f88df880b7016c2d6805b03520cb4191832f07c623dc23f8a75065111fe2a5843b89c20532194c32906460f8c4c5832f11ee016c23f81a9001617ac196830700da16cc68e814d09921394271861f17cd0f8e02d847f035217ac1968329065e150c0a684c909ca138427186f50e76187c075843b11a626641f185ff131d0f8e14781e91d860f8c0fb897288772a8c0f4864305ca14945e8422191ea240c47d85ff0a0503ae5888b7b119102be1749010814707a45ec8aa280b706a4075805b0a86053202dc0a300b611fc21d8aa3015e07a41948323065e1cdc5e882e50c86088447a443b80b603ac0d4800b065a0cbc036854b190e46ca110c1350b6224b210ac1cb04264a6c15f92428397072c8ed40af80b6028c07581a9001607a4196832906460cbc1de83ad1316269c057864300ce01b42a591b3029a08544d6822104ea25d433891db228e072e15f91ae815f0cbc19188f7134e0ca402d80a301d611fc0d4800b03d20cb418383bd075a072c033806d0a9646cc0a68215135a088413a8975015e084c21d86711c4a455a110c5ed0e861a3210ac3bd27521ad43a1879501de4ab20e5c3230652262c02d80a308fe140c55182130d763ae202dc0a301d611fc0d4800b065a0ca4191832f060e17e437b86f3029a016c39b81cb042a184c036861911ee262c4d185b30a76040c094815503221ec452887eb03d60a24110421583960cbc19180eb03521bdc0a6873700b61bcc051847f065a0ca410a878f0c331864a0c8e9a8f1f0ef4075805b065e0c8c194832d08fe028c37b86f30396085408081a9029a1e3c4d642159c6e06a40a687370bf217b418383b5077a0eb421182150cdb16bc346421f85220a244b74215835207a413a82150cda02bc0fb89830522133c10f82210fd2222435086310e52095c718421f83ee25cc0058a9b03d6095c04d8a4f292603bc094810714f22fea057c98b135a25d414880af111e22443e18857044207ac4b2809f14a2))) (q (ReplayFast.packedGroup 6 0x50c5c8838f03260c0416181e10a82053422384ef04ea036a161c2c3028607a418086e302fa0e3c17d832100160c7409485b1035206141da8511029a11dca3f4e1392a64e4c70948a78016003445344778352002c2f5883908ee1ca283ac4a907f90f1e6b49233078e457a834c00b06860d7c1ad812897bb2f7455150558bd607a49cf8235054a186a828c9a712ea19cc4d950118e720bf20efc1df03ba232234dc74f0d362f543bb88d301aa235a805c36d1ad53f4e006829f052a036a78cc26104be3902786c499091a1f1c7b04ecb854e474a1acc949011a0d62434c10f10d223d2511c1e923ba288c94a4ec7931a300607588cd180223ba083c1e90de222e447d898f020e245a45cc1e9009a202445c88f4931b17ac31085b3133625244c7898d1546180476a83391d453b160f48b09151a253a75fc6bb205926564cd88f5133a2654438891091bf24044aa804711bd297e15e919493572a8c35d8f0e923b17ac310800b00da23bc4a4894f0ae2233402485028ceb26bc4d589a50e9a19d44d346cb80b60c1c4ad8949121a25742b8808d2531161602d8307123a27b44f585850d963462087c10f14be2402738c00d001602a2737c00b02560b42724cd3d1fad390e3a28a5c830b0ed41d685ed0e1e1c340c283429c7b002c274800d0ca602b22eac6090baa451c10b918a9c7705f42cb427b8bda09ec14e870f06d6052a617c3ab185d38d6247947c82fb17b40bf817d0e292fbe2728bee9c4f139c0564e2593c617f44f04e23986a07ba2c3c1e90c12161c8c548cb83d20e4c4654e1d9c3a27dc2ff89cc9c3b17f430089ca81430c6c05045d583d23adc2ea8ec697df137c5f74e1392b62334477895112ae14f47094e17801a1c0c382818c9c2b235415588d695f3166c0ef80ed068e1e2c220857515f1384e0ef867486e323740ef837091b309f44f089ad137e26641558bfa916b25644a5894d12921d3c06a43ed801617ac1f688db11b222d446f4dff880e08448e04d6b8bda05fc6ff48e78bda17ac22b865f001607a41f4861f00d6239c4e589a3139e25e431981f7239e3b1410d914491cf17b42f584570cbe07a46c688e71c26238c4c189ad009607dc6b54e138bfe18cc706d277080e3c2a473c1e913f2239c4d889870bfe012c0fb8ec29c1307a4151805f0461381e0768293050a260a700c1e9053609d26fec00b03d237f26ffc17d0e2537f61958069046937e62788df8936f17f49a747ab852a0a743d584e118ed0d1e4d289d5136e0d1c4c84de98d5217742f585ed0df638dc30e8de909c20a5c3484df98bda13946f980cf0d210dc64d389e11372264c1a3c74f06e20d1a6fbc60123a937ce0f485ed09ca0a643484df1893a15d49d94ded895600342f680db09e21a42135c4ab001a09ac07b80da9bd31aa42f581e90c3a186c217823091970a5c13a40bf83d23cec79c825d1e8d02f605e892b017e232a05ec0c5017a234230ac05b03d218523c9c4f100b6002c0f48de50f26218230ac61510c1379e1098f64902f07a400685ed125e24ac0fb8de709de138427388cb126e114440b4de7927a39042f581e91266187c2ff8dcf1ee9379600584f109da01aa07fc00b0bda1d040a586ab01fe1a44270806a9233003406b84e501bd15e62bc85751231134e3a5899b132a24b44c786c909a5274e2be858113a50a6614c82729bbf07a4006827504ee0a6406c4ddb801607a46f34bd18d7242b25e6c1e917a2376c1088bcc9bb707a45e89069042e41d26eac5eb0c4213b43ab4dcb83d2372c10b821b1eb1373e12d825f23a1372e0f48f6304223dd26e0cdcb03d237047b64dcb83d2096c12f91ae9b8b39045cb8f7c9b8309747cc4d699ad20af415f90449ad335a47fa447788ee0fa26dec325140936ee02d86fa9b6f13c4346463d8c7a43426d9c12505a136c60f4838719360d0a573c1e915cd36be0f484a3094a09da4f7c61f0dfd274600585eb07d2276c4e889ef116b0f346c64183830622d21acc79f1ff60d648c84b5f96be25ea598c1e912b2272c4b78b311331265e4cb89fba93619cc33889fa9b5b0d0c6d2c35f016116a635485a896bf2d7c4b04da1a44a367635d92688b5306a40f48409085209cc2d48d95895605326c8c2890df9233e02588ce9b1f1d3c3a689f69b1b07a44048d8d043608448dc4d8d83d22a4c7794a29801a17b42628a2904f91d262f7895112a625544a7874912bd362e1ca83870e1d35fe2479158967339a435e8e5895272ce45494d7b8b5e3632350c2910d412de60fb86711eed133e26786a0941f07640ef8a0e95cf0e1417e46f18de22b9c5bc4d7581763f026b7c2a10d6916262c485a7029935ae4048b391d850ca67f18fd51fa63f6c1948fdc9acf1ad41d783428143028429e8e0702a11596680856502990bde20393b685e70bdc179814a9acb00849e045d984c217626b1c62f0ad21132406c495284620321ddc4e9253d0ece1d983ba9abf00c4203848d28f9356684586bb20fd16d603f80ef0b69326612d8c99006a4d22088c013022131ee17381fe884b01d4649419585da065220dc41b084928f60ab8ade87e3036451e80da808731ec126845f155e0fc40214d558c1e4d526a0c25f27ce51249d04c37802a36c25c7c393171d2b9e108821b201522e610d886c88df082c1194313862622e42374adf8012) (q (ReplayFast.packedGroup 6 0x19d2068c04701de03420c2cebf20b1034602380d10bda033c34a813f0a8216c400585eb0bba0fcc2a285430a7e0b0c006815f054e1ad4310846120aa1c7c0c28e3b0ca61e3c058415f8dca17b434a83fd0bd607a430d8997046a161c4a5895b0ae2257c36b929c827f011c2d881a901e60532046c5eb0c3638747068d8c808f0b0c2d881a900160034023808d027e15140a681d1039e41d429786e50e7216dca3f822d01b6137c0af832b117e02aa0afc54500160034035815f015508b6005838f11960ef40359360839f023409f81ce83a316c40d4808d0a8a0534264813f008e0b0c00581e9001a17b402d85c100821e4c03582910442188c1168b5903a22eb405a83f107560ebc1c9871509be12ac11984f50bf21ca43188b5b0636039c4718e1511d22344143866f1bc61a6a073c0e717aa1e344e589e913aa212c3c8431b91a62f544cc422d811a04fc02385450522002c2e0806b00b617b437f822d03c651a2110ca7104410a462d8839709b21b7429742218b6217b42db8bad0e1d02362d881a90bda0d8c11083651b66023402d85430522188c0a686030e1e0e5c8438c0304d6052a046c22106c60d94725800b008e01a4110846106c60d9415a82c30b6206a42f6808d02fa1b9430181ab03a61c3c05a8557001617ac1f581e900d208d460084771c7a0d1c4a7854f06350d1e0f4800b00d208d460080eb1c3a18c41a3408d801617ac02383eb03d201a41108461046a30041b182b5058616c40d4818128fe13dc0a684d903a2074c38184770a4a02d43a28bb91bda12ac34084f301d6029c0468ca7199a387400e8ad31d4513662d881a9029a23ac83a8deb0a5a075223bc1e9046a2a8c772894f0ae251545aa44618bd638e472343479daa3acc7798f0b003a2b4c0d08ea2863707a411a88ef1296256c2b8831b068e3b0a165ce1d1355054e005800d0ca6194405640eb801601a40a980eb1c3a178c5ad4221859651fc1b182cb02fa0e5c26c836d008e0b0c2d881a907be1ca423b810308c218c400580690bd6192430d815301d638742818221133519260f486af0d5a19240a54221801601a42f581e90c36054c0758aa30442140c76180a1131521265f784f285970d8c26c85ed0b2e216438f8849072e0b2a424c5b109b20d8c1b685970e3e0f7c29f8859008e06a42f681d103a61ca427a83c310921c5427984ab111f14946f544d986c6011c6b584d9046121660d4838920d221ea26ccd6b0bda136427a870d0e260e5c83444d98a7e06a400585eb0bda21ec28687131a6a0fa2118c00b00d206a40f485ed025a06ac43d83b7076a1c3c11886431d8d0d8e023800b00d20b0c2d881a90bd6003405580a906c604a442c84d905421954274825728c605341da8543062e188226cc869001604a43d8827f053a136242cc1a90a7e053423c883889b317ac30f800b025201a40f488690de223bc4a58959129e23342a7830d09b222ba1b1c00d001602a405585b11cde14fc1e18bd906c5212600684e30d4a380406d47b1801601a42f581e90172186c2678649846a0cc205cc5eb03d2016c2a180b90dfd155e0c0814c899f002c03485eb03d2415431086f11239118e2a18dba88c3016c32140a185ca0b9c050434785ca0b9c5b141df935e18044d1415383d2002c03485eb0c3608d44a5894f11de23342b88959009231847618ee5111e0b9469c8152808f011c63f813f0bda00340d485b10a82053427384ed001617ac05580ad06d2133c32f81df02fa38eca37871f059713d438a41df801600342d881a90a82053427380ad099e094c27685ed0bd6197c31880ab06d20b2c6c7804718fe04fc0ef84c903c20b0c1cb87050e06052c198834703a602d406d88cb0cd611842ab817113ee240c4f0846313a9155e0ef88e51192237446d84638a7a166c6f8446191c205c44f84347872e04fc0ef85ed001a11442d881e902ce071c07286910e8a14b43f688d9050e0d1c1b8844108c10a1e143829311a111861a383710aea166c2318460899f002c00685b1035215040a684e7015a02ac1b481e1185e095c7e981d318f235aa231c55710b221220a7c05b029d0b2e02d8c7f029f14949ca4047801600342d881a90a82053427381e1008e016c27685ed0bd6188c32f814f01590a46311805b0c8629c20a7cc2f06c60b2c7e9864903a5011e63f813f026216c40d48541029a139c27684c903c20b0c00585eb001a17b4488908d0c62198c1688bd926e2316408183ad060e0c0c6ea80ab03a6049405a80db071e19ac2148291008e053c3d8877301ce239446a88cd11c617f42f14047808e237a148c90511de240c46485fd17a9011e29b81510f621ddc02388cd08c62562023c04711ca238c46e82910bfa133a846c9110b6206a42a0814d09ce0784005800d015a30bc1b18fd303a5392e1d682cc92230b442d881a90a820534273800b001a392a324c1a10c9121a608788691221421e36e874498ff002c00685b1035215040a684e718fe07841d781d51fa602b263fc5b1035215040a684e703c2002c00690870a5e108420f81cf01b60fc41c98c7f28fe15b40f48235058600340c687512016052c0af8db30661057e08d815e839f16c42f681cea10f16c40d48541029a078400685ed088e0e3c06d81cf839e094437b9468871f07a41c98274858716c40d481e9001a) (ReplayFast.packedGroup 6 0x23540fb80bd25a10356005806b084213242f6800d08a202ac4cb83ff00ce010402380d7035207a4a3f84f706862bcc8e5815b02ae052c17d827f102e23640ec874f06d2381c3c587731176177c4d9899f01aa27121b4c8d3171a38545fd40d18352002c00685af0e0603440a684e7015606ac08d84f686a7011c00680d70352002c0f085ad00d605340bf84df06a6372c78c88d1009625e21a9c00b0bd60fa400680d702e6295c70e417383d2053c76a8eb31d863bcc00e8a1e81db03a407f836b0ca6091c02381a9001607a400685ed01da0a4c07286910d1e10240f0870301a205cc03584df015613dc0d58751023638741b18c010bc63b5416a8ec28527036425d8d9481db19ac07480ff0ca6011c0d4800b0bda0dbc1d68741185e1a3c34686310cba0e1c1c681e10b5a1bfc38a806b11d638740a684c909ea0fb44e8828f050a230c3b9877701da1a8402589ca850b177c398893f0dae24ba074c0ff06d6194c02381e9141e23344ac829301d20a5412b86310cba0a144a8866b09aa05c43bb80b501ca4ab4606838726e222d2074c95909ba0a4c0238927128e02ec074878b117618441a987050e0625344ab859f02ea4b0a1a9d49d0bbe257a1a6c1e91eea3f0412e8f84850b03fc3298959119a011c49381a903d200343188253050a251c38c8277075a02d406c86ff17aa07842b8428592b223340d4800b01762f540b8867112a6078403580b90ae103fe02381a9001607a40068347029a03fc2748a1909c613b405580d906d2095c31886a50d5a09dc1bf8353075a37f423b8c3103a2283c4ae895112b6253c4a982850e9614e464041d183d2003406c827702fe07446e5814f1ca6084c72a4285924e23344a3895d12a2253414280bb069a135a1a9c0ff001600340d48347029a13a4055836906fe07a402384e301b2286412b86a504ee1ab431884ed076230b41198c3108aa1cf42628927119a251c4ae895112920a1405d835309ad13160f4800d01b209dc26244558016003450c81e9046630c4055836904ae0ec402380d904ee17b4386870f070a13d43728455098b05fc0e88dcb1671129e35e8e6888ab002c00680ab06d2095c31880470bd617b4507874886ff06a41a3814d001a13a40058a1904ae1ab452b40ff83520d1c0a680470bd607a400685ed08aa30bc07f82cb09be0364072869106fe016c843827b13dd0dfe26f85ed0d2207a43a98393053a37f411940ff868e115461781a9029a1324023800b001a02ac1b4825704fe0ef414e829501fe11dc8438c2d06fd11de2f6870d03061c3a1bfc4c5001a035c3ab84a709b20dfc23b89d7132217f4296437f9b1e24f44fb88e3133227e40ec837f063203a41a98cd488ef11dc4ce899b0c6617f47df44778a5a17f4472847713f914b67ca8f63057e3f0a26cc9731306261c468847712f5129e0d480bd0302074478c81e112e6260c4c3897b130a25e470e85810c66217a0c0c757035203f40f0818081ff011c006834708aa002c055836904ae0a5406b829d077a09fc61781a9029a07a42f687ab0d221a3c20481e1094e03fc17e8abb0a5e30b40a28165023613141f6836311ce24d405d897a898b249c466894712ba25444ac8949017611de1a9863309ad11562f585ed0786197a1cbc00b0a8a01a42a182c2859715041654393871203f21c7c4df098a14540a64389801601ac3ab800d01ae07441b1894712b219c44a943639c3a053a1a3c5ed0b4e2c3a165c1a90bda139c1698b0f02990b0e2f581e90c3608d448e8c0105950a662888744852308b4128c0bd126e237405d897c845b3f2c35d8f98844324c446b80bb12ed085672c8e571cce0ce431a41d383d23d3c72882111e99074605e8f1912f9073e35d8fca831f02f47e08de71eed06060f489931c4a08548c5417f83d217520b4c00d01ae002c2f5806b0c3e1bfc07e949d1c3a053c78c897312f223440258502829f372c73040fd8bd6187c005806b03d203f470e8609231503f62f5861f001a035c49388cd128e15c46ba40d1808e00343828703031d011e0b480470b6206a40bf814d09d6002c2f584ef07d203ec27880d1058603f45ac8baf1806053c0af40fd8ada03f20bfc0fd0ada03440bf416981a2011c2d881a909ca05340b4817f8a262d620b4c00b035216c402380d109ca07842f58caf029a03f400685ed0ade05fc2618ad10a2e28941108b8f0d1e194c2ca80b081fb011c2d881a901fa13940a6813f8a7e13da07ec13f01a2011c2d881a9001a03f46b58a7117ce0e5c0b4814d1bf2223a0b4c0d1027e03f400685b11ad6144c5f340fd81a205a412880470b6206a407e84f10a26053207ec5b102d20e5c02380d102fa17b434885eb035209446f58519029a04fc70b900b01fa03ec04d8cbf0e5105a62f6813f01a2011c16185b10352002c2f58715071205f40b4814d09de13ac27883e901fa03ec0f1805b02bd05a602380d10bda1c541c4816902fb07a414c4169827e05f400580d10bda1c541c488150a7e04ac2a085b10bd617741f986f70a2e14642a18531001a11540b382c3035207a434a81810e1602c40e783030ca605a44cb8869205a416c173900c830317b434a800b0a7e04ac2ee84570b2a265c16888691e5e412c27f9042827f03442d885ed03a6300c1c4871481a316c409f80d1072e06020e7c8f703ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac10c82a12752039c3ca82510e722ce2075ced504b63982074c0a70a8a1504005806901a230042f585430c42011c00680bd04b2035c0f48ec31caa094410c80e7814e15042f585430016151403480d10c4214fc2ee81a9001a17b432982a1275219fc32a870d0e1e02ac0c188b1075a285a05ec0a70a82002c2a280690a8614fc2ee80470bd607a400680e701d6034405e8621180203a476140eb801601a42f581e901d61884600815b1d8503ae00580690bd607a40c740e7814e1504005854500d217342f585dd07e6150c29f8531008e07a407f80e701d6063e14e8235062e317430d83ad0ca61acc70089870c6223444bc897f11e625cc024831281d7002c03482470bd607a43108c0102b63acc779801d031e0a5438c82770d6a30bc1c68395016a18c437280ea82b717ac310815b052a1ad410cce1d0ae1039e0538541001615140348543008e003406880bd01ce03a6074815b1c3a1a0c06c80e481cf02f405385450a82002c03480d1180217ac2a1862101fe17342ee83f30a7e14c41238047001a3acc779801d031e086405a80d9096a12e43418f031df64fbc0b4845708b2117c07383ec84330a5405385410016151403480d1180217ac2a186211dca07a40728c0d0d161b940e5c6bd1e21063e2f586211802002c0348eb3001a035c468897912fe23cc4a38e61051e00d403a861925a502f605385410bd6150c005854500d203443108047001a121406c80e5128e02f40ad814e81cb07a42f680e51b161d04329868c82b725e44c28601128d03fe2a0800b0a8a01a42e685eb0bba0fcc2a1853102b6034407f86211802121476783fd1a29056e00580690bd607a40ad829d046a0c5c62e85f90c360eb432983bb0d6638044c3863112f625cc4c285811031056e00580690bd618846008ed51d563b3c1098d150ae20a845f140ff8a82002c2a280690a8617ac068862118023b540748c3d1d5503a64a989470d0615c2068c5410a8617ac0f48235062e34b430d83b50fc5029e1238047035217ac0f4800d0bda03fc329836b014e034414980e904b20a54072839504ae0e8c1c3848503c216b438a88eb0c3e154421a820d02b605a467080c31a91056e0f48e410186334a074c1a90bda1a4420481e11c6d034602381e9001a03a40ad80d104b23c6406b80ed9eb609747ac40d182b603fc32985eb014e06a406881e10c360dac30f829d04ae075c02d8643062e010431885ad029a137c2648623041a12142fc81e90bda072c4e182771b5e1c5405a83c10aa20c6c5ad818f02d239048a080ed2275063e8bc915f01da45420adc0e901fe194c2f580a7035203440f0861b06d6187c14e825703ae016c32183b106de002c18b8069008218c400685ad029a137c05584c90c46083410c85f9048e011c0f4815b0d76063c0e589c304ee02d418d8b5b056e0aac15c8e150c8a26fa0e5c98311a225ec14387d117d6381a0c7c1e9001a096478c80d702c33e2c12e8f7882b706a42d6814d09be0784023800d0bda056c1ec8715070e0d0406b887b04fa046c1f78161030337046e241619256260c468898912f225ec4bf85a50e9e14cc208415b835216b40a68485008e07a42a887070732096413b8daf0782056c0b4922b23c6030e03e80c282b707a472091a523524bcc03e8b9d089103a607f86530bd6029c0d480d103c2186c1b5861f053a095c0eb805b0c8638dc31885ad029a0ec4311820d090a17e402381e90bda03a405a89190782129418d8b5b04b2270c38a855102b6072c0b0923102d300f422d4161857e0aac90c933f2525056e8c2915722ce03b6155933e81d3011c0d481e9001a17b413b83990e0e0f64290827c81a3011c0f4800d01b209dc12880ff0ca6034406ac9970459034605380ff0ca606a42f585af029a0344279861b0cba30bc84340d1801a06a42f680ff0e060f642d7814d0e0a011c0f480d904ee0944053836b0ca610bc06a83ad1876034206ac3170c861d5a068c41f085e0ffc2fc81e9077a016c12b8dd50c62317446c8bd506d1029e07f836b0ca6011c0d481e9001a17b4053829d046a08cc18f825700820eb402d8dfd064a18c432e83ff03c20364a4980e50d22094406886e50b5e1c14381814d0992108446c83690fda0a1c0b880d50ce22be4495817512ed035649b89b902ea0dc2068c5ed0d2202eca1b899681773f2c35c8fcc814f03fc1b58653048e06a400581e90bda03a407680a7075a30bc318865d0dfe4dc405d81e100d652bc70e80d1070e0e3413b83950e2a02d41e0831b16b6140c27a8a8d07da0aac5ea89be81a3002c035817f075a1bfc70e804703d2003406b816906c605cc38283911e3208845468975055625ca05dc047001607a400680d903a209dc035806701a2265c0c78180814f03b407480ff06d6194c1238047001600342f6871906a60744035806701a202ec05382d3031251b205dc0ed0e3203fc329824701d20d4c1b5804703a2002c035806701a2265c00680d7035217b4055845101aa05342cc85a70e2a386c0b381a1028202ec2938529065e05840c080bd045902ee0e8804102b60bec3c5861106fe25f449b80bb25850dfe00680d703d202f49688de71f81056e00680d703d223440ad88dc85f7381c26884dd13c10356006800b01561c6407f865306d601ac03380d1084e035408d883882b7) (ReplayFast.packedGroup 6 0x39ca578106821345fc27f9184820f0afc93492812526007432040e792e6264c062892c817b029c023804501ce041c38385eb0bda06a43948663001a11441fe800b01be03fc0f480ad09e213dc1ef851f0a3a02f2083c00d014e17b40738343075a28141c583af001617ac1f4804503520d1c38684f50db621ec09680ad0a8a053427880fb0172057a073c045001600346d240e5801604bc0cb809e814f0114053836106be0b2c36d40a78a820ccc006804701be01140d485ed06860eb41d7838b140a029c07380e50596139c169936707b61bcc32883d90a3a146c9ca8c5f01fe10cc3ab81cf00c60942072c541001a011c06f80450352002c2f581e90bda114436d84f502361c3405681450e5213bc0808663029a1ad430984230dca0392073c00d008e037c022800b025e04b407380ad09de22aa073c00d008e037c04e8290814f150400680df035206ac36d84e7271208b4128810100c2051404fc869013740b40f4900d203a3f8c797803505ca2b3a022c0470352002c00685ed014e0a7c04f809b008a07842a084ef029a169c2d783470e2a0624329836b06864da434683ad070e4dc406f899702020184031812901ce21a40c240e7828a003406f85ed08a206a40f4850d10f21474072c0ff017b288c05d80ab05ce0ba484440ab925e269c0628974808b029c04d809f0352002c2f583e9008a02f40558ddb00da0c9407281291421039602380ab0016011403680bd1bb60c7c0a280a7053e0ed412b8325060e026c04f85eb01f603940208247035207a42f6812b10d2228c0a6853101ce179407586e5020e1ce48e9865e820f002c02280ab00da02f46ed831f014e026c04f80fb01ca07a4023814502560c94434824700820c1c0d488a3029a14c407385e501d61b9428a829f076a095c07792ad0ca610243818a2907021aec07f40eb937a34ca073ca51134a23dc4c5858306a2308a055c0a70136027c02280fb017a03940778047035200342f6854510de05342d685a70b5e0d1c05587150312194c1b5869126d2265c10c86e51b3103960d4805b0a86321c55d40bd814e011407d800b013e17ac1f4809b035202f430f861b00be150c0a683470c4604a428688a2817b17e4053804501de03ec04f85eb053e06a43298347029a150c310822f01ca039c3598631076202f42878a28817b029c02280fb03520d1c0a685450a7e150c04d8e6f132a21a40ae853101de010404f8247008e07a400685ed07fa114405e8333104a0e2c37281450e1a154419480eb015e03fe5fd818112f903ae4d78a51135223dc43889b0817b39bc4348ad9057602f2073c0a7008a03bc07285eb01f606a43298347029a150c310822f0a8a026c29f8e6f10d2027c56c815d0a6217e402080471a5a30bc3f1889504f60d1433f80bd132624b44c8899d0b46134a05ec00b0bd60fa407380bd1fe6408c15f903a81cf23ec48b811d139102f6343819f0f761efc3089391017a24e44bf89dd137603142d1816b0f6902f61e680bc81cb07a413b8683015501160f4804501ca08d418b80e7075a0ed402d8e011c221f8a072c0a7008a034c05580f3035217ac072861f0c42194c2a1834702990396053804501a602ac07983fd0016027c2f583e901360a7c02381a9001a17b407291d30e320eb46178387072a18c438a818701724dc42d383d3043204bc0a6898d0a8a21a40838d070e910396053804501a602ac079800b013e17ac1f4809b035217b4072890d129e25440758aef0b5e053429f85430a8a04ac4aa821911de04241e6903681d7029c04d804501ca24340ed80d3015603cc04f829f0bd617b432993a90d0218c438683d30e91039605380d3015603cc04d81a9001607a42f680eb0ca61a041a3870d029a0f4c07240eb814e03cc04d81a9001607a42f68aef0b5e053429f80e58a8a04ac07f40ab83d2039413b40458016029c04f85eb07d20a7c123804703d217b40228439020202ac073861f09ca0ff434880d112f2260c4a388090bfe36346ff817281a33c640bf8953018a249a022c0a70136027c14f80470352002c2f581e9001a246406f85ad029a14fc2a1854502560114068862101d603fe3788e6f10d103ae005812b0bd60fa4486895511de253c4a88109079a40dc73b80ff081612e481940d18016151429f812b0a8614c42f583e903d208d418b8c5d01a2039c2fc88690ca61acc56c8631132a03fc07589cd1032273a07fc1e90142401a075cad90d0e0d440cf85850f7e0f349c880bd862a275a050d03904ba4052022c09b001604ac04f85eb07d2091c0f48a4f12f625e44bf898511e60f340848ff3200e39dc8118015009a01144a387ad062e028418f89748157002c04f85eb07d2026c14f824703d217b421c810109ca11a41fe8691015602f44bc897d25a2039c4a3861f029e085c54940e78bd607a411a831700b6186a05ec3fd03d203ac05e80e7080e3dbc074c25d1efd039e0f48f7104ba3e0205ec9cb0ce2271a055ce651eca3ddc7d28fb104224bcc61a82f6814f011c0d4800b0bd6003405385dd0a7e150c2a2854100d202f407380e90c42186c2308317077604b41da80ab01fb51fc0d540eb83d2395c12e8e5481d3003412c80d703d208d46b780fd04323c641a640e7808e003405e825901ae029c2a0800b0a8a01a42f585dd0a8603443108c0101d2)) (q (ReplayFast.packedGroup 6 0x7641bd85a305021d3496187cb0c2220045cc83570496267413187050ce6267a031c05f011a059c006804701be01140f48a0503c60a8c153806100c6026c04f82bf1332264c4c58b791291027e0f480ed1ec9026e0f481611f95018e4b0892b12fa25d44b98947130607641bd85a306120d3c43b8611038501867ae8181153625ca02fc08d173e003402380df008a06a412880ab00be060407f892b12fa0ff41bd81090b5e0d1c05f852706c21ca4068809b0c62018c50281e301ce0a9c18489fb00c1018e006804701be06040d48251021216bc4c480bf12560dec4be830700b601844c284950dae381202fc04701560234006805f06660aac031818680bf011c0558251011a003406f804500be24ac4be897706f6027c068809b00c20c1c1848a0501cd0346022896104fe0a2414681e3128e260c21c822f23a5027e023897d12ee09445cf81a90932125404f834702120ff46b0409f808e094400680df0e0e1c144cb8439054e474c7228c6b05a235a4073409b92c20d541a7890f00c7039c0d082d080c3011c49585a303b206a437e89890b5e35ec38287090dba04244c38981130a25e43a58577099a14e440e405f808e02ac128808d173e01140d481e91e320de404d805f126e24a41408061124e07dc1858e411b3647248a3848f0926092c8e186fd07fa250c2d7810880c30114023892904a20a8c0f1830700b60cac192893f11da039c3a681dd0a7a0d3c5cc8c5111764e4414289431af61c143688a371281017e78c804701560944046800d01be01142f581e9018a25ac03089e1013e078c02d80d100be040411a84ef0c35017e02d89e300c6017c11789c7028a23fc2fd813521a503462f581e912a618740fb8e2523a1027e78c825103d20a8c5ec895301ce07dc0f5914680c3011c2f581e909e210e415386b503c6016c117862112a601840fb814511fe04d4844409b81a224c2046c00d008e037c0d4800b0bd6027c05f808d0136094405584f108720a9c084814d0d661ad4a4983fd0a7e150c2a280ff0c4208bc50b82d101ce0aac498897701a303144dc409b811a027c006804701be011404d8f5d03023d4c7be8961125625dc0ba824d13023e5ca4980ff09ea0ff427681e68137027c006804701be01140d481cf013603444b0892b12fa25d42d182ab12e603547208f5105ca05ac403890f028a0d948e540d586f607641a481e906723d3c7a68cb703860b6412493bc81a307a405e833904ba3d3a04dc9770136097405ec6bb1f15026e0f48ce6811b027c006804701be0114046809b017a043c07281cf01a203544b5897d134e08f41558e41132607dc1928952821f003402380df008a17ac2f68f5d1f3206047a98f7d01a225844958175049a26047cb87030cc1039604f808d0136003402380df008a073c06880d512d625f449b89a7047a0aac7a8899302d60b341b2891a81ab363c06a893d13ee25bc4d6898303b2168c1bd830f06920a0411e83a91c821f3417281c481ab19c44b0892b130a25d41a4828d03b2168c1bd830f05560ea432389730f9a23cc16881c3023205ac48740d1937e25dc33889b8817b07a44cb86e51eaa3e647c48f770e363f3204dc00d008e037c02d864301a9023604f80bf008e06a42f5825102120394046805b0a86190c37f83990c3e0a8c0a5408d81ca06a404f80bf008e094408483fd0156003406f8045001617ac0f485ed0c36023415182350466017c192814501ce02f43948663013a13ac09483df2926043c07f82ab1ad226e4786809a817b011c022809f035202fc128810901ca023415185eb0c3607a41198235075a17b4389870f0b5606a407d8bbc811b17ac30d83fd0156094400680df035217b410c80bd01ce38841688bd9268a32fc06885db285a25e44a38e31011903960d4809f017e011c1288109001a037c02285eb0bda0eac1db83b501ca0d9c1b287130e1e421c30d846f0db613ac2c4854518d103961da83b70352027c05f804704a204241fe80ab001a037c02285eb0bda039c08e85430c8602e437f814d0e1e265c38a861f09d613d41b6805f08a2051407f82ab01c904761da83b70bd6186c2378219017904262a084ef029902fe2f685a71c7d02f60f480bd1e32373c90740bd92ee2a6c1559162813f0034022800b013e02f405f8109132e0e2c6d64109801a002c05881a9001600341af887b06860eb40568a0509e2053429f871c817f02f404f80a7008e01142e685af068e0d841a183ad0fd20d0c1d68997001a173c6b3869720a2037c0d4800b0dca1b6c43d80ad087202fc0ab8736817f003406f8c6b01fe17ac08480bf00be153431040bf9c8207a405f8f19158a24ac4798135210502fe00680df03d24b4405f410985ce0b9431e40bf801a037c4be893711fe04d405f40bd813e06a405e85af068e265c1b081078ca21ca205ec09f014e003402380df0352002c0f480bd029a14fc2a185450a8205141fe80ff020e4144372811d06860eb45028a170356042208ec1e906b60d7c0d3810990d226f2083c5111af502f627584e709d2265c1c5908706861d4c1c483b7076a11ba053c00d0771027e00683b9017a115c05383fd0666003402380df0352002c07f81cf04a213ac0838347029a14fc2a2809d1cde0514094809e820f003406f83fd01fe073c08481a906c21ca41a183ad140a) (q (ReplayFast.packedGroup 6 0xeac3a0808d00c214fc28683e909ea041c386408d801601b42f6868d01721d5c10c868f01a61b943d88c01123a2f742f1898a80c3017c3a083ad0756018c0d480610dca2efc2a186a906460534394834680c3017c3a083ad0756011c33581a9272a03f4030406380be19ac02381a9001617b40eb806307560eb43a0838d070a1c3c3478695017e1c5427180ff07a60504030947f1959018e005808d01ca1ff4031812c81cb002c0f4806d269a2fa2031c53f011a017c02280470352002c0f4800d0bda1fbc09480e509ea03b417e83010a3e053408080630d2203cc95684eb01b1018e02281d70fde040402f80630bd6188402381a903d200342788c010526329c95682511cc2394c72a8e671cba39a42028b6881e7011402f884901e637ca087c80922f61f9c8a1410189ca137c271884881db017c41b84b706da06841a140e58bd6176a046c1d700be06a400585eb03d20504036808d0a7e14341f484f5059e3474180851f029a13ac27482c2811b002c0a0806d00be018c2f581d70c420b5c0f483eb011a25244ad88ef12aa16cc08586cd0d0a403c8228b95207502360a081a903d21bc4434947f0b2e06ac23b83b52021018e0f488eb0a2a145c1804061801617ac1f5806d0c4207a443486f10d0a25244a7892712be4e4c4aa890d0a9221b4207854f03b216942ef857f16f9017e02281a9001617ac0f485ed00be075c0568c3f011a0eb41de831f0642018c030834708ee1c34181814d02520f4c298854110d2188437886b50d950186031808d077a07a41d6827500be0c8418f83b503ae011402381a9001617ac00685ed0e52018407286630d6a18840f0810901be02fc65f83430f9e02c40d0884f114503960f48275008a011c0d4800b0bd600342f680e501be32fc6348303013a0b4c073cca1017d03960d481e903c216b4634814d08ea144425e89f30601018604683b503521ca403183bd03d20eb413a805f06420c7c61f80ad03ae0114023800b00ce0394328875700c207842d683970299018600680d704a2265c0e880611eca3f2c15f894881cb011c04683bd03d20eb413a800d01ae017c18f83210016019c03183b5187e02b40eb8045035217ac2f686630d6a18840f0854104a2053403085a7017e0d0c0b38e1301aa03b462a40d58d76399a031c08d077a07a41d6827500be0c8418f83b5015a075c0228047035217ac2f6873b1baa246406a872900c6039c33184ed09c6300412881d11ca62524072894681cf194427384df07250356023808d075a017c1da8c3f001a17b423b80e6811b017c61f81e9011a0ebc21e8192811b017c0d4800b0bda03540a58385017e1c3c38a8729011a03fc2ee80450016003427a8a17118e1fba07fc14d07be151450b408d81aa06a42f6805f02960e1438787290e2a02b4022808d0ada2992075c2c114bd02360a081d7001617ac0f484f510d21b6c169865107d6186c1198ddb0119035602f81e9075610f495940ad83d217b45ec831d19160f2416686e306ce1c3a02fc0450352002c00685ed00be07842d680d5015a02c4272814d0a7e151407584c316da114c07f871f142e2f641928c6881ff16b40d481ab0b2e0eac1df847681d7017c2d681a90016011400680d5015a13940a680b101d60eac1b6829908ed03ae0d4805f03c216b40058045001a035405684e5029a151424b80f10a8602c42f585ed01d603fc1688461034229b483486630532519a07fc05f0016011400680d5015a16b40d484e5029a151429f80b10e3e03f2075c1a900be16b40058045001a035405684e5029a151429f80b1075a03a650b80fc81a315140a280d081cf1cb438740d581aa011c02f85ad0352137c0a68545028a150c29f81e1001617ac04e806901ce285c16890551802188428885b3125a262c4a488f5026a2e0a073c04703d200341d683bd1442039a06ac1a900be07842d684df029a011c2a2814501a216b40d484df029a150c29f81e1008a002c2f581e9001a02a415180d5075a039c07782350c361acc23a81e70979039e2d681a9179e0e3c22584751c85035615184df0bd607a482a823301de186c5e785e10d661e3c3f540d18a7e1514005812b05a221a42a181a90bd607a418186210a221bc44a5809b81d6179202fc045008e06a400585eb03d200342f6805f04ee377c06c83ab075a0ebc1c383951b160b3405f87150e520424031814d07e60f4c2a18545142e15b40d588690db61e3c077861b20aa02363788685043221b44a4406389e232ea02fc045008e02340b3805f00c6026c4b0892b12fa25d4468837b0b46134414581c303721f2a04dc05f008e003406f80d10135018e02f808d173e003402380df0352018c0c380bf02120ff407f80ed03520424005897512ee0aac4b982d117b20d9416683251c72046402d8303128e474c1b1409f81d23e92031c00d008e037c046805f02ce0cfc031830700b6039c06a8e21013e0604076c6bb0135034600680df0d76060204fc00d008e037c0a2809f008a2584495897d12ea03444c288f30b461d3409a864704963cea04fc1e91eb23d7404f8a4d1e6d039e006804701be017c53d806300b6017c046800d008e037c02280e512c224ac4be897501a2261454d834f0b461d34195864711e503960c082bf01350356006804701be01144b98993125a262c4b1899b013e) (ReplayFast.packedGroup 6 0x250429a857d0d920c2c0838d190bfa24f2080c4c9001a061c33585eb0bda04040838661024a25144ad894d121a2574284895502d61b24899412586f607640a0830b02a2049410f89b712dd04960ec82890eb22e641d487770c22202c3e181250bfa1a7a092c921024a26fa0a8c1d90282248c4b889eb138227f4144857d0dd505063a5874d13f904960b581e9038206fc19e85b9016a08f40cd8273121d04060ec8965135e252c4d0891313520a243a6831906ea15fc37540ed8016011c03082d1015a028c2f682cd06ce2814389805f01a215141d580f517b206a40f4800d021e03b2068c4f5142d028e03080f505a2040c0568bd900be011c0d4800b03d200342f683ad060e016c19387c5028a0c0c068810f1c720404051894b03be23dc53a81cb1dc9028e0ec804506f6028c4a7894512b623bc29c874d026a054469c812507520d5c1a4895d0e0a2532092c28d050225643408946814707a45e680a3026a2a3448288fb05d20b946fb4101864e05144938101125d043e0f085410212053406c84ed181d040619388ed1c7224cc5e6804d01450346005806101ea06a41938303008e02b40a2805f00b61f1418382d1020619ac06885bb0202249c49f8943125e23b436b85a106fa1cc449b88c103c21ebc69d893282030c9c0d485a30b4a279c4af89b31212078409a8e3917050346005806101ea06a41938303008e02b402f83ad17b207a42f68101016a09cc3478695087207842718e39029a4ea4068815308ed040602f866b00c202b41688103060e016c19381250202002c07a81a90606011c0a283b5075a01142f6810f02ce0d0c07f9467029a06cc29885410282257c4d98909026a2f320a0c1d90706177c0e288c10f5e050409a8a7502a9050647788f111f20a241a486fc824b01841938047015a017c18382d10cd601144948927128624bc476828906fa077437e835706920d544a0893112161c1c09284f6821f04040e1816f06f626ca080c7c90f9a1ebc46285df13fe26cc48481350a7a054207acbd905a2017c3358047035207a42f685990b5a169c2d78347017e03940798695285a188c2a58e21070e09cc328906901d302d40b380b981ea24d44ed821d0bbd018602f866b008a011c0d481e90bda01840f080b90b9e16642d385af068e02fc07280f30d2a1ca41c3829b07c619440a5834304e6080c1838167016a03d4074899081eb040407a81c30f961f3442a88c50e6a279c24e89f4820324dc49d8575093a110442d885281eb07641d0838306f6279c4ff89f51366132c6f883210a7a2422074c93512d2276c4a881d9069e0e0c6c840b980c215040d48045001600340a681091c4d018e367876280c3017c0d4806300c20edc1de80b901ea1a9c394834701d103d605c8061077a0edc031805f035217b407980e981d20532079c5ad0cd903a602381a90016173429f854501d2034205cc061077a0ebc031805f0cd6011402385eb0992173c2ee8c7701e61aac13580ed11d61bfc10c8df3028a1f14154816504b2176c05c80f50202262c4c788d30096178a080c34f0a06233c4b340f592920d3c4a240b9966203d44a58949129e249c4ad88cd141e0c241bd873280c3018c02f866b008a011c0d485eb0bda01842a288eb01720eac1a283b501ca03b40a68131099231dc11c87c501e6059408185db0202050410c815909ca1a343488259021e1c0c07a894b1292253c4ad895d129a0aac29c82c881eb08646c780f4821f13ac2f585db09ee046c08741598a8a011402381a9001607a400685ed052609cc0a7c7990d210506080806101720ed42a2805f075606a4072814d01e605940318c77047203b40988045008e07a400685ed09e213a4271829304e61a54128814109ea15b43818b5f029e074c6e582151ca5053e4a5894f124e256c4a9895d119a0de429c874d13a61de20a0c4f702361b6a080c0610a8a02e407281a9029a01141af8100821f08646c780f318ee132433585ed09ca37cc34880b504b2043c07ac0f506160c644d7410f9296253c493895b12ae254c29c81d906f615e43a140f5966207a410f869f112203d49a7810f0282178c76282df05c647520a0c96503d6262a087d1630cae043a07ac1e9190a35ca079c00b00d6379407a8df2817301842a2805f035217b4079814b0e8205040a685ad0171050602f87410bda03fc1c3811d8d1e0466271869481e7018c03080f30a8a06a400585eb02b2147c0a681190a1a11e41f44119808a06a4a3f81ab0201041e27486da8203002c00688a7016103fe02f8045035217ac2f6870f0e521a9434684df0cc503ce02f854511d6002c2f580f3075a016c3e2852f01ce228c08d884f0d3a2cb2073c047001a169c07340f380be17b4076814b0b5a16bc05cc0bf011b0e1c34a406180c6017c023800b0bda051405c8061142e14fc07685ad0b5e02fc072847f0d29018603180b9008e0514030814b01ca03b4287806100c602e40a5804701ca051407680d106be0db42f585430c42002c03685dd011a0fac02281e90bda51fc118898d013a199c9d483590de22f3445c814911f503b602f81a911d605342978c770e722efa072c34706c202fa069c36d08ed02e602d8330811b017c0d4800b0bd614fc28688eb07d213d41678d1d0a5e16bc1a380bf0dd250ca030c06300be06a400585eb0bda)))) (q (q (ReplayFast.packedGroup 6 0x1254077412181fa4efc3ec411d805e0b9c07f410f8d76495a085c6bb0d7a49b2083c3330aa212da082d4090f36463204fc105013e3dba082ce3304b6097c8dd410188162bea07fc0150422314a07ec21b002a07c2028c02d00a103be03a8d4081db01cc2ec40e9802e15ca072c0351521034e0188a6a81a32c1c5aa40c580ea376205fc07d192502e603a87fa816b01d49f340ad80624be2055c07d089102a625c83fc814f151c37940a3802e28fa046c07d25f5018e19c82b280a3006c0a4805080c3007412687d90fee4bcc0f9824304820c4414182bf058a0dcc409404da58200c402693b680bf01e403e9126809b1f7c3d0813b009a515a02dc02f17b5011e35e8f8c808b3e5c35e8fc8807f1264247928c801b0ce4664400b808a017c030800b001a16bc39c803f077a028a006c00d0016018402f80470bda02a434a85ad01fd0036005806100be011c14b800d007e02a404680fe807f002c030805f008e06a42d787410e72029a006c061052e002c01f810300be011c0d4800d0356016c03185af0e82029e056814c80c7018414b81a9007e040c00681ab00b6118c0b3800b00be19ac02385ed015203fc45881e3017e16642d6834701e602d439486510171016e005806100be1ce405481e300b60c7c3e2400d8016018402f8045076a039406887390145002e030805f001607a42a2854100c61d040538069054600340778272801b011401f810305a214fc2a280c5008e02ac053804110d206a4006834501f903164b188f1021625b2055c1d903ba23b2053c54500c200fc08182d10a7e21a42a08543035241541da80fc801b017c031873900c21d0445685450a8600fc08182d1008e0034496898b133623d44b9837b026a1d341408104801b011c2a2805f00c61ce40308741115a051401f810305a214fc43485410a8614c4005800d0b6601a41dc850f28fe165c2da809d02822b4405388f7120e240447e877111e5029e0858939135227244ee897f13da0dec09a84cd018a274c3a14063807e040c168853f0a8a21a40d480d101f900fe030805f035207a401f806301a202ac0698543014e14643e2872903260c7c696823281a7034c031806100be011c07f80a881a702ac031806100be17b42d680f30a561a5430a88990f8902ae01f806301a2018402f866b008e06a40f485ed08c602ac05480ff0b3216b42d3834701e61a5439482a5070e09cc3518651046603a41a140d18756034a055c5410a8a018c030805f0352002c0f485ed014e1ca469682350156522c6ed806914b21a3a055c1e900c2017c0d480a70e5234b411a853f007e0a941198325110203f2053c5450a7e018c01f8061035217b4386870f116236f438f4063807e018402f80470352002c2d787410e72018c1de83b506560c94056814d0a7e04b407e406380be1ce4231806113ca1d042d7803f008a011c00585eb014614fc2a28541142e415416880ed0082376c0a5861b068a0db43408141014e018c81786bd20b9018e03187630d92266a053c96d127226a4480897f06f60a041cd40a38352002c00685ed029a028c35582970546053a01fc03f014e1c2409f80aa814f0404023804500be018401f80a701a2023407f85411ce20e1c0be854301da00345538343076a125c9cf41018bda017c34a8047008a018401f80a701a2023407f8541001617ac2ee83f30a8603b40d481e9001a02c408083ab075a08cc6968729020d04060058045001a0184023805f007e023407f854101a2029c2a180ed0bba17ac1f980b10bda1a540d481e90202052c11983611a5a041e386844b09050406023800d076a1cb207fc1a9001a17b40a680e7023a02fe0f480be81cf12ac6db829281a3029c01f806100be011c0d481e9001a17b42a2832b01562f04149808d14921a3c05fc387123d02362f685ad01ca023407340a780c200fc6de800b013604a405380ab80c2017c0228047035216bc3a0873901a20532053c00d001601841958e090352011c02f809b0526029c05584f500be011c0d4800d0bda1c340c4836126d236c43948689177d02ae00681a9008e017c005809b00c20cac7048293014e17b457384f50e1a06241b083431b621ca41d7868908dd029e005812b025e0c9c502409b8a7e2d8201fc09b015217b438a870f017e018402f804509ea029c01f40a98bda1c5405f806100be011c0d481e9029a03fc1d583b7076a02b42d48232807f002c2f5803f001a17b42ee850f01561b6c2ca8aef015102ae2ee81a903d217b425f86950d1a326c95688611a5a1ca204dc00d008e02fc030805f008a06a42f581e90e821ce445680d1029a150c2a28541028a026c30d823501561a2c08083b90a1e12fa080c00d030e16d2055c1e900c202fc0d48047008a017c3a0873901a205342a185eb0a82026c30d82350a8a002c29f812b01da17b4348849704e5026e05f81a9008e011402f80610e821ce4068814d0a7e22b42a28145001604ac00681e90cfe1a0406f80f5013602aa07acf330d723cc2076c2d1077a0a8c15284ce81a3002c00680ad054602a2056c5dd115a06a40f4800d0bda028c1958145021e23ac29740a383d237a4119406180be011402381a9001617b403082d117b202b408180f501460b3450283ab068a0d941b387130e1e190c0688545024205340768131020224e4493893f125e) (q (ReplayFast.packedGroup 6 0x446c88a825d091a02fc11987f286eb00f4246825d0eba08ce43e8de080db08cc03642c3a21644445448fe8853f016428582c30a1e146c2c4829e80db225c2d8806c86e7002c9b1416d807a1a64246825d02d90dbe017821106dd0aee15d81e686e3002c9bb436f8ed21e02027c45f009d0d8e005836286db44cc1b5c6bb22190da601e876a86cf092415f87d907a90d9688f9125220e0afc1ea43639d3a28b47a9435f849a4b7a030c07d00c10d6601a812886ab0d541ac435b80fa077a1accc7d22250d5e87986bb21e90d5635e86b9222105165f2814486a7002c3de815700fe0bd40a2852b14a50c7e24c826102d108ce51e934d05460c7c1194351803620421a6c407184d0d26285858c868f4c043d4434589f24ffa1a1c2f7186a09fa1a0c0351bb90cf618e83fc86572cdc8844329a56a12345f6432385f2228218bc14d116e10841fe41e9801607a2156c42b055906d6246825d062d03e601781ff0fca1e9c6e44069836a01a2033c0f90446019a173c2e705ca4342190ca791a62213218ec50f07810c6e172803d26624c5a18cc25919910c5e01e840b2682016a18ac07d04890c4e64a856109ed066e316844d0946066a187c027010606da185c55913690a8628382a102990a36316845108a6128c14643078d723eea181cc1503190bf686890c90dce433a17dcf090292413a171c02327810b7e29f8cfa85530aa428784a119fe0a3427b42a9a7da146c28782a919fe0a3442b42d9810e0a340a6872f089d0b4e8678f07029241320b5c0270a0e05aa13cc3ad04f10b3e285855303b20532165c24d19310b2612684ac8577105c15d83e48587105c54f82bb89be4fb215cd4351af6503a15bd2b70f010ab6213814c85570aa42838d6308760fa2152c0a705490aa62358d16854f002c9ba42a58a4235ea150c5a70b5a113214fc9b502990a761ff94ae8537141c3af42998a3e053214ad47725ce4ad20edc84703b50a4e00a8d84852300cc0168e56851f185c35b428d8ac21062145c47108ce0532144c2ed25750a1e741801520010a161768da8814f12bc0538d62850347847c7825b234909fe1088198814f12bc3aa83fd0a36029a13dc25b00b5077603e8015148d012629d81dd09b601243ba414f8bba173c0a742758e4a17da139c24d0fe909ae019812884c703f4128cc350159092641883f682f71b0c303412980ee1daa066c03700ee38d2036c157147a01b415180cd04660eb4192817b025108e62a2843100d908c655e87e4845f0b9c19c823e845b00bc31b891484430ab40ff421f806e12645fb8c42840306bc100408981120ee210ec55115d108661308c0526b205ca10ac51318e9080e0059354837b1ce4214851110361a940f24051822231240288a77006e06f459e848f00ee2dd455c801d16e501460888c4900a200cc10e405198b6087c10c8203037a2cf40888c4900ee2dd455c801d0bd6085458f800d161a0f4459f82bd00a2087210acb1f042a2d7412c8207041a082c16b81bd167a0444624807716ea2ae400e85eb0ed61f6456b8b3f07a20884586421f842a2d740888c4916ea2ae400e85eb182e2c3410f825904160b5c110c5231b522dba10fc1bd167a316c55c8111189201dc5ba801d0bd6305c10f8b0c842b06f459e8111189201dc5ba8ab9003a17ac10a8219182e088210ac1bd167a0444624807716ea2ae400e8215010208865868c5b04b6087e0068b1e842b17ac0078025042a2cfa101cb75157200740de8b3d0222312403b852328d62dba088c111043e08640de8b3d18b601f45ba8ab9003a03a453b8523288a00b45b74111843e08640de8b3d18b601f45ba8ab9003a044453b840700622912088c5eb00fe003c0128b3f043e08640de8b3d18b601f45ba8ab90a462dbc1018051805a115c00e92d3020a044412383cd0322014407080b2842b2dd4108852316de2c7c56b82e50fa61e846e44203857a2c7a0dec1bd043217ac0f4c01f27e906f604181bd189217ac1018a77001e07a40128b3e83d307a41ee8523161a06cc5b74203837a3124101882910662dd455c801d0bd2101c1d941bd83d2080c414883316ea2ae42f48679010e29dc20381bd17fd080e10a8c4918b62dd455c801d043e08640f48ba10405087e2f58a2c842b085401b803314ee08762918b6e84333c3c2f88f14842b2dd455c801d0eda01cc101c3dd161907a62f4802b0062312433c8a7683c300740efc7610eda21040edc82928e50766013847907cd075e1c389df0685074e2a2858883a30b9406241cf80ea096c50d41cb892a097c99f41c58a1617da0e1c5e92869070662186690fe506fe018803d1d5106e65999164836706bc039814919d650220d5c2e505d2452a0d4c6bb2329069e172813c833f1ae491a419b896605320cbc2c70241064e9fb80c8831f1f643ce918c830b1ae4926418399ea3e6a0c0c42527ee05ce0398033295505be0b9803902dd05ce0b98f39005e393a0b9c035006605ca0bfc32b183505f61058aa9151e0ebc17f417984be05520b9c02b1d1105be019802d1ca905ae23e83e682cb1aec78a4161875a08ea0afc6bb2501057635d86bd2509056e109801925aa2b5a0acc6bd24d50556019863a82a70ce40bc41518be20fea0a7c3c30cc9050635d9260827f005474741358d763e9a095c6bd1f5103be12680ee824b) (ReplayFast.packedGroup 6 0x934229445ba4fa480c77f824d00f20a4a22ad203143e3eca229d1e3143e3e42227cefb07464102225c213039d06de01181b6888b1af493d443da45a3e448f18213087110ee7c88ee100e60f8221cc035039d10d60398340854b0a9428d850f051510c67da86bd1f21103e087921c856f0adc6d543e1842230dc6fd42a58eaa15a431785210a360a921edc24d143d0a9615c85910e260a9438643d387c2141c0cd40f38516193407943cd80322dca1b6d3bf02f50d86203838a846700741ed41dd8046003a0b8d2c111790106119832b06da0d54590843502da2cd403e852108720cac1b88521008201f40b88d2f06c218ac39c8b05079a07745958259017e1fdc3b58019071a0f4a1b0c171081e00ec1b086bb22690d8603e84190d760f4c1b087d915651066421855125d9103e35d906683bb01f474286bb086105c61b8841880830054020807d02e20934207803103ba4b4c83182bf0861103e8308a4b223d05c600a807d2242103c895803110e6086c205875d22b20334302877f091a05c4029443986e2023c21c8ea11d0a3a94684803b049a3a9c55b8e6c887300541b88d090832093421c803125a60afc4464439802a41846b48cf6846743dc195807d06da0d541b88b21086a05b4290910720be443401d824d0876442c21e8833110a094474e82330c561ce458288bd1ea508ce886910f0466123409286771ea6096421c443da2160dc4886824d26461dbc68680bf1d3a0964103820d03de00641c68fe8887734248888ab71fd110e670185b4886b14941aa4361a24a419c1b08fea88670b1c082425184a2333a218d133225e292c753426784ce500a147c0a918660a3c64e438b98520fd427c882f09ee21049dd437f891a2dca1b6c35506da0dfa1c4c6bb22390db6590836d065614942908389071610c401d90670d76417a218c389080a0e1c03e801d148910ae03e83e286db0db459043cd807600dc79a436d86560a9c00e836d070e01f40ed83cd1a8634fc1b5911088331aec89944118c1a1022207d121141241921f9c01f001d0fb603e8acc82f7086c3ec887302f603f21f5c55b28390f9601981de87c72d9c56643dd845638621edc0151d3d0e7603b802b03bd0e460a6841f06790d8e00a821b00564b5a1b0c01914110d5e012800e82db05b41ab42c38fbe4b0439c862b007a0e7412c8b150d2908ce8868699221d05b61aa823302da0cac1b08b2107161494020838d07220b0c7f487d900320d641b1439187a61aec5899066871b142c42185630ab614440a682ad03b10d860b68355070a08cc1b8832b164214941c8838d07120f74283832b09ea0f6c060c4b7106e080c1b080c087bb13dc28881e507b6111c0ec43db84260f7435d91331d4e0f6c89a43dda21e3a741ed910c871b418c01c838c87b7102c1ed43c980fa09341e443db891a29fa1ecc02f0f6508ce0b683550be60cac1b882330a42176c2928391070e0f4c03e80190ed61f641b6824d15664b2c88843d39fd61aec7f4423386e217cc10190e521de43b4290807d04ba43ac01e8233091a1fcc41f8445262a115ca27802707d2280c44143d182922cb452a43cd849a4c8c3b78b1726490e4e10983928793084c12e93150fe61fc43ef9301098e52ea171c0250769002e00582e28783002c9fa41638016058a1dfc00b1aa90ef60058d648777002c37a43b780164fca1dac00b259d0ece0058aea875f002ca5843ad801628b21d4c00b0cf90e8e00587bc8743002c60b439b80164dba1ccc00b170d0e3e00593c086fb002c9d341278016049a1bac00b07a10da60059336801f002c0074367801617ba030c89f104e0182119c25d091a08ca1b2c213044106c620281b114c2208c242886728b610a2124c03d003a0974246838e82db0da41958b21070a05b412483650bed08863b592d70fca08821b2c63106f90d7e39c81bd0a2212140b4839704b21022124c32b06aa0da4590838502da0d941af8739003a17a41b382130492117c1ba803d1476523c3ee84850dbd0dd687d910700fa179c29290608493084c890803d080a092488687d90fca08841ea4367a1fa44ac88f807d06e90d96195816d06ce1ce42888525037a0e5c204825907220e2c1b294ba872f17a432584e303ca1c321b3c32b07160e5c89a9123221e00f42028366872f084c1c48393807a101424682490c6e1f6497943658fca1f7441893010e460d921c8c039007a41820b6c00b26aa17bc313835f2232445488b911b02da43e21afc01d0722117c1af82130726093451a863f080a1a648914393a1f6440401e848d291d0d7e87e912d06be447a1c8c01d225644c489090ff091a097401e838f8c6e1eb21bec37d178d0e36885912f20c63a8c15f82e501fd0e2e88586bb225d0de603e85f10e721a8c1f18689090a09646fa87f3107e0c54083844886d7117c0308827108a227c5ff8afd25ea13ec27e84cd0b364d2a1b4c00b0bf20cac9ba8b21070a0da41b5832b06fe0de401e838700fa07821bcc01d1a96351c89290fb00c201f45b34375807a07821b4c00b26aa0dd41bc801d08be0e1c03e824d071644d48918d531aae0da4030438ba5be0e266b69124870f440c35d90f686eb002c9ba935506e90e16290835487070afc96b436b86d601421bfd11d06fb1aec8824375a23244848988c1921fe00741ba4379a1f2))) (q (ReplayFast.packedGroup 6 0x2d0a140c01900e600d41bd83170502096c66f428185021156290901686f700d41bd825b06720c543f987df2976148c820437b8a46405a192c2310032007403780c30d7a0c941bd801904b61aec66f8fe486f740547ea85f30596080c80e4325882a149481e43179fce14847ed42cb892a0862118c06f018601cc01a823118ae01cc01a875d0fbe1af416583170a422224556815b1fb50c5e03980350eba1f7c18b8aad02b63f9a18bc4fb21ad0b2e6a8803500e61af42928281a426056c8104231806a01cc62b8231047e0a9c29086bb08a908fe27d8d4d047e0a0431583a907361af486390bd15aa4372140d09b045e438211fc03500e61d8495e875d0fbe30446e8909e846300d40398761257a353429184150a4a15fc153852883a74334556928683a31d743ef8145042631ec0ad904e828b1af4945412d8d76433a04ec6bd21a101be0618cab03a200841f58231003a08fc1f781450a16210c2b18349055a0e341f381d90a5e074c04d8a17025a0274192806e828b05148f9423f818632ac5a28339045e08fc1728b6a846307440618073006a059c655875d05020c5c2a5844b00da0b2c11882c280db0fac01081f50a260e8c0dd806d0532300c27084ed0b9e520c3494317995615bc0ba42cb80e60b2c12d822f17e24342165d095050a4832140c073006a1d743ef83eb050214d4291850f0a36148427d83170a4e4332140c56f09f642541178b6a83a3030c65581d100322d02118c2132192481c12d8bf083a314cc2928175968a1aec0e890ce81870b2c655837b02ea0074118848f0502151412d80c30aa2210c910821302d115168f0838d099747bc233c6b923d90a060fa8d090ade478414090a103020abe15392228463479490f8d09055e48dc233923882eb32ac165837b0462123c0ba84cb23ce13348f084dd843a210a266c213091e101431b8e231415132e247817500e600d4684856f211e13bc57183a923d508c665582cb06f600d426582310a89132e8f2856f214a2b8c91d82030752132a1bdc37b003a00648099023204e096c24784ff02d2115c10987cf20510dee039803518ae01cc01a91e504b62cec3b0837b04264af491d923715820ea491c421586be080a0ddc1f50376158428f82ac837700841f781f50746225c10a806d05ae06ea265c073006a1d743b087df257a4ee456082d721960a1469484cd252111ae1ff8a44882b1f3c3978023082a11e414c441b891e01cc01a8b72859711ac00e8cab03ea1614265852308360a7c01a81f523c20a048509221243e084ca5d82cb0fca488c3c48173244e121424a86b9244a15e4914441b803a004420d82a718d6478414090a109ba488a265c019003a404c8118af10ae2132a2c5c6b924c5161e35c8adc8b0b11ac00c801d243a40941c685808b07143c2c2446b88d6161c2c14589a3ce429c70592468b0f01cc01a875d0fbe148c2c3825b2976429c7058521248d161e03980350eba1f7c8f3908f04264b6429091ee8b0b146c18b458388d610f22bcc1bd040511ae2bc846a8b03067c919457995e215e2235ccab08d514ae0398035054e48740ef922e88d700d4039876d0a5615e429182a718d6121429081750b02076c2354175806a01cc0ba4581a42e0a1484c457f83b62b048f8457da046078481544efa3c2077c8f4417584b613bc664817525f515e615384528adf0fac1d18513053210bc07d8a3c841f1254107452ba456148c29090a5050a48fa061c48f04b6030a0f6c6b9241505161f781670ade0ce411f82d705ca42cc0ab821f112e051492f852b18061024315869509c612fa061c0c3015607b441f87df171115de39c862b096e1c3c2c587288ae71aec7834571883a52ba2b7d21f045e498a2b0c0290ab301b41d145578c560e6a1c1cfc11f320e0c7e5454fa44a488410982c28a9b00f40398ac68897482422592868a970dec62092068a8b48dc61591e4899f096c01a87e50fee133a2a1cf8f08c63e9a2a0cf930a7b1aec7dd4539804e003a29ac03524de084c0e791fc8a671af4298c6bb252d14b635e920c856f084415b45298d7a49fa293cc41246e374494545198d7a4a5228bc6bd1e110e0e10983828a2b1af47de450987c248ea209c7b307aa104a281cff5003645b227ec6bd22ed13ee1728da889e71ae48bb44f18d763d5a1a0d22f1dc248c4126834086f7287c24c824d041d0d06017821127d24cec3c0420f84ba00d403a8a1f09de37340e7875d18820d04125837b110a083c3c28ca90c8a0322277c075006a096c3c344eb80ea332a274c6bd20f5139e7b486b91ecd1376242818089b7121412c816889b30eb473b44d784224aa49f444d580324052269cdbf2135134600e8a42899f52ec2129240899b121436944cba052119c81544c99dee0844605926c898f18143e08052898b096406d44bd9f2a1aec7e144bb8ad2210a232c1351f1d0b7e232858f08da0b7a259c6bd23f50b7e2b482df095f16bc52e44a59dd20ea477342f785ee4fec1a6449d803a00f41088a73080e2c4221ac43527723b62241c03d08ff2bec3ae447d8eaa13e45b9941f090a115c6b14477890a358a23ac4352772483a238c24d052511be7d486bd1f1d11ae8fd8285212111a67e286bd1f29039612680e488cf084c1654463857e0f62230c0250781115693e9203049a1152229d22f23c6) (q (ReplayFast.packedGroup 6 0xa9c2918485008a077c22f824d0072201c5a743079f223c9c15e8ad3054e3eba17dcf81054e148c7c38ad519da3cea156c06f19563eac0378cab04f7148404ec3071f7901be655806f013a005417d827b0abe137403782ad01390bee04e801500de09ec156805905a73bfc35d8ee0855b005400e8a8684f701bc04e8019002a331202cc50b00b211e40f342198bea176a0bad32b14e5053e352814e82e33be4061c5231d25027604e806f00e600d4655876d1066030c0ba8219117a00d43ae87df04f6084463d876d10660f840b882c3015a4a2a13dc03518ae00d43ae87df1e06084c5568c7b1d261494784421980e600d43ae87df0efe1db44198cab1a120864108849d18f6179c62b90b30a4a498a10cc03500e632ac62b857282eb030c037817504f600d4039821884f701cc01a875d0fbe354413d8ed5155a148c745427b80e600d43ae87df1df6084c5568c7b1d2207fe2928f0082eb030c0398035013a01bc6558d0903fe05d46a882a707b20afc44981df23f108fe15380350ec24af43b6857f240105d601a8073195607fc3b587d9047e148c6558174847f342492a827f057e49ca0ffcd09006a01cc2b98d51054e0742080cf1703be3bda061c073006a1db4419809d00de32ac06181ff117a04020ffc073006a1d743ef877f0eda20cc68481ff093a315c90f41ff80e600d409bcc571dc5030e03980350eba1f7c04e806f1956030c09b81ff087908c685392d9248d07fe108852303fe09ec290823083ff14842c44137995601bc04e80c300e600d43ae87df026d030e03980351a12030c0ff8211054e10e427741ff9a12030c03980351dbe0a9c0ef8ee683a33b3c0ef8ed6818701cc01a8761257a0a9c91c8ac123c90276061809d00de01cc01a81d118ae01cc01a81ff0433084411041ff80e600d435e875d0fbe07fc556815b1cf2148c73541ff9df6148478841d180e600d40618c5700e600d404e81d1042207fc10c85210a4601cc01a875d0fbe2ff41b18321036634f2118d1ef25b2423a10cc073078e0d8a0ffc76b0fb240a4605924483a301cc01a875d0fbe027403781379dc23b94109852303fe3a34176810f8a423bb2061c09d00de01cc01a8cab026e030c3ae854d03a2043c10882c302e300d422540c3995601bc061410180e600d43ae8ee3020248da09bc073006a030c3ae876b0fbe1f64087821115ae40fc8238523155a3f72087cf0302b639ea061c073006a1dac3ec8ee3042207c481382c7247902760378073006a32ac04e80c318ae01cc01a876b0fb21d743ef877f1a9a20cc2fc81370c56080c1cd810f093a15ca09bc073006a1d743ef877f1a9a20cc2b9821107c212740e78d830736497a061c09d0836027403785f900e600d46558b510eba1dac419877f0fbe1f64061862b04060e6c087849d1dc5043e778903504322dda061c073195614246558ee2813b17e40378073006a32ac087876b0fb2027406182a7057604dc10186bd0a4210ec0ef8324826f0aec29182a70a4201cc01a86bd026e077c85e82cb24d504de03982ad05964a8a061c073006a030c31583a9073635a41ec8eef03be3bf2061c0730d7a08fc29284fb1d220f84861409d80e600d43b587d90eca1e9406185230a4202740d782e50d760b4c09b40c3a07e3be410880c2821f01bc655810f046205c417d82bb854e0e6c2f985210c560aec282883519fe1ac4a0393ea85f701cc01a876b0fb20a9c2fc806f05f60dec10185210876077c264903c8877014482b82191e2d0dee1bd84358a4248a21bdc2a700e600d40ef852125460f8478b42fb80e600d43b587d9054e01bc17d820306f615f476f8219244d0dee03980350bf2077c18242fb854e0bea18bc6b9244d0c1635c805085f700d40398761257a0bec15681df1582424217dc073006a1d743ef82ed25b2084421a42ad9d2e0f8486c417180de05c2118c06f0a4605c60b885f3040608c211fcf0107c24a0a118c43b246108661088c0a82e332ac037852b021f043c2918073006a05c410c81af0eca1e9429082fb027108662918fdd1d260f6416390ce82e301cc01a90a50eba1f7c96c82111dc5043e039903f1df2084461b87d90187302c939406f80e600d40b380c300de05c401083eb0462007410c810f091e0c5c11f850b108615442b18443055a0c1211fc48f06f608fa269c62b02331ce408c8408862f0fac0fa8513037601b414c8281035a0ffc213809f15e9043e061806f02e208c410c801d07d600840398035062e1af4087850b108615442b182ad053e0f9c22b84d3035e0b9409e94510f45134e1c690c6821f0fac23a82cb021e160c290926a88eb42c429090bc862f0fac0fa85230a260a6414084270a4a496411791f08433007410c848f0ade0c5c1bdc1af05ca1722192c6bb24d90c5e684823f8d7642ea10ccd09003a0fac35e856f047e31ac2c184850a4249ac10c90bc846301bc039803518ae08c2140c0210ab108c6061806f02e208c46a883eb0d7a0a0418b858300e600d43ae87df064a0b945568474864b134c84b431780e600d43ae87df1aa247fc55690928503148c2929204846301cc01a8c570d7a342401a80730ade08c40ef823f0a4213ec85e423f9a12043a118cd51047e0a9c290920082e301bc0618231064a1af4140831704b60ce418a81710fe50c5e06182310032) (ReplayFast.packedGroup 6 0x189c265825b29761f8495e8315066615b4a3f87150e261cfc1ef8a3906e620e205bc281042600d431381f504ee2e5ca5d87dd0fc24c0495e887f03e20d0418f831506660cec36386c30a422fec13e8b53178602dc5e4431fa3d6148418f91e2868300d45cb94bb0fc221fc95e87dd2602084c31384cb062a0ccc19d86b918161bbc818433ba49e15b424a8aa48503365c29086412459083e8f084cd23c503260308cab1f2648dc1098035039e4792030c0c90c560a9c1408cab008a0104107833b1986331c7be8f9728fe0e6c27c8f9b00c23e3a19dc48f00ee00f45b9420f841e3e447cd86b90a423e72107c2a708a6083c1ed82d485f71ae491442d59a6e47b2107cd2b2495032615382811956011410783ef17f603247cc8f7d1f2e0974126871709ae115c22f8e590f9e3e3a064c03d0bf22e5c16a83db2492032445e42d5a3d647a418f821109fe3b3422b845f0f9e4782107c2a70502083c7cc8f911efa3e5c03e825d049a02fc3fb87f126024fa472c8af118723e3a107c281054e32ac0228041172e083c290922f17f6478c38b834108ae117c3e7921c841f2e5c03b82d505f60aec03b820f158209343f8876f26024fa41d081db1dbd083e107924885f747a48f782bb0a46478484781db266a4fc216ad1e307420d02156d31f017d0a06655804523ca3e4c01a825b050248ac1569239158209343f982d525820b5c1fc84851812080c91e86b90da648fa156d22b1f2617e431883a924762fec06483f885030a9c29185212472429491f82811c1503264179357257a21fc24c8c43016a32a4064867b06ee092c630880f06750a0695b8ac081eb080c869406f84064892036c6bb1dfd0116655806f055a011403680f500f60054108803d06fe1dac3b6875d0fca20cc1c180ad05863e5463d8fc481eb03d47d0828100e214e2140cfb7037b102c00a848281eb00f405d80791f0501b602282ad00de10ec03d806d1a12150c03d803d0177101c00a8a44812712341c5406d887601ec022801504220ab401e806f00da077c110807b06fe1dac7c787d90be6080c7978c0b1f950116156803d07de01bc655804501ea06f40018011003a0a0417d84650a16210c2ed84190bea02ec049851103ca026e22383e710762fd2049c8430ac6142ca0a852f0136024c00740bb9cca0e3405d42fb9cbe3e841c6809c850306f400e80f500de342423241bd81ea0114156803d00de32ac17d854100f60dfc3b5875d0fca06f4140850b0bb617d421c838316e62914161848507fe28ac5fa8a9e837b00f403d837f06f610e41c181bd04050dee03d81df07961dac3f28f9708862ab47df41bd957e06f217dcd090a8201ec23281bb807a077c03640f580de03d40378045055a00f465581bb084601ec1bf876b0eba1f94218843905f60b0c10984bc85f73d1c7cc8b131f810a062258f3e839b00f43b587d90f8e0f5425e41bb80de0ab401e843b00f60dfc03681df0f8e285423285f304063e22036c2a71f2e1aec7e34045855a01bc655804505f600741bd841500da035472c406d87d6144c14c85cf02ce07d40dd828100da0734a4184e1084e3dfc7d2809f1f1e0ce42468bb6882b397c1a48fa086f7342421742fb808a0ab40378cab05f60dec03d803d03ea1dac3ae837f0fca10f451584150586399221ec46b05010dee655806f055a011417d803d1cbe3edc7c983a3042601c411042fb807a0fac289829906f601ec68482fb085f15bc72d42fb807a15bc17d437b9cbe3e4c1d1842f00e24d343b58525041a1f9463d8fbc85f70dfc0ef8e650752398a07ac01906f501160378cab055a00f402282fb00f6149401e80f5087a3f140ad8f9c887b1af435c8f9a882b39a472c8a2b18f50bee7948e5f1f6e3e4c17d815a808b0ab4037843b00f6011400e80191c9a10547924045807a0dfc0228525017618ac1cd846e808b00f41bf81df0a4a02ec1d4804485f701c41f942ad80de32ac156801505f61124291854100f610f2225cf8f155a3e8a224ccab00de0ab417d8015005e0aec1538523087601ec2218747277e1f64232801503b609fc7cb82bf1f8d110e03d8f3f03be3d1221dccab00de1502218cf1d1e462ab479544239e523d0c7db8b131f25106e79281df1e590cb6108802f04410bee7d58f9100f60f6415f8fb2855b01bc156801d00320bec72e8e5b00b2393217dc019003a01bc17d843b07d6148c2c1829f1e7e3e947bf8d811f1d0bee00c801d1e4e3e7c1c68430855b01bc65581f5055a397c72e807b05f628ac2918e4f0bce396217dce5f00f605be72f82bb054e148c72d8e6302de077a156c06f19560ab417d832d0746148c038843c865b3e447d58fad00f6084c2f383e085f70fac010806f195629f41d18523084631ac15380710b06121428d850f0a42053427284e30922083417d832d05721544224883d108e4c0467681f11e7a0afc7a442fb9e86179c7c942ad80de0ab417d841b14fa01ec291843d8a4210e621c84690426179c35d8f4888370aec53e42fb80de0bec7cf8f8f0a4204aa17dc2ad00de0bec20d443b8a4203d220dc07b0836148407a852308721af47e28b131e9510e67ce8f951e7a084c01c876925b1106e7c88f271f5a2c4c1f0cf410d7a14947da42fb855a01bc17d437b9e621aec79143078d763eca17dc07b02ce0bec183852118d6))))) (q (q (q (ReplayFast.packedGroup 6 0x83c6558045016e03fc03e947f09f215b41d6811d02e208fc76f821105aa428408282c7244d08fea3f84f902e2006401e807d05ee2abc1bf84a482e3408c17b8e74823b32ac02280b701fe01f408e81711dbe487429085232452428417692e082e3011405b8cab01fe047400c947f09f2059c0b882a7047e00e4557879f02e908fe6928d2121520dac8564171a8fe14fc2b681c70a3e222a08ed0250a4240c435c902e81ff51fc27c856d075a08fc07f803d023a0af40b88ef10422284c16a82e5216505c61a18572823b40d417b8e7a81ff0adc15e8281023a0b9407f8ef90a42145a08ec171023a2daa15bd03f0a42367a11fd47f09f2487c771823f05ee48aa11fc5211af1083e05b856d008a0214655823f007a083c2f981dd04060adc1698cf304220b5459382e50636284c246901c85a700f48098ecd23da47ac1088c0b186a4ad2107c23f016e51fc2b6804505a6083c679803d04220b5419682e5172a284c80a432da1223f5415e834285ab02140e3838f0776025c06b84db01b10b4e27c91e1075a0bdc76642b7968a479211fc23f0576352211fc2b7016e08fc149947f0a7e13e42b682d305aa1484291851b160220e42e281ad023a0c7c84f82e50ba50b5610891f1202e0af45f0845f054e4802169ced10a42346a15bc3a1016d0a4e16a91e2847f32ac8f2823f23f907f603e82208143084401e901500fa1c843ae86bd01420b0c81e40a9a066405403e876b0fca1e0463d9039207a12e405482030c1610a20cec32d1cf1066685b90b906f242f208ac4971c52051c1068115145e06620bac07d0eda1d94969941f0ed620a43cd824b08ba11643ec8c27022a045c29d819d18e2104a05bc04506d202dc00a801d041e2a1a05bc0b706d2011205bc175016e32ac0208cab008a07f403d803d0ed61fdc10782a7056e0a4c8f0832d1d9d0a4e5f9824d05263b7a15bc07b23ea03e491141fda3e601e401e85f90ed61d743f283ad1de208443c0925f04060b0c2c58b7682eb02dc655804102ea01ec01e837f03be02ec10781fd01f212920feced907523b5a0bac0b71956010402283ad02ea01e45a28c6682eb00f405d876b1da63b8c3fb8bf3054e3c12080c03d091a05d43c04055880e084401e92af03fa0ad402a87e481f300f43b588050fee00341108a9703ee07ac03140b7808a03e4290850f0a360a9c291820f1956010405b807b0202329c01782110ed61f9415b87811b4250a40a683eb05260f64126879e856f01ec2778c7b23f50406080802f00f60f640ef82e30f3d040615b803902010ade74686bb1d31040603d810103be1af477340f9841e32ac02080b7081e03e41d482d3005e01ec0f08ce308b503e607c807b065a01b207cc07b1dc2478c1b7923081871c346bd8712816f32ac02080f9041e02dc0619254816f32ac02080b70187030c11f80790d761dac15387f704e72fcc947423f8a4214b205bcef923fa084403c833904e602da07cccab243e32ac0228041041e03e411f8281805e00e40b8423fa4560a9c5d08829047e50a405483ff184e13e40f3423f9dc648ec15b9238818700bc01c80c281f33b4c8fe82110a464254290920d05da03e41719026841f0eb402241cf86d2487a0e6c36923c105be1d68e8a808b05bc030801500320074655804500820dd41d08e7683770dd480a406180c205be655804501630e64020406180c202c409a816f039e32ac022804100c202c429e807d03760dd40e641bb80fa06ea0b7c061016205bc10786bb0d7a14847e7420f80720f820b7c1cf195601140208061016214f403e816f01020fcc515822082df073c655804500820184058853d00fa02040b78375041d05be03e81f5057a0f6435d8fb307e605ba107c2a70835073e05880bd00c103167c085231e7502c606280b0816f0a9c93840b19956018405891f30d7a47ec290864123e102c665580450082018410781cf00ee00d405882bd02b60f6435e837b0c8247fa058c3590fca1f6403b8081006a0cec15a82bf016e00940d08ba909f2507c22b80b1048e4bcc1099210816f02dc556901a839f0a040e7420f80c232ac0228041041e01dc01a876d10660d0415e86bd07b20dec45e823e86f702041f985211db908fe03b823e86830cec1ba8b00867701dc01a876d10661af49698247117a0c7c1d384571a450c7e22a9020841f32ac022804100c2083c140c2bd07423b4c1a1811d23fa1484906420f9956011402081cf86ea4062062c06104b601d401a8cc905620312064d0b10a4a496205bc0c9016d05a681985231fb1032680a84cd203502de80b85231fa901866558045008201841cc8015003a0e8476f406181923df46558061016e03247c98f971f2a084c03e83c9049a3e640f784ad0fb21f541998845257a090412c818301cb18ac39c8a01096d032605b8cab008a010401a80c9042603940e791e902d215b4a3f91ed0d7247bc10787390406141c0e14169806a2e5c8f584951725039691c80e523c9032603080b719560114020923728fe479c27c924104b6133c1568827113e4884285886c816f018465580b71f2a084c7be80c91f361ae47ce8521075e0d7c7c840c984263e6412e81830a423e445fd8168816f03240308cab008a01041408035016e0c7c1b9820f04b652ec3f092bd062a0ccc2b684b6841f1484107431f806a) (q (ReplayFast.packedGroup 6 0x15606f80ad000a0154005804519563f7408e8041077a32241318e9281bf02b4002804505c6002c65582b6815b084c00580451956048401e80ad01be0cb2056c13300aa02b40b7804482670154056800502423f540058045026642441c9909b040601fc0128b7e8267058c0388463213904860908523015a327c0054121815a015400590930a42356a056c00500160114056802f0d7a048417183ad1d050486022800b000a02b401e802f0a420b8c1d68e7882030ce402040df80f60d92056c21303f9001602a800b008a32ac056800501be040401e802f024104061098ad70fa64b0435e82bd02b601c45b5852504c61c8c78481dd24c5037e0058cab0259001600586bd1956001401e8b6a800b32ac02280a10016084c35e8ad70fa6001406f87df2582056ca5d807904b201042608b6a81bf1f7c86881d305862daa002c7d5257a1f4c3ef821304ba1dec0fd800505620912056c00b0d7a015402280ad01be00f401781010243148c1d68ed08203427c290909281bf02b4005821315ae1f643ce86bd057a01540228cab02b601ec020856d28fe13e408b81910776427c0b7852104c6424a056c00b04262b5c3eb88030faa4af43ec879d057a0114655807d02b602b406f804103f202142b6947f056613e4199830281bf1f5495e87d30fbe07ec1588314815b01ec19c8dc700c501560058cab00aa2d1402a800b155a1f943d3883100720b9410985e700e22c4c0228cab00f6010409e81ad154e1af40d083ad063e02b4739405580162ab43f287a700720b9468882b51626084c2f38cab00fa01e4020813b028e21745a0400b801600e409880451956037c02a8003003a006400a81cf02660c6c42184190ac60eb47748eeb0d723bb428882cf088e079202ac0df001600e40508cab00aa0404090821302d2102c95f8175033a01f49df87d90fca21cc0bd8d0d03de5294a5d86070c0a218c35f824b05b6227412785c30dd9067691e8a63204e176c5bd85f5008248e46338a4a82eb084c90f9229036a153c912806f0fa60d7c686922282d30484109810100aa037c0058039008a32ac0e7807d026605a42ed85f516e62cec5d5848504b209349718ee682d3073c03e83ad0b664b5a099c3ad1dbd04860808055001600e40508045195606749109237042201f409085db0bea11c4920412190da4b5a080c055039a011202ac0df07de002c01c80a1008a32ac0fa83cb026604041098405188a0eb411a843702d208b4242805500fa309424393bf02f61f643f288730d7e07bca5d86050496093a02acc45247e05d4012805504b20974090923a82eb04c41e8902682d310141098ee31dda09246128ee9042a3b9a080c19d246e0844203810118da30949219247042a4902099c0df001600e40508cab23ca479c1098405072631148f591ef0362080c22f835f23d104863158132821f0eb473e40df808a06f40ba80df00160114655812102d20b8c03e82130072043c3b587e525b20da421a410f80fa084c01c813104621dac00387e50efa4b645d383ad021d08c61d68e750a4210341909031069640ba0b4c16905c60da48138521243e0a2491f412182ea037c0058045195648ac11e807f06ae01f41e38120837b00441da417581be002c02291e302ea0b8c1da8027202614848f092bb05da47ba06fc0a1008a037c171902881bf02846559237245a002c01c8131008a00648f3807d0ed61f940ce82110a4208c2005c27f0142011465580df214e06f4020947f09f2002c1de8b7b1d1a0bdc850400b9fae006467c90a100163a347248262837b028406f90a71956429413f804500f60eb40de8e8c81bf09fc0228cab0502084c196827f05020b4c0228cab01be0b8c1698079008a00f41f78369075a0344521847e81bf101400e8079007a0d041c5807f281a110406f4341807a0cee1d680bb1dc50b4e109804519560b4c196c0410ada0b52169c045039a00f40228cab23ca01ec169431b875a39d2169c3ad01763b32140c27f007a02840228cab246e479c03e819d06d202ec910427f84fe069c050804523c601f411e82e306d200bc00a8b09204a16f490e427f8a42148c11fcbd1215d08f61d68ee0841f0c5c91441ff875a3c420d3ccab214a148c91540df84261dac3b292fb0fb21f943dc848503de52ec12c823d0ff2037a0cec3ad1dc906661d68f0282eb0eb47664171875a3c220b4c3ad1dc5047603c80f8816f007400c9034814302dc1ba80a081ff0e3c09183ba8153146c1c840a1808a0da410780b728fe13e42b68045010a32ac07f807d023a02a401e83ad02d2290c05082bd06fe1dac3ae80070d7a1f643d087971566045c0c88aa7077606b40d381988143290c0508e7682d300f403e947f09f2059c2fc801d05ee05a415e835116e60dfc0038aaf283e4b4c35d84030802122c3cb8111022e080c65185c682d351fc27c82f7173503260c882e528b22a9a054c11d041e32ac02280b701fe01f4a3f84f9075a05c406480a9057a05a408286bd1dde148477b41699d1e118c85d40a9948605a473b8039042202a2064c1310a461af4064417180fa02dca3f84f902ce00740b882bd07b205d401c86bd033a3a442908e9a833b148c0ff4171803a01f405b947f09f205c40ce80390ed62abc15387d91cfe1e7c13f419d9fb6148435e8fe682e30074291819c823b) (ReplayFast.packedGroup 6 0x148c153843f057600140ce81130081067603b8c0709f6076c8b241998cb6076a0a4c4f322e904ce50e907681f31ae48df40df84362e9a023c521008d012635e8132808f037c02380f90292060c0a4852300920dc409e823f03321ae48b59251249a047c8f74199a49e45a4925811f23d901260a48523009208fc0cc86b90a4610fc9288113008235c48f741998a4610fc9278113008235c48f640498292148c11f807700661d849ab87650f4a1db4414826b0fb2307c0a48523087e066435c92291bde45ac0899445008211740d78da902720b5c18682090416083412c81f11816296c06386c7092601241eb419984d621cc291843f24a6044c0208b59035e36a416b86d90daa08241058b4d041a1a2ca5c8606829305240b6413da87a04f40f3416d8d7a28c20a4c52302920dc40b688a482f717a415c416d84d6043c65986bd0d7602fc90d41498a462294291814902260e120a4c0331b520b5c174820b04b2003449241338d764a9a07cc04701f2365a089d47f06ea028450840f9808e364a07acae52349037e2908d0281930fac2c140c58d7a36d2023c0df054e0fec15d8523008e031408980c91e6e3a1c1ce906e8193011c0628113054e0fec15d80f9019201f450e915c8193011c0628113057603d4064915c82270a9c8b240c5808e0aec29180c5022604cc64b90a08267011c06281130576148c07a80c92141044e15385232151031602382a707f60aec062819d01ea4784064c0c903bd03d603b8f7c81930a9c1fd8523019103160b68047054e3e5c03e8047054e0fec21f852300661d943cd80c5008235c49248ee7046e156ca0e813320550316a3f856d09f2146c7738375010240ac5f381490322044a023c2a707f60aec2918047018a3cdc743907720de01dc0158a1c818b011c15383fb0576148c062807d02f6325c05f80f50ed505ee35d90da818b011c15383fb0576148c1f79099018a42441ce8e8a808f0a9c1fd843f0576066402380410d7646440bd9174808f0a9c1fd819901f2011c03e82bb0a4206b40ef84fc835b14840cc804700fa0a9c1fd8eb523260ba497083751ff5066602382a707f60aec0cc819d80fa325c05f876b277e00cc72d40bf849a1f643fb81ef17f202fa0ccc521054e043a0bdc07b08be076ca228c07159105d603b81de808f05b421f82bb054e0fec023804115ee01ec15383fb0a42117c0ed9445180e00b425340478a4205d403b804682eb0a440ef81d123f60ba497081ba82db0a9c216410f8d7a1aec95240df8a46066483f82a70576148c087807d035a10fc15d8523054e0664087817502da14840bd819d0d7246f403e80df03c1067635c91d682eb51fc27c80df234a2abc8d6410f887e05d4087816c8333148c0cc85211b8506660ce807d054e0aec0cc81ada28a44f41f28f58833310fc0d6816d0a4206620d6c19d054e0aec0b385210d7a47648ef8da31b4e0dac8df419d887e0aec29182a702ea05b483e82a70576043e03d91a1233a043c7b5417b80f605ea0ccc07b054e0aec35e817ba37e47640878f7a82eb51fc27c91a1233a41f47b5845f006601dca0f416f814e0a920b4c5050555058e28282a082b714141e9414585f20d4a07bc0f70df104f62828cfe826700ac0d94067803e019a093c30905dd039e2ee80e6824301dc4064043803a010a08fc0750acd003603c800c823b005c6af40a98a1e02a2088cce71ed9043e60381da820715942ae8d0081f300cc56440f78df650ac114820881eb500474740df9eda00cc83f40c9819239640198e8c819300ac0168f3c815b089445094391749028604085cb034a15745f3405f842e1034a2984c700b5015625493ec809b004c75640398d7a4622005c3ad1e0d00160028045003a006400a82e306d21362002c039000a002c0508b48807300140508045195600e4026805f00aa51fc5bd83bd09f2496c17b8f0280bf013401e80a11956001401c800b008a411c02f90c90a4a051202fc2e5142608440cc40558016013400280a11956010402f80f8809b00e40508005195649bc0058521028900e6002800b01420114655807d007200f402a8041015a15b4a3f8b7b077a03fc01e875d009a42d405d8e94809b0b9435d804d1e1d02b6655800b007200f402a8041000a028402280ad0ada149416a8211019102b601e807d0ed6001c3ec88050f2e15b4a3f84f906fe2c9404282bd1566045c0c8818d06661aec159811105ca03d201cc0050142011405680df01ee00bc01c856d28fe0ef407f8e9481ef011406f80ad01ee15b407f947e81ef02b406f8045010a040c03e8005001602840fa856d28fe0fac1de853f046a043c1c785210a360c74093811f02460c0437c814d154e063419881c906660cfc0a580f70632036a087c44f08c649e206fc0050016028465580410d76015401c90d50a4649e202ac07d00aa1dac3fb8a9703d60882064c6bd03fd02b60568005001602842918525088902b6002800b014202b401c8b28815b02840058005008a32ac0568041010a01f43b587e5023a043c3b287a5000e1e5ca3f84f9057a1af408b80c901bd04761088c7b0bce037e860852121ad02b603e83390ed61fdc1218055057a07ac2f38fde80ab01f43b58805001a018c0fb8220800b01141718055015a0014655901880ab015406f821300160114655811d0659))) (q (ReplayFast.packedGroup 6 0x17602e80390026148c852405d8072003c004801300ba0ee491d405d801e00241dc8039001e0044009916100ba01848d4405d802600e48b0921f001e017402081310a42002400880130ada51fc8f2850f0a362f9c0918069023e48e202ecdd31bae148491f8033002201cc0d78c070eba001c41487850f424c046d480dd02720b5c17582dd090a126c244820904160ff4106825907fe017496b81ef018e2ffc1eb8ee3069e038c2bd8537103900e600780090772148401c80130a3100e60078009077200e429080130a2900e600780ad00120ee40098521007102b6056800f00220182056c00f00120ee405680af8a42004c35e852321a102b600785210012004c05683b9188d02b600781310a42002400880130772143c28d80ad008251fc2b68be7024601a435e920d023e4a42056c033002201cc0d78bb101ba36a43ae8829090a126c24482d705d20b843c287a107fa082410592631c5a38ac09c83ff041a017412c83d717fe4b5c78480c70af614dc0718126813b0ce4275406b8ad218bc29087550a36030c1ef816f09421132034c6270a1a16440614047a0e60014842400f8a42003c0238cab00260fbc0348131034e00e40308db880d3004c6558047001e01ac034947f06ea0284287850c80d73dcc0308f6080d3011c65580410026003c034907300c24212034cda900d2473417491a8801f011c65580130a420df4007809d0082146c28785230a42004c1f780ad022636a406e82d7090a082ca4283fd03ae0e5420f806a815b004c1f7817d022636a416b92db04120584a42400f99560df402085230a42011c00983ef0226027400780710a36143c1be81af006636a43ae82d70f424b6c105813903ae32e40a3847b00d7079c0f283df0e21011e2908523002632ac0758047060201ac002918522c241cc8b782e700363fdc1ba8b59008209dc57f406ba28200748db4069800a46148c4907304c20802023c013195603ac1be804101da01a427a80470a36143c65583eb029a108407d847b07fa01ac08d8bcf044602cc056862706ce196406140ad84ae31e41d5835d0e0101a60098cab01d60df402080ed015a143c0f384f70aa2108407d847b07fa01a46418147065e12140658129041609644ef82cd025e064405788a516e20ba419c920c815f02bc64482fd17ad04a600983ef05ae0bfc1d582cd025e06440578113a19e1ae45b540ed950204fc0d981b524be498c19c82e9038103ae7d0801d1ec102be0018001035e05dc09d409f8a1e146c02c8d01136a105c094405989ea079420b81d8808f161c07640458376027a009c521008a01640098047015e01360268e75002a3fc2026c019009902be02285230361004e089804502b202bc09e804700b205ac21f801106fa01040758013050d04a623c94af02f60fa2075c16b087e01040d680138032004c75b82cb1d5102be022852302b20c0421f804700220a7c094837d05a22d6402080eb05ca0ba40578019229503ae07581c9000a33c20e4cf2100323d62075c1af1616072400282cb01d507260e48019058245220e4cfed057e403a0acc0450a460aec023801103620dc409e837d00b210fc020817d04b205ac0d781590d7a3aec00c8e8282b3000c000801500263ff47fc8a331ff50116023804502b22b840ac804515da011a0d6c1ad045e0b2c80e41ada01a05248014159808e011435e80ec8217042c00e801b1fa103b6076801d00364002085d06f00323f62076d177003240f204fc4d5229d011608580c9008e10fc04f812b02b2148c022801d22d644ec8b3906d092a03b40c5c375008101168ae804523490566023809f0256042c1d180c907d6004421f85230a1e146c0a6842107fa12142728adf00d6320c0a38223035a062c065804082573d7400e8f8e81970004095801d22ce41b4065914c8257428491291e1019706bc12f8139174605ca04fc10b074603241f58047002210fc04f85230a1e146c0a6842107fa139426f8adf00d6320c0a38223035a062c02080cb0256007468f40cb87fa12141f780cb02b21af423a4159896605e40ac40cb803a13a400e83fd090a000c00081af02721e8c9ab80cb04b2082c17f88511a8a0ce458e83cf1635062ea3f856d03c6046c0c541ad83aa2e441d583c4813f042c06480470a46027c0d680051a3d027e023843f06ea01040e4801d008a467404f9081237612540aa41c98392356483d822f20d507260e482cb232e08bc8ab41c9a28e44e40a4c49502f1042e02381c902160c5c0a4410b8216072602381c90292005c66d41c9802e334209fc13f19dd06f626894428377007400d8fee836706cc00e80171d5906d67678015229d06ce8ae80151dbd04ce9a18132836310740238011087e0ff4287829f0a3601a42728129098506b67ac801d1edd05ae0b58e53003239320b5c01500263c7a0a4d229002e3bb2099d44d227904a620e850f07fa05ac45b41138a462292075c0eb1ff9011e023800502263d7435e85211ed1044e0238133000a14842918113029200140948521033b0014648412980ee00d417285e717e204a4955820d04b61f940a39155229e2ff443c8eaa8227011c291800502260526274906c8227011c002843f0226052402041138796148c089414989f60a148b541338576011c002852102920a9c03b8047006a148c0028133008e) (q (ReplayFast.packedGroup 6 0x9c4042838f013204c402b4177806202ea0b7c16f1a0a1aec6bc40ffa8fe15b40e3851f0a2603fc1b4888a82e301548af416f9a0a004c94b40eb880e00c4075416b8ed62b320b4c07d06d9058e00e824d0296117c627863e82c3091c129825505e631920acc07d141202fa0a8c62b0e720e6c595414b95fa21141f64147867e078c179881e827f099c04281c7281630740f1814b0346061a09ec45f01d104c61388130827718ac20894b682733b2c0594131838e353a097c33f04ce18e40a541278ede2fca091c07926122a5a078c0310ed5021e0438c6e804300840bf8c73044e4d1444085471895035e54780f101ad026664e8271010a2a3c0be82a31b11021e04384b504e2026461041139dda29cc914410f9c062a541058865151e0a8c06d4109880a101c78140998132036a080c00f19ad03de02a800f19b1038e20283f681c3142c07192fc818f09642e8405580aa459c02a81a8815f20cc5394055994a02bc08980f707de042421f827d00fa12340638a7b04be015408780e104ee0dfc09386d102022b841ba804116b22c0a080c25f091a04040918bc5043e13fc194833508ba16742aa412786022ed40d5913b032a45aa070c1090226031c0578a7b01ee0154087825f00fa123421f8127150204bc5708375008206bc0b98af50f0a0f3c070412f887e048c094ce2f0081043e21f906d021e048c020412781ee03b202ac25f22ba040410f88bd06520ccc417872b0e2a51d402a41138a4a031c08480af0262044c21f84e7021e010464881238672087a08fc03706fd043e12f803700fa12340b3821f25da0a5495a832906ee1174087411380fa12348ae8f5f006e097c10f92ed052a4ad41948377067215d4087c82f0eb62b0a080c43f0aa215b408081ca815f0424063810f075a02bc03e811e821f0eb408781130211047e1bf811b85c606f2089c07d1502149408986bd023a3aea089c48d1d5a00c41b040c38c4e13dc06185911421043e0638a8a821b00c45b94109995633a2081c407068a13da075c34528fd038641f9476814f00dc05340cb806e2b1a063c0c701c24534655810300c203ac07083ef22c21234065913b007a097420c91691fe20b4407683ad04fa09dc5d9810d1562165c3628bca819745a4065803b021241b2065d169011e458c8b0848d00c2010401183ad1eba097c084906d02e606bc0658b810bea4592084c5251a4d040e1d080ea81f713d429785b1031103ae07580e100fa3ab40188419009a0dfa075c09f01c32d2c0708cab0732010407580fb091a0eb435d907902f23d9a07dc07d015e1064020836901da1aec0b5814920f103de01b803b1e6d03b603e837e81d732ac5a340e3944e0c9c45440e18a4a32ca065d3570f0a20bc41f864e819311b42fa8629073e1d540b180090b9e05a2063c1a922cd02be018803b1d0d02b6145828c81530eb475840a789322a6204fccab22c101ae01383c080d3121407084c480cf00540158c3716310156313917280930bd4033814a801f148c290800f00aa0122030c07d00f20caa02ac00f018a00146594049833a323a01cc07d18ce0caa007c00f027a01540248d7c801f003c030803909720e94147403980c200e42878055009247ac91d922500fa03dc927806921563ba400780a90aa640b402c916680930154024406982a20f72030c00f0ffe018402a8d7c80c3015400787ff009100e6287800f096200e428d82d880b31404219405580b2003c030850f00aa040c1aa40618cd601640538061013e444c8b5850f28fe15b4035923f2452325c034924c813f0d54287947f0ada19ac034820f0cd601ac05640618cd60164030806b001e0a9c2878225008202142b6947f015203dc2c98591031a030c0f185e9045232d2030c059014e1af40308d9328fe143c2b6866b064a027c034c37500d1027e007866b00d6027c8c492910d3209345378170813f1aec06340618cd601ac020405980c20164452823e80c311cc007405980b20aec1b880a700f2018404f80af248e49347768a4b22d502be03c86bb021e364c78d8a4b1965027e03c86bd0d7245a4775924b14964912030c00f083a0a6c19e4059813e059c335800f0a36032c053805900c2038c0644059814e027c065800f0a36059c3358059015e038e153817d110e09b4435874514ca038a053c0a713b1038e28d850f001e189c1e194b70e1e09d432c833d021202ca065c3ad001d032606486bb22d648fc64b924c81934a5c063d199192e4a92057c6bd015b1ae48b4923d192e492a053c6bd08cd027e171800e80c30c9491440598d7a0c5a009c6bd1aed003e00782a900b2004c13d4059801e0aa402c80130a420176298923e80b3003c15480590732003a02cc059001e004c09e86bd2475016633586d1001e0174007852300821b44009850f03da016468093ed090a318c45290a480b3143c02c405d8022027a01cc4a1284d003e009800f014e00e4290923f014e35da01cc00f014e004c01c85210a2900e601c800f014e02ba01cc03900ba0024098856d28fe146c5f381230b26284202ec37d0073004c00780a700720104053916f014e14848c482e91b52006c54080c91fed00e600780a70082003c00980390a4236a405382e90a6100e6053801d002a02dc0648ef0801f003c004803900ba004c1dc8f9280bb017400780090771) (ReplayFast.packedGroup 6 0x4b5a04dc07320b24134740848f22b22a84101406da4ca456477a40599f760dfc7e540258102068401280e0806703f450680de805700cc015800f22bd00ce01580ab001e3e4403a8033243a007402c8cab24560a9c1f1922e80b300ac0078033243a00740558f9100ea32ac915806d245e026c91980591c5e441c050819e81630ec414c8727029d02862bc8525090a037485140598406487400e8f911dc21ae491a85790e72183c2428ad1072e428c204805904b2409452d8375220d026e007802b01563e44019921d195648ac00e9231181209f412f9233013638bc8838d71214614940cf409ba45a3b8421b80d104362d945dd829704f208ea036c01d00ea0f8a024c569070100ce015800f1f2202ac019804900da0dc4917406da456023c77080150be63424101923104be0f1c1564033801e00ac01980d7245d00ce007802b009248ac91680ab1f2201d4318824d024a48c410192330d7248d429290a30a3a14440198ab7204a0fac0e280291086026c0a64049801e00ac0558f91009203249174049849a12ec812923325961f5495e80b5018648c2015c00f19ae003c183802b1956003c0558d6100da01047178cab0156003c0158d6100da010415380a1009233f2050c019002a02c2036c33900da023c5d282590d760574962925706461fdc00e826b218901b605b82a719f9012635e80d8805732ac00780ab005601b4717806d00ea0e64050888906ea51fc6b4884f107201241b184bf0d7215e478040db824e076a036c04100da028435d862b24ae080c00e815d0af21ce41df848515a20e5c3479441218902862fb820280db01b41b986bb24fa1af45f992850fe20e349808ab3208901b605b837319f900ae655800f015600ac71780ab001e32ac06d804102ba1aec940852502924312015c06d0056028402040b186ea39e2050c37528fe2844050852502b901b6058802b805601b206dccab001e358206cc24d00ea02fc6328c3704d63c0417c8e9081af17d45e940c3840615a40ad8754816f01d435d8bf31dfe30dc3fb40b388da2db2015c02b002a02740af40ab852602160078c9e80933bfc1b19278808b055c17880488073003c6ae400b8016015c682803923ca02ac8f5848d00aa149484783ad05c60da47669013010a1e0c8f482a723cd00e61718057007202ac02a83690089010e00c837e8073015c055800b1a0a015429290a5075a0b8c1b4804d1dc6487c02180eb0071021600591eb23c212341d6845f01a63b32022c07d00ae149400583ad01662a0c022922501763ba2022ca8306fd010e01d833a8017015c05580551a0a010c020800b016e0b8c03d8085007602ac1b4804506fe47dc1d680bb1db102de682800b168902162928b2680170b8c02b8d050086010403080ab00aa002c042803b06d202cc504800d0d761f6412c820706fe083456b90588167007400c801509b10216005852501560da408586bb2176437c6af83ad1d31002e2928d05025a00ec1b480b714121aec3ae87d90fee1dfc5f98085054e4a248268a410015021605b9049001a2fe456b404380ae02ac02a804305c60e3c008947f0a2215b429280ab164e00ec04280b30c4e0dc4580850d075a1c94061870d10561b8c1a340b3810a02ac292947f09f20e3c0088b2700760da41d680c3105602cc8fa80eb1dad030e95a83f71db2101c8fb40b38f2e208444f90151d9e0af48c640859a0a2d12021c2e3071e004402b851d0a2202142b6947f0a4a02ac02a8d05001e010c0618631054e189c5e983710a1a20e41d683c30e4a299c0d285c50e1a043c37180cf041202cc106824703de1aec3e987d900a24b0450482511a1601f477840c380760e3c008947f09f202ac1b483ad018601f40ac875d25824ad48298f13057a0412061cd05071e0044a3f84f90ada035c061903501d639ea06bd25d01d63c12061c2bd010a380c1268ab30fb21e748c681171de206443db818d025e0422021c38f0022015c28e8511010a15b4a3f852501560154682800f00860a9c1b8850d10720eb41e18a67034a171408780cf0166058435d807d219d010e29280ab1a0a010c7f18fe11fba12340a583691fb1010e1c7801128fe13e429280ab057a0da4061807d075a010c86c80991d2d010e03e824d00864b4c0188e8e81870af4682838f002251fc27c90cb216609343db80eb07fe045474940ab84e23274315820308121ce409d8b2b0f2a14441cb4097849a048a02bc097001e015c2c04097875a015c265805702de025c1388bdf0c56080c06c8c9106d202ac061817d00fe050c06b40c38bf20a9c0c2805081573274106827100fa058c05f80f11dbd025e0b7807d00ae01541b4811b01b6025c15382e301861544086848d015603ec41f86b92582044a086cee902ee489207dc00f015620fc9608eeb00622c241fa40db823605bc03e82e301b63ba4912902d0062066206dc16f091a01f40a580991dbd025e9248ee71abe488a02bc00f02ba0eb404b86bb0d7a32cc90d816f087e015c020807b01b2080c64e820d04e22aa419c82c900a217e411d807f0546036c24291591e35025e0b783ad00aa1aec35e843f012e010403d92a701323c6a04bc00f28fe0e3c07f809681b30da408d4057801e51fc1c78057027e025a04cc48d002a043204bc53f010a14bc07d85b10b5a025c06c4057993a)))) (q (q (ReplayFast.packedGroup 6 0x1014921804f246d018e0248013244a00ac024801300c64412024c04d004a00ac01b80130006012403b8c5680931aec318802b006e008c930805d17a50096012802b006e004c00181e90046012462b9238809f097c09084ea809300dc3b688470092013c0b591e4809747ac24f91e68093478403a824d191a024201fc07500e643da012c00300561aec012804b0092008c01b805d040600fa02ec05100b31014522403f806e00fc5b9404b804a1aec001802b0092008c01b876d108e013c6468acd2415012601286bb0056012403a80730112440a024c03708f9009635d801324ce00ac0018013009a008c35d8c8d0fee38bc0208bf323f1008e03981288027035c01580030092004c0118f931c5e3e5c7a9804b00f63cf401d876b017e3df2011c049002600ac0018023076e3d4c7be8025009714940c140259e7a00ec04d4013802638bc001401380260dcc01580030026009401b804907de03245fd829d28f9004e024802b009a01040258073191a1fdc320923923ca004c212805d04b20542025c02b009a0124001808f07de2fec320804a809b07a4001404ba46e48e491d80ef23c90126015804900960dcc35d816d1f8e030c2928fbb1f1605647a4404b8092000c0258e2f087e00ac020807b0d7605b47e58525140e0dfa025c0490006008c35d80d700960edc7dd404b80921aec7dd86bb1f163d5c7e384bb0f8e2b4a024c02b0c8201241b98049000600ac0618129157a1fdc35d82732415012601580030092032435d8129006e012a024c0031c5e00ac01b86bb00920104025d20b013a4a4a024c6bb006e01240508386809300dc0319219012e4a82012c07100e606dc02040038092000c02581b3004a0132025c0490006012c1ba84d08097000c0248015003200945cd4049805601640258e59000601240758f8e8093000c024805900963964a3f8b7b1efa13e479187c700fa3e6c0828f3d0d7214947ce404980b2012c0248f92809700ac320804b00b2000c01580891dc603ac90f404b80561904001802b00b202245bd923d1dc6479481382c704c648dc2ab82a72476012c91c405980ce0124001802b0a7a1aec02c406d906e16440e140599f1601f4733803102da03ac2b6947f00b23e9c28380c080cf00ac320802b006e012403680750d763c1c03380bb049a49841b8928e80db2d14024c0890007000c02480151cb206cc026802b0976137477140498092000c0368e9d1ea601d401580370eda20a4020808d01a24412046cf530056010406180c9221e012c886406d8092000c0158cab00da01e47c98e5900623e6c0fa876d10521ae47ce85251e7a0234a2e8f8f1a1e05a408e8f971f2a0ea47cc408d80f21d8495e800726023e6c6618cc706fe3e6405383731f2d01b66558049000600ac0368079153a2af404680af091e4564419809914e60abc9104099891e1fdc423824d009610941218afd01320964199922701ca0bea057c08d006e01e405d921e811b00dc03c813680db32ac0248079000600ac54e8abd108e02bc036808d016a02e49248557016d02e62fa94af04060ffc066923a816f48e46bf9240816b1fdc3ec824d1a1a109412186b92596096419980b5248e48dc0729242816b155c684902c815f00dc7718a690aa2210c2a48371142a3b9a04dc09b061e3e5a04dca1509761f1a048c7d90fee07bc5fc84248097093405a80b901361fc40258090814f01e41268a15048609040f78311058a0cdc1418264813700dc24c825f032602d2024c00321ee000c7be80490056000c8f28ecd091e026c8f08a9d015d026e001804900563b348f2848f00e6456403691e70aae47aa04cc0af24490236039923d249e123c8ac8557248901b6015806380e6032a024c0031d9a00ac02491e100e647b42038a9d014e20a48f5834d09f2020c07484570c5e114435c84a3062647ba024c00300e618bc766802b0092030c8f540498932456441691e6801b0ccc6094003801a0054024800301a901260068015003208cc02084bb1cd9000e006802b00c6012400a801d150a005400c80030d7608647404003802a0064001855f091e059435d8bf31d021fdc2df884280c7005400c801d0d763bd425d8e8080930054679400d801a13c4006802b00c602f403080490d762e843b08fbb1cce21d495e8bf31f8e01b41538fc280db102c10d915916ae44a43024063801a00ac031804900da1aec5d08e6710520342036c07901aa00c435d87611f4e4af45f9830f1f8d018e00680bc809300c406a400d8056012402080730d76003401b8c5701763c1a006c063157a1fdc5f980370d7602740398099091e003493382a700d9003601b809d0d762af43fb8bf30132123c046855100e62014421809b057a003204cd29324c20dcc9474063806e2ec403186bb24163b6c24780ae80c71aec039920b23f23b6c24791592422155c04c92188093018c024802b016e00dc5c588290d763a9c068c34d09f21d5205bc389018600dc35d80a180ea1d8495e9135016a03243604063870e01260158063016e012403980370175012655e87f717e600dc35d809d0142030c024926681431aec0508d9c816f2af401b8073100a0034230854880c700ac01b807319e602ec0158af70d76018c061921880c701cc24c9159242217cc1d9400d80c6096400640a1861e4a82031c063040a) (q (ReplayFast.packedGroup 6 0x54018804280d7468c1268525211646c48d18acb00320074807838d2379010e09191b0803f003c8e2806b2292468c00f8079008605dc8de406b801e47148d1801f22923b2402191bd003a01e40f483ad19a6047c088401fa346007c6699149008646f400e808f2116023400780ed2389007e8a48043237a007487a808f21160234007856b238a040c00f8ec88087010c0358cd28087023c845800f238a02348a491a300fa1064021408d80760232047d1b10a4a0312046c00f2389022e02a913e8037006c1ad404f8ad214943aa830b05be14140cd804e80df01bc8cf4083810620e427b408389ee213c1ef4081800a3292039c00522d900d600e803480df00148a8406d806e2e2a009c013040501362b4800f0eaa14fc29785cb095d007e00f83b6809338bc2da40438086403a017c00f005d00d60088017015100be002803522bd001e03e802f0ed61db40ef80070fca21cc414917d0efa0ea4026917a806b00140248055002200f41e58c911956458403e83ad03663ab409e8361006a4592034c3ad292901260248067800a0042024c19d000a00248ae4035890a15e2004c005004618ac10185570e7217d4009851d0ada13d429285110092079400484ab09a600d406783f080c701548b64053807a1d743ef805280b720cc45e4053807a1d743bf840b042e456402d806900a5017e01e947880af319c1c3404f8c5e29742d782b8809b005c02f404b8e72134c34a85ad097d00a60028d090052142c4218219009600440268c9100931444024404d800a003c0b8404b8022003c35d8cb32302144402a804983ca12ac2238bf507cd011e030807b22a5011600b80ea8017002c000403f80ae000201ac5d701cd004653d800f19b232ac02a8011000200d465983730c56080c2928511002615442b681e515d2010408c914120e606bc063403580aa004464883730406012c04f4011994a003c008802380aa3362008c075001e00040108023007e44fc8b6917d04b600d4655917922be077c281837521d6337c2928010807f00040108023005633a40118a8b0372117c27f402b840615a40094023801e336401083af0c4a00dc39c85790a4a1444242839707f21a3c4178259257a008c04f802b19562e141728046805732ac8a0402395d2041c18a402199663242008c00f20e1000e5d08022800300ac00080031eba00fc6559161009a00445708a81197a0204020848f07d6008411588b322d208e40a686b90a3a45aa010c05504060f2c1f785f7004201148b4906d0d7206bc024916a809b00ac00080031eba32ac8b0848f00ee00fc01b804d22c60a9c0ef9164809b10141c5403f805600040018f5d007e45848ae8055040645a41b986b922d6012e10e8012807f0004001915d0056030c02a40038006000467840038006012c0158001195600fc5408055040600441158239054e22cc0f2804c807f01541538203007e01042b6804d802632ca01fc055054e080c01b807317621d9442387b9007e14940098551014a41cc0a99152807f00dc03985f9007e077c1829192807f4d948c340138e7201b427b40038056000402a8cab009600fc5408cb30006004c2b6826900c5000e015800100aa012c35d8003195600fc8c38cb30a4a2a042478add21e2012483c403f8c8200fa025c00300022cba01fc0372306454c012cb8b004720cc07140038056000402a862b0d7632cc1b983670e72030c8c38ae90aa2000a009c56d028e12da001c9b50385000601583ef0006004c00c8001004a04ac0118f22804b0004009801d026a1aec00080130032000c01583ef00463cc2000c013003200740088001000600ac012803f204638bc65e91050106478490f848f244e1ae491483eb0a4a42840d7804d244a01bc39c804b00931ce41f7802100910136247825f02e64d5c41792b4809708ac153804a807f00940098019000600ac1f78e2f03d2010401f848f09ba023c814902f0d7240c429283711fae404c815818101de09640a8902c807f008c813402580260074001802b009a009401f848f0d7a1aec7178041009e49b48fc8145067242ec0a481af02aa49a43b382590aa22e94031c2030c561ce42048b2b0c9620da027c019003a40ea025c8b3047207940e1404995562efa022c3eb0a2609bc0588044807f00740a04025809a004c00c80030056009424786bd0d7638bc02084dd20ba14947f28371007e407c0a8825902a900fe82e901f20b2149419c8adb1fc9009602680130032000c01586bb07de4134011ccbd10860e341a48563011614ba009c0230026000c01580251f1e00fc0f48f93009214947be842b1e7a3e5c1d48e2f1f2a1b847a94049804a008c015800300263e3c01f81e91f260fbc7cc8bfb1efa01f40a58f97054e3e5429284051e7a00ec049403f804a008c0c14025800638bc0118013005604d4026804102da149435d80250c622f4c6268f4900760172012c6bb004a01ec7c580db1f8d00967c18fb91c1e3d0a011c0031c5e012401280030056012c1d48063007e008c01b804f18ae48da027c03700b100fe012804b009200ac01f804e80c7004c024802b00c6190490f406380560094025804900264414039804f806e18942b4820309ee14fc5b980f308ed012e0318049004a00ac00183ef03d2008c5fd8041054e00dc3ae87850eda211c419804b012a) (ReplayFast.packedGroup 5 0xc07a40078006006c011800f002244f4031914f22da43a41d483ad00fe01e48b88eaf0236014a001c003004600446828041008e006c0078009000e45e41718055007a01a41d480592305001e008800f004e001c037402780220b8c02a83a9007a008c0088d050082011c0348b7300b212148aa857900e2463a004c003004600446828041008e006c0078081011644fc1d683a9037e01648a140038006001400d8d028007006c1538023003a001465580410a4a00248d58009004e0174001919a8037008c00782a70002341401f85250016006c91990a300c248b48af823d05c6065c8124031875a3af2016c065000a0152014c0090016006e080801b0012000400782e31ad1006e0078029010a002400080390d76495c1d682e31dfe4114016803324f2003c68282a724e6006c93e40298012005e1b48000801332ac01880090d76003c002918080130024018800500221aec1d68eb8801300e40478031000a00ec652805500fa024400480170d763ffc0149174801301f41728e1f0d76002410b917504060d6c028409185ca4b82047ccd3000a2d1a01cc039000a2c8a01cc065007101b6036805a811300bc89d4083805e41fa02ec00f00b902061d6813280f700dc0ba40738d764692023c167008d01c635e802e80c30104030807b23f90026007800919650196005803080bb01748f14027804e41fa022c00f2145009e017908e80470a9c0078065004e008c6728031234a01141d08ebc80470224013800500ce0204011805501fe51fc29f856d004e0dd4041884f106e14ba011c07322f2001e01a83ad0046001c7584065811207d40138001007e002c007852528fe019485184f923c648b490e922b00fa028c11e4065801e00c40388bd3004e189c2f88659007e51fc2b684f90e261c3441b86e325b6051c1ba83c700461aec92b8eff00ca49e2038c02700e20dd4240803f28fe14442864071804e0dd401f947f0ada0a9c28880830a1a199441b85930271009e2fa8bd30166009c1b4806700e2334a013c027001e01bc02e838f00ce226a046c6b9238d013e064804e80ef023c088848f00ee00dc046408f822213746604071803e023c1b98070811f086400f8cdd0cd604442478077006e003c5b98019004502361e6801080e31aec8d7405780c2015a02fc05f1506469a035d00500164092004c00900cd017601791a680631aec00f40038076000a00fd149003e476c01886250c62468c6898373237a0074035800f238a0d9c02e851d0a2201c403e80ad19a501ae689800f238a00ec292908a8063344c00791c523ae007c8ed803121ea010e2b680128063468c126806b1d92))) (q (ReplayFast.packedGroup 4 0x2c0008017000600340158cd2801b0024000800d233a0014088800f00da46d2006c0170016000c00080050222003c315802b0026012c0218cd30082154464d852500ee15dc0069082801300040078ce5000e00740018001000a044401b8009234200948e74009800200140888007003a01ec0044007802200160038001000a340a005c0011a05001600380050041001e0038017000600aa003c369002e000c02183ad05c6046c2928001001e00a402f805700ba1dac3ec800b000e4782005c001000600bc04491ad200a2ad400f4001802e000c007803f0a4a00a400d8001010e09c470183690092015c005811b22be00cc022922f24563b8490e8cb1017d006e01f80170006010a00bc01700aa001400b8027003600b48cd91af234a007c1b48022804f005c02a801b005a000c00e8027235a46bc6558cd308be01ec246811101a600c200dc00b002f00e400d80ab0a4a00a4022800f006a005c90e4035801e48cc001922f22be000401a824d05c60f1c81281f30a02063c11e4039807e006a019c00f0a4a00a48f1401b80ba03dc35d801a804f001407b402380aa044412f86bb195604440018cd300b61dbc21291ac8037001400f40099956334a003c003000e47a48f2803b03bd001e014908e8007189c00185f506cd000e00380050036) (q (ReplayFast.packedGroup 2 0x117c0ed85250fb600a4041806b180e062a004c009000201ca006c0011b0d002600b85570011002e29280288013002c0018001000a005c004802b0406334c03b85f68013000400f8009000203e400580030002001403b8cd3009e0132005c0070016006400a80090002003c8da8ec12012007c1c6808c8017) (ReplayFast.packedGroup 1 0x2001403340018002340c0008003000e002c8d640078002007c6558cd3000a04440068075000e003c1268009003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40653 : (runProg 6 (evenMask 217) (s40653,get4 s40653 0) p40653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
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
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h57 h67 h70 h73 h82 h85 h89 h105 h107 h115 h122 h125
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s40653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R Z7213 u82 82),(R u1 Z3 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4730,(R Z7655 u85 85),(R (R Z962 u17 17) u51 51)⟩,⟨Z1819,Z5706,Z1819,Z1819⟩,⟨Z2648,(R Z6558 u122 122),Z2648,Z2648⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3823,Z7322,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1203 32),Z5059,(R Z7791 u122 122),(R u32 Z1203 32)⟩,⟨(R u70 Z1970 70),(R Z5974 u82 82),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2822,(R Z6761 u122 122),Z2822,Z2822⟩⟩,⟨⟨Z404,Z4094,(R Z7430 u85 85),Z404⟩,⟨(R Z1410 u89 89),Z5224,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2156,Z6198,Z2156,Z2156⟩,⟨(R u125 Z3133 125),Z6854,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z652,Z4402,(R (R Z7536 u82 82) u122 122),Z652⟩,⟨(R u32 Z1581 32),Z5416,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R (R Z6392 u82 82) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,(R Z7109 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R Z7236 u85 85),(R u65 Z63 65)⟩,⟨Z1015,Z4816,(R Z7691 u89 89),Z1015⟩,⟨Z1851,Z5759,Z1851,Z1851⟩,⟨(R Z2678 u115 115),Z6612,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u70 Z290 70),Z3861,(R Z7343 u89 89),(R u70 Z290 70)⟩,⟨(R u96 Z1242 96),Z5083,(R Z7843 u122 122),(R u96 Z1242 96)⟩,⟨Z2004,Z6014,Z2004,Z2004⟩,⟨Z2866,Z6784,Z2866,Z2866⟩⟩,⟨⟨Z501,Z4174,Z7456,Z501⟩,⟨(R u96 Z1445 96),Z5261,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u107 (R u105 Z2229 105) 107),(R Z6249 u89 89),(R u107 (R u105 Z2229 105) 107),(R u107 (R u105 Z2229 105) 107)⟩,⟨(R Z3182 u61 61),Z7040,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R u70 Z702 70),Z4470,(R Z7573 u85 85),(R u70 Z702 70)⟩,⟨(R u32 Z1631 32),Z5484,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),(R Z6440 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,Z7129,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7259,Z141⟩,⟨(R (R Z1065 u17 17) u53 53),Z4916,(R Z7718 u89 89),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1873,Z5814,Z1873,Z1873⟩,⟨Z2763,Z6684,Z2763,Z2763⟩⟩,⟨⟨Z314,Z3883,Z7364,Z314⟩,⟨Z1317,Z5133,Z1317,Z1317⟩,⟨Z2026,(R Z6124 u85 85),Z2026,Z2026⟩,⟨(R u57 Z2947 57),Z6809,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z548 107),Z4246,(R Z7493 u82 82),(R u107 Z548 107)⟩,⟨(R u125 Z1508 125),Z5303,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6306 u89 89),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R u125 Z3252 125),Z7059,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z747,Z4542,Z7599,Z747⟩,⟨(R u96 Z1654 96),Z5555,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),(R Z6478 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3455,Z7159,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z185,Z3758,Z7298,Z185⟩,⟨Z1167,Z4989,(R Z7745 u122 122),Z1167⟩,⟨(R Z1948 u6 6),Z5872,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2782,Z6742,Z2782,Z2782⟩⟩,⟨⟨Z353,Z4030,Z7393,Z353⟩,⟨Z1372,Z5164,Z1372,Z1372⟩,⟨(R u112 Z2061 112),(R Z6160 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u107 Z3035 107),(R Z6830 u89 89),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z614,Z4314,(R (R Z7514 u82 82) u89 89),Z614⟩,⟨(R u96 Z1549 96),Z5362,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2332 105),(R Z6352 u82 82),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3321,(R Z7087 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4634,(R (R Z7633 u85 85) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1755,Z5624,Z1755,Z1755⟩,⟨(R u112 Z2483 112),(R Z6516 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3501,Z7183,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7218,(R u65 Z20 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4757,(R Z7663 u85 85),(R (R Z986 u67 67) u115 115)⟩,⟨Z1824,Z5721,Z1824,Z1824⟩,⟨Z2665,Z6570,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z238 65),Z3828,Z7328,(R u65 Z238 65)⟩,⟨(R u32 Z1212 32),Z5064,(R Z7805 u122 122),(R u32 Z1212 32)⟩,⟨Z1987,(R Z5982 u85 85),Z1987,Z1987⟩,⟨Z2829,Z6766,Z2829,Z2829⟩⟩,⟨⟨Z472,Z4118,(R Z7436 u89 89),Z472⟩,⟨(R u32 Z1414 32),Z5233,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2169 105),Z6210,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u125 Z3147 125),Z6861,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R Z666 u73 73),Z4418,(R Z7544 u82 82),(R Z666 u73 73)⟩,⟨(R u96 Z1601 96),Z5429,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R Z6408 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3388,(R Z7114 u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7242 u89 89),(R u65 Z70 65)⟩,⟨Z1024,Z4849,(R Z7695 u89 89),Z1024⟩,⟨Z1858,Z5779,Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R Z6620 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z294 70),Z3866,(R Z7348 u89 89),(R u70 Z294 70)⟩,⟨Z1250,Z5097,Z1250,Z1250⟩,⟨Z2010,(R Z6020 u122 122),Z2010,Z2010⟩,⟨Z2872,(R Z6793 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R Z506 u73 73),Z4194,(R Z7465 u122 122),(R Z506 u73 73)⟩,⟨(R u96 Z1452 96),Z5266,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u107 Z2233 107),Z6256,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3210 u122 122),Z7045,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R u70 Z715 70),Z4486,(R Z7580 u89 89),(R u70 Z715 70)⟩,⟨(R u32 Z1642 32),Z5504,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),Z6444,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3430,Z7135,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z159,Z3671,Z7267,Z159⟩,⟨Z1096,Z4927,(R Z7723 u89 89),Z1096⟩,⟨(R (R Z1897 u33 33) u53 53),Z5832,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2770,(R Z6702 u122 122),Z2770,Z2770⟩⟩,⟨⟨Z323,Z3974,Z7371,Z323⟩,⟨Z1330,Z5140,Z1330,Z1330⟩,⟨Z2030,Z6130,Z2030,Z2030⟩,⟨Z2958,(R Z6815 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z567,Z4262,(R (R Z7498 u82 82) u122 122),Z567⟩,⟨(R u32 Z1521 32),Z5308,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z6314,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7065 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z764,Z4562,Z7608,Z764⟩,⟨(R u96 Z1658 96),Z5563,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R Z6488 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3463,Z7165,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3762,(R Z7307 u82 82),(R Z189 u67 67)⟩,⟨Z1181,Z5014,(R Z7763 u122 122),Z1181⟩,⟨(R u70 Z1954 70),Z5887,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2786,Z6746,Z2786,Z2786⟩⟩,⟨⟨(R Z377 u6 6),Z4046,(R Z7401 u82 82),(R Z377 u6 6)⟩,⟨Z1376,Z5183,Z1376,Z1376⟩,⟨(R u112 Z2070 112),Z6172,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3055,(R Z6835 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z620,Z4334,(R (R (R Z7519 u82 82) u89 89) u122 122),Z620⟩,⟨(R u96 Z1559 96),Z5379,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 (R u105 Z2338 105) 125),(R Z6364 u82 82),(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3325,(R Z7093 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4658,(R (R Z7638 u85 85) u89 89),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u97 97),Z5647,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2507 113),(R (R Z6522 u89 89) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3510,(R Z7191 u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z7225,Z35⟩,⟨Z992,Z4773,(R (R Z7675 u85 85) u122 122),Z992⟩,⟨Z1840,Z5743,Z1840,Z1840⟩,⟨Z2670,Z6584,Z2670,Z2670⟩⟩,⟨⟨(R u70 Z281 70),Z3832,(R Z7333 u85 85),(R u70 Z281 70)⟩,⟨(R u32 Z1219 32),Z5069,Z7810,(R u32 Z1219 32)⟩,⟨Z1991,Z5994,Z1991,Z1991⟩,⟨(R Z2836 u115 115),Z6770,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z480 u9 9),Z4138,(R (R Z7441 u89 89) u122 122),(R Z480 u9 9)⟩,⟨(R u32 Z1424 32),Z5240,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 (R u105 Z2218 105) 107),(R Z6222 u122 122),(R u107 (R u105 Z2218 105) 107),(R u107 (R u105 Z2218 105) 107)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z6872,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z671,Z4434,(R (R Z7558 u82 82) u122 122),Z671⟩,⟨(R u96 Z1605 96),Z5455,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z6418,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,(R Z7119 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z7246 u89 89),(R u1 Z92 1)⟩,⟨(R Z1036 u82 82),Z4865,(R Z7701 u89 89),(R Z1036 u82 82)⟩,⟨Z1864,Z5788,Z1864,Z1864⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨(R u70 Z298 70),Z3875,Z7353,(R u70 Z298 70)⟩,⟨(R u57 Z1267 57),Z5107,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2016,Z6104,Z2016,Z2016⟩,⟨Z2885,(R Z6797 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z512,Z4210,Z7479,Z512⟩,⟨Z1463,Z5274,Z1463,Z1463⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨(R Z3233 u61 61),(R Z7050 u122 122),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z736,Z4506,(R (R Z7585 u89 89) u122 122),Z736⟩,⟨(R u96 Z1646 96),Z5511,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z6456 u85 85),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3436,Z7141,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z163,Z3680,(R Z7280 u122 122),Z163⟩,⟨(R Z1121 u6 6),Z4939,(R Z7728 u89 89),(R Z1121 u6 6)⟩,⟨(R Z1920 u97 97),Z5849,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2774,Z6733,Z2774,Z2774⟩⟩,⟨⟨Z335,Z3994,Z7375,Z335⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z5145,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2039 48),Z6138,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R Z6820 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z588,Z4278,(R (R Z7503 u82 82) u85 85),Z588⟩,⟨(R u32 Z1531 32),Z5323,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7070 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z773,Z4586,Z7619,Z773⟩,⟨Z1730,Z5582,Z1730,Z1730⟩,⟨(R u112 Z2475 112),(R Z6500 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3488,(R Z7174 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3794,(R Z7311 u82 82),Z194⟩,⟨Z1193,Z5027,Z7771,Z1193⟩,⟨Z1958,(R Z5943 u122 122),Z1958,Z1958⟩,⟨Z2797,Z6751,Z2797,Z2797⟩⟩,⟨⟨(R u70 Z382 70),Z4062,(R (R Z7408 u82 82) u122 122),(R u70 Z382 70)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨(R u112 Z2076 112),Z6182,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3078,Z6840,Z3078,Z3078⟩⟩,⟨⟨Z628,Z4358,(R Z7525 u82 82),Z628⟩,⟨(R u32 Z1573 32),Z5393,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R Z6372 u82 82),Z2348,Z2348⟩,⟨Z3331,Z7098,Z3331,Z3331⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4694,(R Z7643 u85 85),(R (R Z907 u17 17) u50 50)⟩,⟨Z1772,Z5668,Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R Z6528 u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3517,(R (R Z7204 u82 82) u89 89),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7230 u85 85),(R u1 Z43 1)⟩,⟨Z1001,Z4789,(R (R Z7682 u85 85) u122 122),Z1001⟩,⟨Z1846,Z5749,Z1846,Z1846⟩,⟨Z2674,(R Z6592 u122 122),Z2674,Z2674⟩⟩,⟨⟨(R u70 Z286 70),Z3854,(R Z7338 u85 85),(R u70 Z286 70)⟩,⟨(R u96 Z1235 96),Z5075,(R Z7834 u122 122),(R u96 Z1235 96)⟩,⟨Z1996,Z6005,Z1996,Z1996⟩,⟨Z2841,(R Z6776 u122 122),Z2841,Z2841⟩⟩,⟨⟨Z497,Z4154,Z7448,Z497⟩,⟨(R u32 Z1431 32),Z5257,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u107 Z2225 107),(R Z6240 u82 82),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3175,(R Z6878 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R Z693 u6 6),Z4454,(R (R Z7564 u82 82) u122 122),(R Z693 u6 6)⟩,⟨Z1624,Z5473,Z1624,Z1624⟩,⟨Z2401,Z6432,Z2401,Z2401⟩,⟨Z3413,(R Z7124 u89 89),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3658,Z7253,(R u1 Z102 1)⟩,⟨Z1040,Z4903,(R Z7707 u89 89),Z1040⟩,⟨Z1868,Z5801,Z1868,Z1868⟩,⟨Z2754,Z6668,Z2754,Z2754⟩⟩,⟨⟨Z305,Z3879,Z7358,Z305⟩,⟨Z1312,Z5118,Z1312,Z1312⟩,⟨Z2022,(R Z6114 u82 82),Z2022,Z2022⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z6803 u82 82) u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R (R Z534 u9 9) u43 43),Z4226,(R (R Z7489 u82 82) u85 85),(R (R Z534 u9 9) u43 43)⟩,⟨Z1483,Z5287,Z1483,Z1483⟩,⟨(R u48 Z2259 48),Z6288,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 Z3248 125),Z7055,(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z740,Z4522,Z7591,Z740⟩,⟨(R u96 Z1650 96),Z5537,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),(R Z6464 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3446,Z7147,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z180,Z3733,(R Z7287 u122 122),Z180⟩,⟨Z1148,Z4948,Z7739,Z1148⟩,⟨Z1925,Z5868,Z1925,Z1925⟩,⟨Z2778,(R Z6737 u89 89),Z2778,Z2778⟩⟩,⟨⟨(R Z348 u67 67),Z4010,Z7388,(R Z348 u67 67)⟩,⟨Z1362,Z5158,Z1362,Z1362⟩,⟨(R u48 Z2047 48),Z6152,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3012 57),(R Z6825 u85 85),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z594,Z4298,(R (R (R Z7509 u82 82) u85 85) u122 122),Z594⟩,⟨(R u32 Z1535 32),Z5345,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2326 105),(R Z6338 u122 122),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3317,(R Z7082 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4614,Z7625,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5597,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6504 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3495,Z7178,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3813,(R (R Z7317 u82 82) u122 122),(R u1 Z211 1)⟩,⟨(R Z1198 u85 85),Z5053,(R Z7784 u122 122),(R Z1198 u85 85)⟩,⟨(R u70 Z1963 70),Z5964,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R Z2811 u53 53),Z6755,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨(R u70 Z391 70),Z4078,(R Z7424 u85 85),(R u70 Z391 70)⟩,⟨Z1406,Z5211,Z1406,Z1406⟩,⟨Z2136,(R Z6190 u89 89),Z2136,Z2136⟩,⟨(R Z3099 u122 122),Z6848,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z644 u9 9),Z4382,(R Z7531 u82 82),(R Z644 u9 9)⟩,⟨(R u32 Z1577 32),Z5412,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R Z6384 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R Z7104 u122 122),Z3339,Z3339⟩⟩,⟨⟨Z953,Z4714,(R (R Z7649 u85 85) u122 122),Z953⟩,⟨(R (R (R Z1791 u33 33) u43 43) u51 51),Z5686,(R (R (R Z1791 u33 33) u43 43) u51 51),(R (R (R Z1791 u33 33) u43 43) u51 51)⟩,⟨Z2628,Z6540,Z2628,Z2628⟩,⟨Z3525,(R Z7209 u82 82),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R Z7215 u85 85),(R u1 Z4 1)⟩,⟨Z967,Z4741,(R (R Z7657 u85 85) u122 122),Z967⟩,⟨Z1820,Z5707,Z1820,Z1820⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6560 u122 122),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3824,Z7323,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1206 32),Z5060,Z7792,(R u32 Z1206 32)⟩,⟨Z1971,(R Z5976 u82 82),Z1971,Z1971⟩,⟨Z2823,Z6762,Z2823,Z2823⟩⟩,⟨⟨Z459,Z4106,(R (R Z7431 u85 85) u122 122),Z459⟩,⟨Z1411,Z5227,Z1411,Z1411⟩,⟨Z2162,Z6200,Z2162,Z2162⟩,⟨(R u125 Z3134 125),Z6857,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z654,Z4406,(R Z7540 u82 82),Z654⟩,⟨(R u32 Z1582 32),Z5417,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R Z6396 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,(R Z7110 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7238 u89 89),(R u65 Z65 65)⟩,⟨Z1021,Z4831,(R Z7692 u89 89),Z1021⟩,⟨Z1854,Z5760,Z1854,Z1854⟩,⟨(R Z2679 u115 115),Z6614,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u70 Z291 70),Z3862,(R Z7344 u89 89),(R u70 Z291 70)⟩,⟨(R u96 Z1244 96),Z5084,Z7844,(R u96 Z1244 96)⟩,⟨Z2006,Z6015,Z2006,Z2006⟩,⟨Z2867,Z6787,Z2867,Z2867⟩⟩,⟨⟨Z503,Z4178,Z7457,Z503⟩,⟨(R u96 Z1446 96),Z5263,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u107 (R u105 Z2230 105) 107),(R Z6250 u89 89),(R u107 (R u105 Z2230 105) 107),(R u107 (R u105 Z2230 105) 107)⟩,⟨Z3184,(R Z7042 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u70 Z705 70),Z4474,(R (R Z7575 u85 85) u122 122),(R u70 Z705 70)⟩,⟨(R u32 Z1632 32),Z5486,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z6441,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3425,Z7131,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z146,Z3666,Z7261,Z146⟩,⟨(R (R Z1067 u17 17) u53 53),Z4919,(R Z7719 u89 89),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1893 u33 33),Z5815,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2764,(R Z6690 u122 122),Z2764,Z2764⟩⟩,⟨⟨Z319,Z3884,Z7366,Z319⟩,⟨Z1324,Z5137,Z1324,Z1324⟩,⟨Z2027,(R Z6125 u89 89),Z2027,Z2027⟩,⟨(R u57 Z2950 57),Z6812,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u107 Z557 107),Z4250,(R Z7495 u82 82),(R u107 Z557 107)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5304,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6307 u89 89),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3254,Z7060,Z3254,Z3254⟩⟩,⟨⟨Z748,Z4546,Z7601,Z748⟩,⟨(R u96 Z1655 96),Z5559,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),(R Z6480 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3456,(R Z7160 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z186,Z3759,Z7301,Z186⟩,⟨Z1172,Z5001,Z7746,Z1172⟩,⟨(R Z1950 u6 6),Z5875,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2783,Z6743,Z2783,Z2783⟩⟩,⟨⟨Z359,Z4034,(R Z7395 u122 122),Z359⟩,⟨Z1373,Z5167,Z1373,Z1373⟩,⟨(R u112 Z2064 112),Z6162,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u107 Z3044 107),(R Z6831 u89 89),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z616,Z4318,(R (R Z7516 u82 82) u89 89),Z616⟩,⟨(R u96 Z1556 96),Z5368,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u125 (R u105 Z2333 105) 125),(R (R Z6354 u82 82) u85 85),(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3322,(R Z7089 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4638,(R (R Z7634 u85 85) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1756,Z5625,Z1756,Z1756⟩,⟨(R u112 Z2484 112),(R Z6517 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3503,Z7184,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7221,(R u65 Z22 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z4758,(R (R Z7664 u85 85) u122 122),(R (R Z988 u67 67) u115 115)⟩,⟨Z1828,Z5723,Z1828,Z1828⟩,⟨Z2666,Z6572,Z2666,Z2666⟩⟩,⟨⟨(R u70 Z275 70),Z3829,(R Z7329 u122 122),(R u70 Z275 70)⟩,⟨(R u32 Z1215 32),Z5065,Z7806,(R u32 Z1215 32)⟩,⟨Z1988,(R Z5986 u89 89),Z1988,Z1988⟩,⟨Z2833,(R Z6767 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z475,Z4122,(R Z7438 u89 89),Z475⟩,⟨(R u32 Z1418 32),Z5235,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2171 105),Z6212,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u125 Z3151 125),Z6869,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R Z667 u73 73),Z4422,(R Z7553 u82 82),(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z5430,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z6410,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R (R Z7115 u85 85) u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R Z7243 u89 89),(R u1 Z89 1)⟩,⟨Z1025,Z4854,(R Z7697 u89 89),Z1025⟩,⟨Z1859,Z5784,Z1859,Z1859⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6621,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R u70 Z295 70),Z3868,(R Z7349 u89 89),(R u70 Z295 70)⟩,⟨Z1255,Z5100,Z1255,Z1255⟩,⟨Z2013,Z6022,Z2013,Z2013⟩,⟨Z2876,(R (R Z6794 u82 82) u85 85),Z2876,Z2876⟩⟩,⟨⟨(R Z507 u73 73),Z4198,Z7474,(R Z507 u73 73)⟩,⟨(R u96 Z1456 96),Z5267,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u107 Z2234 107),Z6260,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3211,Z7047,Z3211,Z3211⟩⟩,⟨⟨Z720,Z4494,(R Z7582 u89 89),Z720⟩,⟨(R u96 Z1643 96),Z5505,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R (R Z6450 u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3432,Z7137,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3672,Z7268,Z160⟩,⟨Z1100,Z4929,(R (R Z7724 u89 89) u122 122),Z1100⟩,⟨Z1899,Z5833,Z1899,Z1899⟩,⟨Z2771,(R Z6704 u122 122),Z2771,Z2771⟩⟩,⟨⟨Z326,Z3982,Z7372,Z326⟩,⟨(R (R Z1354 u82 82) u89 89),Z5141,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2032 48),Z6132,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,Z6816,Z2959,Z2959⟩⟩,⟨⟨Z573,Z4266,(R Z7499 u82 82),Z573⟩,⟨(R u32 Z1522 32),Z5309,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6315,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7066,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z768,Z4574,(R Z7609 u122 122),Z768⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u112 Z2472 112),(R Z6494 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3464,(R Z7167 u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3763,(R (R Z7308 u82 82) u85 85),(R Z190 u67 67)⟩,⟨Z1184,Z5016,Z7764,Z1184⟩,⟨Z1955,Z5930,Z1955,Z1955⟩,⟨Z2787,Z6748,Z2787,Z2787⟩⟩,⟨⟨Z378,Z4050,(R Z7402 u82 82),Z378⟩,⟨Z1379,Z5184,Z1379,Z1379⟩,⟨(R u112 Z2071 112),Z6174,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3056,(R (R Z6836 u89 89) u122 122),Z3056,Z3056⟩⟩,⟨⟨Z621,Z4338,(R (R Z7520 u82 82) u89 89),Z621⟩,⟨(R u96 Z1560 96),Z5381,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2339 105),(R Z6366 u82 82),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3326,(R Z7095 u85 85),Z3326,Z3326⟩⟩,⟨⟨Z894,Z4662,(R (R Z7639 u85 85) u89 89),Z894⟩,⟨(R Z1762 u97 97),Z5649,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2510 113),(R (R Z6524 u89 89) u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3512,(R Z7199 u122 122),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7227 u85 85) u89 89),(R u1 Z37 1)⟩,⟨Z993,Z4774,(R Z7676 u85 85),Z993⟩,⟨Z1843,Z5744,Z1843,Z1843⟩,⟨Z2671,Z6586,Z2671,Z2671⟩⟩,⟨⟨(R u70 Z282 70),Z3835,(R Z7334 u85 85),(R u70 Z282 70)⟩,⟨(R u32 Z1221 32),Z5070,(R Z7812 u122 122),(R u32 Z1221 32)⟩,⟨Z1992,Z5996,Z1992,Z1992⟩,⟨(R Z2838 u115 115),Z6771,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z481 u9 9),Z4142,(R Z7442 u89 89),(R Z481 u9 9)⟩,⟨(R u32 Z1425 32),Z5242,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 (R u105 Z2219 105) 107),(R Z6224 u122 122),(R u107 (R u105 Z2219 105) 107),(R u107 (R u105 Z2219 105) 107)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z6874,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z677,Z4438,(R Z7559 u82 82),Z677⟩,⟨(R u96 Z1606 96),Z5459,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z6425,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,(R Z7120 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,Z7248,(R u1 Z99 1)⟩,⟨(R Z1037 u82 82),Z4867,(R (R Z7702 u89 89) u122 122),(R Z1037 u82 82)⟩,⟨Z1865,Z5792,Z1865,Z1865⟩,⟨Z2748,Z6660,Z2748,Z2748⟩⟩,⟨⟨(R u70 Z299 70),Z3876,Z7354,(R u70 Z299 70)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5110,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2017,Z6108,Z2017,Z2017⟩,⟨Z2890,(R Z6800 u82 82),Z2890,Z2890⟩⟩,⟨⟨Z517,Z4214,(R Z7480 u122 122),Z517⟩,⟨Z1466,Z5280,Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z6280,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3234 u61 61),Z7051,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z737,Z4510,(R Z7586 u89 89),Z737⟩,⟨(R u96 Z1647 96),Z5513,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),(R Z6458 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R Z7142 u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z164,Z3682,Z7283,Z164⟩,⟨(R u70 Z1137 70),Z4940,(R (R Z7730 u89 89) u122 122),(R u70 Z1137 70)⟩,⟨(R Z1922 u97 97),Z5852,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2775,(R Z6734 u82 82),Z2775,Z2775⟩⟩,⟨⟨Z336,Z3998,Z7384,Z336⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z5146,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2041 48),Z6140,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3000 57),(R Z6821 u85 85),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z590,Z4282,(R (R Z7504 u82 82) u85 85),Z590⟩,⟨(R u32 Z1532 32),Z5332,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z6333,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7071 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z774,Z4594,(R Z7620 u122 122),Z774⟩,⟨(R (R Z1733 u33 33) u50 50),Z5585,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z6501 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3489,Z7175,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3799,(R Z7312 u82 82),(R u1 Z205 1)⟩,⟨(R Z1195 u85 85),Z5028,(R Z7773 u122 122),(R Z1195 u85 85)⟩,⟨(R u70 Z1959 70),Z5946,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2807,(R Z6752 u85 85),Z2807,Z2807⟩⟩,⟨⟨(R u70 Z383 70),Z4066,(R Z7412 u89 89),(R u70 Z383 70)⟩,⟨Z1395,Z5192,Z1395,Z1395⟩,⟨Z2079,Z6184,Z2079,Z2079⟩,⟨Z3087,Z6842,Z3087,Z3087⟩⟩,⟨⟨Z633,Z4370,(R Z7526 u82 82),Z633⟩,⟨(R u32 Z1574 32),Z5394,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6377 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,Z7099,Z3333,Z3333⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4702,(R Z7644 u85 85),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1786 u33 33) u43 43) u51 51),Z5669,(R (R (R Z1786 u33 33) u43 43) u51 51),(R (R (R Z1786 u33 33) u43 43) u51 51)⟩,⟨(R u113 Z2551 113),Z6534,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3519,(R Z7205 u82 82),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7232 u85 85),(R u1 Z44 1)⟩,⟨Z1005,Z4795,(R (R Z7685 u85 85) u122 122),Z1005⟩,⟨Z1847,Z5752,Z1847,Z1847⟩,⟨(R Z2675 u115 115),Z6596,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u70 Z287 70),Z3858,(R Z7339 u85 85),(R u70 Z287 70)⟩,⟨(R u96 Z1236 96),Z5076,(R Z7837 u122 122),(R u96 Z1236 96)⟩,⟨Z1997,Z6006,Z1997,Z1997⟩,⟨Z2862,Z6777,Z2862,Z2862⟩⟩,⟨⟨Z498,Z4158,Z7449,Z498⟩,⟨(R u32 Z1432 32),Z5258,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u107 (R u105 Z2226 105) 107),Z6242,(R u107 (R u105 Z2226 105) 107),(R u107 (R u105 Z2226 105) 107)⟩,⟨Z3176,(R Z6881 u122 122),Z3176,Z3176⟩⟩,⟨⟨Z694,Z4458,(R (R Z7567 u85 85) u89 89),Z694⟩,⟨(R u32 Z1627 32),Z5478,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),Z6433,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3417,(R (R Z7125 u89 89) u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3660,(R Z7254 u122 122),(R u1 Z103 1)⟩,⟨(R Z1041 u82 82),Z4904,(R Z7708 u89 89),(R Z1041 u82 82)⟩,⟨Z1869,Z5811,Z1869,Z1869⟩,⟨(R (R Z2755 u50 50) u53 53),Z6676,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z308,Z3880,(R Z7359 u122 122),Z308⟩,⟨Z1314,Z5123,Z1314,Z1314⟩,⟨Z2023,(R Z6116 u82 82),Z2023,Z2023⟩,⟨(R u57 (R u49 Z2902 49) 57),(R Z6804 u82 82),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z4234,(R (R Z7490 u82 82) u89 89),(R (R Z536 u9 9) u43 43)⟩,⟨(R Z1489 u61 61),Z5288,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2260 48),(R Z6294 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 Z3249 125),(R Z7056 u85 85),(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z742,Z4526,Z7593,Z742⟩,⟨(R u96 Z1651 96),Z5543,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),(R Z6470 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3451,(R Z7149 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z181,Z3735,Z7288,Z181⟩,⟨Z1160,Z4971,Z7742,Z1160⟩,⟨Z1927,Z5869,Z1927,Z1927⟩,⟨Z2779,Z6738,Z2779,Z2779⟩⟩,⟨⟨(R Z349 u67 67),Z4014,(R Z7389 u122 122),(R Z349 u67 67)⟩,⟨Z1368,Z5160,Z1368,Z1368⟩,⟨(R u48 Z2048 48),Z6154,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3024 u43 43) u51 51),(R (R Z6826 u85 85) u122 122),(R (R Z3024 u43 43) u51 51),(R (R Z3024 u43 43) u51 51)⟩⟩,⟨⟨Z605,Z4302,(R (R Z7510 u82 82) u85 85),Z605⟩,⟨(R u96 Z1546 96),Z5353,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u125 (R u105 Z2327 105) 125),(R Z6340 u122 122),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3318,(R (R Z7083 u82 82) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4618,(R Z7627 u122 122),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R Z6510 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3496,Z7179,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3818,(R Z7318 u82 82),(R u1 Z212 1)⟩,⟨Z1199,Z5056,Z7785,Z1199⟩,⟨(R u70 Z1966 70),Z5966,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6756,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u70 Z392 70),Z4082,(R Z7425 u85 85),(R u70 Z392 70)⟩,⟨(R Z1407 u89 89),Z5213,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2150,(R Z6192 u89 89),Z2150,Z2150⟩,⟨(R Z3101 u122 122),Z6850,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z646,Z4386,(R Z7533 u82 82),Z646⟩,⟨(R u32 Z1578 32),Z5413,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R Z6386 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3340,Z7105,Z3340,Z3340⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4718,(R Z7650 u85 85),(R (R Z958 u17 17) u51 51)⟩,⟨(R u107 Z1796 107),Z5692,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2645,Z6548,Z2645,Z2645⟩,⟨Z3528,(R Z7210 u82 82),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R Z7216 u89 89),(R u1 Z8 1)⟩,⟨(R Z984 u115 115),Z4751,(R Z7658 u85 85),(R Z984 u115 115)⟩,⟨Z1821,Z5712,Z1821,Z1821⟩,⟨(R (R Z2651 u50 50) u51 51),Z6562,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z231 65),Z3825,Z7324,(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),Z5062,(R Z7794 u122 122),(R u32 Z1209 32)⟩,⟨Z1977,Z5977,Z1977,Z1977⟩,⟨Z2827,Z6764,Z2827,Z2827⟩⟩,⟨⟨Z470,Z4110,(R Z7434 u89 89),Z470⟩,⟨(R Z1412 u89 89),Z5230,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u105 Z2164 105),Z6202,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u125 Z3135 125),Z6858,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z660,Z4410,(R Z7542 u82 82),Z660⟩,⟨(R u96 Z1599 96),Z5423,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R Z6402 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,(R Z7112 u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3635,(R Z7239 u89 89),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1022,Z4839,(R Z7693 u89 89),Z1022⟩,⟨Z1856,Z5764,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6616,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 Z292 70),Z3863,(R Z7345 u89 89),(R u70 Z292 70)⟩,⟨(R u96 Z1245 96),Z5091,(R Z7846 u122 122),(R u96 Z1245 96)⟩,⟨Z2007,Z6016,Z2007,Z2007⟩,⟨Z2869,Z6788,Z2869,Z2869⟩⟩,⟨⟨Z504,Z4182,(R Z7458 u122 122),Z504⟩,⟨(R u96 Z1450 96),Z5264,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u107 (R u105 Z2231 105) 107),(R Z6251 u89 89),(R u107 (R u105 Z2231 105) 107),(R u107 (R u105 Z2231 105) 107)⟩,⟨(R u125 Z3192 125),Z7043,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨(R u70 Z706 70),Z4478,(R Z7578 u89 89),(R u70 Z706 70)⟩,⟨(R u32 Z1633 32),Z5487,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),Z6442,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3427,Z7133,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z150,Z3668,(R Z7262 u122 122),Z150⟩,⟨(R (R Z1068 u17 17) u53 53),Z4923,(R (R Z7720 u89 89) u122 122),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5816,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2768,(R Z6692 u122 122),Z2768,Z2768⟩⟩,⟨⟨Z320,Z3885,(R Z7367 u122 122),Z320⟩,⟨Z1325,Z5138,Z1325,Z1325⟩,⟨Z2028,(R Z6126 u89 89),Z2028,Z2028⟩,⟨(R u57 Z2953 57),Z6813,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4254,(R Z7496 u82 82),(R (R Z559 u67 67) u73 73)⟩,⟨Z1519,Z5305,Z1519,Z1519⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6310,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3262,Z7063,Z3262,Z3262⟩⟩,⟨⟨Z749,Z4550,(R Z7602 u122 122),Z749⟩,⟨(R u96 Z1656 96),Z5561,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),(R (R Z6482 u85 85) u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3460,Z7161,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z187,Z3760,Z7302,Z187⟩,⟨Z1173,Z5002,(R Z7756 u122 122),Z1173⟩,⟨Z1951,Z5882,Z1951,Z1951⟩,⟨Z2784,Z6744,Z2784,Z2784⟩⟩,⟨⟨(R Z374 u6 6),Z4038,(R (R Z7399 u82 82) u85 85),(R Z374 u6 6)⟩,⟨Z1374,Z5173,Z1374,Z1374⟩,⟨(R u112 Z2065 112),Z6164,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6833 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z617,Z4322,(R (R Z7517 u82 82) u89 89),Z617⟩,⟨(R u96 Z1557 96),Z5374,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2334 105),(R (R Z6358 u82 82) u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3323,(R Z7091 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4642,(R (R Z7635 u85 85) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u97 97),Z5634,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2485 112),(R Z6518 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3505,(R Z7185 u122 122),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,Z7223,(R u65 Z29 65)⟩,⟨Z989,Z4763,(R Z7665 u85 85),Z989⟩,⟨Z1834,Z5727,Z1834,Z1834⟩,⟨Z2667,Z6578,Z2667,Z2667⟩⟩,⟨⟨(R u70 Z276 70),Z3830,Z7330,(R u70 Z276 70)⟩,⟨(R u32 Z1216 32),Z5066,Z7808,(R u32 Z1216 32)⟩,⟨Z1989,Z5990,Z1989,Z1989⟩,⟨(R Z2834 u115 115),(R Z6768 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z476,Z4126,(R Z7439 u89 89),Z476⟩,⟨(R u32 Z1419 32),Z5236,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u122 122),Z6216,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z6870,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R Z669 u73 73),Z4426,(R (R Z7554 u82 82) u122 122),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),Z5436,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z6412,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,(R Z7116 u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z7244 u89 89),(R u1 Z90 1)⟩,⟨Z1034,Z4861,(R Z7699 u89 89),Z1034⟩,⟨Z1860,Z5785,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z6623,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3873,(R (R Z7350 u89 89) u122 122),(R u70 Z296 70)⟩,⟨(R u57 Z1258 57),Z5104,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2014,Z6024,Z2014,Z2014⟩,⟨Z2878,(R (R Z6795 u82 82) u89 89),Z2878,Z2878⟩⟩,⟨⟨(R Z509 u73 73),Z4202,Z7475,(R Z509 u73 73)⟩,⟨(R u96 Z1457 96),Z5270,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u107 Z2235 107),Z6262,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3229,Z7048,Z3229,Z3229⟩⟩,⟨⟨Z724,Z4498,(R Z7583 u89 89),Z724⟩,⟨(R u96 Z1644 96),Z5506,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R (R Z6452 u85 85) u89 89),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3433,Z7139,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3675,(R Z7269 u122 122),Z161⟩,⟨Z1102,Z4930,(R Z7725 u89 89),Z1102⟩,⟨(R Z1918 u97 97),Z5836,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2772,Z6731,Z2772,Z2772⟩⟩,⟨⟨Z328,Z3986,Z7373,Z328⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5143,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2035 48),Z6134,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R (R Z6818 u85 85) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z574,Z4270,(R (R (R Z7501 u82 82) u85 85) u89 89),Z574⟩,⟨(R u32 Z1523 32),Z5311,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6318,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7068 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z771,Z4578,Z7610,Z771⟩,⟨Z1723,Z5577,Z1723,Z1723⟩,⟨(R u112 Z2473 112),(R Z6496 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,Z7168,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3764,(R (R Z7309 u82 82) u89 89),(R Z191 u67 67)⟩,⟨Z1191,Z5019,(R Z7766 u122 122),Z1191⟩,⟨Z1956,Z5934,Z1956,Z1956⟩,⟨Z2795,Z6749,Z2795,Z2795⟩⟩,⟨⟨(R Z379 u6 6),Z4054,(R Z7406 u82 82),(R Z379 u6 6)⟩,⟨Z1380,Z5185,Z1380,Z1380⟩,⟨(R u112 Z2073 112),(R Z6178 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,(R Z6837 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z622,Z4342,(R Z7522 u82 82),Z622⟩,⟨(R u96 Z1561 96),Z5386,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 (R u105 Z2340 105) 125),(R Z6368 u82 82),(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,⟨Z3327,(R Z7096 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z895,Z4666,(R (R (R Z7640 u85 85) u89 89) u122 122),Z895⟩,⟨(R Z1763 u97 97),Z5652,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2517 113),(R Z6526 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3514,(R Z7202 u82 82),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7228 u85 85),(R u1 Z38 1)⟩,⟨Z996,Z4779,(R (R Z7679 u85 85) u122 122),Z996⟩,⟨Z1844,Z5745,Z1844,Z1844⟩,⟨Z2672,Z6588,Z2672,Z2672⟩⟩,⟨⟨(R u70 Z283 70),Z3839,(R Z7335 u85 85),(R u70 Z283 70)⟩,⟨(R u96 Z1229 96),Z5071,Z7813,(R u96 Z1229 96)⟩,⟨Z1993,Z5998,Z1993,Z1993⟩,⟨(R Z2839 u115 115),Z6773,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z483 u9 9),Z4146,Z7444,(R Z483 u9 9)⟩,⟨(R u32 Z1426 32),Z5247,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 Z2223 107),Z6226,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z6875 u122 122),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z678,Z4442,(R (R Z7561 u82 82) u122 122),Z678⟩,⟨(R u96 Z1607 96),Z5460,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z6426,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,(R Z7122 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,Z7249,(R u1 Z100 1)⟩,⟨(R Z1038 u82 82),Z4875,(R Z7703 u89 89),(R Z1038 u82 82)⟩,⟨Z1866,Z5794,Z1866,Z1866⟩,⟨Z2749,(R Z6662 u122 122),Z2749,Z2749⟩⟩,⟨⟨Z300,Z3877,Z7356,Z300⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨Z2019,Z6110,Z2019,Z2019⟩,⟨Z2891,(R Z6801 u82 82),Z2891,Z2891⟩⟩,⟨⟨Z518,Z4218,(R Z7483 u122 122),Z518⟩,⟨Z1477,Z5281,Z1477,Z1477⟩,⟨(R u48 Z2254 48),(R Z6282 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3235 u61 61),Z7053,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z738,Z4514,Z7588,Z738⟩,⟨(R u96 Z1648 96),Z5524,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R Z6460 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,Z7143,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z165,Z3684,(R Z7284 u122 122),Z165⟩,⟨(R u70 Z1141 70),Z4942,Z7733,(R u70 Z1141 70)⟩,⟨(R Z1923 u97 97),Z5863,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2776,Z6735,Z2776,Z2776⟩⟩,⟨⟨Z342,Z4002,(R Z7385 u122 122),Z342⟩,⟨(R (R Z1359 u82 82) u122 122),Z5147,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u48 Z2044 48),Z6148,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3003 57),(R Z6823 u85 85),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z591,Z4286,(R (R Z7506 u82 82) u85 85),Z591⟩,⟨(R u32 Z1533 32),Z5340,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2318 u41 41) u61 61),Z6334,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7078,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z775,Z4606,Z7621,Z775⟩,⟨(R (R Z1735 u33 33) u50 50),Z5586,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6502 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3491,(R Z7176 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3800,(R Z7314 u82 82),(R u1 Z206 1)⟩,⟨(R Z1196 u85 85),Z5037,Z7774,(R Z1196 u85 85)⟩,⟨(R u70 Z1960 70),Z5958,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6753 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z386,Z4070,(R Z7420 u122 122),Z386⟩,⟨Z1403,Z5197,Z1403,Z1403⟩,⟨(R u107 (R u105 Z2110 105) 107),(R Z6186 u85 85),(R u107 (R u105 Z2110 105) 107),(R u107 (R u105 Z2110 105) 107)⟩,⟨Z3088,(R Z6845 u122 122),Z3088,Z3088⟩⟩,⟨⟨Z634,Z4374,(R (R Z7528 u82 82) u122 122),Z634⟩,⟨(R u32 Z1575 32),Z5408,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6378 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7101,Z3335,Z3335⟩⟩,⟨⟨Z936,Z4706,(R Z7647 u85 85),Z936⟩,⟨(R (R Z1788 u33 33) u51 51),Z5671,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2554 113),Z6536,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3521,(R Z7206 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7234 u85 85),(R u1 Z45 1)⟩,⟨Z1011,Z4802,(R Z7688 u89 89),Z1011⟩,⟨Z1848,Z5753,Z1848,Z1848⟩,⟨(R Z2676 u115 115),Z6606,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u70 Z288 70),Z3859,(R (R Z7340 u85 85) u122 122),(R u70 Z288 70)⟩,⟨(R u96 Z1238 96),Z5077,Z7838,(R u96 Z1238 96)⟩,⟨Z2001,Z6008,Z2001,Z2001⟩,⟨Z2864,(R Z6782 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z499,Z4162,(R Z7450 u122 122),Z499⟩,⟨(R u96 Z1440 96),Z5259,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u107 (R u105 Z2227 105) 107),Z6244,(R u107 (R u105 Z2227 105) 107),(R u107 (R u105 Z2227 105) 107)⟩,⟨(R Z3180 u61 61),Z7037,(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R Z695 u6 6),Z4462,(R Z7568 u85 85),(R Z695 u6 6)⟩,⟨(R u32 Z1628 32),Z5479,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),Z6434,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3418,(R Z7126 u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,Z7255,(R u1 Z104 1)⟩,⟨Z1044,Z4910,(R (R Z7709 u89 89) u122 122),Z1044⟩,⟨Z1870,Z5812,Z1870,Z1870⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6678 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z3881,Z7360,Z309⟩,⟨Z1315,Z5127,Z1315,Z1315⟩,⟨Z2024,Z6118,Z2024,Z2024⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z6807 u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z4238,(R Z7491 u82 82),(R (R Z538 u9 9) u43 43)⟩,⟨(R Z1490 u61 61),Z5290,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u48 Z2261 48),(R Z6302 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 Z3250 125),(R Z7057 u89 89),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z743,Z4534,(R Z7594 u122 122),Z743⟩,⟨(R u96 Z1652 96),Z5548,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),(R Z6472 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,Z7150,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z183,Z3741,(R Z7290 u122 122),Z183⟩,⟨Z1161,Z4981,Z7743,Z1161⟩,⟨Z1929,Z5870,Z1929,Z1929⟩,⟨Z2780,Z6739,Z2780,Z2780⟩⟩,⟨⟨(R Z351 u67 67),Z4018,Z7390,(R Z351 u67 67)⟩,⟨Z1370,Z5161,Z1370,Z1370⟩,⟨(R u48 Z2050 48),Z6156,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u107 Z3031 107),(R Z6827 u85 85),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z606,Z4306,(R (R Z7512 u82 82) u89 89),Z606⟩,⟨(R u96 Z1547 96),Z5359,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2328 105),Z6344,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3319,(R (R Z7084 u82 82) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4622,Z7628,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1750,Z5621,Z1750,Z1750⟩,⟨(R u112 Z2481 112),(R Z6512 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3498,Z7180,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3820,(R Z7320 u85 85),(R u1 Z213 1)⟩,⟨(R Z1200 u85 85),Z5057,(R Z7788 u122 122),(R Z1200 u85 85)⟩,⟨(R u70 Z1968 70),Z5970,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2817,Z6758,Z2817,Z2817⟩⟩,⟨⟨(R u70 Z395 70),Z4086,(R Z7428 u85 85),(R u70 Z395 70)⟩,⟨(R Z1408 u89 89),Z5217,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2153,Z6194,Z2153,Z2153⟩,⟨Z3103,Z6851,Z3103,Z3103⟩⟩,⟨⟨Z647,Z4390,(R Z7534 u82 82),Z647⟩,⟨(R u32 Z1579 32),Z5414,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z6388 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,(R (R Z7107 u85 85) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4722,(R Z7652 u85 85),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5702,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2646,Z6552,Z2646,Z2646⟩,⟨Z3531,(R Z7211 u82 82),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3564,Z7217,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z985 u67 67) u115 115),Z4753,(R Z7661 u85 85),(R (R Z985 u67 67) u115 115)⟩,⟨Z1822,Z5720,Z1822,Z1822⟩,⟨(R (R Z2652 u50 50) u51 51),Z6564,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,Z7326,(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z5063,Z7804,(R u32 Z1210 32)⟩,⟨Z1978,Z5978,Z1978,Z1978⟩,⟨Z2828,(R Z6765 u82 82),Z2828,Z2828⟩⟩,⟨⟨Z471,Z4114,(R Z7435 u89 89),Z471⟩,⟨Z1413,Z5231,Z1413,Z1413⟩,⟨(R u105 Z2167 105),Z6209,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u125 Z3141 125),(R Z6860 u122 122),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R Z665 u73 73),Z4414,(R (R Z7543 u82 82) u122 122),(R Z665 u73 73)⟩,⟨(R u96 Z1600 96),Z5427,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),(R Z6404 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3385,(R Z7113 u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3639,(R Z7240 u89 89),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1023,Z4848,(R (R Z7694 u89 89) u122 122),Z1023⟩,⟨Z1857,Z5765,Z1857,Z1857⟩,⟨(R u125 (R u113 Z2712 113) 125),(R Z6618 u122 122),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R u70 Z293 70),Z3864,(R Z7347 u89 89),(R u70 Z293 70)⟩,⟨(R u96 Z1247 96),Z5093,(R Z7849 u122 122),(R u96 Z1247 96)⟩,⟨Z2009,(R Z6018 u122 122),Z2009,Z2009⟩,⟨Z2870,(R Z6790 u122 122),Z2870,Z2870⟩⟩,⟨⟨Z505,Z4190,Z7462,Z505⟩,⟨(R u96 Z1451 96),Z5265,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u107 Z2232 107),Z6254,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u125 Z3193 125),Z7044,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨(R u70 Z714 70),Z4482,(R Z7579 u89 89),(R u70 Z714 70)⟩,⟨(R u32 Z1636 32),Z5503,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 (R u107 Z2428 107) 112),Z6443,(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3428,(R Z7134 u122 122),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z158,Z3670,Z7266,Z158⟩,⟨Z1095,Z4926,(R Z7721 u89 89),Z1095⟩,⟨(R (R Z1896 u33 33) u53 53),Z5828,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2769,Z6696,Z2769,Z2769⟩⟩,⟨⟨Z321,Z3886,Z7368,Z321⟩,⟨Z1327,Z5139,Z1327,Z1327⟩,⟨Z2029,(R Z6127 u89 89),Z2029,Z2029⟩,⟨(R u57 Z2956 57),Z6814,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z565,Z4258,(R Z7497 u82 82),Z565⟩,⟨(R u32 Z1520 32),Z5306,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z6313,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,Z7064,Z3264,Z3264⟩⟩,⟨⟨Z761,Z4558,Z7603,Z761⟩,⟨(R u96 Z1657 96),Z5562,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2468 48),(R (R Z6484 u85 85) u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3462,(R Z7164 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3761,(R Z7304 u122 122),(R Z188 u67 67)⟩,⟨Z1180,Z5007,(R Z7760 u122 122),Z1180⟩,⟨Z1953,Z5883,Z1953,Z1953⟩,⟨Z2785,(R Z6745 u122 122),Z2785,Z2785⟩⟩,⟨⟨(R Z375 u6 6),Z4042,(R (R Z7400 u82 82) u89 89),(R Z375 u6 6)⟩,⟨Z1375,Z5176,Z1375,Z1375⟩,⟨(R u112 Z2067 112),Z6170,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3054,(R Z6834 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z618,Z4330,(R (R Z7518 u82 82) u89 89),Z618⟩,⟨(R u96 Z1558 96),Z5377,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2335 125),(R Z6362 u82 82),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3324,(R (R Z7092 u82 82) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4646,(R (R Z7637 u85 85) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1760 u97 97),Z5635,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2487 112),(R Z6520 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3506,Z7186,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3594,(R Z7224 u122 122),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z991,Z4768,(R Z7674 u85 85),Z991⟩,⟨Z1837,Z5733,Z1837,Z1837⟩,⟨Z2669,Z6580,Z2669,Z2669⟩⟩,⟨⟨(R u70 Z277 70),Z3831,(R (R Z7332 u85 85) u89 89),(R u70 Z277 70)⟩,⟨(R u32 Z1218 32),Z5068,(R Z7809 u122 122),(R u32 Z1218 32)⟩,⟨Z1990,Z5992,Z1990,Z1990⟩,⟨(R Z2835 u115 115),Z6769,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z478,Z4134,(R Z7440 u89 89),Z478⟩,⟨(R u32 Z1420 32),Z5237,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u107 (R u105 Z2217 105) 107),Z6220,(R u107 (R u105 Z2217 105) 107),(R u107 (R u105 Z2217 105) 107)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z6871 u122 122),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R Z670 u73 73),Z4430,(R Z7555 u82 82),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),Z5453,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z6414,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,(R Z7118 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R (R Z7245 u89 89) u122 122),(R u1 Z91 1)⟩,⟨Z1035,Z4863,(R Z7700 u89 89),Z1035⟩,⟨Z1863,Z5787,Z1863,Z1863⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6624,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨(R u70 Z297 70),Z3874,(R Z7351 u89 89),(R u70 Z297 70)⟩,⟨(R u57 Z1261 57),Z5105,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2015,Z6102,Z2015,Z2015⟩,⟨Z2882,(R Z6796 u82 82),Z2882,Z2882⟩⟩,⟨⟨(R Z510 u73 73),Z4206,(R Z7476 u122 122),(R Z510 u73 73)⟩,⟨(R u96 Z1458 96),Z5272,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u107 Z2240 107),Z6272,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3232 u61 61),Z7049,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z735,Z4502,(R Z7584 u89 89),Z735⟩,⟨(R u96 Z1645 96),Z5508,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z6454 u85 85),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3434,Z7140,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z162,Z3677,Z7270,Z162⟩,⟨(R Z1119 u6 6),Z4932,(R (R Z7727 u89 89) u122 122),(R Z1119 u6 6)⟩,⟨(R Z1919 u97 97),Z5837,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2773,Z6732,Z2773,Z2773⟩⟩,⟨⟨Z334,Z3990,(R Z7374 u122 122),Z334⟩,⟨(R (R Z1356 u89 89) u122 122),Z5144,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u48 Z2038 48),Z6136,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R Z6819 u85 85),Z2965,Z2965⟩⟩,⟨⟨Z586,Z4274,(R (R Z7502 u82 82) u85 85),Z586⟩,⟨(R u32 Z1530 32),Z5312,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6328,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7069,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z772,Z4582,Z7618,Z772⟩,⟨Z1725,Z5581,Z1725,Z1725⟩,⟨(R u112 Z2474 112),(R Z6498 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3467,(R Z7170 u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3793,(R Z7310 u82 82),(R Z192 u67 67)⟩,⟨Z1192,Z5020,Z7770,Z1192⟩,⟨(R u70 Z1957 70),(R Z5942 u122 122),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2796,(R Z6750 u82 82),Z2796,Z2796⟩⟩,⟨⟨(R u70 Z380 70),Z4058,(R Z7407 u82 82),(R u70 Z380 70)⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨(R u112 Z2074 112),(R Z6180 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3077,Z6839,Z3077,Z3077⟩⟩,⟨⟨Z627,Z4354,(R Z7523 u82 82),Z627⟩,⟨Z1572,Z5389,Z1572,Z1572⟩,⟨(R u125 Z2341 125),(R Z6370 u82 82),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3328,Z7097,Z3328,Z3328⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4670,(R (R Z7641 u85 85) u89 89),(R (R Z906 u17 17) u50 50)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R Z6527 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩,⟨Z3515,(R (R Z7203 u82 82) u85 85),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7229 u85 85),(R u1 Z39 1)⟩,⟨Z999,Z4782,(R Z7680 u85 85),Z999⟩,⟨Z1845,Z5746,Z1845,Z1845⟩,⟨Z2673,(R Z6590 u122 122),Z2673,Z2673⟩⟩,⟨⟨(R u70 Z284 70),Z3852,(R Z7337 u85 85),(R u70 Z284 70)⟩,⟨(R u96 Z1232 96),Z5072,(R Z7815 u122 122),(R u96 Z1232 96)⟩,⟨Z1995,Z6000,Z1995,Z1995⟩,⟨Z2840,Z6774,Z2840,Z2840⟩⟩,⟨⟨(R Z484 u9 9),Z4150,Z7447,(R Z484 u9 9)⟩,⟨(R u32 Z1430 32),Z5253,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2224 107),(R Z6238 u82 82),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3158,Z6876,Z3158,Z3158⟩⟩,⟨⟨(R Z692 u6 6),Z4450,(R Z7562 u82 82),(R Z692 u6 6)⟩,⟨(R u96 Z1608 96),Z5464,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6428,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R Z7123 u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,Z7251,(R u1 Z101 1)⟩,⟨(R Z1039 u82 82),Z4879,(R Z7706 u89 89),(R Z1039 u82 82)⟩,⟨Z1867,Z5800,Z1867,Z1867⟩,⟨Z2750,(R Z6664 u122 122),Z2750,Z2750⟩⟩,⟨⟨Z302,Z3878,Z7357,Z302⟩,⟨Z1309,Z5117,Z1309,Z1309⟩,⟨Z2021,Z6111,Z2021,Z2021⟩,⟨Z2892,(R Z6802 u82 82),Z2892,Z2892⟩⟩,⟨⟨(R Z533 u9 9),Z4222,(R Z7486 u122 122),(R Z533 u9 9)⟩,⟨Z1480,Z5283,Z1480,Z1480⟩,⟨(R u48 Z2255 48),(R Z6284 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3236,(R Z7054 u82 82),Z3236,Z3236⟩⟩,⟨⟨Z739,Z4518,Z7589,Z739⟩,⟨(R u96 Z1649 96),Z5534,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R Z6462 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3443,Z7146,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z179,Z3708,Z7285,Z179⟩,⟨(R (R Z1143 u82 82) u85 85),Z4945,(R Z7738 u122 122),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1924,Z5864,Z1924,Z1924⟩,⟨Z2777,(R Z6736 u85 85),Z2777,Z2777⟩⟩,⟨⟨(R Z347 u67 67),Z4006,Z7386,(R Z347 u67 67)⟩,⟨Z1360,Z5152,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z6150,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z6824 u85 85),Z3006,Z3006⟩⟩,⟨⟨Z593,Z4294,(R (R Z7508 u82 82) u85 85),Z593⟩,⟨(R u32 Z1534 32),Z5342,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2319 u61 61),Z6335,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7079 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z4610,(R Z7624 u122 122),Z777⟩,⟨(R (R Z1736 u33 33) u50 50),Z5595,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6503 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3493,(R Z7177 u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3810,(R Z7315 u82 82),(R u1 Z207 1)⟩,⟨(R Z1197 u85 85),Z5047,Z7782,(R Z1197 u85 85)⟩,⟨Z1962,Z5962,Z1962,Z1962⟩,⟨(R (R Z2810 u51 51) u53 53),Z6754,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z389,Z4074,(R (R Z7423 u85 85) u89 89),Z389⟩,⟨Z1404,Z5203,Z1404,Z1404⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z6188 u85 85),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3098,Z6846,Z3098,Z3098⟩⟩,⟨⟨(R Z640 u9 9),Z4378,(R Z7529 u82 82),(R Z640 u9 9)⟩,⟨(R u32 Z1576 32),Z5409,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z6380 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7103,Z3337,Z3337⟩⟩,⟨⟨Z941,Z4710,(R Z7648 u85 85),Z941⟩,⟨(R (R (R Z1789 u33 33) u43 43) u51 51),Z5679,(R (R (R Z1789 u33 33) u43 43) u51 51),(R (R (R Z1789 u33 33) u43 43) u51 51)⟩,⟨(R (R Z2574 u82 82) u122 122),Z6538,(R (R Z2574 u82 82) u122 122),(R (R Z2574 u82 82) u122 122)⟩,⟨Z3524,(R Z7207 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R (R Z7235 u85 85) u122 122),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1014,Z4808,(R Z7689 u89 89),Z1014⟩,⟨Z1850,Z5757,Z1850,Z1850⟩,⟨(R Z2677 u115 115),Z6608,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u70 Z289 70),Z3860,(R Z7341 u85 85),(R u70 Z289 70)⟩,⟨(R u96 Z1241 96),Z5078,(R Z7840 u122 122),(R u96 Z1241 96)⟩,⟨Z2002,Z6012,Z2002,Z2002⟩,⟨Z2865,Z6783,Z2865,Z2865⟩⟩,⟨⟨Z500,Z4170,Z7455,Z500⟩,⟨(R u96 Z1444 96),Z5260,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u107 (R u105 Z2228 105) 107),(R Z6248 u85 85),(R u107 (R u105 Z2228 105) 107),(R u107 (R u105 Z2228 105) 107)⟩,⟨(R Z3181 u61 61),(R Z7039 u82 82),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R Z697 u6 6),Z4466,(R Z7569 u85 85),(R Z697 u6 6)⟩,⟨(R u32 Z1629 32),Z5480,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z6436,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3420,Z7128,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z113,Z3663,Z7257,Z113⟩,⟨(R Z1063 u17 17),Z4911,(R Z7710 u89 89),(R Z1063 u17 17)⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6680 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z3882,Z7362,Z310⟩,⟨Z1316,Z5128,Z1316,Z1316⟩,⟨Z2025,(R Z6122 u85 85),Z2025,Z2025⟩,⟨(R (R u57 (R Z2916 u41 41) 57) u61 61),Z6808,(R (R u57 (R Z2916 u41 41) 57) u61 61),(R (R u57 (R Z2916 u41 41) 57) u61 61)⟩⟩,⟨⟨(R u107 Z545 107),Z4242,(R Z7492 u82 82),(R u107 Z545 107)⟩,⟨(R u125 Z1502 125),Z5293,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6305 u89 89),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u125 Z3251 125),Z7058,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z745,Z4538,Z7595,Z745⟩,⟨(R u96 Z1653 96),Z5551,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R Z6476 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3454,Z7158,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z184,Z3756,(R Z7296 u89 89),Z184⟩,⟨Z1164,Z4984,Z7744,Z1164⟩,⟨Z1930,Z5871,Z1930,Z1930⟩,⟨Z2781,Z6740,Z2781,Z2781⟩⟩,⟨⟨(R Z352 u67 67),Z4022,(R Z7392 u122 122),(R Z352 u67 67)⟩,⟨Z1371,Z5163,Z1371,Z1371⟩,⟨(R u112 Z2058 112),(R Z6158 u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3032,(R Z6829 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z613,Z4310,(R (R Z7513 u82 82) u89 89),Z613⟩,⟨(R u96 Z1548 96),Z5360,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 Z2329 125),(R Z6350 u82 82),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3320,(R Z7085 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4630,(R Z7630 u122 122),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1753,Z5623,Z1753,Z1753⟩,⟨(R u112 Z2482 112),(R Z6514 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3500,Z7182,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3821,(R Z7321 u89 89),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1201,Z5058,Z7789,Z1201⟩,⟨(R u70 Z1969 70),(R Z5973 u82 82),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2821,Z6759,Z2821,Z2821⟩⟩,⟨⟨Z398,Z4090,(R Z7429 u85 85),Z398⟩,⟨(R Z1409 u89 89),Z5223,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2155,Z6196,Z2155,Z2155⟩,⟨(R Z3104 u122 122),(R Z6853 u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z648,Z4394,(R Z7535 u82 82),Z648⟩,⟨(R u32 Z1580 32),Z5415,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R (R Z6390 u82 82) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,(R Z7108 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4726,(R Z7654 u85 85),(R (R Z960 u17 17) u51 51)⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨Z2647,Z6556,Z2647,Z2647⟩,⟨Z3533,(R (R Z7212 u82 82) u122 122),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40653 ok40653)
