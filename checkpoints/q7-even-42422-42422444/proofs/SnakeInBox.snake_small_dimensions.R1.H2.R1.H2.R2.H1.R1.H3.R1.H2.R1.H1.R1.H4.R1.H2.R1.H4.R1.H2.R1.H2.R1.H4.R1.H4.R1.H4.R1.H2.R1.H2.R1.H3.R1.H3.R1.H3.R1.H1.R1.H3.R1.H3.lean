import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s9767 : Store4 := (node (node (node (node (node (lf 1122313) (lf 2039929) (lf 1122313) (lf 1122313)) (node (lf 12081004709) (lf 3228003) (lf 12081004709) (lf 12081004709)) (node (lf 16980091067) (lf 141303619682412) (lf 16980091067) (lf 16980091067)) (node (lf 745559) (lf 11409080362) (lf 745559) (lf 745559))) (node (node (lf 1663147) (lf 2105593) (lf 1663147) (lf 1663147)) (node (lf 1342130966965370923) (lf 7600842263873569800208) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 2105521) (lf 9395814412) (lf 2105521) (lf 2105521)) (node (lf 8255135819) (lf 134153572876356) (lf 8255135819) (lf 8255135819))) (node (node (lf 7674638256168252850316) (lf 3162407) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 846773498580074636) (lf 9372081008709192351820) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 57729259987013) (lf 9530032142) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 16778215532) (lf 1810649) (lf 1810649))) (node (node (lf 1286173) (lf 3293509) (lf 1286173) (lf 1286173)) (node (lf 65424767508519) (lf 141304022646906) (lf 65424767508519) (lf 65424767508519)) (node (lf 59928551661581) (lf 1261676) (lf 59928551661581) (lf 59928551661581)) (lf 8255266859))) (node (node (node (lf 92369178460297) (lf 69827243499579) (lf 92369178460297) (lf 92369178460297)) (node (lf 161631833538599) (lf 3211625) (lf 161631833538599) (lf 161631833538599)) (node (lf 12819292335) (lf 9127657480) (lf 12819292335) (lf 12819292335)) (node (lf 7852433477) (lf 134151828045866) (lf 7852433477) (lf 7852433477))) (node (node (lf 1207006484530069517) (lf 3350935) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1417261) (lf 7527046288075924013086) (lf 1417261) (lf 1417261)) (node (lf 178125984563269) (lf 134149814779916) (lf 178125984563269) (lf 178125984563269)) (node (lf 999920078253801626) (lf 884806) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 14295670941) (lf 3195179) (lf 14295670941) (lf 14295670941)) (node (lf 25841409253391) (lf 141296640294924) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 9530425358) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 1126007667170312260) (lf 2105553) (lf 2105553))) (node (node (lf 270353) (lf 3293511) (lf 270353) (lf 270353)) (node (lf 12416524441) (lf 141300800765990) (lf 12416524441) (lf 12416524441)) (node (lf 44535523139655) (lf 93469494558756) (lf 44535523139655) (lf 44535523139655)) (lf 139654084542638))) (node (node (node (lf 1269901) (lf 139654822838458) (lf 1269901) (lf 1269901)) (node (lf 57727112241189) (lf 3408241) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105535) (lf 10335911948) (lf 2105535) (lf 2105535)) (node (lf 16443416773) (lf 909820590197129258) (lf 16443416773) (lf 16443416773))) (node (node (lf 918828892453732493) (lf 3178761) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 59927477723179) (lf 9371864818334892130348) (lf 59927477723179) (lf 59927477723179)) (node (lf 14228717765) (lf 10335928334) (lf 14228717765) (lf 14228717765)) (node (lf 14832853197) (lf 13556875338) (lf 14832853197) (lf 14832853197))) (node (node (lf 14228553884) (lf 3391789) (lf 14228553884) (lf 14228553884)) (node (lf 11879686313) (lf 10805690382) (lf 11879686313) (lf 11879686313)) (node (lf 1486246156383649867) (lf 11007115300) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 23757471850)) (node (node (lf 1319057) (lf 3244363) (lf 1319057) (lf 1319057)) (node (lf 138001528610987) (lf 852001) (lf 138001528610987) (lf 138001528610987)) (node (lf 7583965201) (lf 11006820388) (lf 7583965201) (lf 7583965201)) (lf 8255365235))) (node (node (node (lf 1400975) (lf 17114816735) (lf 1400975) (lf 1400975)) (node (lf 101166882300068) (lf 3219847) (lf 101166882300068) (lf 101166882300068)) (node (lf 2105533) (lf 93467883945996) (lf 2105533) (lf 2105533)) (node (lf 8120901657) (lf 1125993373519151146) (lf 8120901657) (lf 8120901657))) (node (node (lf 43433863553039) (lf 3408153) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318390292645) (lf 8043708269816829296716) (lf 97318390292645) (lf 97318390292645)) (node (lf 179225630408775) (lf 9529769998) (lf 179225630408775) (lf 179225630408775)) (node (lf 106390194915959185433296928) (lf 884840) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 10330573028833030774792) (lf 3375425) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058213) (lf 17248239686) (lf 12685058213) (lf 12685058213)) (node (lf 1679437) (lf 13154598980) (lf 1679437) (lf 1679437)) (lf 8255283307)) (node (node (lf 1315079681447624741) (lf 3318163) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4094124085) (lf 2105452) (lf 4094124085) (lf 4094124085)) (node (lf 7718232149) (lf 852006) (lf 7718232149) (lf 7718232149)) (lf 68727597867061)))) (node (node (node (node (lf 1188989886728896521) (lf 66528440393833) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 30239724216359) (lf 3309923) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 10335879176) (lf 12685058221) (lf 12685058221)) (node (lf 942171) (lf 111062083518506) (lf 942171) (lf 942171))) (node (node (lf 909820593553129612) (lf 2105585) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 11745468587) (lf 9371864802941729341456) (lf 11745468587) (lf 11745468587)) (node (lf 2105505) (lf 111060070252556) (lf 2105505) (lf 2105505)) (node (lf 138003676356811) (lf 13154304068) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 7674638256168252850312) (lf 3211559) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1433647) (lf 10805641224) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 111060204470286) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 16375529588) (lf 2105565) (lf 2105565))) (node (node (lf 10478164998020239958028) (lf 3162439) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 65425170161703) (lf 11006148641) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912724082885) (lf 16375824500) (lf 114912724082885) (lf 114912724082885)) (lf 7181262891))) (node (node (node (lf 109961364504713) (lf 139654890217690) (lf 109961364504713) (lf 109961364504713)) (node (lf 1384489) (lf 3309929) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 137448081276936) (lf 12819226783) (lf 12819226783)) (node (lf 14564368581) (lf 11409473578) (lf 14564368581) (lf 14564368581))) (node (node (lf 1207006484530167821) (lf 3416479) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 59926672416811) (lf 7600833264370896437278) (lf 59926672416811) (lf 59926672416811)) (node (lf 178126521434181) (lf 9396207628) (lf 178126521434181) (lf 178126521434181)) (node (lf 1126021967399051418) (lf 966726) (lf 1126021967399051418) (lf 1126021967399051418))) (node (node (lf 12080873624) (lf 3244331) (lf 12080873624) (lf 12080873624)) (node (lf 855780697969082510) (lf 84671925067790) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 119310502109321) (lf 137448483930126) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 111057923014730) (lf 1712289) (lf 1712289))) (node (node (lf 1319071) (lf 3342663) (lf 1319071) (lf 1319071)) (node (lf 16711622825) (lf 11409825834) (lf 16711622825) (lf 16711622825)) (node (lf 43435743043599) (lf 11006427172) (lf 43435743043599) (lf 43435743043599)) (lf 111225898279994892218925104))) (node (node (node (lf 1400973) (lf 2072701) (lf 1400973) (lf 1400973)) (node (lf 57727112241161) (lf 3252619) (lf 57727112241161) (lf 57727112241161)) (node (lf 1548473) (lf 882790198755753996) (lf 1548473) (lf 1548473)) (node (lf 1761367) (lf 909820590465564714) (lf 1761367) (lf 1761367))) (node (node (lf 1171471) (lf 3178765) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 9371864822732938641460) (lf 59926403964941) (lf 59926403964941)) (node (lf 14228750533) (lf 84671925370894) (lf 14228750533) (lf 14228750533)) (node (lf 14832803997) (lf 134153975529546) (lf 14832803997) (lf 14832803997))) (node (node (lf 12215107736) (lf 3391797) (lf 12215107736) (lf 12215107736)) (node (lf 1482805) (lf 141298251284516) (lf 1482805) (lf 1482805)) (node (lf 1486246157188956235) (lf 1261606) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 66528037642313)) (node (node (lf 1351717) (lf 3293515) (lf 1351717) (lf 1351717)) (node (lf 855787295844155546) (lf 1056872) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14027448525) (lf 13153894438) (lf 14027448525) (lf 14027448525)) (lf 974963))) (node (node (node (lf 1663119) (lf 2105473) (lf 1663119) (lf 1663119)) (node (lf 101166882300040) (lf 3416479) (lf 101166882300040) (lf 101166882300040)) (node (lf 1515697) (lf 765688909446594572) (lf 1515697) (lf 1515697)) (node (lf 1794139) (lf 1125993373519233066) (lf 1794139) (lf 1794139))) (node (node (lf 1187857) (lf 3440925) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 9371900864724097204300) (lf 103915460059301) (lf 103915460059301)) (node (lf 179226167279687) (lf 93468018163726) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827037) (lf 966760) (lf 1827037) (lf 1827037))) (node (node (lf 1253513) (lf 3522881) (lf 1253513) (lf 1253513)) (node (lf 16443154597) (lf 141300801421386) (lf 16443154597) (lf 16443154597)) (node (lf 59928551710789) (lf 1261638) (lf 59928551710789) (lf 59928551710789)) (lf 7315742795)) (node (node (lf 99517413531813) (lf 3539297) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107765) (lf 141300801044554) (lf 8389107765) (lf 8389107765)) (node (lf 7718264917) (lf 884774) (lf 7718264917) (lf 7718264917)) (lf 136355885252788)))) (node (node (node (node (lf 110512261177481) (lf 113643749955257345633878072) (lf 110512261177481) (lf 110512261177481)) (node (lf 161631296618535) (lf 3342691) (lf 161631296618535) (lf 161631296618535)) (node (lf 12685058205) (lf 765686710423339016) (lf 12685058205) (lf 12685058205)) (node (lf 1522279352254513236) (lf 11409358890) (lf 1522279352254513236) (lf 1522279352254513236))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 9371864807339775852568) (lf 12550791339) (lf 12550791339)) (node (lf 9445588753034933305504) (lf 9396092940) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003407790235) (lf 137452107808836) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 7674638256168252833928) (lf 3326247) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941189349415) (lf 141297580081164) (lf 26941189349415) (lf 26941189349415)) (node (lf 57730333745223) (lf 9530310670) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810593) (lf 137455329034356) (lf 1810593) (lf 1810593))) (node (node (lf 10537361549) (lf 3211591) (lf 10537361549) (lf 10537361549)) (node (lf 8120639541) (lf 11006910500) (lf 8120639541) (lf 8120639541)) (node (lf 121509793849541) (lf 1261686) (lf 121509793849541) (lf 121509793849541)) (lf 68727060930605))) (node (node (node (lf 109962438312073) (lf 139654890217658) (lf 109962438312073) (lf 109962438312073)) (node (lf 31338833174565) (lf 3178861) (lf 31338833174565) (lf 31338833174565)) (node (lf 96718788214909369626001440) (lf 78074720927756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443449557) (lf 137450362978346) (lf 16443449557) (lf 16443449557))) (node (node (lf 11611119757) (lf 3449251) (lf 11611119757) (lf 11611119757)) (node (lf 24741897609229) (lf 9371864816135868874792) (lf 24741897609229) (lf 24741897609229)) (node (lf 178126521466949) (lf 137448349712396) (lf 178126521466949) (lf 178126521466949)) (node (lf 9224371956933029609626) (lf 16778215494) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 14228357272) (lf 3309867) (lf 14228357272) (lf 14228357272)) (node (lf 7583703085) (lf 84671925854222) (lf 7583703085) (lf 7583703085)) (node (lf 118761216090248) (lf 882783596988366862) (lf 118761216090248) (lf 118761216090248)) (node (lf 9445732885817342951584) (lf 1126010965705195594) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1319069) (lf 3162443) (lf 1319069) (lf 1319069)) (node (lf 1531963) (lf 1318982) (lf 1531963) (lf 1531963)) (node (lf 999913480378728590) (lf 111061680865316) (lf 999913480378728590) (lf 999913480378728590)) (lf 8255348851))) (node (node (node (lf 1663117) (lf 68727732084845) (lf 1663117) (lf 1663117)) (node (lf 97318121808009) (lf 3408249) (lf 97318121808009) (lf 97318121808009)) (node (lf 1548465) (lf 84671791153164) (lf 1548465) (lf 1548465)) (node (lf 7986667591) (lf 9224281857446180896810) (lf 7986667591) (lf 7986667591))) (node (node (lf 25840603766799) (lf 3293453) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 7600977394952135344186) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834058006599) (lf 84671925649422) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 13556957258) (lf 14832738461) (lf 14832738461))) (node (node (lf 14362591384) (lf 3424565) (lf 14362591384) (lf 14362591384)) (node (lf 11363716799950966136868) (lf 1319066) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1486246157188972619) (lf 11409768490) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 66528037642281)) (node (node (lf 160531650773029) (lf 3342667) (lf 160531650773029) (lf 160531650773029)) (node (lf 1126004373065261226) (lf 2105448) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14027432137) (lf 573478) (lf 14027432137) (lf 14027432137)) (lf 1007731))) (node (node (node (lf 1400987) (lf 2105599) (lf 1400987) (lf 1400987)) (node (lf 1342130966160048171) (lf 3383707) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1515681) (lf 9224137725765430362124) (lf 1515681) (lf 1515681)) (node (lf 6241869899) (lf 111063828348996) (lf 6241869899) (lf 6241869899))) (node (node (lf 9346855575561) (lf 3178789) (lf 9346855575561) (lf 9346855575561)) (node (lf 846773498580123812) (lf 9372026965513663807564) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 179226167328839) (lf 765690008958222350) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 16375513196) (lf 2105567) (lf 2105567))) (node (node (lf 1777817) (lf 3178821) (lf 1777817) (lf 1777817)) (node (lf 1098981675520925860) (lf 17248239724) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 42336231399437) (lf 13557252170) (lf 42336231399437) (lf 42336231399437)) (lf 7315742763)) (node (node (lf 11544101029) (lf 3162467) (lf 11544101029) (lf 11544101029)) (node (lf 8389107757) (lf 141300801126474) (lf 8389107757) (lf 8389107757)) (node (lf 745557) (lf 966694) (lf 745557) (lf 745557)) (lf 1135043461982617780)))) (node (node (node (node (lf 110512261243017) (lf 2056315) (lf 110512261243017) (lf 110512261243017)) (node (lf 161631833489447) (lf 3178857) (lf 161631833489447) (lf 161631833489447)) (node (lf 12684992669) (lf 111059801817096) (lf 12684992669) (lf 12684992669)) (node (lf 1744981) (lf 11409391658) (lf 1744981) (lf 1744981))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266259734699) (lf 9371864809538799108124) (lf 102266259734699) (lf 102266259734699)) (node (lf 1459212463857270853) (lf 9396125708) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1126021967399051466) (lf 13556596806) (lf 1126021967399051466) (lf 1126021967399051466))) (node (node (lf 14295474329) (lf 3162411) (lf 14295474329) (lf 14295474329)) (node (lf 34637770743847) (lf 10805673996) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259986953) (lf 9530343438) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 16778215542) (lf 2105561) (lf 2105561))) (node (node (lf 8117414157133615939724) (lf 3227975) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622761) (lf 1318950) (lf 12416622761) (lf 12416622761)) (node (lf 990906280989769868) (lf 16778477690) (lf 990906280989769868) (lf 990906280989769868)) (lf 13429788191944845393964))) (node (node (node (lf 1171597) (lf 138555311210682) (lf 1171597) (lf 1171597)) (node (lf 22542605918217) (lf 3244397) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564833) (lf 639588117598289932) (lf 1564833) (lf 1564833)) (node (lf 14832804037) (lf 93465468256298) (lf 14832804037) (lf 14832804037))) (node (node (lf 13758603405) (lf 3547567) (lf 13758603405) (lf 13758603405)) (node (lf 59926403964965) (lf 7600977387255553949740) (lf 59926403964965) (lf 59926403964965)) (node (lf 13691846853) (lf 1125976880844734476) (lf 13691846853) (lf 13691846853)) (node (lf 8389369885) (lf 13556842570) (lf 8389369885) (lf 8389369885))) (node (node (lf 14228553880) (lf 3326251) (lf 14228553880) (lf 14228553880)) (node (lf 7583703057) (lf 141297580097550) (lf 7583703057) (lf 7583703057)) (node (lf 1663051) (lf 1125977980356362254) (lf 1663051) (lf 1663051)) (node (lf 942187) (lf 137447141638248) (lf 942187) (lf 942187))) (node (node (lf 1319065) (lf 3195211) (lf 1319065) (lf 1319065)) (node (lf 1414197357364871227) (lf 13557309514) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 7583965257) (lf 11006738468) (lf 7583965257) (lf 7583965257)) (lf 958579))) (node (node (node (lf 1269903) (lf 1153060609204125884) (lf 1269903) (lf 1269903)) (node (lf 101716168319113) (lf 3187075) (lf 101716168319113) (lf 101716168319113)) (node (lf 1548449) (lf 84671791431692) (lf 1548449) (lf 1548449)) (node (lf 8120901705) (lf 1125993373519118378) (lf 8120901705) (lf 8120901705))) (node (node (lf 43432789811215) (lf 3408145) (lf 43432789811215) (lf 43432789811215)) (node (lf 90673421238059478307602444) (lf 9371864833728054919240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1468220762757857351) (lf 90169483231246) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 137452510462026) (lf 14967070927) (lf 14967070927))) (node (node (lf 1261056277933719577) (lf 3359035) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416622757) (lf 2105498) (lf 12416622757) (lf 12416622757)) (node (lf 120410416455883) (lf 1125993375666749482) (lf 120410416455883) (lf 120410416455883)) (lf 1621361843598065704)) (node (node (lf 160532187676709) (lf 3293523) (lf 160532187676709) (lf 160532187676709)) (node (lf 1126004373065261210) (lf 1319020) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14027399313) (lf 13556596774) (lf 14027399313) (lf 14027399313)) (lf 68727597867093))) (node (node (node (lf 1663131) (lf 2105597) (lf 1663131) (lf 1663131)) (node (lf 1342130966965354539) (lf 7527046280379342618640) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1450145) (lf 107761535320076) (lf 1450145) (lf 1450145)) (node (lf 6376087627) (lf 13154222148) (lf 6376087627) (lf 6376087627))) (node (node (lf 82209907429036952849055752) (lf 3326245) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 846773498580123788) (lf 9372062994310682837068) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1646665) (lf 107761669537806) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 966764) (lf 1826977) (lf 1826977))) (node (node (lf 981886983952629915) (lf 3227973) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1499191) (lf 141303619993716) (lf 1499191) (lf 1499191)) (node (lf 59928551710733) (lf 1261672) (lf 59928551710733) (lf 59928551710733)) (lf 8255266891)) (node (node (lf 12080971941) (lf 3195235) (lf 12080971941) (lf 12080971941)) (node (lf 12685107357) (lf 1157562556744679498) (lf 12685107357) (lf 12685107357)) (node (lf 7718264919) (lf 107763548586026) (lf 7718264919) (lf 7718264919)) (lf 66528440148023)))))
set_option maxRecDepth 524288 in
private def p9767 : Prog := (q (q (ReplayFast.packedGroup 6 0x41402740e5836603fc033407b819201ea041c20303ad01ee03d80e480af03ec041807b00ae039603e80a904f503161ec80c704e209a408140b180b6013a041c08307b2031c1ed827101ca09a408680b1002e04a4062813b028a05040078312828b003c18b4129832a0316007831481630f6413880c7035e09a404180fb01920314058813b068a050419f40c581920654058c1290699020e07d80c501920f641ed827101ca04340418017011b003c188408387b20f6c13880e5021a011c1e88057018e09a40ab812f02b20544055819b033e067404680a9016201f4045816f06660b3419a82cb032a04ec0b481450106021a0b7c0110619055e09f8137061e00441994137832a04ea094c15b025202aa091c27102a500a605980288203048c13a40a18422082c08080a0820705ac081813882570a34052411987b2031c13881af023104a60be812c824708a404e40e3811e01d2070c3d30139020e07180e1010503060ad80c080af081c02b80fa82430f6406483db01390466096817d02a50436059815f011a066c0a940ed8192027204fc1470275023604f81e701da023206cc0d9010103be077824c81f70dec1a980fb018e09cc1ba810d02a205ac088c017067104361ba80c704e6011c132815b06e6005c086816b0671043609b810382a204fc0ac812e81fb057c0a840fb832a0dd207cc16b027903be13c823481cb0a4c14740d585320a22066c297050d031e14181d0808306dc020403f80e200fa05ec0e70205019e03680668157078c0a940a1843e085a046c213041d020e08681b9045e096a02bc05707720dbc03bc0910179015e03b8057015e09ea02bc2e305ca074414082930496027405080ab0162015c07180e101c901de06a80af03a209fc140827d05320a4c14b8243049608f404f8077010601d203bc0af018e0314066808705e20bcc046807701f2039608680ef04ae096206ac0c9066e033e00b8350819b024404340c383be07840ec8392817b0a6c1b080c9002e0d1a05bc1f303ea0f1a034c06900e9029613e81d08147097409d408984ba04a203dc08b053501e60ad83e480d30744118823c80c709040964059812201e202bc3ed0111012614281d0808f09fc0e84043828204a2000c043039206f400c802102da000410e821f041a088c05281e88003006400e80210026088c10e81c9037a05b40f482cf0386059c05280c3035a011c045800105fe0ba417e82fb03b202140f883ec80030b1417082d905ba05ac0af80010572082415a4047803200740108013044608740e481bd02da07a405182cf0386059c03e82db058a0b6416e82d302d6057c05a82ae8087011c021801705ad011e00f82d6808b07441ee8138808707240de816d044608740908111019607a2020c17302ad00fe0bb8040806309140434027831204aa000c223043e087415e82c100020be40f280bd056100960c88132800b0f740e840018442087415f8223057a000415681d505e90006013802500e6087411082bf043e0b0411182bd0436000415b819702de074c00282b100f60acc0fc80fb01ca081414a822b0539001606681e501fa02dc0f5829104a10006013802500e6087410f82c104460af40188001000a0a8c03480cf02e200fc11b822b04a2010c159807b0562079407e80b6808708740188007054a00141518221057e087c16081f9008900c6013821d04420afc10f82c1008e07e40fb82b3057601ec02481c9024604840218030808f009c10e81c90246048402382a30087003c0214047843a087c1608223057a011c03d82b103ca036c1804047843a01a4013802500e6088415f821f05820acc07d80e5008a0a9406a8255045a08ec0238063054d011e110821f00ca011c0fe82de808b088410e82bf0332039410f82c101f601a403980d504a608ac02b402780e6088410e82bf04460af417a81d303aa0adc15680450546009c034811900f60acc110821d057e039410f82c101f6088c15e81d5055a074c15b80d504a608ac11c81c70002001c152819900b1071e0e481c702990466013821d04460af410f82c1056207941fa8300804f087411082bf04460af417a81d3056e075415680450546087c16081f903ee0acc15d807b0562009c02482a6808b07240918121000a0112060c1d107aa054205ec1210232030400980bc804f018405481e5004e00c41644261827604ac12ec24904c5015e11c8056835f09e41304063835e018a120c1d104ba08c614b827c828705741f04003828602140018241052e08c2122c24504d604ea14ec25301a9055e0ab816c84f707441eb809c845f08bc13d410380f6040c06e429b83a20fac0424257853a095a148c29b05210a3614b828c87eb036c040426984f209a21f9c3e70481093e02d804c845308a4127426f84de04e2135c22904d50fc60b581db02ab05540e84271852609c211fc229047d0fbe057807707ce091a13bc27904ed0fb60e883eb84860a6413f43e982be0f921f3c297047908ce14b823287cb076c113c22702a50f561ea827082ab0a0c139815487c3054c1f0812884e709e4139422784e60744113828284df099413743e382b6054c09683e184da092614b825c844b0924112824301090f7e0ad812c87bb09fc132c29904c90f6e149824a87b30a040e843d784960f56149828087a709241e8c2990485) (q (ReplayFast.packedGroup 6 0x5c00780c28137026c1a540c386ba01c4188409b802e0d9a043c0cf0009013e0278017000900ce019800501360084043800701ee030c05b80ff01f1021e010800b016e03dc06181d9008e039c1d383b5010e0eba061c0fb076d026e019800501ee035c07b80d9006e03f41c1400b87ea065c06180d101350006005812f0266063c000400b82ca058c000800a81ff076c07340fd818a0e0207dc1db017e03141d640f9803a0d72073c0c5070206841f480e681ef02dc0ee807a81c3032407080bf0201038e054808b00a1009e0ef802680c707bc03140c381b6030a002c005066d009e0fa802680c306240be400586d6038c030837101ee0012030c14f00c103de0f1836881eb07840ee83c8806305ac018409d81ea076c04e40f582de0ec2079c32d03c20c62075c1f5076d03a607580e9071903be0b5805e81db00ac13640eb83c207741e040e983b20e1a049c01d06cd018e0c48062809b005c02640838126020a071c36d003e0d4204cc15d023101c60af806a808301c404c80410019028e0ed81df078102760f18386808303a40204007800e065a004c0730011021e0438306810b003c18d4075801e0c8a032c1f30775018600e804e8077024407f40098012005c01d405f808e0554132818102790126007832680770174027402983e60e2a004c05d009e0024014801d067500a602e800906860d1c0ed8345012202bc03a83e701ba0292004c05d009e002400e802900760214008805e807700740488387071607cc024823f016a004418c40298762028c1c1400980ba0ebc0278009003a0e12004c3b901920184057809d048e034c1f3807501c6022c184805b00ca0024192803b0051001606a81f3000902761f7809c81cf004c190409981320032038c11500e2066206fc1f303de0f0a024c1db009103760f9834880bb005400f83510036007c188801f00420d54198805d06bd035e00f8354816707740598120815b02bc073406181920182051c09103ba037a046c1f3075501a6048806880bb02b4042404f81ba0d4c1af835d06a20d6c1b2804f06aa0234023826501aa035a027c09103c6032c07f804e809b04a40c8802f026605d40a681c100ba028c02640278342009a072c1ef004f031c0d78277004e055409a810c81af0064198409f834201e2046c1db06c1013e04683308097004c02d802d0096013c07280a6800f036c0948007018500be02d81910266093c0278105005d020e0ca8147013e03bc041409781ae025a000c14b0001039e0ee812080cf073c033813b02f205fc091812680cf098c133824904e2049c0bd80aa805f06d4017806680bf02bc02f40df815e0142000c149000103760f9836481ab065407c40cb8122032414d4069815e077403440c38322013a05fc1ef03ea0f12043c14701260354043406b83be01aa030c1dd02e5014e085810900a50146064822501d900ae1198249005604b40308050813b02bc04e408f811e0244182409581b60fd40cb809503f502e60c4826080cb0194025409b81d2026a014c15f0051028e01780fa80c70584031408982d60222038c1150236037201fc1db02b600fa037c1410146010a035c1f50271002e005813080bf02b41934055873e05741d8402d80b6012c01681070331010608980e7033100de0a280c3030a076c1ca400b801602e2000c00b000100d600580368063076c07e400b8016007416a400b80e201bc018800b001100c601a803100be06fc03881170396047c08782eb01e60bbc07582e70586005c163816d05da0b44065816b019200f4150400b823a047c173809b00160bb201cc0af025500d6018805500bd00c616a80bf05de00c417581cb002e00441638039024a01c417b80b3006a0a7a01cc15f05ed00d60cd80ab04ea08a404e806b05a200d401c82a900820aaa05fc1a5017d015608b810f003e0084079400b80e201ac037805300aa002406f8193001502fe05f801f01e902fe0df80f680db057c059806c813b078c04e4031822e047c0c580be80170474038811f00de022c04d800b006103d60df8117038a043c07a81a700bd062e0df81c5002206a4075408581920212075c117021e017c00880f2809b01740c6804c8173062c0c78000812b03ac068809a80fb02e404a807c8333012c02781b300cd054e0ae8152832f036c03f402983ba00a20a2c1dd028906160a280c3073105160f081e3079903de08781c5022e03dc0a240d983ea07cc1cd40bb81760362070c0db07ea01fc054808b01c105f60ed83e282ef07cc1da4173815e02720b8c1f5075905be0ee838282d307cc02b403f82d20292006c009007e0032021c161008505a6124804282cf07cc1d1415783ea0d2a0a8c15b02a205f4113415183b6056c03141238246097a0a2c1ab00bd04060f1807a80af076c02b40c183b60302043c08703ad01b60ec810080bf01ac036805f05a904960d8816680a3061c02840b5816a01d2005c13f0015040610a81ed0255025e04b807e81df09a4145408787a2099409d81ff010d00a6059802901de0272000c001039900de0008124806b00dc01a810082730684113412b8256079a081c16b020504a60c881308203078c0804085812201d41f98084820304040a8404582820112086c1ef03120612081c26f02a103fe056806881c3038404240898282022409c40fb80ce) (ReplayFast.packedGroup 5 0x274007815101320122017c02f07020ea41a080b306b60044190402f829e0274017816b068e00c601f8344805f011406083b8800f001c007801b00470e9c04e83b1075e0294124804300e9001e0078023005e07741dc83a902820efc0ca80b904c20ef40c38006805f01ec0238345068209940a081370691008e1c18387070a0e041c5819500de005418c400f801e00041bf8001073e05a41d1400f8046003a012c07f01c60202007c00106fe0e7c0ee800e8047000400d839c801f00041bf800d80f60cfa003c0db01620252000c009000a001c0008009000b01740274001800a00040068021070100360008005003603440ee83a8800b0014000802e800b0014000801706b5002e0058342800b00041c083a702020d02000c009000200140f98370800b001c000c0010032000400d800f0002005c1ae835506c2015c1b240018012001406180df00020044000801d0002003400f833b0686003c1a48057068d0036000801f00120014006810106320e2c06a826704e200c41c3400d80120014005c09d00f60e0a000c009000a0004003c0c301bd000600480050002004c198800700f60d52003c01501390006007800d001200140058001034606ec0038219014100360078009000a002c006802280170024002800b06be0d94181808306c5003604b8007017601f401a80f100b6014c025800d017a029a007c00f0042009407c800e804b003c019802502b201ac04940338066003c05f80930032077c02f816b003a0cc2019c00f005f00741ad400f801e01cc019809a801f00e41c3803901b2021c007803b01d20134020801f005d010600d801f00b60102026c0a507ce023c05a8318807700540074039807203840438039001e006c1dc834701d2032a01cc087001e02dc00d80ad03ba00541a2803b0619003e01c8387007203640438037014a0f9c0268091016a01641c180a507ce024405a81a107020fc419d800f0631016618e801106ad01361c78391072e06841f483f1010a0cf201cc037010e00e402c802502b20384063827300d200ec065804d01560ec2034c3cb01560f3a02cc087006e00e405f803700ee0ee2026c34f001e0cba01cc0690252009409f8159007205c40758103009a055a01cc02502b204a409f8191015e029401c83e7019a084c073809100b2075c069820103f901a605f806901cf02b41a2801706bd03860fa83c081a301ec1a0409b870e034406180bf01d2006c04d40d181a2005c1b040d1870e00dc1d880e1068d02ae0d080aa813701ec1a340338066026c00d809b019f007c19840c3800e002a04dc09b0186033c0088330819f0d0c038830c8187))) (q (ReplayFast.packedGroup 4 0x3e00780270016004c0d0802900f20c9c0f183f50152036c00b40298026003c000831f00e20e7a009c00f004e078c00583f50152036c0038001065a004c1d24027801e002c1fa80a901b6000401481a103be0dfc18c801782a60574076400f8706002c0cb808b07ea02a401781e100a2005a005c00f0056002c01381a100f20ef2013c1a100c2009c1d4400b801e008c005402b8056003c0178007078a078c0038189018e06bc1ef83c0805f001c1db402b8052003c1c181a103be0e2407283808053001c1c6400f801e0004008835880270574015400f8026003c1d38321000e00dc04c4013800e00dc0078013076602641944013800e00dc009807b006e005c01380990659005e1a1801706b9004e1c680270705003e00083a1000e00041bf839f063e0e94036839c800f003c010800f000e073c06f80db0052009400d80dc801f003c0468006801f001c0178013001e05dc0148065028207cc033815b077d00be003800102ce05dc032802f03e60caa017c141039e060c0a1400f800e00040b34007800e00840038019001d00ae01580a4801f003c0038013000200bc01883a907720d1c1938055011100c60ed803300620d02019c0ef01320c82017c013074e0ebc1d8832300de06541da400f8002001c00e8358800f001c007802f029e) (q (ReplayFast.packedGroup 3 0x7c1a940038012001400380b7000600640018007001a00841ad800b01460d72005c00b0661003600e8002801703bc1ae4003800e02dc005800d001e000c06d800700020e940f0802500360cfa001c00f001a0fd406d800b0022005400d81970116001c00981e101e60c2c1a5803d0192000c1d640138036036c01280ce8023007c016400d800e0004007801101ea0004008800f0016006c0064011800e03a40058015003e0d8c188806306c1003e06b800b800e002c1fa800f006e065c04580a90002004c02883d904e2005c008835906c2056c0558366802f00041ce80230685004e003800106fe0e0c1c6809f070d) (ReplayFast.packedGroup 1 0x18001000a0ddc1ba800703b60dea003c0030012031408883528007000c003400983e60df2003c00506ea0dcc1bc837d06ee07cc01f837a800b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9767 : (runProg 5 (evenMask 217) (s9767,get4 s9767 0) p9767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h89 h105 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s9767 := ⟨⟨⟨⟨⟨Z141,Z3052,Z141,Z141⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3769,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1549 96),(R Z6680 u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u41 (R u9 Z2096 9) 41),(R (R (R Z7634 u25 25) u89 89) u99 99),(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u112 (R u96 Z3309 96) 112),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4818,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1656 96),(R (R (R Z6983 u25 25) u89 89) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u41 Z2312 41),(R (R Z7694 u25 25) u89 89),(R u41 Z2312 41),(R u41 Z2312 41)⟩⟩,⟨⟨Z403,Z3498,Z403,Z403⟩,⟨(R Z1147 u118 118),Z5816,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1821,(R (R (R Z7119 u25 25) u89 89) u99 99),Z1821,Z1821⟩,⟨(R u112 Z2477 112),(R (R (R Z7726 u25 25) u89 89) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z671,Z3639,Z671,Z671⟩,⟨Z1369,(R Z6348 u13 13),Z1369,Z1369⟩,⟨Z1943,(R (R (R (R Z7439 u13 13) u25 25) u89 89) u118 118),Z1943,Z1943⟩,(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3121,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3794,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1603 96),(R (R (R Z6833 u25 25) u89 89) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u41 Z2144 41),(R (R Z7640 u25 25) u89 89),(R u41 Z2144 41),(R u41 Z2144 41)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3328,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1095,Z5213,Z1095,Z1095⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6989 u25 25) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2343 u105 105),(R (R (R (R Z7700 u25 25) u89 89) u99 99) u118 118),(R Z2343 u105 105),(R Z2343 u105 105)⟩⟩,⟨⟨(R u74 Z504 74),Z3519,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1160,(R Z6084 u118 118),Z1160,Z1160⟩,⟨Z1857,(R (R (R Z7126 u25 25) u89 89) u123 123),Z1857,Z1857⟩,⟨(R u112 Z2484 112),(R Z7762 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3649,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1456 96),(R Z6420 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z1978,(R (R Z7501 u25 25) u89 89),Z1978,Z1978⟩,(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z3157 u117 117) u121 121),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z993,Z3827,Z993,Z993⟩,⟨(R u96 Z1647 96),(R (R (R Z6935 u13 13) u25 25) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u74 Z2182 74),(R Z7661 u116 116),(R u74 Z2182 74),(R u74 Z2182 74)⟩⟩,⟨⟨(R Z299 u66 66),Z3351,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1104,Z5480,Z1104,Z1104⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z7071 u13 13) u25 25) u89 89),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2376 112),(R (R (R Z7707 u25 25) u89 89) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3528,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1238 96),(R (R Z6126 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7400 u13 13) u25 25) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3665,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1507,(R (R (R Z6509 u25 25) u89 89) u116 116),Z1507,Z1507⟩,⟨(R u48 Z2050 48),(R (R (R Z7520 u25 25) u89 89) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u49 Z2904 49)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u119 Z3251 119),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨(R (R Z1037 u83 83) u116 116),Z3868,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u96 Z1651 96),(R (R Z6971 u25 25) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2261 48),(R Z7681 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨Z310,Z3433,Z310,Z310⟩,⟨Z1122,Z5791,Z1122,Z1122⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7096 u25 25) u83 83) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z7718 u25 25) u89 89) u116 116) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z591 u10 10),Z3614,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u74 Z1350 74),(R (R Z6316 u13 13) u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z1924,(R (R (R Z7434 u13 13) u25 25) u89 89),Z1924,Z1924⟩,(R u49 Z2686 49)⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z3756,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u32 Z1520 32),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u41 Z2086 41),(R (R (R (R Z7582 u25 25) u83 83) u89 89) u116 116),(R u41 Z2086 41),(R u41 Z2086 41)⟩,Z2959⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3054,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z941,Z3773,Z941,Z941⟩,⟨(R u96 Z1556 96),(R (R (R Z6782 u13 13) u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u41 (R u9 Z2102 9) 41),(R (R Z7635 u25 25) u89 89),(R u41 (R u9 Z2102 9) 41),(R u41 (R u9 Z2102 9) 41)⟩⟩,⟨⟨(R u69 Z244 69),(R u112 (R u96 Z3310 96) 112),(R u69 Z244 69),(R u69 Z244 69)⟩,⟨(R u69 Z1071 69),Z4875,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨(R u96 Z1657 96),(R (R Z6984 u25 25) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2335,(R (R (R Z7695 u25 25) u89 89) u123 123),Z2335,Z2335⟩⟩,⟨⟨Z404,Z3500,Z404,Z404⟩,⟨Z1148,(R (R Z5986 u25 25) u89 89),Z1148,Z1148⟩,⟨Z1822,(R (R Z7120 u25 25) u89 89),Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R (R (R Z7730 u25 25) u89 89) u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z697 u10 10),Z3642,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1378,(R (R Z6357 u25 25) u89 89),Z1378,Z1378⟩,⟨Z1951,(R (R (R Z7441 u13 13) u25 25) u89 89),Z1951,Z1951⟩,(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z3152 u117 117) u121 121),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z989,Z3799,Z989,Z989⟩,⟨(R u96 Z1606 96),(R (R Z6838 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u74 Z2177 74),(R (R (R Z7641 u25 25) u89 89) u123 123),(R u74 Z2177 74),(R u74 Z2177 74)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3331,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1099,Z5214,Z1099,Z1099⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6990 u25 25) u89 89) u123 123),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R Z2344 u105 105),(R (R (R (R Z7703 u25 25) u89 89) u99 99) u123 123),(R Z2344 u105 105),(R Z2344 u105 105)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3521,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1195 u83 83),(R Z6109 u13 13),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z1859,(R (R Z7127 u25 25) u89 89),Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R (R Z7803 u116 116) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3651,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1457 96),(R (R Z6450 u25 25) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z1990,(R (R (R Z7513 u25 25) u89 89) u99 99),Z1990,Z1990⟩,Z2866⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3158,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨Z999,Z3854,Z999,Z999⟩,⟨(R u96 Z1648 96),(R Z6936 u13 13),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2189,(R Z7662 u118 118),Z2189,Z2189⟩⟩,⟨⟨Z300,Z3372,Z300,Z300⟩,⟨Z1105,Z5624,Z1105,Z1105⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7073 u13 13) u99 99),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2387 112),(R (R Z7709 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3564,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1307,(R Z6296 u13 13),Z1307,Z1307⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R (R Z7412 u13 13) u25 25) u83 83) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2645⟩,⟨⟨Z883,Z3668,Z883,Z883⟩,⟨(R Z1513 u89 89),(R (R (R Z6511 u25 25) u89 89) u116 116),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2058 112),(R (R (R Z7578 u25 25) u83 83) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u49 (R u41 Z2907 41) 49)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3264,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R (R Z1040 u83 83) u116 116),Z3875,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u96 Z1652 96),(R Z6976 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2295,(R Z7687 u123 123),Z2295,Z2295⟩⟩,⟨⟨Z353,Z3454,Z353,Z353⟩,⟨Z1126,Z5801,Z1126,Z1126⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7107 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R (R (R Z7721 u25 25) u89 89) u116 116) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3619,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u74 Z1353 74),(R Z6320 u13 13),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z1930,(R (R (R (R Z7435 u13 13) u25 25) u89 89) u99 99),Z1930,Z1930⟩,(R u49 Z2687 49)⟩,⟨⟨Z920,Z3764,Z920,Z920⟩,⟨(R u32 Z1532 32),(R Z6612 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u41 Z2089 41),(R (R (R (R Z7583 u25 25) u83 83) u89 89) u118 118),(R u41 Z2089 41),(R u41 Z2089 41)⟩,(R (R Z2996 u114 114) u121 121)⟩⟩⟩,⟨⟨⟨⟨Z186,Z3078,Z186,Z186⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3774,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1557 96),(R Z6823 u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u41 (R Z2104 u33 33) 41),(R (R (R Z7637 u25 25) u89 89) u116 116),(R u41 (R Z2104 u33 33) 41),(R u41 (R Z2104 u33 33) 41)⟩⟩,⟨⟨Z247,Z3320,Z247,Z247⟩,⟨(R u69 Z1082 69),Z5028,(R u69 Z1082 69),(R u69 Z1082 69)⟩,⟨(R u96 Z1658 96),(R (R (R Z6986 u25 25) u89 89) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2341,(R (R Z7696 u25 25) u89 89),Z2341,Z2341⟩⟩,⟨⟨Z405,Z3506,Z405,Z405⟩,⟨Z1149,(R Z6044 u13 13),Z1149,Z1149⟩,⟨Z1826,(R (R (R Z7122 u25 25) u89 89) u116 116),Z1826,Z1826⟩,⟨(R u112 Z2480 112),(R (R Z7731 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u74 Z702 74),Z3644,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1426 32),(R (R Z6359 u25 25) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z1955,(R (R (R (R Z7442 u13 13) u25 25) u89 89) u123 123),Z1955,Z1955⟩,Z2749⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z3153 u117 117) u121 121),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z991,Z3810,Z991,Z991⟩,⟨(R u32 Z1642 32),(R (R Z6890 u25 25) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u74 Z2178 74),(R (R Z7642 u25 25) u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩⟩,⟨⟨(R u69 Z281 69),Z3333,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1101,Z5389,Z1101,Z1101⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6991 u25 25) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2345,(R (R (R Z7704 u25 25) u89 89) u99 99),Z2345,Z2345⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3524,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1216 32),(R Z6111 u13 13),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7128 u99 99),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u112 Z2487 112),(R Z7811 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3661,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1466,(R (R (R Z6498 u25 25) u89 89) u99 99),Z1466,Z1466⟩,⟨(R Z2025 u99 99),(R (R Z7514 u25 25) u89 89),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u49 Z2898 49)⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3163,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1027,Z3859,Z1027,Z1027⟩,⟨(R u96 Z1649 96),(R (R Z6937 u13 13) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u41 Z2203 41),Z7666,(R u41 Z2203 41),(R u41 Z2203 41)⟩⟩,⟨⟨Z308,Z3378,Z308,Z308⟩,⟨Z1114,Z5717,Z1114,Z1114⟩,⟨Z1770,(R (R Z7076 u13 13) u116 116),Z1770,Z1770⟩,⟨(R u112 Z2389 112),(R (R (R Z7710 u25 25) u89 89) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3566,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R Z1333 u10 10),(R (R (R Z6306 u13 13) u25 25) u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7423 u13 13) u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2646⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3670,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1514 u89 89),(R (R (R Z6512 u25 25) u89 89) u116 116),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2067 112),(R (R (R (R Z7579 u25 25) u83 83) u89 89) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u49 (R u41 Z2910 41) 49)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u112 (R u96 Z3300 96) 112),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨(R (R Z1065 u5 5) u17 17),Z3881,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u96 Z1653 96),Z6981,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u41 Z2300 41),(R (R Z7689 u25 25) u89 89),(R u41 Z2300 41),(R u41 Z2300 41)⟩⟩,⟨⟨Z354,Z3488,Z354,Z354⟩,⟨(R Z1143 u118 118),Z5813,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7112 u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R (R (R Z7724 u25 25) u89 89) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3632,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R Z1355 u89 89),(R (R Z6332 u13 13) u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z1931,(R (R (R Z7436 u13 13) u25 25) u89 89),Z1931,Z1931⟩,(R u49 Z2688 49)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3765,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1534 32),(R Z6624 u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u41 (R u9 Z2090 9) 41),(R (R (R (R Z7586 u25 25) u83 83) u89 89) u123 123),(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩,(R Z2998 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3105,Z187,Z187⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3793,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1559 96),(R (R Z6831 u25 25) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2136,(R (R (R Z7638 u25 25) u89 89) u118 118),Z2136,Z2136⟩⟩,⟨⟨Z261,Z3326,Z261,Z261⟩,⟨(R (R Z1090 u81 81) u117 117),Z5164,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6987 u25 25) u89 89) u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2342 u105 105),(R (R (R Z7697 u25 25) u89 89) u99 99),(R Z2342 u105 105),(R Z2342 u105 105)⟩⟩,⟨⟨(R u74 Z498 74),Z3517,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1159,(R (R Z6058 u25 25) u89 89),Z1159,Z1159⟩,⟨Z1828,(R (R (R Z7123 u25 25) u89 89) u118 118),Z1828,Z1828⟩,⟨(R u112 Z2482 112),(R (R (R Z7732 u25 25) u89 89) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z721,Z3645,Z721,Z721⟩,⟨(R u96 Z1450 96),(R (R (R Z6406 u25 25) u83 83) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z1974 u118 118),(R (R (R Z7443 u13 13) u25 25) u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2759 u50 50)⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z3156 u117 117) u121 121),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z992,Z3813,Z992,Z992⟩,⟨(R u96 Z1646 96),(R Z6892 u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u74 Z2180 74),(R (R Z7654 u99 99) u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩⟩,⟨⟨(R u69 Z282 69),Z3339,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1102,Z5473,Z1102,Z1102⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7030 u118 118),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2364 48),(R (R (R Z7706 u25 25) u89 89) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3525,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1221 32),(R Z6112 u13 13),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1871,(R Z7166 u118 118),Z1871,Z1871⟩,⟨(R u49 Z2499 49),(R (R Z7836 u116 116) u118 118),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3663,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1489 u13 13) u25 25),(R (R Z6502 u25 25) u89 89),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u48 Z2047 48),(R (R (R Z7517 u25 25) u89 89) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u49 (R u41 Z2901 41) 49)⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z3210 u118 118),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1029,Z3866,Z1029,Z1029⟩,⟨(R u96 Z1650 96),(R (R Z6940 u13 13) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2259 48),(R Z7677 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨Z309,Z3393,Z309,Z309⟩,⟨Z1121,Z5760,Z1121,Z1121⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7084 u25 25) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R (R Z7711 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3589,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u74 Z1347 74),(R (R (R Z6308 u13 13) u25 25) u89 89),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z1899,(R Z7433 u13 13),Z1899,Z1899⟩,(R (R Z2652 u50 50) u51 51)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3704,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1515 u89 89),(R (R (R Z6514 u25 25) u89 89) u118 118),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2074 112),(R (R (R Z7580 u25 25) u83 83) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2958⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u112 (R u96 Z3306 96) 112),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4804,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u96 Z1655 96),(R (R Z6982 u25 25) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u41 Z2306 41),(R (R (R Z7692 u25 25) u89 89) u118 118),(R u41 Z2306 41),(R u41 Z2306 41)⟩⟩,⟨⟨Z379,Z3496,Z379,Z379⟩,⟨(R Z1145 u118 118),Z5815,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1818,(R (R Z7118 u25 25) u89 89),Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R (R (R (R Z7725 u25 25) u89 89) u118 118) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z667 u73 73),Z3635,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1360,(R Z6340 u13 13),Z1360,Z1360⟩,⟨Z1934,(R (R (R (R Z7438 u13 13) u25 25) u89 89) u116 116),Z1934,Z1934⟩,(R u49 Z2698 49)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3767,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1548 96),Z6628,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u41 Z2095 41),(R (R Z7633 u25 25) u89 89),(R u41 Z2095 41),(R u41 Z2095 41)⟩,Z3009⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9767 ok9767)
