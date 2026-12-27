import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s38507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050875) (lf 738675003700232204) (lf 57349)) (node (lf 123708011454617) (lf 83572212531224) (lf 9445579732637779984420) (lf 123708011454617)) (node (lf 105016045559979) (lf 8855211860285916020764) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843423) (lf 135800692178956) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499205) (lf 9482770506747171700960) (lf 5903624714399380570126) (lf 110510650499205)) (node (lf 128104984289447) (lf 1135001673426501676) (lf 8781695117560772362300) (lf 128104984289447)) (node (lf 8523341871) (lf 9297942731852075089960) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 1044933530578911264) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6641530511650192507012) (lf 3195179) (lf 7305631310497920057364) (lf 6641530511650192507012)) (node (lf 131404458762415) (lf 1008923973604081750) (lf 131404458762415) (lf 131404458762415)) (node (lf 1646791) (lf 9371954890327439704108) (lf 1646791) (lf 1646791)) (node (lf 138554170441900) (lf 1153049059969204328) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 103914654638235) (lf 3473761) (lf 8781442897289941483546) (lf 103914654638235)) (node (lf 33538661720085) (lf 1080958478233501740) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134471) (lf 8855473093253559795784) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 8560027915313891016712) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 115457138711701987074490430) (lf 1071944679626637324) (lf 1335443)) (node (lf 29139809902627) (lf 85771235786780) (lf 7674638261661448142890) (lf 29139809902627)) (node (lf 33539064504349) (lf 8265042150715703230492) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101206689) (lf 135805256138764) (lf 15101206689) (lf 15101206689))) (node (node (lf 1215997190170861574) (lf 3547567) (lf 9445453619753585475598) (lf 1215997190170861574)) (node (lf 1342097980676988962) (lf 900818890849321012) (lf 8781695136252470034526) (lf 1342097980676988962)) (node (lf 70922862567457) (lf 9298023796645367906344) (lf 70922862567457) (lf 70922862567457)) (node (lf 108807751488355205487820872) (lf 1071955129014272042) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1253401) (lf 3522869) (lf 7674611227969055965204) (lf 1253401)) (node (lf 26941189365801) (lf 1135032459752079460) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107132035209) (lf 8486529190285791756334) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773255855) (lf 5682236760618164142088) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 52228882915343) (lf 3482023) (lf 6272631663363885400096) (lf 52228882915343)) (node (lf 93696104730989123072213014) (lf 900825488254632000) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 9150621013826612281444) (lf 16711753881) (lf 16711753881)) (node (lf 8389566549) (lf 8781442887394336833544) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1006706695) (lf 70927023808625) (lf 1044928579017981964) (lf 1006706695)) (node (lf 125906229502117) (lf 963857191004717086) (lf 9445732858323645743146) (lf 125906229502117)) (node (lf 106115557187757) (lf 8855247890182446678046) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789605) (lf 1044933529370951694) (lf 15369789605) (lf 15369789605))) (node (node (lf 97317584773263) (lf 3260687) (lf 7305757407988951777294) (lf 97317584773263)) (node (lf 33538393350181) (lf 1035930178205564986) (lf 33538393350181) (lf 33538393350181)) (node (lf 141300197695649) (lf 9150620980841263448104) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899561) (lf 1153018270221000752) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268876937) (lf 3408193) (lf 8191291198819703324692) (lf 10268876937)) (node (lf 132503030849705) (lf 756690508969213980) (lf 132503030849705) (lf 132503030849705)) (node (lf 13893165199) (lf 9371954894725486215220) (lf 13893165199) (lf 13893165199)) (node (lf 62129454063665) (lf 6936642379230459625480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 9445525687243228184608) (lf 8191210140627843104918)) (node (lf 1515577) (lf 1080987065535823968) (lf 1515577) (lf 1515577)) (node (lf 15101288605) (lf 806225706286743560) (lf 15101288605) (lf 15101288605)) (node (lf 2023639) (lf 9445669789237164769288) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13355901063) (lf 116061638510497148122693696) (lf 936857579513495564) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 1008898684836642856) (lf 9445732861622180626480) (lf 8486285992611741450374)) (node (lf 139100905971885) (lf 8412490009113151242280) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214782563847118569510) (lf 806232304564568090) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 82814444134824463330082835) (lf 3293467) (lf 9445777878926756741134) (lf 82814444134824463330082835)) (node (lf 26941189349391) (lf 963880280748900424) (lf 26941189349391) (lf 26941189349391)) (node (lf 1468229559387750471) (lf 8264952087519248678956) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040943787) (lf 1153030368271532102) (lf 16040943787) (lf 16040943787))) (node (node (lf 8043492070650799079562) (lf 3342673) (lf 8781370839695903424538) (lf 8043492070650799079562)) (node (lf 8855234388183685070992) (lf 783718703803252776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080978823360086160) (lf 8855446067257749012544) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175145137) (lf 6051252706886319079432) (lf 16175145137) (lf 16175145137))) (node (node (lf 10625756967207516209176) (lf 9664815188) (lf 8781695102167609573408) (lf 10625756967207516209176)) (node (lf 12953526425) (lf 6641539521041959993372) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 1071931485487259656) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615675) (lf 999877188910170124) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 286727) (lf 2105597) (lf 936833390257324044) (lf 286727)) (node (lf 8265006124671624773776) (lf 1035911486507892760) (lf 9445624768634053771300) (lf 8265006124671624773776)) (node (lf 138001260044443) (lf 7084360458003596869660) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101321425) (lf 135801497583628) (lf 15101321425) (lf 15101321425))) (node (node (lf 6198790635083801870468) (lf 9482761497348356702400) (lf 8559955861018387841038) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 864786795295408174) (lf 8560226107782356140102) (lf 101716705222793)) (node (lf 12953575583) (lf 7379508369780556333096) (lf 12953575583) (lf 12953575583)) (node (lf 66527500754985) (lf 936838887815667748) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 810733704834072708) (lf 3326251) (lf 8781370836397368541204) (lf 810733704834072708)) (node (lf 105015105904783) (lf 1117010364661170262) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035271) (lf 9298239971626505338924) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856897071) (lf 720650709317550088) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12684861595) (lf 3359079) (lf 8560136011600552755226) (lf 12684861595)) (node (lf 93091568007182266614972436) (lf 1008901983707070510) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976631495) (lf 1080987063388209236) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 6936741458422261956616) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1409359877) (lf 140204578824415) (lf 846766893925957644) (lf 1409359877)) (node (lf 55528894341157) (lf 1080949681804935196) (lf 7674692304856976687146) (lf 55528894341157)) (node (lf 68723570860061) (lf 8412724189696705167388) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 140749501890572) (lf 6913040483) (lf 6913040483))) (node (node (lf 1215997190170861574) (lf 3227913) (lf 8560027918612425900046) (lf 1215997190170861574)) (node (lf 6862972516324592599178) (lf 1026919680415924276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 96718788228421268288241696) (lf 8486403086197690269736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404901) (lf 846775148047990832) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 18143619751945) (lf 3473719) (lf 6936768486617095995412) (lf 18143619751945)) (node (lf 62125695672361) (lf 1135033559263707238) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695883) (lf 9298239972726016966702) (lf 1695883) (lf 1695883)) (node (lf 9372026984762365821102) (lf 6493893499862860808200) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86440483642843358226989070) (lf 3375481) (lf 7674584212968361459744) (lf 86440483642843358226989070)) (node (lf 1515671) (lf 1116998270368809024) (lf 1515671) (lf 1515671)) (node (lf 1117015867253129368) (lf 9372026979807314968678) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114405) (lf 8191201120230085984264) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1543626759) (lf 70927023743041) (lf 891809487940616204) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 1080950781316562974) (lf 7674692308155511570480) (lf 8412526037914533249156)) (node (lf 103916399665309) (lf 9371954882630858309662) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443580645) (lf 738671710735466516) (lf 16443580645) (lf 16443580645))) (node (node (lf 114909770817673) (lf 3195157) (lf 8781496933888400261134) (lf 114909770817673)) (node (lf 11068316686594672508964) (lf 1144016569262653498) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9445602264933595545760) (lf 9372026945722454507560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789159081) (lf 999902483382517820) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12416393353) (lf 3522881) (lf 8560289130689348747284) (lf 12416393353)) (node (lf 106114751766697) (lf 864776900026302492) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125265038) (lf 9372026952319524274228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323012656) (lf 8559955857719852957704) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1318945) (lf 3178881) (lf 8560136014899087638560) (lf 1318945)) (node (lf 8120639541) (lf 1135039057157390448) (lf 8120639541) (lf 8120639541)) (node (lf 15034171548) (lf 1112473779482869768) (lf 15034171548) (lf 15034171548)) (node (lf 13872496543863466164280) (lf 8781695088973470040072) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 22541666164743) (lf 141304359002337) (lf 1153030364848504844) (lf 22541666164743)) (node (lf 57727112241161) (lf 1116985075893731368) (lf 7674737350748855124028) (lf 57727112241161)) (node (lf 9298023808194401697964) (lf 9297933724652820332584) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143526599) (lf 1112492472388780058) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3244321) (lf 6272586620770541846548) (lf 14161240211)) (node (lf 25841409253391) (lf 1080973871060746312) (lf 25841409253391) (lf 25841409253391)) (node (lf 127008023060679) (lf 9371756731943835041836) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980517099) (lf 1112516665268830288) (lf 16980517099) (lf 16980517099))) (node (node (lf 1286173) (lf 3490133) (lf 8781388854094412939290) (lf 1286173)) (node (lf 1466419) (lf 900812294115098664) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 8855473088855513284672) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 7305631303900850290696) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 123705863954589) (lf 126453502009446) (lf 8560054952304818077732) (lf 123705863954589)) (node (lf 16711622809) (lf 8264852999531353325596) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194702) (lf 1153019920025387016) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 693635708220506124) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1138821) (lf 16980549821) (lf 738678302235164684) (lf 1138821)) (node (lf 2617548835) (lf 1143997877564981272) (lf 9445669804630327558180) (lf 2617548835)) (node (lf 9224218816401005428890) (lf 9371756723147742019612) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025113761) (lf 135802302988300) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7379454317793767399558) (lf 3227907) (lf 6493947546356924235790) (lf 7379454317793767399558)) (node (lf 8560118009301034123428) (lf 1026916381881040942) (lf 9445732873716808532038) (lf 8560118009301034123428)) (node (lf 17114325179) (lf 9297969753449839362088) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227497) (lf 1112516662316040228) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5838675991) (lf 3211569) (lf 7305649324896429572116) (lf 5838675991)) (node (lf 131404458745999) (lf 1035951068926492768) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712329) (lf 9372080991117006307372) (lf 1712329) (lf 1712329)) (node (lf 1648386740367253550) (lf 846751500762972168) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 12684861589) (lf 3309929) (lf 8560181047596826542106) (lf 12684861589)) (node (lf 6936804533563976614036) (lf 837768496401563700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950551) (lf 8855464099248444571744) (lf 16711950551) (lf 16711950551)) (node (lf 1728691) (lf 8560054936911655288840) (lf 1728691) (lf 1728691)))) (node (node (node (lf 2483200005) (lf 9445881521099733975230) (lf 1044925280483049484) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 756691608145297438) (lf 9445579735936314867754) (lf 88255274414891845003001860)) (node (lf 35738221912093) (lf 9372026939125384740892) (lf 35738221912093) (lf 35738221912093)) (node (lf 1053968771944571042) (lf 806232303759261710) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 113811198713999) (lf 3178765) (lf 9445498655749859262478) (lf 113811198713999)) (node (lf 8633913991695749628042) (lf 1135006071473012788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 141300197744829) (lf 8486511172588747358248) (lf 141300197744829) (lf 141300197744829)) (node (lf 136905372803303) (lf 936847140595564592) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10330428896601853558792) (lf 3391803) (lf 7305757411287486660628) (lf 10330428896601853558792)) (node (lf 11216124826914795126824) (lf 1135043454868357240) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 128657491869834) (lf 8855274923874838855732) (lf 128657491869834) (lf 128657491869834)) (node (lf 70926084202601) (lf 8190993954647226564616) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122606352326807) (lf 3473785) (lf 7305676353091263610912) (lf 122606352326807)) (node (lf 1466519) (lf 1117002668415320136) (lf 1466519) (lf 1466519)) (node (lf 2056411) (lf 9372081032898448162936) (lf 2056411) (lf 2056411)) (node (lf 16443547829) (lf 7674737322161552801800) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4765048839) (lf 70926889590849) (lf 1071953475719790604) (lf 4765048839)) (node (lf 3154452519) (lf 774711504212951080) (lf 8191246178216592326704) (lf 3154452519)) (node (lf 139100906021021) (lf 9298239963929923944478) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876133) (lf 891811142442729492) (lf 1876133) (lf 1876133))) (node (node (lf 936836693155233928) (lf 3408153) (lf 8781541969884674048014) (lf 936836693155233928)) (node (lf 11611234469) (lf 1008911878976176192) (lf 11611234469) (lf 11611234469)) (node (lf 15369576581) (lf 7379481350381815316524) (lf 15369576581) (lf 15369576581)) (node (lf 9150666052579047833768) (lf 1153024870713393212) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10404224882845128286226) (lf 3227975) (lf 6051252716781923729434) (lf 10404224882845128286226)) (node (lf 132504104607917) (lf 756691608480841758) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353743) (lf 9298167921729048674362) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194289) (lf 6051225685288554807304) (lf 16175194289) (lf 16175194289))) (node (node (lf 35736342749209) (lf 86871083409438) (lf 8560181050895361425440) (lf 35736342749209)) (node (lf 3825541145) (lf 6198808653873847435288) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 806241099449761800) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 693632409685573644) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9740205152082650513412) (lf 141304358772929) (lf 1153035862406725644) (lf 9740205152082650513412)) (node (lf 31338833158153) (lf 810742500255236140) (lf 9445624781828193304636) (lf 31338833158153)) (node (lf 4362592315) (lf 7084333443002902364200) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 999897533902471194) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46732801122323) (lf 3195173) (lf 8191048004439824875540) (lf 46732801122323)) (node (lf 91277957943850287122137102) (lf 117657073008724) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1035945575462789254) (lf 8265006130714777223212) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980467885) (lf 1153035865829670992) (lf 16980467885) (lf 16980467885))) (node (node (lf 15944730714125) (lf 3490135) (lf 8560054946807259938842) (lf 15944730714125)) (node (lf 417811) (lf 1080956279210246184) (lf 417811) (lf 417811)) (node (lf 186924762046546) (lf 9298276011418640646208) (lf 186924762046546) (lf 186924762046546)) (node (lf 958563) (lf 8781370829800298774536) (lf 958563) (lf 958563))) (node (node (lf 123705863954577) (lf 139647641542782) (lf 8191147092427720228900) (lf 123705863954577)) (node (lf 33539064422427) (lf 6641584557038233780252) (lf 33539064422427) (lf 33539064422427)) (node (lf 9371954918370892693662) (lf 135799215603724) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846250171) (lf 846758097832804364) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204359) (lf 70927023726687) (lf 891800691847462924) (lf 1204359)) (node (lf 11476983971) (lf 783712106397941788) (lf 8781695104366632828964) (lf 11476983971)) (node (lf 35738222026797) (lf 8855301932278463594524) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821457) (lf 135803645329420) (lf 17248821457) (lf 17248821457))) (node (node (lf 1400971) (lf 3416479) (lf 7305631307199385174030) (lf 1400971)) (node (lf 8560118009301034107016) (lf 1135002772938129454) (lf 9445732879214366670928) (lf 8560118009301034107016)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 846775147645337642) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671546515) (lf 3375413) (lf 8781388850795878055956) (lf 10671546515)) (node (lf 8781505959783715651726) (lf 1144037459983581280) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1646729) (lf 864786791604420654) (lf 1646729) (lf 1646729)) (node (lf 132507192058031) (lf 1044909887320064008) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52229017165851) (lf 3285391) (lf 9445669799132769419290) (lf 52229017165851)) (node (lf 9002857884217955877012) (lf 1035926880006225972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868569) (lf 9372026976508780085344) (lf 16711868569) (lf 16711868569)) (node (lf 8121131109) (lf 7305703361494888349704) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11074183301) (lf 70927023841401) (lf 846770192460890124) (lf 11074183301)) (node (lf 99517413531813) (lf 837756401438113822) (lf 8191291210914331230250) (lf 99517413531813)) (node (lf 68723570810925) (lf 8264916051025648255006) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241507) (lf 891811142040076302) (lf 15638241507) (lf 15638241507))) (node (node (lf 7600842271574581174410) (lf 3293453) (lf 8191147080333092323342) (lf 7600842271574581174410)) (node (lf 26941055131661) (lf 102263910203450) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115557105825) (lf 8855464068462118993960) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803301) (lf 1044933531652653104) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805780631) (lf 3277117) (lf 8781496937186935144468) (lf 10805780631)) (node (lf 97318524526737) (lf 810731505474502680) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040730831) (lf 9371810779537410097204) (lf 16040730831) (lf 16040730831)) (node (lf 70926084202545) (lf 5682263782215928414216) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 122606218076303) (lf 3375485) (lf 9445498665645463912480) (lf 122606218076303)) (node (lf 1368215) (lf 131951059927124) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 74774776741896) (lf 14967070875) (lf 14967070875)) (node (lf 974935) (lf 9445624753240890982408) (lf 974935) (lf 974935)))) (node (node (node (lf 13355786375) (lf 70926621089889) (lf 999902477677985804) (lf 13355786375)) (node (lf 15503532199) (lf 864783496760524840) (lf 8781587024572645507120) (lf 15503532199)) (node (lf 106115557073053) (lf 6862963506918730334248) (lf 106115557073053) (lf 106115557073053)) (node (lf 61029942616135) (lf 1044933529773604884) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1204243) (lf 3162395) (lf 8781587005880947834894) (lf 1204243)) (node (lf 12684992677) (lf 1116998270033264704) (lf 12684992677) (lf 12684992677)) (node (lf 15302459524) (lf 9150368781461153497132) (lf 15302459524) (lf 15302459524)) (node (lf 2056427) (lf 999907980940656710) (lf 2056427) (lf 2056427))) (node (node (lf 1270046982769172498) (lf 3211601) (lf 7305631313796454940698) (lf 1270046982769172498)) (node (lf 132503030800529) (lf 963857191340261406) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178546321) (lf 8855337980866691924032) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363505) (lf 7674539163777948139528) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 53330676293657) (lf 98965711314996) (lf 8781587015776552484896) (lf 53330676293657)) (node (lf 12416622761) (lf 8855220865286147522584) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 936847137911209992) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712016057) (lf 792711602964119564) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 92918464454791) (lf 141304224555201) (lf 1071984262045827084) (lf 92918464454791)) (node (lf 89464347826477860678582308) (lf 1008900883859898412) (lf 9445669817824467091516) (lf 89464347826477860678582308)) (node (lf 4228341807) (lf 8412499016312405999656) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 1112479278651703328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801187861) (lf 3375401) (lf 6051252713483388846100) (lf 46732801187861)) (node (lf 131403519221931) (lf 131950724382804) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120453641) (lf 9371810775139363586092) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980418733) (lf 1153057309192093790) (lf 16980418733) (lf 16980418733))) (node (node (lf 33537319477269) (lf 3293535) (lf 7305703371390492999706) (lf 33537319477269)) (node (lf 1466515) (lf 783720902826508332) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 9371954905720602493000) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 6936714436824497684488) (lf 2023669) (lf 2023669))) (node (node (lf 106113677893777) (lf 783709907374686232) (lf 7674692301558441803812) (lf 106113677893777)) (node (lf 94902964506261946789871642) (lf 6420241642551826022428) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332689952801) (lf 135800021008396) (lf 53332689952801) (lf 53332689952801)) (node (lf 14020102025499227619388) (lf 1044916484389896204) (lf 14020102025499227619388) (lf 14020102025499227619388)))))) (node (node (node (node (node (lf 155653) (lf 2072827) (lf 792718200033984524) (lf 155653)) (node (lf 123708011454609) (lf 963853892469833752) (lf 7674737337554715590692) (lf 123708011454609)) (node (lf 103916399583387) (lf 6641611578635998052380) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321425) (lf 98417699536908) (lf 15101321425) (lf 15101321425))) (node (node (lf 92919001391241) (lf 9482770506747171569856) (lf 6051198666989325418510) (lf 92919001391241)) (node (lf 97318121808009) (lf 1144008872681259052) (lf 9445777904215524180028) (lf 97318121808009)) (node (lf 8523341855) (lf 9371729708147047514152) (lf 8523341855) (lf 8523341855)) (node (lf 62129454243913) (lf 1071944679626792992) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 702645114753925252) (lf 3244331) (lf 7674566191972782178324) (lf 702645114753925252)) (node (lf 131403519221903) (lf 1026938372113596502) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012103) (lf 8855473077860397006892) (lf 15638012103) (lf 15638012103)) (node (lf 138554573095084) (lf 639585914816921608) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 10805813403) (lf 3490145) (lf 9445525683944693301274) (lf 10805813403)) (node (lf 64325524299813) (lf 1144008873016803372) (lf 64325524299813) (lf 64325524299813)) (node (lf 14967038151) (lf 9150620998433449492552) (lf 14967038151) (lf 14967038151)) (node (lf 2056439) (lf 8781388844198808289288) (lf 2056439) (lf 2056439)))) (node (node (node (lf 729663413244969092) (lf 141304358985919) (lf 1153009474127265804) (lf 729663413244969092)) (node (lf 29140078370853) (lf 1008892087766876188) (lf 8560081977201117233194) (lf 29140078370853)) (node (lf 68723570860085) (lf 1080949679992766492) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821409) (lf 130849266098188) (lf 17248821409) (lf 17248821409))) (node (node (lf 148436083138566) (lf 3383707) (lf 6493992582353198022670) (lf 148436083138566)) (node (lf 1342104577880981547) (lf 98965375320116) (lf 9445777922907221852254) (lf 1342104577880981547)) (node (lf 70922862469153) (lf 9371810772940340330536) (lf 70922862469153) (lf 70922862469153)) (node (lf 108807456308923179341512744) (lf 1153014971685560362) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 18143619768341) (lf 3359031) (lf 8191120062033862934548) (lf 18143619768341)) (node (lf 35737416622121) (lf 1144039659006836836) (lf 35737416622121) (lf 35737416622121)) (node (lf 15638012041) (lf 9150611976940543574062) (lf 15638012041) (lf 15638012041)) (node (lf 9372026984762366017742) (lf 5903597689503081414664) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 52231030431771) (lf 3359091) (lf 6493992592248802672672) (lf 52231030431771)) (node (lf 1515699) (lf 1008911879311720512) (lf 1515699) (lf 1515699)) (node (lf 136354475983048) (lf 9150666049822886068324) (lf 136354475983048) (lf 136354475983048)) (node (lf 8389566517) (lf 9445525674049088651272) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1543577607) (lf 70927023808609) (lf 1071950177184858124) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 1008893187278503966) (lf 8781695107665167712298) (lf 6641602578041397330052)) (node (lf 106115557187741) (lf 9371756724247253647390) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443580645) (lf 1071955127135223822) (lf 16443580645) (lf 16443580645))) (node (node (lf 114909770817679) (lf 3293455) (lf 7674692289463813898254) (lf 114909770817679)) (node (lf 26941055082509) (lf 1080966174479351866) (lf 26941055082509) (lf 26941055082509)) (node (lf 141300197630113) (lf 9298194933431208296488) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474212521) (lf 1153057306105086000) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12416393365) (lf 3440961) (lf 8560226080294565445652) (lf 12416393365)) (node (lf 106114751783057) (lf 774704907478728732) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040845519) (lf 8855473082258443518004) (lf 16040845519) (lf 16040845519)) (node (lf 70926083956785) (lf 7305577260705321746440) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 8191210140627843104910) (lf 3359103) (lf 7305757417884556427296) (lf 8191210140627843104910)) (node (lf 4362543157) (lf 1117015862554853472) (lf 4362543157) (lf 4362543157)) (node (lf 16980336797) (lf 666607519627640840) (lf 16980336797) (lf 16980336797)) (node (lf 2039929) (lf 8560289124092278980616) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13356032135) (lf 116061638510494949099438144) (lf 999907975236206604) (lf 13356032135)) (node (lf 1384489) (lf 1026913083346157608) (lf 8781695110963702595632) (lf 1384489)) (node (lf 139100905971869) (lf 8486276985408123666472) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407277777123) (lf 1112477079225761818) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10134659219) (lf 3359007) (lf 9445804900524521013262) (lf 10134659219)) (node (lf 61026184060971) (lf 1008916277022687304) (lf 61026184060971) (lf 61026184060971)) (node (lf 1468220762355195910) (lf 8486313016404165951532) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15772442795) (lf 999913478498795600) (lf 15772442795) (lf 15772442795))) (node (node (lf 8043618172539944263818) (lf 3375445) (lf 6493992588950267789338) (lf 8043618172539944263818)) (node (lf 8855301943827497320592) (lf 810740301567524904) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898670224) (lf 9150593972437638709312) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952529) (lf 6272613635771236352008) (lf 17248952529) (lf 17248952529))) (node (node (lf 88521357631641) (lf 117657408987222) (lf 6936741473815424745508) (lf 88521357631641)) (node (lf 16711688377) (lf 6862900449926877265948) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 1071955126732570632) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114833147) (lf 1044913185854963724) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 286739) (lf 17249050813) (lf 1044919782924828684) (lf 286739)) (node (lf 8265006124671624741008) (lf 1080947482781679640) (lf 8191291207615796346916) (lf 8265006124671624741008)) (node (lf 7010609527555859234970) (lf 8264952078723155656732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821471) (lf 103358119960588) (lf 17248821471) (lf 17248821471))) (node (node (lf 7379382255801213173892) (lf 3162371) (lf 8781316789903305113614) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 95666840436782) (lf 8781587036667273412678) (lf 128105521225897)) (node (lf 17114341567) (lf 8264952085320225423400) (lf 17114341567) (lf 17114341567)) (node (lf 57731273269289) (lf 936847139790258212) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 810733705035423876) (lf 3457325) (lf 6272631656766815633428) (lf 810733705035423876)) (node (lf 131404458746027) (lf 1135024763170685014) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912455614601) (lf 9372026947921477763116) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438291503) (lf 738665108095467528) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914654638229) (lf 3457383) (lf 8781496940485470027802) (lf 103914654638229)) (node (lf 103916265447573) (lf 1080959577745129518) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 1144046255204073556) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 7305676339897124077576) (lf 2056371) (lf 2056371)))) (node (node (node (lf 2483101701) (lf 140203773386943) (lf 891802890870751244) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 1116978478823964700) (lf 8191201138921783656490) (lf 88253503491431971867082756)) (node (lf 35738221977645) (lf 8855446047466539712540) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 140754065293324) (lf 15504023779) (lf 15504023779))) (node (node (lf 96216999387271) (lf 3260681) (lf 8781388847497343172622) (lf 96216999387271)) (node (lf 8633859947400709554314) (lf 1035926879670681652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 96718788228421268288176160) (lf 8855337967672552390696) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835916005) (lf 1112492473865175088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 31338296188949) (lf 3506487) (lf 7674638249566820237332) (lf 31338296188949)) (node (lf 62126769446953) (lf 1117024658312331376) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925339) (lf 9372026949020989390894) (lf 1925339) (lf 1925339)) (node (lf 9372026984762097385646) (lf 6936615357632695353352) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521357615247) (lf 3408249) (lf 8191093047033168429088) (lf 88521357615247)) (node (lf 2023609) (lf 1135012668878323776) (lf 2023609) (lf 2023609)) (node (lf 136354475868312) (lf 9298276037806919712880) (lf 136354475868312) (lf 136354475868312)) (node (lf 16712114357) (lf 8560136001704948105224) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 2617368583) (lf 70927023611969) (lf 936845484885409804) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 1116979578335592478) (lf 8191201142220318539824) (lf 8412526040113556504708)) (node (lf 139100906021045) (lf 8855473070163815612446) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241445) (lf 806237801720135700) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559497) (lf 3227925) (lf 9445579720543152078862) (lf 114910844559497)) (node (lf 97318390292645) (lf 900825487919087680) (lf 97318390292645) (lf 97318390292645)) (node (lf 9445602264933595480224) (lf 9298275998224501112872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835670185) (lf 1112511166368432188) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 8781650059574266019860) (lf 6789122479188201341064)) (node (lf 97318390276241) (lf 1008892088102420508) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 8265006138411358617658) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 8781316786604770230280) (lf 16175194345) (lf 16175194345))) (node (node (lf 18144022470681) (lf 3309953) (lf 8781496943784004911136) (lf 18144022470681)) (node (lf 4362543145) (lf 1144046256412147824) (lf 4362543145) (lf 4362543145)) (node (lf 138553499271324) (lf 806232303356608520) (lf 138553499271324) (lf 138553499271324)) (node (lf 13872528070710259417144) (lf 9445777875628221857800) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 40134926082057) (lf 141304359002305) (lf 999913472794427404) (lf 40134926082057)) (node (lf 31339370061861) (lf 1134999474403246120) (lf 8191246184813662093372) (lf 31339370061861)) (node (lf 9298023808194401697948) (lf 9371720700947792756776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143297191) (lf 891811142845382682) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220629) (lf 3277089) (lf 6493947549655459119124) (lf 1220629)) (node (lf 61027123585067) (lf 1117002668079775816) (lf 61027123585067) (lf 61027123585067)) (node (lf 1035945575865450695) (lf 7084387488397454164012) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175161517) (lf 1071971067906097203) (lf 16175161517) (lf 16175161517))) (node (node (lf 18143888236565) (lf 3539285) (lf 9445471640749164757018) (lf 18143888236565)) (node (lf 434227) (lf 1008898685172187176) (lf 434227) (lf 434227)) (node (lf 5839151123) (lf 9150666030031676768320) (lf 5839151123) (lf 5839151123)) (node (lf 132506789224625) (lf 7674566185375712411656) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88521357598865) (lf 131951060148336) (lf 8781415881189735350308) (lf 88521357598865)) (node (lf 1531963) (lf 8855148809891132719132) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 78068748238860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816747) (lf 720657306387382284) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204357) (lf 2072765) (lf 765699900402040844) (lf 1204357)) (node (lf 2885984291) (lf 711654512359882780) (lf 8560289139485441769508) (lf 2885984291)) (node (lf 9224227823600260169882) (lf 7084387479601361141788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843409) (lf 108863664209932) (lf 1843409) (lf 1843409))) (node (node (lf 7379454317793767399556) (lf 3260675) (lf 7674539167076483022862) (lf 7379454317793767399556)) (node (lf 8560081976655523119240) (lf 1035923581135798318) (lf 8781695123058330501190) (lf 8560081976655523119240)) (node (lf 12819226783) (lf 9371756729744811786280) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738633) (lf 1071946878650048548) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5838725143) (lf 3244337) (lf 7674584206371291693076) (lf 5838725143)) (node (lf 7010555477762724118670) (lf 1080987065200279648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15638077641) (lf 7084360467899201519662) (lf 15638077641) (lf 15638077641)) (node (lf 13503584177088541540398) (lf 891787497707765768) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 846764701413228692) (lf 3162479) (lf 8191291202118238208026) (lf 846764701413228692)) (node (lf 9002857885867424759972) (lf 864790094165835828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255833) (lf 8855473106447699329120) (lf 15101255833) (lf 15101255833)) (node (lf 9224480056518695862450) (lf 8781415865796572561416) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 10000343173) (lf 9445881518900173848766) (lf 1071946878649925644) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 774706006654812190) (lf 7674737340853250474026) (lf 88255274414894044026257412)) (node (lf 68723839311917) (lf 8855193846986918133790) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 806237801317482510) (lf 1876069) (lf 1876069))) (node (node (lf 6420178585566483398790) (lf 3195149) (lf 6936768483318561112078) (lf 6420178585566483398790)) (node (lf 1417261) (lf 1144013270727770164) (lf 1417261) (lf 1417261)) (node (lf 106115691323553) (lf 8855446054063609479208) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404841) (lf 936845487502917680) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10330428900450345598984) (lf 3440955) (lf 7674692292762348781588) (lf 10330428900450345598984)) (node (lf 11216124835161333678124) (lf 1144050654123114616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 663565) (lf 8265006135112823734324) (lf 663565) (lf 663565)) (node (lf 62129856913489) (lf 8559928836122088685576) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 105014166282383) (lf 3506553) (lf 7674611234566125731872) (lf 105014166282383)) (node (lf 1564839) (lf 1135017066924834888) (lf 1564839) (lf 1564839)) (node (lf 1794203) (lf 12013461516) (lf 1794203) (lf 1794203)) (node (lf 991351) (lf 8191246156226359771144) (lf 991351) (lf 991351)))) (node (node (node (lf 9597689991) (lf 70926889525345) (lf 1153018270220419084) (lf 9597689991)) (node (lf 6912548903) (lf 783718703467708456) (lf 9445624775231123537968) (lf 6912548903)) (node (lf 106115557138605) (lf 9372026940224896368670) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443547813) (lf 936847138716516372) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845489248256136) (lf 3424537) (lf 9445624756539425865742) (lf 936845489248256136)) (node (lf 12684992683) (lf 1026926277485690944) (lf 12684992683) (lf 12684992683)) (node (lf 1867976) (lf 8264925065921484406828) (lf 1867976) (lf 1867976)) (node (lf 9150666052578913616040) (lf 1153057306910392380) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1270031589472165906) (lf 3293511) (lf 6272613645666841002010) (lf 1270031589472165906)) (node (lf 132503030833297) (lf 774706006990356510) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595473) (lf 9298239979323086733370) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 6272586614173472079880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 53328528793625) (lf 92368641548328) (lf 8781541979780278698016) (lf 53328528793625)) (node (lf 8120639529) (lf 6641530511643681980440) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 1112485874110955528) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114361) (lf 720654007852449804) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 79791760605869319544422404) (lf 141304224751857) (lf 1044957166320730124) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 837764098019508268) (lf 8191291220809935880252) (lf 57727112224777)) (node (lf 4362592303) (lf 7379481348182792060968) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266164902) (lf 1044933530176258074) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 3227941) (lf 8559982885914686996500) (lf 29139004497941)) (node (lf 97318524510375) (lf 123154631229524) (lf 97318524510375) (lf 97318524510375)) (node (lf 1035945575865442438) (lf 8855301941074556616748) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980517093) (lf 1044957171353976926) (lf 16980517093) (lf 16980517093))) (node (node (lf 33537051025429) (lf 3162463) (lf 8781415875692177211418) (lf 33537051025429)) (node (lf 1482931) (lf 1116985076229275688) (lf 1482931) (lf 1482931)) (node (lf 186922681647124) (lf 9372062987713613070400) (lf 186922681647124) (lf 186922681647124)) (node (lf 958547) (lf 9445453616455050592264) (lf 958547) (lf 958547))) (node (node (lf 123708011454623) (lf 702645114081869848) (lf 8560081973902582349860) (lf 123708011454623)) (node (lf 67624059232283) (lf 7084306414808068325404) (lf 67624059232283) (lf 67624059232283)) (node (lf 9371950412022486253726) (lf 98416222961676) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16846119099) (lf 891794094777597964) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1335431) (lf 70927023595583) (lf 936836688792256524) (lf 1335431)) (node (lf 15235113123) (lf 810733704162213916) (lf 9445777891021384646692) (lf 15235113123)) (node (lf 35738222026781) (lf 9150449837458353291292) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101206689) (lf 122057803939852) (lf 15101206689) (lf 15101206689))) (node (node (lf 3020136461) (lf 3449251) (lf 7674566188674247294990) (lf 3020136461)) (node (lf 1400875) (lf 1144009972192886830) (lf 8781695128555888640080) (lf 1400875)) (node (lf 35738222010417) (lf 8486367057400671240232) (lf 35738222010417) (lf 35738222010417)) (node (lf 66528037642281) (lf 936842186350551082) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671546503) (lf 3391797) (lf 9445471637450629873684) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 1035953267949748324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15638012041) (lf 8412616113201252728878) (lf 15638012041) (lf 15638012041)) (node (lf 140203907735727) (lf 1071931485486940168) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52229017165839) (lf 3309935) (lf 8781650062872800903194) (lf 52229017165839)) (node (lf 466967) (lf 1080962876280012852) (lf 466967) (lf 466967)) (node (lf 16711950537) (lf 9298276029010826690656) (lf 16711950537) (lf 16711950537)) (node (lf 8121131093) (lf 7674638242969750470664) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1220741) (lf 70927023841393) (lf 891806189405683724) (lf 1220741)) (node (lf 125905692598437) (lf 864777999202385950) (lf 8560226092389193351210) (lf 125905692598437)) (node (lf 68723570810909) (lf 8264925058224903012382) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474425509) (lf 936847138313863182) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7600842271574514024582) (lf 3162383) (lf 8560081961807954444302) (lf 7600842271574514024582)) (node (lf 33538124898341) (lf 963872584167505978) (lf 33538124898341) (lf 33538124898341)) (node (lf 141300197728433) (lf 9150611973642008690728) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789388489) (lf 1071955129416925232) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268893321) (lf 3309885) (lf 7674737328758622568468) (lf 10268893321)) (node (lf 132503030849709) (lf 837753103238774808) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448463) (lf 8486403092794760036404) (lf 14027448463) (lf 14027448463)) (node (lf 62129856716849) (lf 5903624711100845686792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 122608365592719) (lf 3391869) (lf 7305703374689027883040) (lf 122608365592719)) (node (lf 2023591) (lf 1008923973939626070) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 135798812934152) (lf 14698569883) (lf 14698569883)) (node (lf 2040055) (lf 8191291192222633558024) (lf 2040055) (lf 2040055)))) (node (node (node (lf 10134610055) (lf 70926621089857) (lf 1044938474622779404) (lf 10134610055)) (node (lf 15503515811) (lf 900812293779554344) (lf 9445669811227397324848) (lf 15503515811)) (node (lf 139101174472877) (lf 7084324435803647606824) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731273252903) (lf 1044916485397217300) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812111379) (lf 3195163) (lf 9445669792535699652622) (lf 1812111379)) (node (lf 846773498580123812) (lf 1135012668542779456) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1867908) (lf 6862999537914772619308) (lf 1867908) (lf 1867908)) (node (lf 1925291) (lf 1044943977214443590) (lf 1925291) (lf 1925291))) (node (node (lf 120409073885339) (lf 3244369) (lf 7674566195271317061658) (lf 120409073885339)) (node (lf 132504104607889) (lf 1008893187614048286) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 1080969471202066496) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 8191047997842755108872) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10625612834976808796184) (lf 102264246198330) (lf 9445669802431304302624) (lf 10625612834976808796184)) (node (lf 12416622745) (lf 8855301930079440338968) (lf 12416622745) (lf 12416622745)) (node (lf 1576312652513853470) (lf 1112503466297262088) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 9445854497302812360888) (lf 846754799297871884) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 110510650499207) (lf 141303956250817) (lf 1153049056546455564) (lf 110510650499207)) (node (lf 89464347790445215167578120) (lf 1026915282369413164) (lf 8560289152679581302844) (lf 89464347790445215167578120)) (node (lf 4228341791) (lf 8486285992607378423848) (lf 4228341791) (lf 4228341791)) (node (lf 66527500755045) (lf 806241101060374560) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83417800140907063963435012) (lf 3424553) (lf 6272613642368306118676) (lf 83417800140907063963435012)) (node (lf 97318524477583) (lf 136348770959444) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259986953) (lf 1035922479140995116) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554573144292) (lf 1071984262045827123) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 33537319477261) (lf 3318163) (lf 7674638252865355120666) (lf 33537319477261)) (node (lf 1482805) (lf 810742500590780460) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 8486529204579442917448) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056437) (lf 7305649318299359805448) (lf 2056437) (lf 2056437))) (node (node (lf 123705863938193) (lf 810731505138958360) (lf 8191201135623248773156) (lf 123705863938193)) (node (lf 94905178124558541550665770) (lf 6641602571436743295004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329633) (lf 98417028366348) (lf 70925010329633) (lf 70925010329633)) (node (lf 14020102025499227619388) (lf 1071938082556772364) (lf 14020102025499227619388) (lf 14020102025499227619388)))))) (node (node (node (node (node (lf 286725) (lf 16980598973) (lf 846761396367736844) (lf 286725)) (node (lf 8264866511433774596240) (lf 1008889888743620632) (lf 8560181053094384680996) (lf 8264866511433774596240)) (node (lf 138001394393259) (lf 8855220867485170778140) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821471) (lf 135801094881292) (lf 17248821471) (lf 17248821471))) (node (node (lf 110511187435657) (lf 9482770506746634698944) (lf 7305577264003856629774) (lf 110511187435657)) (node (lf 128104984289445) (lf 810743599766863918) (lf 9445804925813288452156) (lf 128104984289445)) (node (lf 12953575611) (lf 6862999535715749363752) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243881) (lf 806237802793877540) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 810733705035423890) (lf 3260715) (lf 8191075026037589147668) (lf 810733705035423890)) (node (lf 96218744414351) (lf 1035945571368353878) (lf 96218744414351) (lf 96218744414351)) (node (lf 13490512009) (lf 9371981911925203976236) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 666607512983797768) (lf 1957999) (lf 1957999))) (node (node (lf 103914386186389) (lf 3514795) (lf 7674692296060883664922) (lf 103914386186389)) (node (lf 93091568025198314593337380) (lf 810743600102408238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038103) (lf 9150666034429723279432) (lf 14967038103) (lf 14967038103)) (node (lf 2023603) (lf 9445471630853560107016) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1089541) (lf 141304358887647) (lf 765702099425329164) (lf 1089541)) (node (lf 55528357437477) (lf 1026906486276390940) (lf 9445525692740786323498) (lf 55528357437477)) (node (lf 33539064438813) (lf 8265105201110486532124) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345375905) (lf 130853897093132) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 148437156880390) (lf 3178761) (lf 7305649321597894688782) (lf 148437156880390)) (node (lf 1342104577746755618) (lf 963869285632622644) (lf 9445804944504986124382) (lf 1342104577746755618)) (node (lf 96716463925156082222497824) (lf 900812290088566824) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108807751488355205487591464) (lf 1153019922307088426) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13745439023113) (lf 3408183) (lf 8560054943508725055508) (lf 13745439023113)) (node (lf 62125695688745) (lf 1080990363735162982) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794255) (lf 9150620984139798331438) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017710) (lf 6051171642093026263048) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 52228882882575) (lf 3391859) (lf 6936714450018637217824) (lf 52228882882575)) (node (lf 1564857) (lf 1026926277821235264) (lf 1564857) (lf 1564857)) (node (lf 123159665246360) (lf 9372026978707803340900) (lf 123159665246360) (lf 123159665246360)) (node (lf 7852433461) (lf 7305757404690416893960) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2617319431) (lf 70927023808577) (lf 1153014971685486604) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 1026907585788018718) (lf 9445777894319919530026) (lf 8412526040113757855906)) (node (lf 139101174472891) (lf 8264979101420431556638) (lf 139101174472891) (lf 139101174472891)) (node (lf 1908965) (lf 1153019920428040206) (lf 1908965) (lf 1908965))) (node (node (lf 114910844559503) (lf 3326223) (lf 8191201123528620867598) (lf 114910844559503)) (node (lf 33538393350157) (lf 1116994971498381370) (lf 33538393350157) (lf 33538393350157)) (node (lf 7121298999747529801888) (lf 9371981909726180720680) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136905372803273) (lf 936852088599216188) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805780617) (lf 3473729) (lf 8781587009179482718228) (lf 10805780617)) (node (lf 132504104607919) (lf 810733704497758236) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972559) (lf 9371981916323250487348) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161132323209296) (lf 7674512142180183867400) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 8191210140627843072142) (lf 3383707) (lf 7674692299359418548256) (lf 8191210140627843072142)) (node (lf 3825639465) (lf 1144037460319125600) (lf 3825639465) (lf 3825639465)) (node (lf 16980385949) (lf 1112470480947937288) (lf 16980385949) (lf 16980385949)) (node (lf 70926621122665) (lf 8781650052977196253192) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7305658333200028598407) (lf 141304359002361) (lf 1044943972181000204) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 1035920282600914984) (lf 9445777897618454413360) (lf 26940786663461)) (node (lf 139100905906333) (lf 8855211866882985787432) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777095) (lf 806241100657721370) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403094675) (lf 3178785) (lf 5903651739295679725588) (lf 10403094675)) (node (lf 34637904994319) (lf 1026930675532202056) (lf 34637904994319) (lf 34637904994319)) (node (lf 1468229558448218118) (lf 8855247897879028072492) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16846250155) (lf 1112511167710609488) (lf 16846250155) (lf 16846250155))) (node (node (lf 8043618171440365453450) (lf 3391829) (lf 7674584209669826576410) (lf 8043618171440365453450)) (node (lf 8855301943827497287824) (lf 837761899331797032) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1080987069898621072) (lf 9298167925027583557696) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248952497) (lf 6493974564656153624584) (lf 17248952497) (lf 17248952497))) (node (node (lf 88521357631633) (lf 123154967126112) (lf 7305676355290286866468) (lf 88521357631633)) (node (lf 12416524441) (lf 7084261378811794538524) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 1071931486091722760) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599019) (lf 1071934784021839884) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1161947396767268868) (lf 17249050813) (lf 1071941381091704844) (lf 1161947396767268868)) (node (lf 8265006124671490523280) (lf 1116976279800709144) (lf 8560226089090658467876) (lf 8265006124671490523280)) (node (lf 9224227824150620029098) (lf 8855247889082935050268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321377) (lf 103366105989132) (lf 15101321377) (lf 15101321377))) (node (node (lf 7379454313395251101828) (lf 3195139) (lf 9445399576558056931342) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 963865987097739310) (lf 9445669823322025230406) (lf 128104984289417)) (node (lf 12819325103) (lf 8486313014205142695976) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 1112503468176310308) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 3440943) (lf 6493992585651732906004) (lf 1237015)) (node (lf 131403384971407) (lf 1144031962425442390) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638012103) (lf 9298276000423524368428) (lf 15638012103) (lf 15638012103)) (node (lf 1648386740367253606) (lf 765686706262343688) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 10805813397) (lf 3539303) (lf 9445579727140221845530) (lf 10805813397)) (node (lf 103915996881045) (lf 1116988374764159022) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 7674611221371986198536) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1409392645) (lf 9445881521099734106334) (lf 936838887815544844) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 1134992877333479452) (lf 8560136020396645777450) (lf 88255274414894044227608610)) (node (lf 35738221977629) (lf 9371954881531346681884) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772475619) (lf 806225706689396750) (lf 15772475619) (lf 15772475619))) (node (node (lf 96217938927759) (lf 3293449) (lf 7674611224670521081870) (lf 96217938927759)) (node (lf 8633913991695816810634) (lf 1080962875944468532) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 96718788228421268019740704) (lf 9150485872852442087464) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608659657) (lf 891811144321777712) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 31337759285257) (lf 3522871) (lf 8191147083631627206676) (lf 31337759285257)) (node (lf 11215908654132681343016) (lf 1135039056821846128) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1794187) (lf 7084387492795500675124) (lf 1794187) (lf 1794187)) (node (lf 9372022478413690945710) (lf 7305550239107557474312) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606352326811) (lf 3424633) (lf 8560027928508030550048) (lf 122606352326811)) (node (lf 1564851) (lf 1144019868133081152) (lf 1564851) (lf 1564851)) (node (lf 1827035) (lf 9372063014101892137072) (lf 1827035) (lf 1827035)) (node (lf 16980549861) (lf 8781496930589865377800) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4764852231) (lf 70926889590897) (lf 999895880608120844) (lf 4764852231)) (node (lf 8412526040113757855876) (lf 1134993976845107230) (lf 9445579739234849751088) (lf 8412526040113757855876)) (node (lf 103916399599773) (lf 9371981904228622581790) (lf 103916399599773) (lf 103916399599773)) (node (lf 2007269) (lf 806241100255068180) (lf 2007269) (lf 2007269))) (node (node (lf 114910844690577) (lf 3277077) (lf 7674737325460087685134) (lf 114910844690577)) (node (lf 103915728511147) (lf 105562445086784) (lf 103915728511147) (lf 103915728511147)) (node (lf 9445602264933327044768) (lf 6641611587432091074604) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9150666052579048063144) (lf 1044938479656304700) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1269787) (lf 3162439) (lf 9445732846229017837588) (lf 1269787)) (node (lf 132503030833321) (lf 1080949682140479516) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 8855301948771138011194) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952559) (lf 9445399573259522048008) (lf 17248952559) (lf 17248952559))) (node (node (lf 35736342749213) (lf 83572548526104) (lf 9445579730438756728864) (lf 35736342749213)) (node (lf 4362543129) (lf 1135043455203901560) (lf 4362543129) (lf 4362543129)) (node (lf 16913219740) (lf 1112477078017802248) (lf 16913219740) (lf 16913219740)) (node (lf 17249018101) (lf 9445804897225986129928) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 9740061028098481635332) (lf 141304358904033) (lf 1044949469739221004) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 1144006673658003496) (lf 8560181066288524214332) (lf 26940786647049)) (node (lf 9298010295745849426076) (lf 6641611585233067819048) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266394310) (lf 936847139119169562) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 29138736029715) (lf 3326241) (lf 6936669407425293664276) (lf 29138736029715)) (node (lf 61026049810447) (lf 1135017066589290568) (lf 61026049810447) (lf 61026049810447)) (node (lf 963883583378350214) (lf 8855274919476792344620) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16980467941) (lf 1071971072536854608) (lf 16980467941) (lf 16980467941))) (node (node (lf 18143888236557) (lf 3359063) (lf 6936741468317866606618) (lf 18143888236557)) (node (lf 483379) (lf 1026913083681701928) (lf 483379) (lf 483379)) (node (lf 14698602707) (lf 9298239982621621616704) (lf 14698602707) (lf 14698602707)) (node (lf 141303419117745) (lf 8191075019440519381000) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 106113677910169) (lf 136349106659448) (lf 9445498667844487168036) (lf 106113677910169)) (node (lf 34638710399019) (lf 9297870667660967264284) (lf 34638710399019) (lf 34638710399019)) (node (lf 9371954918371161194654) (lf 98415820259340) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816731) (lf 738671705165299724) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 792721498568917004) (lf 1335429)) (node (lf 11476967587) (lf 756690508633669660) (lf 8781650068370359042084) (lf 11476967587)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 2105569) (lf 135802974158860) (lf 2105569) (lf 2105569))) (node (node (lf 1171595) (lf 3318163) (lf 9445426598155821203470) (lf 1171595)) (node (lf 8560118005452542083208) (lf 1080959577409585198) (lf 8560289163674697580624) (lf 8560118005452542083208)) (node (lf 17114325167) (lf 7084387486198430908456) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738601) (lf 1071955128611618852) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10268893331) (lf 3260721) (lf 8191093040436098662420) (lf 10268893331)) (node (lf 8781505959783715651750) (lf 1117015862219309152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027399305) (lf 8855247898978539700270) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740300070958) (lf 936823494652559368) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1302559) (lf 3211631) (lf 8560226083593100328986) (lf 1302559)) (node (lf 9002857885867424759956) (lf 900818891184865332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868617) (lf 9150666047623862812768) (lf 16711868617) (lf 16711868617)) (node (lf 2007157) (lf 9445498652451324379144) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074084997) (lf 9408965512754617893054) (lf 1153011673150554124) (lf 11074084997)) (node (lf 88255274414894044227608580) (lf 783713205909569566) (lf 8191246174918057443370) (lf 88255274414894044227608580)) (node (lf 68723839311901) (lf 9371702681051725103134) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328477483045) (lf 806241099852414990) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 7600770206283894702214) (lf 3244301) (lf 7305703364793423233038) (lf 7600770206283894702214)) (node (lf 26941055131685) (lf 864793392365174842) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197744801) (lf 9371954888128416448552) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915977) (lf 1112503468981616688) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10330428900450345582600) (lf 3506491) (lf 8191201126827155750932) (lf 10330428900450345582600)) (node (lf 11216124835161333661736) (lf 1144052853146370172) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027448519) (lf 8486367063997741006900) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 8781289765007005958152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122606352326799) (lf 3187075) (lf 8191120068630932701216) (lf 122606352326799)) (node (lf 1564823) (lf 1144024266179592264) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 74770213339144) (lf 14967070931) (lf 14967070931)) (node (lf 1040503) (lf 8560181037701221892104) (lf 1040503) (lf 1040503)))) (node (node (node (lf 10134560903) (lf 70926889525313) (lf 891816085010481164) (lf 10134560903)) (node (lf 6912598055) (lf 810740301231980584) (lf 8191291214212866113584) (lf 6912598055)) (node (lf 106115557138589) (lf 6420241649148895789096) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892455) (lf 1112503467102568468) (lf 1892455) (lf 1892455))) (node (node (lf 936845490254913678) (lf 3473689) (lf 8191291195521168441358) (lf 936845490254913678)) (node (lf 11879686309) (lf 1035933476740448320) (lf 11879686309) (lf 11879686309)) (node (lf 1638532) (lf 8486285994806401679404) (lf 1638532) (lf 1638532)) (node (lf 1958123) (lf 936857586157355078) (lf 1958123) (lf 1958123))) (node (node (lf 1270046982769180699) (lf 3342663) (lf 6493974574551758274586) (lf 1270046982769180699)) (node (lf 106114751733905) (lf 783713206245113886) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353737) (lf 9372026955618059157562) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 6493947543058389352456) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 53330676293663) (lf 94567664803884) (lf 8191291205416773091360) (lf 53330676293663)) (node (lf 8120639513) (lf 6420223625954293252120) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 891787497708085256) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249018089) (lf 738668406630367244) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 9740205152083657170950) (lf 141304224751809) (lf 1071978764487606284) (lf 9740205152083657170950)) (node (lf 31339370061833) (lf 864785695783780396) (lf 8560226102284798001212) (lf 31339370061833)) (node (lf 4362592287) (lf 783718699776720936) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 1071941381091909658) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 3260709) (lf 8781343814799604269076) (lf 46731190542357)) (node (lf 105015240155307) (lf 125353654517844) (lf 105015240155307) (lf 105015240155307)) (node (lf 1646665) (lf 9150449846254446313516) (lf 1646665) (lf 1646665)) (node (lf 16175112365) (lf 1071978764487606323) (lf 16175112365) (lf 16175112365))) (node (node (lf 33537051025421) (lf 3211615) (lf 9445498662346929029146) (lf 33537051025421)) (node (lf 1532083) (lf 1134999474738790440) (lf 1532083) (lf 1532083)) (node (lf 1531287650685304852) (lf 9372081002112122585152) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 811059) (lf 6272631650169745866760) (lf 811059) (lf 811059))) (node (node (lf 88521223381137) (lf 711652313336627224) (lf 9445525689442251440164) (lf 88521223381137)) (node (lf 34638576050203) (lf 7379454319987958022172) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 81371846574092) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 936830091722391564) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 1204363) (lf 115457138711704186634747998) (lf 999887084514967564) (lf 1204363)) (node (lf 1351717) (lf 837755301926486044) (lf 9445804912619148918820) (lf 1351717)) (node (lf 68723839311931) (lf 9298023790048298139676) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821409) (lf 135804584968204) (lf 17248821409) (lf 17248821409))) (node (node (lf 1206988891270258692) (lf 3482023) (lf 8560009904213916385294) (lf 1206988891270258692)) (node (lf 32438747504683) (lf 837768496066019380) (lf 9445777915210640457808) (lf 32438747504683)) (node (lf 35738221944865) (lf 8855301938875533361192) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129453998121) (lf 936847140192911402) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14429708439) (lf 3424565) (lf 6936741465019331723284) (lf 14429708439)) (node (lf 8781505959233624260750) (lf 1080989264223535204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638077641) (lf 8486403089496225153070) (lf 15638077641) (lf 15638077641)) (node (lf 140203773485231) (lf 1152996279987568648) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17044242358287) (lf 3342703) (lf 8781695098869074690074) (lf 17044242358287)) (node (lf 417815) (lf 864793392700719162) (lf 417815) (lf 417815)) (node (lf 15101141145) (lf 9372063005305799114848) (lf 15101141145) (lf 15101141145)) (node (lf 8121131061) (lf 8191147077034557440008) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1351813) (lf 70927023841377) (lf 936842186350477324) (lf 1351813)) (node (lf 125906229469349) (lf 900806796221415454) (lf 8781587021274110623786) (lf 125906229469349)) (node (lf 95507501207548606221221916) (lf 8486285987109820284958) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876195) (lf 1112503466699915278) (lf 1876195) (lf 1876195))) (node (node (lf 88520417992841) (lf 3211535) (lf 8781442890692871716878) (lf 88520417992841)) (node (lf 24741897609229) (lf 1008908580441292858) (lf 24741897609229) (lf 24741897609229)) (node (lf 141300197728417) (lf 9298185926231953539112) (lf 141300197728417) (lf 141300197728417)) (node (lf 132506789388457) (lf 1153018270220443696) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805780629) (lf 3350935) (lf 8191246162823429537812) (lf 10805780629)) (node (lf 106114751783081) (lf 1080947483117223960) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972615) (lf 8855446060660679245876) (lf 14966972615) (lf 14966972615)) (node (lf 70926084153425) (lf 6051198663690790535176) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7010483411371519295630) (lf 3416479) (lf 7674638256163890004000) (lf 7010483411371519295630)) (node (lf 2023575) (lf 1144031962760986710) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 806222407751811080) (lf 16846119067) (lf 16846119067)) (node (lf 2089207) (lf 8560226073697495678984) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11208351879) (lf 70926620958785) (lf 1071960072789655564) (lf 11208351879)) (node (lf 15503581351) (lf 92368305553448) (lf 8560289146082511536176) (lf 15503581351)) (node (lf 139101174472861) (lf 7379472340983537303592) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029808136231) (lf 1071938082557026324) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812127763) (lf 3244315) (lf 9445732842930482954254) (lf 1812127763)) (node (lf 1433647) (lf 1144019867797536832) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 7084360466799689891884) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 1071965574978715718) (lf 16040943843) (lf 16040943843))) (node (node (lf 120409073901723) (lf 3260753) (lf 8191075029336124031002) (lf 120409073901723)) (node (lf 7084346957107568115856) (lf 1144001176435408926) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1080987069898670280) (lf 8855401031261475225664) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17248952553) (lf 8559982879317617229832) (lf 17248952553) (lf 17248952553))) (node (node (lf 10625756950164884652056) (lf 105562781081664) (lf 8560289137286418513952) (lf 10625756950164884652056)) (node (lf 16711622837) (lf 8855446045267516456984) (lf 16711622837) (lf 16711622837)) (node (lf 1576329145255452702) (lf 1044933528968298504) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 2056315) (lf 891790796242665484) (lf 2056315) (lf 2056315)))) (node (node (node (lf 84122371432581) (lf 141303956119745) (lf 1153052355081388044) (lf 84122371432581)) (node (lf 89464347826477860678582280) (lf 1080958477897957420) (lf 8781650081564498575420) (lf 89464347826477860678582280)) (node (lf 8523341883) (lf 8855220874082240544808) (lf 8523341883) (lf 8523341883)) (node (lf 57731273498697) (lf 936847139521822752) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980840616371454885892) (lf 3457321) (lf 6493974571253223391252) (lf 83418980840616371454885892)) (node (lf 131403519221927) (lf 138547794247764) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874249) (lf 8855446056262632734764) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957100675244) (lf 1071984266676387944) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 33537050976269) (lf 3342687) (lf 8191147086930162090010) (lf 33537050976269)) (node (lf 33538930286629) (lf 864785696119324716) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419007622332438) (lf 8855464086054305038408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007267) (lf 7674584199774221926408) (lf 2007267) (lf 2007267))) (node (node (lf 123708011454621) (lf 837753102903230488) (lf 8560136017098110894116) (lf 123708011454621)) (node (lf 94905178124558541550665754) (lf 6862963500321660567580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010214945) (lf 135800423710732) (lf 70925010214945) (lf 70925010214945)) (node (lf 1711436586065756220) (lf 1153002877057400844) (lf 1711436586065756220) (lf 1711436586065756220)))))) (node (node (node (node (node (lf 155655) (lf 17249050869) (lf 891797393312530444) (lf 155655)) (node (lf 8265006124671624773784) (lf 1026904287253135384) (lf 8781541981979301953572) (lf 8265006124671624773784)) (node (lf 105015911211163) (lf 6862999529118679597084) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 98418102239244) (lf 15101321377) (lf 15101321377))) (node (node (lf 110512261177481) (lf 9482770504547611443392) (lf 7674512145478718750734) (lf 110512261177481)) (node (lf 128104447385737) (lf 837765197531136046) (lf 8191291226307494019142) (lf 128104447385737)) (node (lf 12953575599) (lf 7084360464600666636328) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755017) (lf 806241101328810020) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 810731505810817156) (lf 3309867) (lf 8560009907512451268628) (lf 810731505810817156)) (node (lf 131403384971431) (lf 1080981567642140758) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027399367) (lf 9150666019036560490540) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574823) (lf 693629111150673928) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537361557) (lf 3539297) (lf 8191201130125690634266) (lf 10537361557)) (node (lf 93091568025198314593337364) (lf 864786795630952494) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430036119) (lf 9372026963314640552008) (lf 14430036119) (lf 14430036119)) (node (lf 2056419) (lf 6494019600652427411464) (lf 2056419) (lf 2056419)))) (node (node (node (lf 872488965) (lf 141304358887615) (lf 792723697592205324) (lf 872488965)) (node (lf 55528894308389) (lf 1035913685531148316) (lf 7305757423382114566186) (lf 55528894308389)) (node (lf 68723570860077) (lf 9371909845535072895004) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 135805658841100) (lf 1859683) (lf 1859683))) (node (node (lf 148437157003279) (lf 3211529) (lf 7674584203072756809742) (lf 148437157003279)) (node (lf 102816082665643) (lf 1008905281906409524) (lf 102816082665643) (lf 102816082665643)) (node (lf 96718788228421268288241712) (lf 8412616109902717845544) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751488355205353373736) (lf 1153014971686117418) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 18143619768329) (lf 3424567) (lf 9445498659048394145812) (lf 18143619768329)) (node (lf 35737416605737) (lf 1117019160754192486) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925327) (lf 9371981913024715604014) (lf 1925327) (lf 1925327)) (node (lf 8855513644349823500462) (lf 6272532570977943535624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 52231030431759) (lf 3252619) (lf 7305649331493499338784) (lf 52231030431759)) (node (lf 1515687) (lf 1080969473349779520) (lf 1515687) (lf 1515687)) (node (lf 136354475983000) (lf 9150666050922397696102) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980582645) (lf 7674692286165279014920) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4764803079) (lf 70927023743073) (lf 846773490995822604) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 1035914785042776094) (lf 9445804915917683802154) (lf 8412490009117514285188)) (node (lf 103916399665325) (lf 8855446048566051340318) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638241445) (lf 1152999578523328526) (lf 15638241445) (lf 15638241445))) (node (node (lf 97317584773257) (lf 3391763) (lf 8560136005003482988558) (lf 97317584773257)) (node (lf 33538124849165) (lf 1135009370007896122) (lf 33538124849165) (lf 33538124849165)) (node (lf 9445602264933595545776) (lf 9150666016837537234984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136905372803241) (lf 1112503469786923068) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12416458905) (lf 3506497) (lf 9445669795834234535956) (lf 12416458905)) (node (lf 132503030849681) (lf 837755302262030364) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040714383) (lf 9298239976024551850036) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323209264) (lf 8191020976244990836744) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 8191210140077751713934) (lf 3506559) (lf 8191201133424225517600) (lf 8191210140077751713934)) (node (lf 3825639449) (lf 1117024658647875696) (lf 3825639449) (lf 3825639449)) (node (lf 16913268954) (lf 806229004821676040) (lf 16913268954) (lf 16913268954)) (node (lf 13872528070710259515448) (lf 9445732839631948070920) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1122313) (lf 141304359002353) (lf 1071965570347876364) (lf 1122313)) (node (lf 26940786663433) (lf 1080956278874701864) (lf 9445804919216218685488) (lf 26940786663433)) (node (lf 7084401006900703232156) (lf 9150359772062875484200) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777063) (lf 846775146571595802) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3211553) (lf 6051225691885624573972) (lf 14161191059)) (node (lf 61026184060943) (lf 1035937874786959432) (lf 61026184060943) (lf 61026184060943)) (node (lf 1468229559387742214) (lf 9297969755648862617644) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16175161573) (lf 1044949474772582480) (lf 16175161573) (lf 16175161573))) (node (node (lf 8043618172539877081226) (lf 3424597) (lf 8560027925209495666714) (lf 8043618172539877081226)) (node (lf 8855301943827363070096) (lf 864783497096069160) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1728595) (lf 9371954901322555981888) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 6936696422425988169736) (lf 16174948529) (lf 16174948529))) (node (node (lf 106113677910173) (lf 125353990381668) (lf 7674611236765148987428) (lf 106113677910173)) (node (lf 16711622825) (lf 7895918118056491204636) (lf 16711622825) (lf 16711622825)) (node (lf 140202699514015) (lf 1112519958971924488) (lf 140202699514015) (lf 140202699514015)) (node (lf 16980599003) (lf 1152999578522468364) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1106053) (lf 2072821) (lf 1153006175592333324) (lf 1106053)) (node (lf 1335331) (lf 1134990678310223896) (lf 8781587017975575740452) (lf 1335331)) (node (lf 9224227824150620029082) (lf 9150395794262824747036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490641) (lf 103362079457292) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 5903651735997144842254) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 1008901983371526190) (lf 8781650087062056714310) (lf 6789194545579406164104)) (node (lf 12819325087) (lf 8855247895680004816936) (lf 12819325087) (lf 12819325087)) (node (lf 62129454227529) (lf 1044933530847346724) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2080579607) (lf 3178801) (lf 6936714443421567451156) (lf 2080579607)) (node (lf 131403384938639) (lf 1026943869671735392) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512009) (lf 9372062976718496792620) (lf 13490512009) (lf 13490512009)) (node (lf 1648379043718676526) (lf 792708304429219848) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 12684894365) (lf 3211625) (lf 7674737332057157451802) (lf 12684894365)) (node (lf 134702859460757) (lf 1144009972528431150) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255881) (lf 9372026971011221946454) (lf 15101255881) (lf 15101255881)) (node (lf 1859763) (lf 8191120055436793167880) (lf 1859763) (lf 1859763)))) (node (node (node (lf 2483134469) (lf 9445881521099734106302) (lf 999889283538255884) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1144000076588236828) (lf 8781496949281563050026) (lf 88255274378863047984037892)) (node (lf 68723839311925) (lf 9150666010240467468316) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 806229005224329230) (lf 15504007331) (lf 15504007331))) (node (node (lf 113810124972175) (lf 3326217) (lf 8560054940210190172174) (lf 113810124972175)) (node (lf 8633913990596238000266) (lf 1116991672963498036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115691421873) (lf 1144006672785244200) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608659625) (lf 936845484885434416) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10330428900450345598996) (lf 3359035) (lf 9445525680646158417940) (lf 10330428900450345598996)) (node (lf 91882494649641645491191848) (lf 1144046256076603504) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1925259) (lf 8264979113515059462196) (lf 1925259) (lf 1925259)) (node (lf 1974385) (lf 7674485120582419595272) (lf 1974385) (lf 1974385))) (node (node (lf 88521357582479) (lf 3449251) (lf 8781388857392947822624) (lf 88521357582479)) (node (lf 1466535) (lf 1080973871396290632) (lf 1466535) (lf 1466535)) (node (lf 1794259) (lf 9372081028500401651824) (lf 1794259) (lf 1794259)) (node (lf 16980549813) (lf 9445579717244617195528) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4764917767) (lf 70926889590881) (lf 1044931877552914444) (lf 4764917767)) (node (lf 1368103) (lf 1144001176099864606) (lf 7674737344151785357360) (lf 1368103)) (node (lf 139100906021037) (lf 9150666011339979096094) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547813) (lf 792714906264010772) (lf 16443547813) (lf 16443547813))) (node (node (lf 792721505079378056) (lf 3375385) (lf 8560181040999756775438) (lf 792721505079378056)) (node (lf 11879686315) (lf 963875882702389312) (lf 11879686315) (lf 11879686315)) (node (lf 9445602263833815416992) (lf 7084333445201925619756) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8855486620552901755048) (lf 1071960072789655603) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 32437673631771) (lf 3211591) (lf 8781695095570539806740) (lf 32437673631771)) (node (lf 106114751766673) (lf 1144000076923781148) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513271053890756680) (lf 8855446063959214129210) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194321) (lf 5903651732698609958920) (lf 16175194321) (lf 16175194321))) (node (node (lf 53328528793629) (lf 85771571781660) (lf 7674737335355692335136) (lf 53328528793629)) (node (lf 8120705081) (lf 1144050654458658936) (lf 8120705081) (lf 8120705081)) (node (lf 16913268892) (lf 806234502379896840) (lf 16913268892) (lf 16913268892)) (node (lf 16712114409) (lf 666610811518697484) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 9740205143286557491204) (lf 141304358904001) (lf 1071971067906097164) (lf 9740205143286557491204)) (node (lf 57727649128485) (lf 783720902490964012) (lf 8781541995173441486908) (lf 57727649128485)) (node (lf 1564735) (lf 6862972514117985091624) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 1112503467505221658) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 29139004465171) (lf 3178789) (lf 7674539170375017906196) (lf 29139004465171)) (node (lf 91276186993368266130636814) (lf 1144024265844047944) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1035941177416278150) (lf 9297996777246626889772) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15772459181) (lf 1112519963803762768) (lf 15772459181) (lf 15772459181))) (node (node (lf 33537319477275) (lf 3408215) (lf 7674611231267590848538) (lf 33537319477275)) (node (lf 417827) (lf 1035920282936459304) (lf 417827) (lf 417827)) (node (lf 119861130453138) (lf 9372026958916594040896) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445818464106941382832) (lf 8560009900915381501960) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 106113677910161) (lf 138548129915004) (lf 7674638258362913259556) (lf 106113677910161)) (node (lf 34638710399003) (lf 9371657643955939688476) (lf 34638710399003) (lf 34638710399003)) (node (lf 9371954918371161129118) (lf 78073311641612) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 792714901499052044) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1138823) (lf 70927023824991) (lf 846764694902669324) (lf 1138823)) (node (lf 15235063971) (lf 774704907143184412) (lf 9445732855025110859812) (lf 15235063971)) (node (lf 35738222026805) (lf 8412580074508629049372) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843361) (lf 114361222430732) (lf 1843361) (lf 1843361))) (node (node (lf 1269899) (lf 3326211) (lf 6051252710184853962766) (lf 1269899)) (node (lf 8560118009301034123400) (lf 1116988374428614702) (lf 8781650092559614853200) (lf 8560118009301034123400)) (node (lf 17114325151) (lf 9297996775047603634216) (lf 17114325151) (lf 17114325151)) (node (lf 57731139051561) (lf 806241101731463210) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10671562903) (lf 3309873) (lf 8560027921910960783380) (lf 10671562903)) (node (lf 8781442908838841073806) (lf 1135030260728823904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1908937) (lf 8855274920576303972398) (lf 1908937) (lf 1908937)) (node (lf 140203907735783) (lf 999873890375270408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18144022454287) (lf 3260783) (lf 8781587012478017601562) (lf 18144022454287)) (node (lf 9002839869819446395028) (lf 1008905282241953844) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430052505) (lf 9298240000213807661152) (lf 14430052505) (lf 14430052505)) (node (lf 8389599349) (lf 6936768480020026228744) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1122437) (lf 2105473) (lf 792726996127137804) (lf 1122437)) (node (lf 125905424130211) (lf 810734803673841694) (lf 9445624771932588654634) (lf 125905424130211)) (node (lf 33538661785629) (lf 6641602572536254922782) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241507) (lf 846775145766289422) (lf 15638241507) (lf 15638241507))) (node (node (lf 7600842263877932630150) (lf 3260685) (lf 7674638246268285353998) (lf 7600842263877932630150)) (node (lf 33538393350187) (lf 900822189384204346) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115557171377) (lf 8486529186987256873000) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608430249) (lf 999897535378866224) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893333) (lf 3178813) (lf 8560136008302017871892) (lf 10268893333)) (node (lf 106114751783085) (lf 783709907710230552) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 8855301945472603127860) (lf 14966989007) (lf 14966989007)) (node (lf 70926084202577) (lf 9445372551661757775880) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122608365609119) (lf 3219847) (lf 8560054950105794822176) (lf 122608365609119)) (node (lf 2023615) (lf 126453501706324) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 98415417589768) (lf 16846151899) (lf 16846151899)) (node (lf 974951) (lf 8781541966586139164680) (lf 974951) (lf 974951)))) (node (node (node (lf 11208302727) (lf 70926889394241) (lf 936852081955274764) (lf 11208302727)) (node (lf 11745435815) (lf 837761898996252712) (lf 8560226095687728234544) (lf 11745435815)) (node (lf 139101174472885) (lf 6641602578033813061672) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731273482311) (lf 999897533499818004) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 936845490254913672) (lf 3490073) (lf 8560226076996030562318) (lf 936845490254913672)) (node (lf 12685025453) (lf 1080969473014235200) (lf 12685025453) (lf 12685025453)) (node (lf 15302459524) (lf 8855220876281263800364) (lf 15302459524) (lf 15302459524)) (node (lf 1925347) (lf 1112503470458011718) (lf 1925347) (lf 1925347))) (node (node (lf 1270046982634954770) (lf 3178833) (lf 6936696432321592819738) (lf 1270046982634954770)) (node (lf 132504104607913) (lf 837756401773658142) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085524113) (lf 8265042170506912530496) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363537) (lf 6936669400828223897608) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 35736342732825) (lf 95667176431662) (lf 8560226086891635212320) (lf 35736342732825)) (node (lf 12953526453) (lf 9371702677753190219800) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 891787500996575240) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956185273) (lf 765690004797243404) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9740205152083657170948) (lf 141304224686273) (lf 1153043558988234764) (lf 9740205152083657170948)) (node (lf 57727649128457) (lf 94567328809004) (lf 8781587031169715273788) (lf 57727649128457)) (node (lf 8523358271) (lf 8264925063722461151272) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 1071955127940530202) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3309861) (lf 9445426601454356086804) (lf 46732801155093)) (node (lf 97318524510351) (lf 126453166162004) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874311) (lf 9298023798844391161900) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980517037) (lf 1071978769118249054) (lf 16980517037) (lf 16980517037))) (node (node (lf 18143888187405) (lf 3277151) (lf 6936768489915630878746) (lf 18143888187405)) (node (lf 1466531) (lf 1144006673993547816) (lf 1466531) (lf 1466531)) (node (lf 186924762046484) (lf 8855446071655795523656) (lf 186924762046484) (lf 186924762046484)) (node (lf 111830139851395718072385586) (lf 6493992579054663139336) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 106113677893785) (lf 756688309610414104) (lf 7305757420083579682852) (lf 106113677893785)) (node (lf 67623924883483) (lf 8264898035527627112476) (lf 67623924883483) (lf 67623924883483)) (node (lf 70925010329681) (lf 98416625664012) (lf 70925010329681) (lf 70925010329681)) (node (lf 2072701) (lf 999880487445102604) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335435) (lf 115457138711704186634616894) (lf 1044923081459761164) (lf 1335435)) (node (lf 24741763391523) (lf 864776899690758172) (lf 7305703380186586021930) (lf 24741763391523)) (node (lf 33539064504365) (lf 9371810766343270563868) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821457) (lf 127555362160652) (lf 17248821457) (lf 17248821457))) (node (node (lf 1171471) (lf 3514795) (lf 8781370833098833657870) (lf 1171471)) (node (lf 10994520702001000833058) (lf 864790093830291508) (lf 9445804936808404729936) (lf 10994520702001000833058)) (node (lf 70922862567473) (lf 9150449844055423057960) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500509225) (lf 1044933531249999914) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7895918115861830975622) (lf 3506485) (lf 7305676346494193844244) (lf 7895918115861830975622)) (node (lf 1450033) (lf 1117018061242564708) (lf 1450033) (lf 1450033)) (node (lf 14027399305) (lf 9150485876150976970798) (lf 14027399305) (lf 14027399305)) (node (lf 140203773452463) (lf 5460875831733246869512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915351) (lf 3457393) (lf 9445804907121590779930) (lf 52228882915351)) (node (lf 516119) (lf 1080966174814896186) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 8855473108646722584676) (lf 16711950489) (lf 16711950489)) (node (lf 8389566565) (lf 8560081958509419560968) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1105927) (lf 70927023841345) (lf 999892582073188364) (lf 1105927)) (node (lf 125905424130181) (lf 86870747414558) (lf 9445669807928862441514) (lf 125905424130181)) (node (lf 95509714830349899516968988) (lf 8855220868584682405918) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369789605) (lf 999897533097164814) (lf 15369789605) (lf 15369789605))) (node (node (lf 114908697059465) (lf 3244303) (lf 9445525677347623534606) (lf 114908697059465)) (node (lf 33538124898317) (lf 1026922978950807610) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115288670369) (lf 8855473075661373751336) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899593) (lf 1153019922709741616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101715094446217) (lf 3375425) (lf 8781541973183208931348) (lf 101715094446217)) (node (lf 97318524493969) (lf 711654512695427100) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714439) (lf 9298167918430513791028) (lf 16040714439) (lf 16040714439)) (node (lf 70926084153393) (lf 6493920521460625080328) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 8191075032088930599054) (lf 3441021) (lf 8781442900588476366880) (lf 8191075032088930599054)) (node (lf 9076653869361316282518) (lf 1035951069262037088) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16980386011) (lf 1112467182413004808) (lf 16980386011) (lf 16980386011)) (node (lf 2023655) (lf 8781587002582412951560) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13355835527) (lf 70926084087873) (lf 1153024867290284044) (lf 13355835527)) (node (lf 15503515783) (lf 963862688562855976) (lf 8781650074967428808752) (lf 15503515783)) (node (lf 103915996946589) (lf 8264916056523206393896) (lf 103915996946589) (lf 103915996946589)) (node (lf 108203214782563847118798886) (lf 1071955127537877012) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570256915) (lf 3277083) (lf 8781695092272004923406) (lf 5570256915)) (node (lf 26941189349415) (lf 109960491597896) (lf 26941189349415) (lf 26941189349415)) (node (lf 56630687899719) (lf 7379508371979579588652) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846282987) (lf 1112519963132674118) (lf 16846282987) (lf 16846282987))) (node (node (lf 6862900449933387776138) (lf 3293521) (lf 8560009910810986151962) (lf 6862900449933387776138)) (node (lf 8855301943827497320616) (lf 774711504548495400) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1008921229322158224) (lf 8412724209487914467392) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175145169) (lf 9445426594857286320136) (lf 16175145169) (lf 16175145169))) (node (node (lf 10625756967207516225564) (lf 109960827592776) (lf 9445732852826087604256) (lf 10625756967207516225564)) (node (lf 12953526441) (lf 9372026936926361485336) (lf 12953526441) (lf 12953526441)) (node (lf 1576329145188270110) (lf 1112516660436992008) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 8523849851) (lf 936826793187459084) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 92918464454789) (lf 141303419248833) (lf 5682263785514463297550) (lf 92918464454789)) (node (lf 89464347826477860678565896) (lf 1116987274916986924) (lf 9445732868219250393148) (lf 89464347826477860678565896)) (node (lf 4228243487) (lf 9150368779262130241576) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498665) (lf 1112503467907874848) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516339658901) (lf 3162411) (lf 6936696429023057936404) (lf 99516339658901)) (node (lf 105015240155279) (lf 139647305891924) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399367) (lf 9150593961442522431532) (lf 14027399367) (lf 14027399367)) (node (lf 138554573144236) (lf 1112519965414375528) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 88521223397525) (lf 3375457) (lf 8560081968405024210970) (lf 88521223397525)) (node (lf 31339638464533) (lf 900814493138354220) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038163) (lf 9150611991234194735176) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 8191093033839028895752) (lf 2007251) (lf 2007251))) (node (node (lf 106113677861009) (lf 864774700667502616) (lf 8781496945983028166692) (lf 106113677861009)) (node (lf 94905178124557991190806554) (lf 7084324429206577840156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450596896) (lf 98417296834572) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1711438235534524476) (lf 720660604922314764) (lf 1711438235534524476) (lf 1711438235534524476)))))))
set_option maxRecDepth 524288 in
private def p38507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c0808467044603cc887537f8fb21cbc2978ad113fe4dfc35f86fca6ff2b54294801709de2b2c2a6806b1bb23ec41df84df0b0a2b3a9bec52d0a5207ac2cc85eaa6f702540699372a6f314b42948097012a005c0088523011e04ec2cc81bd0bd54d9624a87bd10621e2c9b25371a6d615ec9b8937313da4dde00893758b3613529b9c9dd10be27929b8c09501a2148c9ae536fa6de217c4298adaa6df2b4442a8b16a6db2b6442f8b14a6d715ec39793698a524d9e28e86b0a6cb025c04a801d002e125441981c305fa047c1df534781ea1aee04b8f390d763cea953c4df227d1aee0b68f048af714a4953857b0a3a1dac358c6130ab915ee95386b10a5e14a400886bb0af61d5459593458e4e1ad49a248fb913e235a35dca97268e2a522bdd2a7063e19dc04c8097012a15ec5348b2b04a24d8457585230d762c7c4f6835306b6034453f8ad9039208941e5847304f223ec44d8943094a1054219841916624cbc56253638bca071a9b0c4f526bb004426a46c586ea1ef43f787928af74a9c35880110d8a15ea538ca71044a088c5544a7194f6089c538535b95a6089453a4b2586e60e4a2bdc31f14ce09442bd809500ce27ac06881c900222be426a87cf0fb21eec33b859b0d6a16842ca8b13164a282c58387b702224d6c451896d257617442ea85d314922cbc24b8832a6b70f4446788f9025e09e407580f7043a2ab499dc373072d15ee5338251063e19dc00b80110af64d6c2cf933aa6b70c7c00b801126b64d7404680c726bf4d4429680970b8e17240c9846508ba0d7a9aec52d012a27ac9ac80d0a6b7299c128801700224cee505808f07a209f447e889d11aa27ac57c809501a207240998135021e03d452481e5145115ee33b859b0d6a16842ca8b13164a282c57c8b070f6e0f442b4811104fa23e447e88a3113a25b446a857b0bf604ca953d2a726754d660fa85c8a6af29ac52c885714c14d565028a0f10ae27fa9a9c9df00d627329a8c01700224d3e0a0808ea69b2cc4599883f15b14d2e3f083fb86da0fea953c75f26951b1635c86c509ad1ac635892a726761d4c9a5d34726964d044f6534b812a005c00889ed01a64d26291808ea68f1ae43628318a6830254069814501a94cee2948095002e0044595933b2682023c046859f028a157406a53418a5202544f580cf01a64cf6310855ca6770254291851d01a627aa953c6b10e0a14b4294809506021d545338b2b0f764cec03392a715d201ac50589eb0b32167c1a1855d16262b5c068884b10ae07ac5978b2d0bd61f8c41852a7863e19dc35a86bf0b422c9458e8a0b0f6e094c1e892a713d6262419c88a314fa23e41128278a6771d54533831f0e0a19dc99d8ae90d6a1afc2d08b25163a282c3db825307a24a9c13e8989138a23e299dc7bb0eaa299c180831f0e0a19dc297852926761aac3918b250f6e094c4f5834315ae0f2c13e88f911fa228c44e898911aa198426f8b070b2216645898a0b10ae076459681330fc6043c41885e514911ac604c809500220c5c9a084f5267a1ac459593458d56135a358c3470d6227b29a0c099012a0c5c9a0834713da1b144ef53418132025418b8b2b15d21eec2cd8b1326822b5c1a189eaa67b026404a8317063e19dc99d933d14ce2cac59282530f761edc4f5834315ae0f2c9a08b130b3e16445058af9160e01ac08884df0ad209f42be88f9268727144b6534190ae212c5968b2f092a4cfe3f1882ea67b0d1c35c89eca67713d418cc01109ad0c5e18b83b306314ce636d9334a66f185c09e818d04194cd604c8215055523364cc88cca66716cc0b0439186e60e42998cbf3190e108464a532f86ea1fa4208532d86ea102a995c473095a0e8496c893e899f1efc12d862f0cdd132e26783a50995327e6518c991086327a994cd671b32216c6ce5327874a0ecc14a4dab9ad636ac41f8daca64b06342e4487190e2122c41853238b0613b24c8c6a3112b22544c8532187be0a5c98fc3b3098d0bc6178890d874224344d78926a63b2ccc58a884b15b14c6e1ef83e504150a6612c867285270a4c1d38298822b045c08a85eb0a5a008a98cc095016d4c5e343869f14c94c5612e93138c5619ba988ca5b0d122b9a987c331261b22cc4db8910a61713ec9715309936a23fa983c2f90e4d240613b8330911f223c48082a0a60b065c981c04d01454c06139822ea5ff00ac1398070a5fb225448352fb8ece158a47bc97b11ed4be62da8792a5ef1d3c36a86fca5eb4b1415052f3936e2402978c04101494bbe02692ed85ce0292975c0a5258b4b1448052e98a761582973c5b90a614b9629c87530ac14b8e0238070a5c30b8c150496f8eee25bc96fc9bd134925364da894ca5bb23c44db88a6a5b70e8448c92d9938a248a96bc12903b94b5647f89b511614b4e02680a4a5a31d3c967c5390ac14ae624b87e325714b3645892cb936a22ea964c9b511b1028605092c791b64b164db88bca58722d4479c9a711e54b0629d80b6a57f0e6c1cf84a8a57b1e843fd494783aa4acc2ff8947130726144c152bb8ad215ea95cc7bd0bc621a441852b78a861caa95ac4910fde103a11fc547017508de11b823f00454ace23a81d509594ac63de871f04ba19d2957d2af1b4e1a4466052af8cf219fc66352ad84b219ba955c28b05020efa954c3c3082e129a953c6290cbd) (ReplayFast.packedGroup 6 0x299c4cf8a610c5229649ab884b0f4e29b43ed87e307460e941e083e907ba20c4417841313ee29542e8871b0e2e295c0ec836b14a6299423887b704aa25bc52f85e514ba28c407b810f025e45b61d092d9119d25be3db8111074224ac44f897125762972314c99f14c2153453387bb0132025c00f801707c61f6c3bd87810f2a1ea43d387ab14c629ac52e8a55107a0dac536848b106220bc20985d10e361c5c52b8a6504c21f843db8629077e04342c28a5f0ad225bc95d499f8a9a299c00b80110b3e16442cd89f7011e297452f8111133e274a7a9c25d0e3219ca4cfc0950ab6034406981c9040607c40fd831f06a629645188a1514a20f3423a87d981ea10c409784a50d7f234c4d789428a9b1eec00b80110a9a29842cf859b13a6023c2bd86bf14b20f8c3ed877b0f4e21c4535883b14d91afe3dd8855109229ac53687a70fc61f6c1d288308af70254304860d01a115363dd885f10a6296453583e306531e9c3ed42018af6080453483290d7e15344e947cf9342267a35fc7bb0b3e1664530885f10a62964535827b89161f8c13d88308a9b1cbc19493690fb214bc04a934901a2034c30b8a6110be29642458343069e4ac435586fc8653025453688471092298452c859f2692274c101861301a108062bd936b04020ca4599884710922c5456c89ed012a004410180d10a461352194c095003a004419487cf0d7e3d4c4248ad10b3e166c4ff9349159a2b2c068806b0c1a07c40fd8a3b0a9a287a7a9c095003a004458c859f0b364d245088aff15de0344035860d03e207ec527810326e228ba3e7c85f108e2b7235fc9dd109227c2194c3290b3e168435f89f1108e279235fc72f268207fc9bf834326bd0ca604c8097012a4d2419486bf01a207e40f78343069e12cc10184b9265a3d4c4238a2314862a3c53c87cf15793d4e04c8097145e293c54d8a830f9e2b2235fc9cd13e2211c41d89e513de166c4ef806b0b8a1ad64f089cd003a00444e78103268e03d430681f326f62742194c095003a004406989f1139a211c41d89e513de166c4f089df00d60ca4265860d03e607f44e889cf0a9b040c9b84329803e004422b845b048627644ea822306523dda100d36b0af614b404a9345091608049bc93490a9a034c4f689e50fb2214c26389ef08ba17222a6c54d26f24d24100934509164dac2bd8099012e1ad435f84b9265a2b144f681f903de0d0c1a78a2b14962a5c53f87cf829e109414e916c8d7f02549a846b5a692122c397852f0a5a025400f801d0fb21f3c35a86bf0b2a18c42b78f5310a64dcc26480d1270e1ef429685290132025c04a93650bd606f41d883b90f2620a418e5373891614b4294801d002e4ac49be81e70bd6047c9b9537d8a5a1722958c7bd0a5e14a400f80170e4e0984419882f27121e2c1df4f5389161ef4397852f0a5a14a495889e503de0d0c2f58727106523561e8827d026623f44d088d48a9b4de49a48201268a122c9b5857b0b5615345718a0500d64df49588099012e12e49968abd13ca07e40f78343069e288c5218a8f14f2053c14e8f52a6fb025406989e4a563025406889e48a9b1f649a4848b0132025c04a88530a9a1fbc3f18a0f15da4ac4563806b27163d647c683f11f4e12e49a9c0d113dd153642987d92692122c3de872f0a5e14a404a8831105e4df439393530a9a277c1a180d2a6a714bc294872f0e4e005c991935327160d0c17e83bf0b0a4e249c089df00d63ec44f484df13c54e2e04a801f0022131c06989cd13de277c22b845b00d6276412189d504463df29c4c01d002e16149c45353813202541d78dd906260d0c9a953898362047a9c3c36108b627ba9a4c01700224d229bcc201268a122c2bd872f012e025400b801107c24e2c9c4813b028a02340de84cd09920d3c1a1938726f22c54429938ca70f1ef42978529106220cc3c593870e4d4e3604c801f0022292c53f8a971662115c22e8445155e090c5158ac50446073c14e91a0a717122c3de85a10b2e2c5413d885310621f8c5985389a6d64d149bf820109161ef42bd89ed0b3209ec41887e313ca214c4f7537f812a07fc06852b190a61534576427b8a5a14a404b8095003e005c00885eb022a07b40de4201a68a122c9b5857b0e5e14a404a801726fe167410083e10b3e164c36886d309da13345848afb0c560c7c9588a9704a209ec9a8c0d113d909ee3dc87bd0cee025c04a806726a204ec0de8a4b022609ec47c88a312da4aec2e8883110661e2c9c3c667077d09ee13e827b078a087455793858f624cea9bfc01700224d249a2936b0af61cbc300937ea703025406889cca6ff02549c080d10916025c0e189ed0fb216449bf84cd09924d9422c8360a703080c30681f303fa27b49bfc01d0022166c08189cd13be27844e889cf00d64dc607a937aa68b4dc49b7861726894dee04b80951e3e3d1c0d08f38a6e71ef424a883110661e2c17e83bea6df005c0088523028a023a9a2c57b26de1f8c9b693710f7a4dac397852f0a5200449bd937326fe4d14416537f8a5a14a4008937f092e4e129bfd36f0fc61ef4397852f0a5220bc39386b526fb1aac18c5373a6de1f8c3de8495105e20c438f82fd26e61f64296852900220ce49be937f10be4e049c2c5eb2707165426a5381940a29e400f801d002206c40f283bf14460dcc1ba84310486)) (q (ReplayFast.packedGroup 6 0x2bec2a6809501d603fc50683d1032206348ae858f0c2617145848b310ad204443d0857512ca46d644c88d10262019c9a8515d8a5a026404b801f00222c542e3932f158a457456c936d03b22cac37b86f314fe2c7c1238419044a46928aecb150a5a14a404c809707ae13242458489166617bc52585d703a6471c8ae83f123694b6e0fc89eca56322844a44e5b873a4d84575852d003a00440b48e5b21db040c2ce85c89cb705a41ce936115d62bec100852d012a17242e686130c2e167450680f51cb643b47fa8feb1ff21cf40eb89ed16562b64892c35b01a943b60b68175102643fa72dc09721ca3fa40eb817b15b2115c8764e4f8a5a025c0c984630b8d392629681690b99370e2968b018c26172235fc6bf02652ade242840a9543025c04a811d26c529a637986f7048d267e0f28a2a873b0804314839d0f764ddc5538ae10f521f6c1f18a9f1542217c3e9c6f315591b164d0898a8c531eec3d583dd0fb50e763dd820100220e743ed87a909b511f6580812e873b15341e2837b073a1ee42bc87bb040214b42948097012a007400883a3074a0ea41f187d307d24d742cd81070c521b145668ad113fe1e9407b8111133e2ad423e8add13461f8c41885d10bd64aec0de896d0392228c467812e934714b42e3447d8f7215e42968529102a174c23e85e9073e45224cfc099012e104c3f487ef15b620f456e46c58af20074296856f00220dec08383a9074a0e8c3dc899f022229a457985690f4a03dc4d18787156e2af43f486c5162e20fc58c4ab78f4a0f141b587b9012e02542388417073e0e1c84490f31232228c4b692bb0ba206840e38a4293470f141b58099012e104c3c98abd0c4e11c420b839f070e4494879891907ee228c4d1877694d304441d383a507460f143dc85790132025c0ec885f109629a455b84131b862be457f871715cd370e0ec81110f721e9407b812f268a233c41888a30ba225b495d4ab782221ee43c38ab70ce215a407b84dd025e15f4578d343119d29a6425801d0a5a15bc1e28af10f0e2adc3d280f71b861b145344ab7956e1f8c57f4dc390ae07641e2836b0f4a03dc0979345119e1f8c4518b29158e248c1298e4e95e30074296856f0a5e007c3c9863d0c6125be296896e933f0074296856f0a5e007c9aa8a05133e370a314c39d0af20074296935d0ade166c1f487d307c60e8c2a683c50f7608042978529003e005c57884f31c9218a49aa8a051b87217c4258a0b14221f8c3c986f30c6125be0c785c88c530e9c1d283a3078a0dac3dc8099012e04446e18af30c5225bc55b884b02662bfc46787e31146104c4918ab91c9f11c41d04e49959a27fc6e1c5690f4a03dc586c1110262234444c89650ae92bc69ae83a70f7608045788ae096032a944684af18a022b7a573c3a7074a20bc3c3866e95c3004426d4adf8c5619c2552c9bd12352a363f7883092df0ea41d28097012a07240e881bd147d18a6129825115ee2a2c3398f530e3e2be44248afe873f0f141b5827304d24b6c1c4439d80224dd410087bb151a1f6c314839f073a0f741f483e307820e942a6935d0b2a2bc45528acf14062c043d280f715ce215c42f884b03b2105c5858b07161a0e1c3f1891b105e226438d894112dd2ade57e885715992a865588857153d2a3629687a70f562a3455285910b8d2a363d48a8d0b2a0c62546c7a70a9a14b42e387a91606089c578801f0f560044124801d002e167c2cd81071406023c57080f700d63cf24b7caa1151918a62a6896f07d20f8c1e083a507461eec04c80970c5228045788acd0b2a164456f8af300d6217c42b884b03b22be457e8aff02661f8c4698413105e226c55c871b128611c420b8a8b15430c8c252496f87ba0fa41f183c1074a0e8c3dd8099012e27ec54f8aa50b2a16445508aa700d6217c42b884b03b22ab45588ab302661f8c4678413105e228c54e871b0e2e248c1b68471150a2aac12887b7074118a600e801107ba0fa408383e30a9a080400f80170f4a18a43db92b101ee396c4b785950b22023c6e1806b04e609dc5658ae313be3924727885f04860d4c574496f86d60f041d483a5012e02545678ae7082e0e1c48d889911a204bc0e481d1037a2902314c3e3074e0e942a68201013202544b78ab7159e2b9c3148251151a0c7438c871f160e21245864ab780224e0a534c85710964d143f48b3492df25bc00e801107ba0fa408383a9074a025c04a8a69038e2ada9a2c36b10960764564812f082e235c1c3889f123d4ac61f483e3074a1eec4ff8a09140616444cfca0526aa217c4258a0b14221f8c38b882e92df007400883dd07d2041c1f183a50746026404b8253133e18a44b78ae7874a0e8c04c80971576104c3f787e9161a20fc5854ab7802e00445048b05148e03dc2ca808f15ce01ac9bd4a69802229a49c18b0494d3007400883dd07d2041c1f183a50746026404b8253133e18a4534896f8b2225bc4fe93550fd2104a4b7c0f712dd29a61d483a5074614b42948099012e025455d84130fde17a42f9860d037925be1f483a50746026404b8017002216542c8808f12de2b8c55b884b08261fbc577499f87d20f8c00b8011159e27fc2ca80f7011e2b2c4b7c06b0d163d22314c7a506d60fa41e0801108e2105c1d08923114624641c380f72706280a2a6c2010132025c53487bb0a9a) (q (ReplayFast.packedGroup 6 0x26404a88510f2e29644ff83d30af61f244d9889f11ae1aa413f831f06422adc54446a9812a019c03589dd1596156c2c780d1159a2b3c0e481fb022204bc07a8a1e84ff0f4c3d987c91362227447e87bd04fa09fc127825326b62b543548717262515ee52c87bd0cee4d4434f86890d2a1e1c5658ad515a6155438b93150cde1dbc336835d0766143c2bd427d87a61ecc13e4e49828639249c4c9ef10a227729c3c099012a0cec55b536f812e11cc12884a5074210541b4836d256a2b1a724c1d3028602542ad835301aa034c0e481fb00ce4dbc3b787170e3639245358a0f16162a645948adb0646094434488d49c9321447248a1ea70729d44288a80a70329ac4268a66a6ff2bf44268af8a6e30254101937b26e2156c892537b813202541a184cd074e0c4a2bdc57b10654de604b80950bc606fa9bbc099012e0dd43f78412a6eb080c4e6537387ae131a520c111021e29029b8ca95109a2a629b5c099003e00441a886f504920b6a9b4c09500ce01ac57689ef0ab2034a585c111021e2c2c4b68a4ca6c72b7442e8b18a6af250c4d789aca6ab10ac22453518f7a19dc344869515aa2b4c9a4c7170c5619bc1d9882ea63b026404a8345156d098600f80170e2e1c6c1304a7f958e213456147718f921dc432f4a6986b627ba52ad1f323fa0b1481842299626210458c41d382861f0c296801d002217242e385a7045206440c6810714aa074c26583d70992122c5348b1910822c4c1ad89e494d321644218b2f044b0d6c4f841d38566007c008935f044a216442e8ad714b227fc56e896d14761bcc0e9824726b629fa112d35f0566007c0088a61140a2b4458c885b12da2c4c52186f303a2091c587822514fd295629685c714aa132c1eb84c9091627ec9a88a7893f721644218b2f06a22a0a114c1430a5a171c2e48097045227ec0c98a5503f229a442c89d52692203c8da931c94d314b42e485c713f629e4407935494ab080453c8ad110b64d5a4fdc45d08ca29a2114c1430f86169c29685c70b92025c114896f9026064a47dc1d3147508a629685c90452210c47d935e84d31ebc8da4229812e14b42e3809912de4cbc0e485c90f6608a45308af3140a2c6455e83d30f3625b41b68a43021e11ec4fd8ad1064e1064252893f1286228c44d892311a626b41d0813304d21f224fdc52d0b9223ee0fc89e48fa723ec4d9422990b2217404b8099265e0acc00f8011101e08a456b86f3048e4d8c1ccc373073108a604b8099265e0acc00f8011236a07e412189fb0fa6295c52a8a6714ba107c37980f70452298a3e9d1b5012e026499787d326d2276420f89daa6d3443c4f080f713b127ee4fb89fb141627f420f84490de61a5450342298452443a9b2c41f08914d8e159801f0022090c5668a5913fe2ad454f935b01ee107c887535f908621145684ab78e360c5a538c099012e0dd455b47d38566088c3e98a70a6af1bdc58953558132007c00891b526a20b6c124931d0dea2c5c4268b12a6a30d3c4f2427d84fa1f2447e89a113614d261a889eaa68f29f41ad89d4a63b026400f801105b61be412451b586e60f5c1ca4201a36a080296dc6f5049146d642c885d14ea1bdc56b4aa5886e107c50e4a7f8132469480882bf234129a653a885d14f1153614e915288930f4c3d9836b0f3a088c3e48385154a26aa1cec201162e21445684201909e217456d41438a9a0e742248aaf078a08045348143236a2c545068aaf0a5a025c00f801d00222bec08385c701ee064c22e846515b229fc12181d9044643e28daca0d155e0dac04b8095003a004430986010b8a06fc5988afb020e292c3d180f70326043c20a8387236a246a0a1c1430a5a00442e38dc38b3a13520a1c54d073a1124557820114d20f141b58097012a171458a8afb0f4a050c20a845d08a2119456c931d158a29fc2388223064e0e1448d8899128212940ea8a4b12d3045c48fc4970379050e1ce82010b8a2c542a68449155e29a404c809703264cbc0a18ac5123e105c20f8ad914fe132c264835109162cac4238b32923f0e7404b82010a9a11245578a69032603ac57d87a5078a0dac1c3891f113e25a42bb4a6994d207d44f64a69941a29a407b8afa94d3185c58a8a691662215c96d8ad894d328340c7861703920f141b58099012e4cbc57d85a7158a1e945348a4b021e04bc468889912360e1c1c4841f044e29fc37c8b1e840311242968dc304024d0e30b85c89b870074008810884030e74224854d0402370c9a15345891206f26e1ca2b155e14b404b8095003e004457d85c91b8603e430081bf1496072c0e68a0d15b227b42ce80d5069e2bac1ad8a7f04862cac111869d222d06fe0df83b503854d0e1ce8a2b08922abc296809726863fac872817521fe204c2e6534381f22bea13dc7bd04f54aee45989b711cd45762cb84d49cb71eb426d4e4f80222a8637984da94d3079c98e896d892e2a82224d15d073a396c515936115d60dcc2a682010a5a007c00884490c2e063c2e387af072a0e641eb936d14d22caa224cafb012e02540c98e4f082a117c231844908aa16742c7860114fe2cc45628ad9141a2c24193836d0fc20f2c238883f0f720444599934314960744252893f1286228c44d8923125e25b446983a107fa4aec0998269034242729a1c097012a125c0e1515d873a396c515936115d6) (ReplayFast.packedGroup 6 0x7ac4a18a23148611d4252841508364cbc55e48a186460c9c547938714f121c63de86770d121a545889349161d1f763d7933a8af7026404a824f04a60944588857b151d1f4e0a186bb10ba277404481130a5a4d623bad35f26c51dc655980f915fd1d564f2884313e11aee04481f702264df235ac01122b91aa608989a28aeb214454c439f89224dda1cbc8a1124107f61b5838683a71ef43f1882c839707344ee412f812e11e40978ff702da43c2097c097012a066c0cc907e822702242ce935c8113050c0e98113011204bc0e58397108a20e40fe8ada844b156c06a41fd848229ac04b8095003e00440fe8193044a180422c8ab1037e2bf4540824301ee2934111847921ce065c8414397825e2cd44288add15fe0e5c07b80f515660894517439794da025c04a801f002209040fe8193044a180422c8ab3037e090c5418a4f044611e4841819b2229090629685cc844b025c0fe84550325072e0a181130112074c00e801103962cd4428884d15ba2cbc120810303fa115411284ca84830074008810683e7112454141cb828602240e9801d002221044228839165a2b6c083801d0022040c0fe845514d2132a097ca0f10722842044c11303a6050c120808914222104505809526ea184c89289cc8113074c12085c50226050c3d983d50112072c32f83970392080c0f989d90f3a274c4e789f113a203cc241810f073e04bc3e987c8872f09040e5865f0112019c0e985c50226050c04b8095072e184c30080d1037e2764079875513a10e5e0338095145e210451489cf0ab603420e5c1d3003a00442e281028113074c00e80110b8a040c0e9824102860f5404483970b8a025c04a865f039604c4086810f0aea4d145094575812e025400b80110d76180404781bf0b1e29020e5c1d30482050c1ea8089072e171404b8095039611fe30081be83970f540e58a1b01ee28820e5c0f3146e043c0e58132872f07240fe81f3026a04cc075810f0cbe284c0798a368113050c1ea82410226074c3d980170022234446b8899113e246c4b289b3072e1e6c3e4857508fe07f410180890d6911fe3cd83d5003a00442e281030cbe1aa423f457590821a6c536447f8f36299c556847f01ee163c2ba8569160d1aa600e80110206025c04a8601037e1aa450d854d146d1d560e584788d531cbc1b580f7070e105453884cb26d62a949a343978482044c0e98143072e2bfc4208af90b8a025400e80170022040c510865f154603cc30986bb224a022232fc37308ae0f5c3d78394872f074c1cb824088ff1a6c34f8ae8872f080c4f0424183a6185c08981d30286025c04a801d002218042e281bf0206075c4228a11145e2bfc1cb8a4e83af00740088103012e02540df8a1f159a27fc2a68a3a8227074c0a1801d00221ef408987e303ae185c30085c526f221c4081824108fe287c56689ff0a9b072c192447f803a0044081885b141628a457c839783a20c9607a8478848328ec42d8a4883af185c13f81d70f2a1e643cd879d26f21f8c3de8099012e007400886010b8a20c40818af5159a280451f8a2115460e941d68491092a07441cb8ab9151609040a7854d14ed075e13f93790fc61ef404b801d002218042e28831105a040c2378491092a1c5c19281d713fe27d44fc89fd13e62824191814f039a1a248aa875522bd075e23f8a3b146a291c51f8a1306461a240eb80f521fa1d54883447f88fe07440e58a1e88ff043c23c86a906da197c23f80f515991aa650e80f51571197e0878099012e0db423f841b029e03d4079915722a62a2c5518461053a29da23fc3d30f66286451382510d12047a23cc097012a420488281a121c90c9600e80110206025c4fb8a5914ae28c450a8a5d03a2053c07a90e484ff1f8c3de860110e1047e1d087c9124627144d441138f7a074c0a187b304fe122c9bb86170c2618049bc887110661e243c587dd0e0a0c9498e871704c21aa43cb811f13ee27d44fc8a0913fa0f4c12884790d120db43e489a91146248c4c483a10cc2043408984dd0b1a280a08fc7b308fe28c451a8a471472047c12884790d120db4451877113120434520866109ba163223fc7b3021e235452b8a871582047c128847f0d12228c3b889890eea197a46ac10f07aa1ecc1b6847b0ee2294c53282550742248c492892b1146226444f89a9134a25c43e4931714b6163c52e8a5f0ad21ddc32b857c8ee30f543d9811f1146248c1d0825304a22a4a08fc3d50f66007400b896313521f2434f86892622163c57b811f160a15a42ba83bf01ee0f5c55546a98f6629ac5078b0b0d522b1c5268b2907a60db423d86890742248c49488a3113a26a44c58770864b074c0a1809514fe2354192806726a50c9659689ef02864e0434d81d326e20944192827d0f364dfa46ac36d27020f4c3d98095109a282c524810f08f627ac9b880d504a20d3c1d08a7d124a109c14e889912620fea13fc14304fe1f663ec8851109a2b5a3eccb2d10b62b6a13fc1d302860254724938304fe29ac5078b0b15b60f4c1938acb11aa019c9b489ef0ab60d1c0688a9915fa07ec23987d91459235635483d316161ef43d9813311aa233c46986770d121a54451889b16522c8449189430e2e4dbc98a8a98959707240e8937914991aa604c8095049e094c1288b29153215ee38b8495063909fe0e981430f66)))) (q (q (ReplayFast.packedGroup 6 0x27d235bc1d103b2290a1fccb1703b2283a1e7c5e10132025485091b9238210cc1708a9883530f3c3d9839f012a026422485e1039206a41fc8559019210cc5638aed0bc612a44a189af135a1f2c3e386770d261e741498b21047a2ac22f1c099082a105c20c8ab10bc62a02219c3cf0f6602643cb87c7135a26bc4a184a9082a10742178433153a29cc2f1c23905b517862388473150d0fe60d481c9079e0e7c04a934101a6019c04383f9135a26cc4d789851286235c2f089fd141e11c420e84a88bc30e7c0998111257e2c2c087841d157625b451c43f98f661f2c3e386770f2e1dbc57687170d0e2ca20d4c1c9079e1ecc04a8099089212641cf8851073a2b1c54c8621067a07c40fd836d08e2034c5078a4d145a019c585814f083604cc46789c51246238c49783a103520ba41fc454d8226185c0e5432589260c4a0e5d36101ea044c0e585550ab6277a0e5c08901ea044c04a84790a9a0c943008097012a06fc2e281ca864b044c3008095011203d423c8097037e274408985c5012a022407a847926c2007400889cf13c2277c2ce8103064a27320e5c1cb139d15361ab88130995072e0e589d088f30d6406a412f8d6604ba1c9c099012e112c997433d86b2156c9a042998f7a1acc38b829883af1a1c3498b1a825f096433840f583ae044c00e80110c2e18042e28a29067a025c04a81bf14922be4008812f01ea370c505433d9b86040a194d0ef0a663fa218cc8d707fa227c49a427f803a004413cc13d02050806243833c83af0734089827f011207341ef81130a5e09e413d820106e61ebc22b81d7072608e437e42018b8a080404b8095003a004408486170c0206fc18c88410ee204bc5274319812e02540df8afb155e292c07c812e84f302240088ae10d861352100ca2b108228ba0ebc7ad07be0dcc22b823d072507360eb81cd01120044100827915b108060eb81cd0226210456e8601159a0ca45678569003a14b42b7879b0f6619dc10087550f5e2a7c1e487c9063226aa194c79b0fc61ef43d986770b2617844ff883103a608041ea83b50cca1f242c689ab0ace0c6644c89650ae1075e0e681130112004413d8ad910822b7472d87e30f7a00440eb8601106208041d683b308f2135a0ebc6010b3a185c2e281d684f71eec19441cd8226022442d827b0f7a1f8c18c8329039a16743008831092e292c3de8329141a2bec00e80110c2e171451581030a9907363de83190652178c12c8617039911e629480170c562b7c3c9858109d907362f18aeb073e2b143f187bd0a52007400b801126f2292c0e6932309da20c40e985930b020eb43348afb141a1e4c0e887af155e041c07b8478839b025c56f8b1f0d1e171451581cd029e457a2f1c2010c1a17842f186b686530f9c19446b7802e14a42778097012a2bac5938b0914961a0c26f91d12322065c867431986321abc3ba431986321adc3bac60104031f8c3de852f0a5208023aac7e30f7a20c40e983ad0cc61e4a13dc84910b60224008827b16650cf612b833d06251b063dd86c10fb51b2e00b80110d77051404546a98f760ca232fc5290a3e03242af457b8a3e1352274c5830bd5044e409811282030074008813d0201112624a871b04ae0c721c4c6c70c51044e0448011022609ee3dd83e70f4e1f6c13cc6cb09a9080641881d303e7125439341138112393c13c83df040207cc58a884702262cca0f9c0891c9e09e41ef81f284030224727827907be2cac0f9c2010916131c1a481f284f309e45898b2b10ba2b5a13cd36d04f2216456841f39c9e022413d844907122c5442381f316650e26044852f0a5a14a4100827910b21ef43f1838915a11126044852f0a5a14a45898b2b10ba080456b87bd0fc60e262e483df091620bc26384c9067a07dc39385ab0b4e096435784e915bd09ee29786fc84f3216c42e8b1284530f7c2458357098d0806114885910862cba0f9cb2b26da0f7c089c48b098e0d544f6408982861ecc04481130d521aec13c885d0af607cc52c83d304f6112454f879d0f9226ac44c891b26fa1e7442e809701324cbc55a836d14b20f4c0c980eb0402088c1c444498a5a0dcc3d783db0fa60e5213dc6a90286044c0f9827910ba296442c8ad70af614b413d8a9f08c6172213dc41508921bdc53a41f38af6050c13c86bb0d52044c044852d0eea197c4218a6d04f62acc20a845b03e515ee0a1827910ba210c42c86bb0d52044c04480950af61dd4536869f15de144428c80d10ea91dd61f0848b26fa1174264427b8132025c997827a8af71dd456b8a590fc64d4213dc84310b2026400f801107c2132c264848b090e29b45978ab3159227ec54d936b083e088c14e824323c509e635d86a9022602240a18a6104f209ec58c884116261f742bd86950de62c3a3eec11301121aa413c852d0cbf1f4c32f457b94c22a9c2bd8a7126d62af49b28a788af7105422d844914f109ee1f0827b0916165c2648ae3082a116c22b869f14f2112455342798286044c53083d30d5202243d9877515a21f8c42d8b130af621c445088d10f9226c444e88fd04f21f7455393550dee29e23eec21d0a5a0f6c3ee87d381fe172235dc6a9022602240a186bb0eea1f4c5308ad110b62c4c44d88d18f362bca451c27907424b6447c489b91421f8c43883d303921ecc04c80970f9226b44f2889b03ea) (ReplayFast.packedGroup 6 0x414c2568fa30cbe1d56299925a895b045413081e3039227340f389dd079a04d40ca8095217e3b0404c922520a63af429680270eaa26d445884ad0b8d1d5645d875489bf4b244584261939e04d604b918320a605d423e8260822b025c8c190530022007408a816902da05c48e0912f03d6040a08ac115032a025485f8ec11d7a04d40e481ef03ca07ac4f98a1f079a137c4db88bd0eab028c053804b00924caa2f0d0530a5a00b4992912e89bf026491280972306414c45988db095a000c0a944ad813a0afc23ec813249904d608a8195012e026404a91c101aa033c09a9267086611262498313077206f2219c299012a42fc29785290e4e157432a84f50a16494c02683cf89ca028c1c3c951134e22fa09ac095019e03548e090bf01324894829801f00221c141768317014e2a3c50c88bd136e22cc09a82b3057a0afc8fa924d08ba118c544824303b2020c4fc4115812a42fc7608099244a025c8c1852d0a52098408a839b03ca47040df80d5019e17442f4811d037a11bc247848909260e1c93382ed15362a1c54c8a8f15121f7c40f83f103b2270c4fc89c5010624fc52983cb094d0e1e297852905bf1d3c39442618a5a05a42e54115832a09844da88b10229098604a90bf012e460c45d88d90387028c0038152822b414c04b8099244a025424b896d073e14bc00f8011002e14a41cd81e5038606f406a80cf07520454266813505660af415f91f5249a1c0437f84690ab208f40474135a0a6004404e802f23ea145432884d6821b205404c80950e5e04d40448261217e489408682df24ce0bb4388899b12f6230c053410d812e04d404482612306025485f8197034204341c2d1c10c1a498216fc1350112098416f810d0c2e470216fc1c9053217949bc89d0853302540e4874f01a9098609a8089012e004400b809504c2072414c832313a6035406785590ab6023c530813b03aa247c518429983920c6404b8011002e0254529829901aa033c2ac855b011e2a3c09d81d5123e28d2130c31904c20e7c2f0852d05be2a1c529836d083a1f841e58299064e12a45378943127e25244d789c512962474469892f130e0ff41c28a19029e28d42198497012e025406a9379079e070a1c2c39f06322a1c1b68097012a0e141c38a3503ca06fc06a9379079f17442a583ce870f02540ce81a1070e03542a5855b079f17fc5474387812a07d40fd89f9151e04cc2ff80670a96034a1c2c0952196428422f81f503ca2a144fc8a350f460e14087826d02650b7e04a8323079e295c4e9836d083a1f842248a3108fa053c50a81f513ee0f342548943127e26bc4e28927125e0fec16f82e11c8e0e1c1d0447d812e026404a909505c245d2224c52d03ca10ce0f885ca870f043c0a789f703ea2852130ca6b06462a62086c135021a022404b8095217e460c8e0839b03ca0e1c0ce826114990e1e09a8089238204341cd81e503ea025c8c18095217e0c641c38a8f14a627e451a83cb256606844a18947135e152c46980d300ce04ca1c3c13501124704086839b03ea3b0404c9225012a42fc75e82e9070e4cac1e689f6873714b42e54261873609821c3c3cb026a022476091c1012e460c04a90bf1d7a0434128932b033a09845858a4d03d6283a130c1350112025485f8097230606748e0810d073e098451c841d026a02243f08095217e025c8c1819d073e0c642f084ad1292252c4e091c1021a4af451f82618a5a07942e5410d863204d4044839f0f7a02544e989ef13b60f2c1b68471083a1f84254893f138a24bc1fd83fd05323afc85f91c11d82275c12882ed2656499c086819d04c227444b6849713c60efc088814713990c6604c8095156d0a66193832313aa4e1c4eb4135826a0a641c3839f012a026422485e113ca27bc4ed885708660c643f089ed0d8e18a44ec83c313c212a495e8949129627021c3c299026a0e7c04a8099089217843de89ef13b610cc1b6831913da1b1c1f3859f0b2218a43ed89e1139a278c4ec8795079a044407b847d070d10ce4288432853304d404a80990892126400b8529039217949bc81d10b3a164c2cf84ed053214a400b84ed013202544ef89d713c627a44f684df2712494c91b82e121a517960e48097003e004400b8529012a178c0df85e5092e06f408a89e503b227322f1c9d103aa27920e8c9d103a227321cec14101150cf64d7891c826b04d436387bd07ce1f6c3d48ae0863310742f141a981ee07f209ac39f012a026422485e103522b14598836d083a1f841ce813510ae2c542ad833d08f2034c50681f103f6019c1e68a4b1456043c0a78319026512ae4e2892e826b0e7404a809908922a5c00880170a520f3c09a90bf21620b8c87187170956034c86d808715d613bc86984f721c21af426b44ab802e14a404a855901921d4c57584ef1e6e438427d90d2826b0e7404a809908922a5c1cf8ac50bc204d491283fb05ce24c492389bd128212a41e68a0d0e9e4d0209ac3cf012e025417082ed20a6460c255926712861c5c4d788d30eaa4d040698a0d00ce0f340998135021e05c44cf8a4a8eab005c294855901921d4c57584ef1f46499427d9252879f026404a90a123720b848e0439d812a072406a80cf0ab6020c58a81d9141906a604a8099089212641cf81a901aa033c2ac855b01060e742d4896d079e1adc50286c383aa)) (q (ReplayFast.packedGroup 6 0x245a2f9c1b50bd517c601d84d48bdb1b6c29845e5835e06cc1df45e3806e135a2c2c5f10a4a17b22a6c5270a5617aa26cc7bd09222a3223fc7bd1061112601b851909b1072e04b809906ea072a205c13d040d0fe69a683f915b620e456e43f9908a214459a43cf8fb22b64598885516550e6e05182e980de0a6645d89b5114908961d483a5038d074630385ca839f185c2e541cb891e102a0a1c20303f2172a089c113146903d645a8071011f269c45440838532023c4f780f50106072422e81cb099503d607a808f010607240e781430397072c0478083039214a443588770b0a158c17441cf8736072e047829913de03d40478083039221e40a1c47f13a1044e519829d147103d604783cf022603d40e7860113c9044e1e7808f01060a6408981c90b0a27bc22e886b0995044e04782990b8a27ba07ac9cf011f020c0e4808f01ea21e40e5811481eb023c04180f510ee044c08a40f5839202543ba80d4811f03d404a81c901aa180c04a80f50392033c06a80830022005c3ba851f0b0a1e541f083df011d03d614c81c9012e02540df87dc81070a640e4852d012e14a404a80f5010606fc0a185e903a22b6c58b83f9166a212c3e9811483a308940e889dc844b074404b81c9012a020c0df852d01ea14a40a185e9044a1ad44e6422583b227920e8c1c9012a050c0e6811501aa1d8c3ba41cd906e15320a1c1c90106025c04a81bf0cbe025c0e48095010606fc14c89ef0c16153408a4085812e026404a8448810703d414c81c901060454042814303962b6a0a1c115053214b42948143079e17cc0e480950cbe164c0e841438392072c52640858106045407a852d0a5217bc1e78a431476212c527408381ea0a640e4852d0a52026404a81430d6e17bc1e782e91476293404285e310e61d5c3b48559019e020c5258317147a28c451a869f0d85050e30f860505d103d614c81cd01ea050c35b88690eaa2b6a0a1c225028607242f243f987f22b6a07ac2250286072407a85e5a6f21dd207ac1cd0d6e0a6407a85e50eab2b2c50740f5822a050c14c80f515b508960e681c9012a03543cb89dd26f207420e6c1430532072404a82250eaa03544f589ef10d2073408a4755839208949bc82990eaa21a430787dd879e29323aac1c9044a4de414c85e50eaa29322f2c115028603d2112c1430392025404280d50f2d050e14c81c9012e02540a1886710da2b6c58b81d507f225a45264143839202540a182250d6e1e5c4b680d50ab21692112c1c926f208940e889dc8287045414c81c9028608942a689ee844b02541124143822a0a643ee81430a9a2b6a0a1c115039202542f2885d019e020c0a147dd822a0a642a68b16810b14a42ae80850ac51f4e2cc8882810b025404280ce8d87488c85d82ed24c50a6614c87f713451ade3618ad10d6e2812361c7d30d8627fa3e9c1d911f51f2636382608f2f17944ee45858a5a025c29480950bde17a42c293448f2b122c43784cc8eeb14a404a87718aba158c28f80ce85d3072404b8095037e0f3c17447558c120f3a14cc2990c020f3a32fc60301a90a663aa81150cbe0a640e48a3b05d227442ad8a49107621345278a4b09160f8c26647558c32197c1748605079d0ff61b6814f07f9197e0e48097012a06fc30581c9012e02540df829908fe18242f0c0d513b912b61d483a5037911fe04b80950ee111f6238847714720e7c5274433927e0e164e289c28533180414c87f7079e0ba430c838485d3072404a82e8879f025c04a83cf22fa065c85c43cf812e02540cc819b21210e1608a8855107e29240868a4e85d303544e842998392025c04a9379037e180c30280d5022a20fc4f842618f760f9c3ed41f58342054a0f4c3b5099904d60fc84ca822b14b404b8529013202548299183244a42fc0f48261022a0a6409a81a124c217bc1cf85e1070a05a40fa81f9031e0ba492682bf07e2027445c897b120e0a8a1c2c2610a5a025c8c190530b960e140ba847c870b098429681150a52025c8c18095217e04d40d092610bde172c1cf8099244a28741f8847c826b0e141308299022a04d40c78a12870b09840f483cf022a0264912809723063afc92683f1147212342054135826a098604b918320a610cc04b9183012a42fc13081e9070a184c06a438583e207ec5094261832e06841c241e984c2274408a8097012a12b44e781e908fd12b613089d1022a025c8c19053086705b48e0861b0ea9098604b9183012a42fc0d09261032e470430380972306025485f81a124c2065c8e0819501324894296852904c217bc1cf84ad13b50ba604a90bf012e460c0ce81c91d8202649128ebd05d210cc256c3f1031e4932219c9fd156a0f3499543cf822a4d7404c9225012a42fc51a82ed24ce146427a8095217e14bc29480d31f46156427f80410e4e494c32a83ce8533045404a90bf0132489404b918320a614a48e0819702da27445218a1301aa033c2568a3b03b227d4042855d053210cc51a82ed24cd0a6604a809905320c5a256c4cb08b2110c5198a39053a28d4243937a822b025404b8115095a197c4ee8771891213341d481bc8cbf045409a8095217e12b48e089cf012e06fc2e88ec1013248948c1852d0a5217944f885e908ee04740de848f0926276c4eb83f707e20bb414e881d249a27544e1845f138a276449f92a8895b) (q (ReplayFast.packedGroup 6 0x49dc9248a698daa299e3a886fc94cb1b54524c74b0df9264617b89b2851329248619057056605a47628ec7147647e415e82c32452492436d80c105ee28f415682ab24ea0fac00d821901664c640ca81e70356179420785470a820d8c1ae91850fd249dc934872f04c60a2438086591f4e055431984fb13222382529c169031a060c899918501b607d45294a618ec2191c37e4a49a0ae0acc52486d5147647e415e82c32452492417c8a3d0ea20ab437f87e914ca0d8c1af80c7264e2982532c7e9096629860c1891e94bf08541574a478cb2291a524d2771492415a52ec48d123d296e10d879294b3193426d4a4d8c7a1e4a524c169031a060c8999185149628ec8fc82bd058648a49248a4924d22934529d273149f16b429e8992949b036c0d081f5098223044f580370a0a1352525c6db24520af451d91f894930acc51d91f9147a49d432c8057148f01347d3827309f6290e35b8a4189ca28fe4a688a4947b1d8432286fc947700f451bc65109b528d600282a0946720942f44a318fe6103a08dc1190236008a517d2cb014528b626088c1014528ae06d815294534bd40544a2784260a82511c20f0fa52886076822a9433150c9734a15923e1e12509c031046a284631984da941f01640114a0d8b0613aa505c2ab055a083c1f5889111ba055a475c49911d52826319822e8c7701049764217842e18ea146c0c7051a0d92502c2ed0541280e32a857909cd2806261875906c9194e0bf89b68c831904329879293fb145c26949fb81b6055a4fcc65909c927de27289f58e1e266c4a949f381ca05824f8c03b09b527be0608303263127b6332872693d73e9c4f2c041014518ee31d86630c61278e06083030a8e02e24e5c541137b017c05d49bb80360ac24dbc0e5020526d60d081f5000e028a4d7c6070b5a150c2f749a78a82017c05a49a1808222c496580a4919f151c46748a3804e228a467c099119d264e04c85ec913f150c44f497b8f7a2b9a4b3c53d264519863db866087ff0db41ff47c78f661f1a3e5c7b30f9515f63dc857c903f1ed440f48218f6a208244dc375113525962a3896491bf026446f465f8a7e197a3eec5430fb9231e4d788c6927b26bc4b34897927a225a484c93d1211231649e88c4911b26dc44648f1936e23c2485c9a1121503864de80e092e726f44dd495192f6272a49dc97b127522464d388909253269c4a8488b936a222a493c9b5132524964da8972874324a41d048c7924e0e82449c9250741038646380e0801b224c006488d911a003244bc89700192246448800c9117222c00649e1812e02540df412f8f7e04ba360c7bd267d0f9e1f386c093bf1efc7a9486f8f7e2b7a114c86f0451273604b9332938b1efc98a4163812e058a0afc09702bd059604b816482cf025c0b342af81320aba154c099055102ce04a80b2847f025411f40bb812a02ea416c7bd1059104e1ba841288230dd420848358f7a20d2417c7bd105d10361ba840c855b026415642b181320ac2155c0990555058604b81608fb71eec3ed48338f7a20ca1cac373072919c63df86708ceb1efc33a466d8f7e19b24e1c7bf255919be3df866e8ce71efc33940b9812a02e205ac0950169228604a92c08b1b1f042c640b78a8e02da3c2c09911411dd63c2877491af14ec46b447d88ea11f2044c837011126ce1689338935b1c444ccc5dd132e25de4cc8976935714fc29848278b62209a4d4c5010be1269629285c893470bec1df499b92f6266a324c6390c921e4a4cfc8190e21262e2a285ad0be7181c2f949898a8e0c0c3934057806e146426a405580aa015c1df47d381321f4a451c6b700de0f4445149858cb21a82457c5430b5a181c2f54093927a22ba048c091001e024a4b8c03d09a925a604c86e105f20aaa3bbc6190ac50c3e02386b6849b0e843bb92df124909161268015048902de04a805d061e02da413c5af0f251b7e95a8965265a104436f882691db25a40bd88ec92d3406c0ba915a92974bf4470492d8742252c49648db936e236a4b2c30d11f5258e1ef84c491431b8c45049498da61b443158674928f229c459c9b7116524e611d8292926b00f426b4931804e23f23e8c0970fa124be1ba92b4925716b42e448678132219a491c7ed08fd209e41383110e512476244891d038924862658b48881f0dd4247840e923f0dd4207491d8752131248dc37b020d245e24e8332920f1b943c948ff841208141f084c691fb09dc98548fb8dc21ca247cd19907e248fa467c30d0dc2233a476c16f201123264538077936e232203ac077000201d2475c1210415238e1da84c48ea71d4c2ae48cb934e232a46fc6e30a61236637286e30f25235e04a8053017e02d246ac1db11a723644da88e483a316b40e848d1927a23b236ec6df0dba1e4a467c2b1003602ea45dc0970a6122a630d855e9143086c158489f905617ba44ec5c30a61226e3f4840c9133325c20b8c9090f30f7c26344b5896a082a43bc5150be121c64cc893890db2664475486991fe26d448748678dc214c2418c7d5110d20762d685ee8fbb16b441286050bdd1f6604b80e526651f4e37082b08fa303942dc81608f2f182c4af47958f821ef42f44775875e1e3c3374755831e0832361c7d10f251ade01380708983266446f44b5896a13041df46b586f20ddc011465f8cca140c277460b92f6) (ReplayFast.packedGroup 6 0x5c40fa4ad58eca202437f4ac789ca0b7432a872694f30af450249698ea21b5415982bd14f248a44b482f904322b1a568c0970b6614c2502c21314092b3e41387930db214c210bc0950a8e1d2c36a8647042d2b3636a85470a612b2e18682b095931bf438088090edd2b1e4378726958b16042b74ac18076040a4f6c6d50a7e1d2c4f64abb8c760a640364a4d8b5a16cc9398a9323092906073856e82b729040ad8ec51d8e185c9a185cf0b6216bc269880f14992ae62929342821713941c392d2820b042c0098104842f085c5534ab78db60b3c1554ab390061e4a520c50114812ac60d580ba955f18f432688270b9a2ab6376853095073b14763864d1506209c109899324512a662dd87929483415c54c8a4121852aae18689b2954f1bec552c80f0501290e3218637104e1722520c517147647e493484f51f4e49d41398a4324ee1b5404a85470a6249d47d39269008e056c7628ec70c2e173c40788270c7a136c007801513de18c49248655148224c2521c0470cb2290a551c1711455299e36a82d514cd2a6682b8fa7004e28ec8fc851715312a7e01d8278953349a47d3804709ea056c93a8273268601c42d685b3114a49cc8c292cb152706840514a7d8db60b3c51e4a7985660af437e86db245129d601b84d482b7056c01b84d50a32056a529c519011528d640486fa937b00bc109809d25aa4b82480c2e10d8a22f445992f3146a02721d0c0db11160e56458809c85130f641ca415b9f4e0a240b49057004e056c1d082cf05a249248fc826d013a22e4305890124d226f42a0805f15160b74186833124ee1cd493a89eb8a060bea4decfa720ae0e840ad82cf24920b448fc890124d20a240b48027013a22c49648a53218524061448169004e027445a808f04da24c44de830e8743056c7d389eb0742150402f890124ee27bc54d49018a82017c54582dd2452415c013828902d229d492482db007a194404e84d71172140c30592750e6a240253ac54100be2a2c16e828902d20b5406091f9134e084c0ca81ab0542461448284c102a6036c53a43a193d648a40ad8fa720ae009c144816921862a4c04e9277117222c445a88f72596023c020922920ae0e8492482db007a194426b84f50a061adc13b927487431b54020802705aa1d448fc821315060e8429f87270cca49d41398a9f00e127ae54c92772452056c54d926913d6430c0ad905705aa0c0c06091f9042629f24f5c6d502b63e9c82b8027051205a404e88b9116223dc965894d25a61b144f582dd24920b543a891f904262a0c551854324e6068453c4aa39f4e011c393865509ca2a7e27a84d2953348a40ad8a99153728ec16d4a9982d20a247d390571526430c0ad82d5018247e4109816905123e9c54990c324d2011c0138a7d05ba06340c182a12266461448180db112129f67d39269008e009c1448169031a060c899918514fa036c541800d0982054c0ca80b3001e136a549c02705162a36966809c95174c640f280ba94ef12443f78834949318ac33746c585c24b4a1d0c2dd25e10a2e17692f083cf1b141d0415b9f4e415c013828902d2079c91480990db628ec8fc828b14ee4924136809d117222c430588f725962924861854100be14c40ad82dd061a0cc493b872f15161bf20adc2ad0176056c5184a8b84da1b6c3228a8324ea083c39a82ab150b0b741984a499f4e49248fc826d013e18ec069927716be0a4c3228a4894ef0a2c0f3922914fe29dc8614a7f8a82017c0608a4694ef415c14481691f4e009c0f392290516027445892c914a5291e17b93188517079c9148a3b23f23e9c82b8027051205a4934804705164924136809d116a023c9858071137b49d427a82fb8c8a134a145d269147647e436d8a3d24ea0a2c10782ab12d20bdc93b8a4721850a2e51e927524d229fc7d341e79f4e415c013828902d228ec8fc821303ce0a2c924826d013a22e430588f725fa2a0c97092770daa14fc37e872f0e960cc414982dd05c22d7c86181e513790a2e53a905703ce28ec8fc82131f4e009c14481690516149c36a927705f6430c02f80c1134e4c640ca81ab05ba461415080db120a13040a9428ba0ae28ec8fc82131f4e009c1448169051649dc3a88a770df92a0647988b501390a2e82b81e7147647e41098fa7004e0a240b4828b0e020bec861809514d7150444e42fb85da027496a82a08517084c0138ec51d8e18f43268a8311de4c2415082ed218602542a08281904e14c20f3ca3b23f2084c7d38027051205a493481e7249209b404e88b9116a23dc97e808f15064b84985927714ca49d20f3c169051228ec8fc926914d6430c7d380470426009c7628ec71502149c36a86d724ee079c93a84fb0cb213944a788f115062a1426d803b2265079e060876103ce0a2c14085e5016a02e402d82ff077d079e060836706c212cc0f384bf05f62a1e05a805b077d2a1693492771f4e011c01392750cda09cc27d8659045613944a7888d01e233ea541c6330c8a08bc1399274950349a451d91f904263e9c51e927514ff29d427d8273008e009c1448a7d045e08ac31986fd0ea249dc32c84e5129e2554446809301da01ca53ec8ef1116036c53cc183230929ae1098fa7004e29ac53bc09d0c66191445c927511ee4c0253ac18d226529b601e84da94d73e9c013809d11624b2c96982ed05c2))))) (q (q (q (ReplayFast.packedGroup 6 0x195c36d82cf09ca27e432a905d05f21d4415687270dfe2bfc392527581b6225c4aa52738d4622544a952698c2e060c2e3892f0a4a1cb2926c7e9055d0b2e16582150a5616cc2d89335055e0bd448f5249892e20d2923c6150f8948de29392298a9a17a424b882ea44b1b5437d5091a12227ca911c48f113547e606081b50415447629586fc9c23060c2d985c89c1f14ac2e44e0b8c0a28ca579c02915e5308e0a38139077d28ce2a18a32945f28bc452417f82fe06b44f94aeb8c8a27c2534c64514c928662999054931f15140da80b481df145c07749898a66411a449c52b0df51a9e16e80b88acf084c44644d1918a2582078c09312c10386070889281df13d40ad8567004a00ec01e84d10a66411c82d8ff120aa40e47889029008e09cc10980ef202e3b1c579905d114e023c446895b01b6401407886a70a9e1b542fc8a1920b103c61598a6881df084c82d9055131209cc0238aef114e229435388f1111a253411580db13f203bc078900520ba060c3a88c229313416c82a8047056629a482e89f90caf25540498aee8b2f447415e910e8acf056c32b856709b618cc27a91c51c22411c706905520723c44023864d0c7a1944814802b04e6084c57788a7114a23c44468801129a196c06c859713f20acc82e86d50ea21bfc41388030ade3d4a400c8f1111a08c406c891a8acf13d40ad85670cae47148238ff120aa40e4788804700522bcc76388a520ba4b2c4a686d50ea2299c27290290caa084c44580db200a286482c8b1713123f6a3e2c8090b8d159e0ad85670caf14cc82d456782b613d432b91c5202e411c7f8905520723c4401480470ace1ccc82e8a672052084c1398aef0d4f229c45288f1129a08bc33c84e48cb7084c117465789ea056c15991c51c22405c7068ff120aa40e47888029008e159c39787330e7a417482f86d50dfe1bf440086511ea640a41098aef114e2294446894d01b2036c27190050af216ec2b74567a0aa3c4402380291c1e382c7068e1109b6185c319864d0c7a194441390290b92171c109827302d2060c4048803200a417c7a980db0ace223444888a7129e263c46e807309c613943538157025a044432b865b0f8a2baa8e2c53302b5278e0da89e2a3234b2c48751858c160cd28bec6050b9545762dc81c4a2af1b5439447d183721f42565c6e1159544ce0048070a24b1fa448f50fda5ba08ba2dbc5b70b6a3d4a64dc659193543c62db8530a1db0ee40e24ae78a362b9a872c51709a9438e17380a6a1a701642878966a1870bb49694b13832e013406d8b12a17322f446d81528a1b160c286866f09e514362868966a143036c64b47ef8fde12444175091891e0592840c2ed25d6281283fc2ed1451415e29885bd0b763d4a7d3c63304653d4e31e864d0f253b1e023802909f627e451f8af29d8b00a40208af3114a4b2c58c4ec1832e279275ecb2b014d393e28084d49c93192c124413f806627c408181090f6204fc5924e478c02171a0a4c37b045504ee0a4813b077d268e05a89a32631370e2d686010b91268e24989a299f70b7498c415b80ae056a599c18701ca0592541c5450a6129362d685c6949716242b749698b5a14c20adc96920ae056c8e28a4b02ee17c48994a4b9f4e25a45999269149a430c02f896724e615042779057004e02542f889712266134c8fc862b1b8646142d9853119f622e447b8a4b1505370e0ad91c520ae293486180951d8a3b1c0cc8aa3259222c4326828119f7009c525809c992f06640a94b33966613ec17d9274966b18542e34b33808e415c013815b238a293486185f112e244cc26a91f902ee2bcc00a88a71166027415982bd058648a49248a4b05ee0aaa57dc05b00ba0efa4b4c9690a0249a24b4d05702b647144b4816902da05dc8c291330b66039459949699f4e011c26e84f520ae009c52690c30a2e49d457d88a7114a22cc4a6809d09ca196493b8547147647e4161896924912bee023815b238a2bcc5778afa966700ec8764b3195ba14c2597c4910fde1032469c8d303b92c4e516815295fb0bb453c8af7a58a029a526ca4d24d22bdc82b8afd16252cb658b81dd165721b44604b1382b6471402b8fa709a613540208645001e49d44b38b1324e622949658b16965300cc9a749b7830e26da593c063077d2c660cb80a2962f066c0514b138be244cc0ad91c500ae25c47d391f9025209cc036414181ca00cc0a08102962315fc2b74a4d95ee415c5888a4d24e92c4657b82fa949b25c48fc8afd162629344528aef16212c5610a82cb048d2c4e27d8b1180ae3e9a57bc50115ed2c2e40785cc96131b5450cc09714312c1e04b853d0a612c1610d8630948329043c94aff8a86202426c4a678ca2299a57bd05715fa145c57b4afd805a00bc57dd13323f22be632889f095ef49a493a84f5149a229451d91f915de14647d34aef84e64c2a526c04d02b647149658aef25a6028c526922905da065c0cd9277230a49cc36a854311752bce094806e95df0264026815b238a4b2c4a680a309ca065c0cd8659230a49cc93b86e114312bb617080a495d70fd41fb824c81db084c15a822b01da2242574d309054126ae36a89aa95cf19142f142f385e60aaa571c1a1014d2b863f4840e82b7015c0ad4adf8c3a172a4f7c54713dd138632c84e095bb1b6436b879295b71ec41cc4ad981b6) (ReplayFast.packedGroup 6 0x5ac51553b987b60e42447c2130662223c4884a0d8a7a28329d9d3b301494ede1f882a4a76b01344fc531786064c5a9d9c8c313361c429d8c01b099e13ba9d7c4fb0cb24dd49d6c95313361c329d5c02b15dd27d64fa937491bf19b433987870f0a237c1d985b9123d4ea63878909921226729d3c5350a16016427753a58c5619b29bbc53526ed232603988c901f54e8e51f8072a7430aa401081649143014c450539f962e17ec40c819b118225dc2ee539d808e13ec9858a3f13f11d5625c8754a737238497e82a49d7b065c75e81de8fa306143e8538385b21b6c9c149ad816a4c640ca82dd13594e6605d81f126314e5e1b6847b1259120e2418820a72b066c21653938e82153a9c8c40305594e3e3af8560a71b15e42d24a5f85a2297a9c5c6d52566248c2984ac7809a4b2c4a68ac70149336e3048cdaa71305ec04e46a7a5924c240aa829f032a1a9a9a6c4ff09a54cce4a692cb009a4ccc051857926994e0e10a8403055d4e0629a861326ef141c2af5375808e13929b1c6f3269f18f432688270b8d49a61a28c2304153fc632387029db313fc26a4e57819a1592728c0e90add183e30787630ab9259e2808966964f202c38147738b5a18143e245778b5a264a2b9c5770ee615ca3e3c3c90f8d01860308b269beb14d429b858c9b0720643864d7d8242169a43cc35510f134b60ba862699df1444269427d8d2a09f2675c0f10a9d099e3a1854e823f1a54133811e99cf017c2a084ec99b714dc2af4cada6120a7a5ffc0f700dd2ff60d089e4945f05f44dac2c7013925760c881048f9b190453646df886210dc2128d2c86170c2c20d8bfb082e2ffa20dc30b0836108466e45999b0632b43408ca8885b0104517807086172ff466d842d19d507de1ba83730dbd04e609c8cf719ce105c6774139827233ac2118cdc827310742178cda81bf202409c80df0b9e07dc3a68888860f063401d810885d3010417480a48273037c09e87bb0f9a037c1f485b30a56149409c85a10b32209c3bc83070f0a24bc39488730ef21e1429585cf24d218ac2694307860e0c2c1df4779831e4db236fc18f097a203423545998f9a1f543dd80df0b4216649b7852b06ea0abc1598e51061a0be416e87570b6616b4292897109a61354007802510120b4c27685cf02d24ddc04e88b125964b246be8e571c6918de0d08aa28c4f4b2496589b487e713044ae40df81be1e043bc85b126b2170c2d78f5326c50fbe137838104690e0e3a692b681bf149429585b326b2063c36f93751ca20be49bd936f055e0b4415985c3031e06340b480df0a221d5a126c26f04da3d2206fd36326f60b742d785b10c6e037c6f68f5281bf16cc2d785b101be37dc7a940df8b5a16cc9a786330b5e16c406f8e1b1ea5037e57181a11db222f4005800306e2036c06f80dd11b623c47f88df31bea3fb40aa8827046608bc1f783f30c4e0f141c18265049918de9b182dd0b6616b431b93810a6644ac92a935522f54e062d785b11c6a3d4a31bd3630c6e191472bc6330a66056c85390d7210e00bc1378381013a4b0c11a4637a6c618cc2d98e570a66056c8b28e6d21de00bc4138381013a18dc45c919511ee09bc11a53538c6e209a72bd36305ba4dfc72b802d26c60b749bf8e570c6616b404e88b911ee14cc0ad920b1dc60e0441382350c6e09bc9a94e578b5e16c42d68e571ea54dfe5718ed9117a000c459809ca6f71f043dd85a6954700b455153799fa2036c7e753779bee37cc70d93551bd94dbe1bb821b104d39469b78e50a6eb16cc2d89359031e170c49792d90e9a221236fc30d1516006c3e983750e9a1b7a551caa302e24dc626088b701394dbe29585250f7e1ef4396411b8236071a9b6c80d0b9d4dae2d785b11ea54da6249848f0fa54d962999048994f0134054468f8d1e329a9b1c52b0e9a1bea4e0c7a3087607f43ff8397138126e625589b89b071a6c3428d828d331a0c34c869d19814d3e8018fd91fde036c9a753618f7e1ef4391535f80564d760208070a6b70184277534fa09a3fbc9a79046a6b320242e7535581b63b629a9c15b21ae450c94a935181b64d3e0b98ed995c639ae96381f49ca31f4c3c28377104d35fe356886e9afb4b4c7288ed915b239aa347cd7d1afe1a743478cba9aff35f466386971b4535f634c869f0d2632e2653cca71afe35f434a8d849aff1a4434d8d7e994f32ac656868d194d1d5e29c87570ab94d360ca85eaa693013427253478a560574158413b8bea0772045c08b011a095c09d534582ca488c0b0533f8a76157a99cc8190bb90f961f28294a66b060c4e65333809a138a995c6db055d4c9631184bd04194c8e0b28021055d4c7602384e2a62f151c98c531581ca4c4e2018164a62316e40b147e58fca1f9c2985301862206cc05c52f585c60a8a96fc61b0ac54b66242891ea5ab017c2a09318a5831e841e6842f03514afe3d787e9123e4cbc1d2848d13662c9223ac475095135ee6bd8cad195219ec6534d7ba57e1a543448d7aa57f360c33f8d7ea56f1b5437f47e38fc611fa95ac75f0ab94ace2d692a98a8614c232bc65725514ab641388030b8d4aa68e28f108caf195c50c815a8caf195c4c44a3781b6282a4c4c98902b5195e32b8025004e00ac51b90288caf195c07752778cb249ca57fc825256d195e023815b09ea14cc82d8a3b2052)) (q (ReplayFast.packedGroup 6 0x4d0403381f1140d053e0808621029e05a420593fc829f02140c78a24820307240428135022a03740438a7b012e02541708a9113ce0794522810100ce034c2a58621161e053c569847d063207ac8074319834217fc4bf8987070a4ac43ef8475144a0f0c22f8aa883d704040138135022a0374170808727d2279c04a813500ce034c310852d02d217220a7c135022a021c53d8097003e004404c8095040208840fc845314c62afc512824904da053c8b54101826a045406e82e11522279c0f28a45039202140438a7b012e07ac2a59341140e07c4569822103f2114c55f8a25155204040a780f321ed07c608783cd0d7e11d20f5ca45026a04544f38099012a03741708a91062e1c140e4809703e206840f58a6304ae0c4c2468495157e2c8c0a78483144a271c0fd89830bfe2c3a0f8cf5f019246620f5c13503d63f1c064929883d7026404a83170e0a072429685290c1a2c3c2f785ff06321c7c4c08b1d16361f3c342874483cb026404a8317012e0c9424983b904ae071c53185d10e0a07240f781eb15a60f441958b1d0e362c8c23b84a908662082042c135022a03742968097012a432c8c682e11522279c04291cd071a07940f885c8871b04d404a90cb012e463406e811505c22a4404291cd27be2afc82f80870a5a14a4522814f24fe240430684e924e102160e48197010904d60438a7b05aa0c7c0438a7b026a10541c68ad328022aa49f88b1f07962afc20e8b210dee0f14548833913cd0f2e04b809927cd0f1620a808714f608e453183d301ba14bc04b8095163a1bec2318a970f962afc4d883f10f9e1d1c84a438d810e0e3453d4135810e29ec09a8ad3071b0d3c4f34221888229c209ac13508e211dca034135863e03740438a7b012a04d45548221144a117c865905f240208e4017821314c608cc1e588ef094e4c244a28a050a661f3c94287490ea22c72110c221026a2aa406e808714f614b40b4838d128225cc1e2905f02da4d0c8e643c588c2111c5908abf07ee4af457a438da812279a110c08714f6025c1104135810e29ec04b813504430b5c8c64135863e0f0c253894112e6250c19e80dd010e29ec09a905f044228942268465157e2c841fb87a30ff5088611081fd01f22bd2110c7a515e904d618f83c3094e25143e780dd010e29ec04a89e706720d4c5488b1d026a0b5c865413585da14cc3a440dd810e29ec04b8099012a3a8c7539045216245d44f3841323da00bc2378aa9071a02744588135063e0d2c1a7833914c62b4c54883c5044250041288473094e250c9f980dc826b11bc1c68a251552021c53d8135082a1164226846515a62afc59084710f461f843fc89b907f511be04b809922ea41140438a7b0a5a11bc09a845f08c228940b681cf237111be20989e70132021c53d834b069e0ce41a98a6315a62a4458e847308c64914237923128121184223893f16422afc255934a88df10549f885170da5104e0438a7b05aa104a231c6770d3618a458f4413810e29ec16c8134872712ac48c438d812e02648ba904502d205b40b891b90202449a09ac099012a42c4822811513ce025c8ba808714f614b4294923102ea289409a8ad32802127455491b9047207ec0f28a63148a0cac19181a1163a2a4492093870bdd021e2978097003e004404c82b3010e41148ba839323da092c2098115058a48c41c684630e01104e1598011003e0264043839323da091c29789e706b21bf21c9c099010e4114159852f058e48c40ebc8130e01021e159852f012e026437e8701010e075c08a87610e322a4414e8abf07264cbc3f484131552105422283a508de2b4c35483c3163e129c3ce87c68e3314bc15986fd010e075c08a834713cd075e15c82b52069021e159852f0e021bf400f801101320254125824707b20e241c98b1f157e0a745488341062e095c08a8a650e320ae414b907b03ae279c0438ae488c7118c8938171144902160428a44a803105ca005409863e0d2c25383cb14c5501e55f839f164550161eb94038f5e2c92a00c42f157e2a5c59040dd918e037444553ff829e28929fec097012a42547f3817121194fee04b80991e0e3c341f88f10a7bf025c04c93de8fbf053c0d08abf073e113c59187df1641207e24a88328fbf20fc3ef881ea7f31234209527fa196068493f5357891a1ca23e3d3570f8d2bde328824a952f025c04c844f265d2a26539833913b515d698482a287f32bdc50243cf879e0fe418c8a890aea2a5a406c80d0b954fde008801d020527fe3a7855c847b0f643d8823d26750f461e883cb13fd4fd632886fca7e7012402588c6a2db12242644133a2da04ca3a3c2ed0e8d4fc61ee87ab16494fbe32882d90e014fb643888b6a7d7084c11542398a5e02641ec823905b62c941a687b10f5e1bea9f4c9a101394f9e9968411074a1dec59253e58eca4f8e40586fea7c314b430d85c8a7bf123499653dd90261bfa9edc2b91201022e249808aa7b30ccc986809c873b00cc1ce53d7a5de01341c389f8a7ab147c66d497d918a25f29e9c4590995245e1608916a7a3065c0a953cf84264b82989c5b326254f364088792a78f16b429b93c6a79709b41618334a62b061498a53c980be008a9e3c6030bdd4f16061933ea787084c15253c18c760b9c9dfd19106611b7636e92b2a77b04a424e81e093eb196417189f4a777) (q (ReplayFast.packedGroup 6 0x16a273ad4030209397624f91da91ab066446a83ca9c8f18542e5487190e210fa711c48b106537862988b338fe21042596c819165306642ee4b2587ce1e4a591c16f07e224fa590c17313f52c7e073871c963b44cc1154b1b87e20552588c5ad22f92c3e0ca8154960b20a43fa4327864e076a581c3f105452bd61da83b906292bbe4128605110d2b961b9837704912b4e32c8a868bff1d0c2ff4ac58a8e0c3498c448d891a0c52512c541144920862a281b91042059a511c3eb14452afe25185fb03bd2aa61c0843e953316cc2e64a97903235ba548c5b302c51f1e2dc87c687f7269c1fd92d4950f0b8c3874a7b8312173a538c4a3066920462e785c91022209a532c5b31665298e25081de94c305ec0be910294bf025402980350d6929760b3837901d22b72522c2bf058e479a518c01902cd28b629586fe934701744d141af8182017c4d381af134528963df87c100be13ca503c1ab02c5279e0ba817d1e71271e4e391ff057e47aa4e6c0c105fe06cc05949c7858e0af491749c385ae26f6409870293731b6c16786fc93631efc279498785ae4f724c1c6fb0a56171a4c0d2a511272024449924692ff3d147ac83cb1f7525ce90682bd247525060948af3000e03ea49fc19902a9246636d82f70559240636d82f72721235e1b9837508d922861bc837502c9226e0c181ab139a208600c80b48ff7137c0ab45bd8b7a2a623efc2af14ba0aaa390c24b0e421c023ecc52b0e011f3e2a281b501711f2e2a280ba8f8f03940b347b18a4e1c023bcc7b1164917962f28a86823304642b747538f8204741df474990161f8a1efc3f704550a967448e9b057a0a921b0c36106c60f7c14a41d19026063c0e846df8cb21cc440c8da887df00c41f743f985da0fe220dc6df08351d1e15c89bc8a1b14f42864699804e4e222ccc6990b31037e30e80de8e8b0b54530472b8a8e219a219c2d30865053e065814e8c1f14dc30747258c3a1de2390c44b257d1c7e2a393008e3b16d4588471b8a8a06ec24a80ba8e33115ca0246e38db6297a1f3c6e316090dbe3d483e686db149c37f42a586da0dbc15246cba58e0562363c88b114a01c235fc36d06de0afc1524141830e050235dc53725f5192e29b861125f518ae2d981830b9517fe25183328a5b121c18d44e99026111a1b8c0c906e112ae16e89b2894f24942ee44758c4215920f9c1f30e450dc629a850b1151003600680571bc10dae31586af138500362538eeb001a07ac72e400d8082388c1b8836d001a3a0c1b585b30b5a39d477a817102ae0684516400d804e0dc41b78177001a11d21b5ce23004e129c775934302d2063c767851112e2134c7498633058e2a041b544a78a66388a241c6070b9111f62878b2886d70dbc1b5802f04650036466800c88eb0dc41b5812901f511c60c387d888df14142f144658a2a178a231c6190ab911861b8836f1115114e27c9374889f184c99f444d8b5a391a223c5b303121732220c2cd08020bd415444338db61004156408b817e022a13cc27900ae3eba209c6030ac5102e3b3856087f7124c18a40bd80a602f435d43f791e6240a1e9c6db0df90f460208b16879b14e43a943cb82d642821e2c6e105590f0e29a84ff0ac10e3656388a48713017c4b343858a26192c49a43198c66134a0bfc5b902fd09e618c8278869b16cc0c193428633417c013831924e20d344aa809306564a0c5778a3b24010d3618c9271069a4c742bc85110c26168c26985a50f5219141f487da86af144c95a434d863249c427d9283065719144fe43258db60aaa18cc319269a09e218cc3191da63b44326863d15ba209c192827984f2056a192c5351db2004429843198b5e09e493c8ed900262b1213cc53320bd08e627f855c845305745184221a5ba08aa100c26d008200ac0f2807083e3160c2d241eb8a2217c20f2c8a525962bb20e5c4fb13f1053e3ad8515259d050e161809c826b084c83f412f83362cb2045c05311ae022c450410d889e0a9c246889a82031cac293872481bb03940af40878e3a1c842984085810e2c844048084810f1fdc042852d166902162978011002e14a404c801d012a021404481cd1642021c591883b107e20e441e8b1d15a62c7c587820107be0e24363859f0b3616445488aa90fb6281c5728af5020e2c0c276877d01ee04bc58d872d0e164a9a043c085039a022404383df0916037426689e70a5a050a06ec0850112021c1aa89e6810f0e7c0438085039a2c840448ad310aa214458e8b1f021a0e241a68468810f02140e68b21011214bc0438b2301ba2b4c42a8b1d021a0d3438040dd810e2c8c04281cd011214bc11486fa810f02140e68b21011220ec41f8839107a2c745698b1f161e1b1c1ab84cb0b36080c3659320810b14b404b8529012a037409a8115010a1054080808715220b8484a81e507e2289455f839f03962c8c4f38a4503f62c3c2f785d721b9021e04c808714f604d4042841505b6045400f8011012a4f7c55f814f15a6080424393730491053e20a9401083a2aa459082390dee298c1958b1c810b0214080c135002202544f380cf01aa147c26b4085810a021c04b809502023f9c84a814f03ca28940c58aa321190796008801d02d209e49fe414f812a025c0809095010a021c53d814f044211649ff8abe829f065404a81c9026a2b4c0a789e701a6) (ReplayFast.packedGroup 6 0x196427d827313f2253c478892d1026111c8ad80db111a083c1099413236524b6881815b0702509c115821323651a8653e910a86a3013c01583511fea04a49d1832b20d918d60cc940d07950d46027942f06a2056c31a89bd228518d6a17802b008e05dc16b8813137a111c2269195252a036c0cc8aa312e60bdc240c6db14150d46a17804702560cac8a1412b858e1a6445a88cb117223dc0158129070250dca0b84f5001603f67d384d280a315142bb404f86a2137438280571a763c241958f190cb21ccc0278813088e11347838f17033217e49db89991e39013e02b832b1e3213dc39986591e0a00c46dc8db51e123c440bc8381279a25644af895700ee266c44a894d0e1e1c344fc84e10902001c028804f282e03f40958569125a25ac2b886350f361a829e6c0571e3213dc78493cd1e2e16b492394391e394f3678c84f70e6617e42a753b7a83a14ac9234d3b8a660d42438d3b70b9d2016226871d10090d4602b8f1500ae3d147b58dd91bb60d4443882d7102626f42238fbd1eb211344bf88dd125213842bc8d3b057a3e3448c94130db6101401080150436075c7a98a59104e15ba69dc0571f7628c60cc8aa290e3015c7a281770e0a056c16383811a76145c7de8659284e3e349e68fbb0b5a18049238a310b8e3f0448287f7094221c29e6c05702b64f347de5427a8260b3c00a84cf19c629641cc53cd9e8a19641638177005e0e542e892c9124e25fc2d99247279a3f0269dc4dd0e0a134c322864d274a3ef41cc86591a7526f616b8645137928c62a293c3144e0fac1f882dd1eb206e4518435180ae3dac7a28dd91bb6137438284f509a61354322864d0c7a4e9400a8fbd104e504c32c92471f1a3f0415e873106a2204c22385c70c0225fca138fbaa877266c6c1435182b60e641c084a11a86338c1a88d34946328c405d54398bfa1cdc2a754378d32251c579543581b60fc44488903278550ce15d92b48f8f06e43e3542f805650baa18cf590fee2a62a17c273273949ce9399374a74713ec0238273274627e2988c5b303124c423d7c7af07314ba606292e8a85b14cc83353bb91b64eea05ec0370a3202f2a15c6330cb550a601b86b4a83f06ac05a852502cd24661678918992f4b244a6941f192d509e6c1899b11c150964a589faa5bb1d9496e5423a0625086299920c933317e44cc541f800e27e2a0ec7651012185437d93a51b254ea69d48a26a8371a441154999903226646c14ad58a4e2b52045c0370a2a022a741c4f71d055066513865927514f9e0c993e6a82f00c40bc838101f54e6e0b983f104260aec9cd89fa84670e0411954159bf237dc1df541385ee2ada702ce051c060efaa08c0352505503e81d82bb20a9503646d89750bb9502e70182bb1c1950269239034a80f1cf483e5005a0b605bc80f4fe99ffe3fa40bc9004a80b1bc42985373a6e647a415f91fca8031b6441753ff8c2a202444253fd823a13ca53dc81314f54f363988d82900b20149e653f3859a0aaa9f3d32d06154ede2d98192a67329140ad5245a48a4ce479d53a19ece0afc7b14d8181ce040a655c5991b0a36043448caa93cf279c7ab81711e814e260c58813212911f602c847ca70f01045794165a2ba059222fc45f020d4dce15e82c724594db6493899ea5034a0439b8278a697184c065851f0ac9442e8d482bd2365165e2cb82bf058e442a034c22b000e01a407d5341901218744c15339a48a05f47b35301874e4c02989c71d0f25446e163911aa623100c9d0524da49a1f7a11cc53504714c1e167923aa6030e9418e4a41961617344018a40a56b084c9db44838b5a0634241451d8a3a14dc30492b483e318340f846bb8c061aea96ec8090c3a2212593c2d7164d4b3e29585cca57f086415852bd8ece26e2495c6031255192e066864aa563045c081444b88960422953c2f508654a960d09338a50b32cc65a8849193126f63b089bca4e3066c9814a6194c2056a17ec2fd24e141161bc904493e706144f946d18f7e1eec36846d38a461b4a941c37306ee090a93fc545037202d293cc6e1260d49c618083bea48b05dc0bd8f40a4830624989522f8a6a48ba8fcc2cd23f148c6139865aa44711c45329223153148be28386b0a4030be43e945098a12157247dc2f911f547e698a852b272147b608b814aa3d70dd41bb82b08bcb03043e782ff0c1a06d4744898f00ba151461185e5097e47e28e6c66907cd46e60c7846aa31b15bc00c84ec8eab185c0a280c70ea9162e6ef8ddd077d0186030858b09e50e6e020839aa2fb424c0b89086a2eb185c7684e75827a063473a909488eb147423a48878f761ef4443516b835a06042019310a26716f40b346d38faa1b4a08cc11d02311d5e30c8756a24f05b40cc8abea1ef184c2e34a99830e2a62483c2b10f0a241a526c6031499432e49788ce8aeb0fc42ba50b18322173a850c19126d9188e3ea8623110d2a460c18a90a12b185c2e7508d831a173a83fc13d0c2e06342e782070e320412503c1830b66281a82fc277273941161b981069f5f0c3411f4ef584ba19ca775c5b302cd3b4e4a684529da3063c2e74ecf9846081a753c5fd0a9d0fee02f854109de4b5412e83fa913f181c2d6889e9d470fc497a4e9b8a8a06d405d4e9382e628aa25ac62309693a263e087bd0b093a0e32c86a290d721ac36045a98f76)))) (q (q (ReplayFast.packedGroup 6 0x2eaa59bc42f083a34c225dc37506f23baa236c213046700c4119411386ee0dd4900406f80ee01bc45183af075a0e8c1d8837506e6360c59b814d037a14cc6f68e05032e405c5ab82d7102611b42348169093212ec71485fd1d7a077c16e88e502264b2c6da4b57829a0dd470683f102de28e45ab8be300f617c40c950178a6637b40cb83ad07460ec46c183af1c0a05340de854b06ea03445ab83f11c1a0b5c5a9829d16aa0c7436a875127b9404e16a8af69fd706541ba83791bda37dc0cd81670b72386a6dac9e5014636dc01f942891430eb41d8837506f2057c8ae88a0968f202c2344b37914601bc03b8db51b060eb41d8837506f22d1c2d98167038a2c2459b8fa78a6637b259bc3ad075e0c74075854b07460ec42998e051c4a0bb402b80d1029636dc0948b369d071b549544e4985aa0a0a6dac3af075a0e8c1d88375164e2994299941495ef0ddc1b98af69b070ddc1ba82cf265534ee1bb83731c910a0e141941080df01bc03b445382d205c44688e6080ef14cc6fd406f914601dc037805f12ce114a61cc5331bfd2e462998e1e88a714cc70d406f80de2e4427c8c9680df015c4a08c39192e025401d86b5007e14cc2a580e11c4a0dcc1bc81070242114c037802b14ce37fa61ccc39192f14cc7094c399722011c2998df315e6114e452894d08a52e4602b894090030e041f88b9080ef228c03b83ad076217440e08b47033217e42e8854b0f160eb429988011c26038471283030a8e30e423f875122ad30e61d683a307620ebc1bb83750fa6381430a8c4518760fc414e8e0d05ae30e2400c5d10f160eb44d3880113960c0c1a188351c4a325c9ff8e28992f206439b8c52968f14cc6fb49418a6636da229c54b1c2603842298e250caa23a618185470daa1d44393407780ae0dd41bc8a650b6623440b381690312065403b853300ae36dc27e81dd8656387a03bc5f9164e14cc6db8e0d005204a40ee88e711d201dc0478941070228ec6ff4b278a6637ca507c37706f2283a520c37706f200cc50748218b7220824bcc5b902cd258660e8423182525460c488d081030164a14407b80f6020435a491b91a2399246bc37506e62d1c5a28417169123462d988a0914714cc703488b812a014ca14486182060f6c084407584e601d2400c9a7068e272a316c62d0cdd1ee617b82cd2621190e2c08e50809f015c070804f07db3c242998f6a809f228c1f6853301c2013c04a8e7d1cfe190c138815a8c8703848eb81cb129e23c4013804f13e218cc32891a904e60b1c32d822f2366083ca0943ed91460384027901f0396254c44a901b0e6628ec4f890110c6609cc74140e1809e1afc070804f07da2bac29980571e3227c4399865900ae36dc6dd863d0c9a0a944138f17248e17e478e88192876254c4bc84e10af229042ee818703323c1a1f6c0e1009e015c78a88a300ae3ef46ec8ddb012a27c457c8f7d005e09c431e864d054a056c4138fbb02f60b1c9238fc10942027440c85fb0e6222e44588951192e50c443042eb9126491c118c64326a50386070853301c2013c02b84dd15d627c4326863d0ca200ec27c8047063e02542f88231005650bc70f8e21104e491c83d85fd2872255c4ad8961129a023c468931d00de15e40908a41136e05a480582a504e241cc32b819914c50a9604a8545164d08c627c90311c0237fc0e588271252491c4ad94392069038602780e115d627c4328823105d62464a0982cf07d627c432882a50c9a00ec04a85f109ea4dbc4c992470a8a1ee41f6815a8f73009c023817b0f7222c445a92c9129a023c0e5806f252a048449f89b723291ee6013809d058e4834908920b0cbb19640e587310ad720649d642eba47650bc8f3423195d627c43288633007640f4836902d2826072c01582730042083c4a793a311e2048448d823081c3013c18f809515f20bac07082d715d60a941f6c1911026235c13842a59d1a50bc77440e1853603ac0ad93390d3222e497e82a50d7e0382175c04f15f200ec023902d0056084c575906d13e209cc0e593a30c66253c090880084e3064440989f1155e049e29285cc81c30afc34c88b5011e22c44a688b925fa009c02383ed263a1394187806f0426289c9e187b90cba09c4093888b05d60fc42b580e091472bac02746bf89ea17c21f6c047004e0afc34c88b9116222d497e894d011e1afc0e5937500de1edc32e812711460bac1f682a2964f16b430087950b5a2c7c226880f166128861f889fa93331fdc2264973842650d2496c5270c0215fc91448978eca224a074c0e90e390d4640482d50ca21d94381404f9476013c1a8911300ae3df48d48ec7065648321a8c05706a21a8e2998f0a86a314cc7f690111d8e0cac818404f809e0d4427c892d112e14cc195901f0cb21ccc13981cb12a6266c44a86a30c6625cc81184db002a504c80982bb1b06405c80e8813089925ce3b28b271372405c15d9012912f24b427c802b008e14cc7f5832b203e196439982732746072c4a7895312aa23c444a86a30c66136c00a94132026084c5108896925b50bc27c80470a660cac7108ff91c3e2bcc047895b287241ec480c6150eca2024923936b13051a863848a2686a3013c015804706a2440c80d892d05660b1c88586a102b6504c48091d7041e456c93a81cb808e072a496d1030056011c382832b23ae) (ReplayFast.packedGroup 6 0xf46ff8221114a07761fa81dc844300f42998dff007637cc7068381030203546f68041004a0ebc1d683a307624b2c05282dd04ca3814a05821303ba09cc11083f480d3002403443f589fa4bfa132c6db23d5060601b894081ab00dc06a894082df0dd41bc81ab0302057a06ac0d500762c9a06ac03d006e00cc1d783a306ee0dd41b985331bfe0354a098db51d7a01fc1478e071c1a389439d826d07022d8c6478c850dee324420e8429190e07e45f840d5801e14cc01e8dff02de00dc01983af075a0e8c1d88e0501aa38942a389ef051e381c136846704ca0fd467d44679bfe0dcc16d8e0d0702315a1fac033001e27bc7038547007a37fc0b7837506e6099416e823f151607bc409846a84cb1b5401e8dff04da084c0128ae9121e23bc198865b0e5e1d0c31990171c5103566ff83ad07460ec41d78e05042605bc01980d504ca0304703873b04da0da697082e3050f21a419842658e0a0eb41d183b1075e38146ff82651bee0a1c70682d7051e0c54703826d05c62d82143c37506e62002132c37506f2507a06acdff04ca03044c780d484cb1c141d683a307620ebc7028dff051e0c54703826d05c6315206ac78b0e0a0eb441a8e1b06ea0dcc06a8b7b1706381c1c088191c1a38a425c8b4682df00cc1d783ad07460ec41ba8373056636d4702940b056a381c25c818f08cd048e0918e87057a3a5a091c2c305723a1206ac31f075e0e8c10e826d051e2d7a03fc37706ea2b2a03ecded032e3faa03bc28705c60b9c719406f906a2202019c533006601bc2f1854b00de0c7c1d683a300fa133403b8e29094617843cb83b100663af41d78e0502de45741ba8373102625442358df7032237cc03f82e105c637b471286d501aa23549598e1a81ab0eb41d881291b6e014c11f92b3038101fe25185fd0bfe344c48a886d1a3203dc0f0407d8f2e0eb41d183b100663af41d78e051b6605bc20a915d00ee01bc18f854b06d20dd41b98837101621fc4a88df711ae301454a8d151716345c6948cd703221e8c06b80d507ea1ffc16c8df300a626fc6ff837f0d6a01fc03e8c7d17b2099409188c691af00cc4a88df710fe1e5c1d683a307623af41d78e0502de01dc03782e105c637b471286d50a8e1ca440a88251c3607042fc81990c6a2fac0c88df290ff0eb41d183b100663af41d78e0500de1d3471282e3101605bc8ae8077063e152c4a8887f0bf2113470d487f90fe16b43028cd317122a3c3758a8301a921fe6fb83ad0762386c0e081990c2a30ea3cbc3ad07460ec40198ebd075e38140b7807700de0c7c1ba837302d2204c468846b1bee13340b58b111c3607042fc81990f2e235c3a6887f1c4a0b8c61d48d7906e31046238c51138221f41e48c4e8f2f01bc01985e390261cbc39d87411c4a1e5c70f416f8066204c1d780331d7a01bc18f83ad062a05bc3a685e30a6638a22f1c16f00660dd41b9806f063e0eb41d183af1d7a0c543a684cd08d21bd43a585e305ba457403b85fd0bfe182c4af85330a9e387c27e84f71b6e11bc709416f91ae14cc2f1806f063e0ebc0198ebd075a0c4c2a58eeb1c3e025418f83af07460a446ff826f16e205bc06b48d7875e00cc75e806f063e0eb418a87978daa01ea376c7970a9d178e0378741172200cc1d78ebd00de0c7c1d683150daa1cbc3a187410bc6202c03d45e39e02204c03dc6450df500ce376806f00ee12741bb80330db60dd41588099063e0eb41d184c50a9601ec5ab80d701aa05be055942880f705bc0378077093a0ddc01986db06ea0ac416e8db50dc6026418f83ad074613148ae86f90dee235c186853300de0c7c2a58e250e762e9c06b807b0bc5235e037831f0a960dcc06a8b93174a14cc6ff8ded044e4b4c8c8832c82df325c0378077093a00cc1bb86db06ea0ac404c831f075a0e8c262854b199e235c06b80ad14822e740b789610976064a4b0c37506e62584604416f86ea0de40b4817b02de057c6fb4b9d80660264037831f0a960eb41d184c50db636d403b849d199e235c06b8a4106ee0dd415880ad00be1ad403f8541061a1b8c1bc86f90dee14c42e1815f173a05ec0b78fe8973b0dd41b98c1918124cc460b873b044e3a5246bc54106ea0dcc5ab8b93173a108446b8530999f0ddc36d837505620eb41d184c5075e0dcc06a831b16ae2e4c5ce853f0842219c46bc5c311ad0a1e72182e11d4100ce03780770dda127418f803305b60eb41d184c50a960ebc1bb8373199e00d452f80d506262d5c5c386f90dee09245d382870e823a7c1708e40999f01bc03b86ed093a0c7c01983ad074613142a580d716ae1bdc5d3806f0e8614cc4048e2893030104576403380661bb62998e0c8067152c037807722ba392c18f83ad074613141bb837506e60de424e830b027217845be80d701aa014c011803327ce12ec2d985c5015a02bc0dc8cf1199e14c42fe85f905c61bb436a86e91301392e18f83ad074613141bb837306f23a6424e85e116fa337406b80d500a6297c0118e8500660e04725515d80de0acc6da915d24020ae41628e98a4030ebc1d683a30762381415b8e0ca2bb0acc6da806f075e0eb41d183b10a66381415a910b9dd637fa80bc80b0df53bae01e82d915ed3af61698db586ee0dd499545e1812a1782154c3af075a0ddc1ba82a9055e1b8418d4b5786ea0dcc5c98b9d0846)) (q (ReplayFast.packedGroup 6 0x20ee4208849107635c256fc8551b61295642d884514a92a7642088391ad929564288dae948333cc684883f1a1521de6fa855e864f4efc052405380a640c2140c19b073504be28888a880a729049068053005a009c88b88771f01014e54e812f050242a4029921314aa2ff41934a55850242a452a85f1222e04bc0299213117a236c56c8327869a459a097ca55050242a40299213235a066c2f8911702ee015c7c0804113ca04a409788bd117e23048f988b3011e21b404e832700d904be0bb805324260a048548a41241a3a447478041025204bc2fd921b0eda1f4252aca410a224832140ca41241a14ec04a8e911d1e144435884d30dce193431e82809403184c4f9c5b3030e172209fc03701ca061c09f844b8896111a4ecc80915bd24ae4048e4691ab4cdc0c682850e3242523e8c8930c9a18f441392468f8f03041818a008bff14442ae40a787d64bd2029d4230a6e014c8b3892b11624b2c5a385ad132647a43e390a90bfe46b476081971f02029c06582e123e517fe3e390a90b5a508c29b899323d224ac45892cb0bfe2d1a3e3d42300a6459c5a380c3235a276446a42a18182013a0bfc5b9012e05fa029c0530db616e404b8a41241a05fe29b853080a705fc02990a90b72025c1508e8324310a868f4892b11624b2c45c92fd05da029400482a126e640c22ffc0c90c963e044c091f280a7014c0bfca7b0c06508a029cb4700a60314a114053a3e60b6c8fe91e9056e1f448d6849d0f8e05fc88b892b116e21b445c860b168e27cc7c080bf00a6483416e85ff0666486c39d8383243127ce0bc85450b72025c09481e10bea17bc597816700321c6c58485310db21dcc41747d1968e030ca1147c78b72025c49588b1259606540dc87c7215105fe2dc8097125622c4965817f0fa24c544f990a923d206543e3417f8b72025c49588b125962dec8f4817f21522c443e3c0a726060bb490289ab243105fe5bd91e902fe24ac45c92fd168e15143e381b920620fac9b98a550daa0a8c90c82dd05c6272c8f99205018a013a5bdc5b9012e2dec85485450bd92dee36d8b07240a01345bd4b078b722c1a5bdc92b11624b2c0518b11832a11c2495c92b2062009c0168f81222e2c442f8492ba0625084818892b0a6e15dc4ec9372925702740b4892a968f29049068b278a22336a588c515284128364b38a0d15d3003c0318a4909ad123693f81b91042017424680b8953b015c7c04a95835a4cd2547c96714af003c7274a55812e4b9a520c533206127763a7856293b3204c52649158a221ac246ac9152426270452a88d4938314ec4b0c0c51283184c97d4915829a3a3c0e48dc3054a064a46bc4cb16f923568188199154607ac88b47cb8a76025430185ad280a172a208c4110fe6378235cc0270139014e02987ca8c5f096c317867088970644072844b14c9106e43d86b90fb50c2e185841b11aa301c20c8c0891ab10ac20f8c1291a3234446a8d631092367246ac84710be35ca468c85b10b221046b3487f8dae18c2434c2790e7a4a02400c4d10a9d1ffe98c849301691e5e328803d048d0e0e4048382835f15040d745e182ea0b1404e450380be15042774285831a04f4082424586e6178c16a82850c8e0912235c8131da1119e139826f1ba10d261768e9684430e0464741dd812a0ddc1bc93c881ab060c46840ab8daa4aca042c0ab013e03542a583af07620dd41b984670bc2077418f82210c8a060426b80650d6a14bc51e82d701de02141a5834913b6276420b89dc810b119c06a80ab0bc2152c110818103ba0c7c32284d7075e0ec404f80650d6a14bc51e82d701de021404b8503075a0e8c1ba83730a6638146fb83f1153a089c52b42219722035405584670a662504020850307ea229496580a5114e23c41398033005608742f083af075a0e8c1d8837306f23814110821328163834115838108d50776281821d0bc2250404f854b075e0e8c14780d30a660ebc04f83ad06260e8c1d88e051c0e0b840ee45038bc2152c29987971bfe0ebc04f83ad06260e8c1d889710bc6381406985031c0d1e5e8098dfe8bc70ebc1d18af702de0b5414b45e19282010404f83af06ee0ec41ba837901321b8c132802305ba01940528181117e023c61c804107ea2e42281c50305c201944eb86b488cf146406a84d488531bd45b84249856a3812055c4291f4e035429980aa82470acc6da812282df0ddc1b98651049102ae055837711160ebc1d183731bfe19444b882490a2e0a5a055c37706f20254011805f007e222c01983af075a0e8c1d88467015609946db8e131c0e381427c802b04da084c15a8071114e23c4115865b02de18cc4f88df288cf0e8c44583af043a0a3c1bb8379012a008c02f803f00660dcc6db8e131c0e13e4015826d00e22d8c453846b02df0ebc1d683a307620e04706816f1d7a37dc70280db0acd10a606a8fa708520ddc1bc80950046017c29990e508cd11ae1838df288cf384c02b8db70f1e0ebc70f8671285e23a4712442988520b5461c442995ee30e20c0c6450a06135a06ac0d503023e9a0eec26d16c106062998181007a00dc0198db71bfe010411080a5117e023c0ee4221875a0e8c1d883af1d7a381416e822105c2389470386d50ea20b5c25c8a3d052a0d7a110c3af075a0e8c1d882dd05da099470241818a66060406a8ded0082) (q (ReplayFast.packedGroup 6 0x330413b8b7300be19c476a8931115a182c19882dd27161cb25b9c27700fe021474e831f012a05bc35a8e8b0076394c5b982dd111d2dce70b8547263208fc06b819503562a8c7364243810a0ddc1b9826304de3a2c01a92db04852db65b98b6f0cf62db2097c0c3025d35ee309855e998302143a78dd8997735c41d783ad07460ec42c5826f1b9d32de1bb837505ba1f4c71d82e11d392d5e24f8b569663193459846478c8e1dba655d2cf27b92ef664b85e896bb483c83782bd24792d6e427883d1a1d14be297802293470eec4d1447b9e1e413c139902687fb11ec1fe4b5996b62ef45ae85d316b12ef62ea85d7177907b60f68c5189120702613c5b30b8d3096810804f20312eee476815a96b72f145dd85d916b52fbe5f7900520152fbe5f7918902f6457a5f7c17502da47225f4c7bb0f7a22022cccbe919561664343869f197d2fa665585991b4e1a2c66346859af605960b2867d0d2e1a4c660416582ca1a1c3458cba82cb32dc34f8da082bf05940af46818d024abc6d186851b412f9e5f38be9184a17646164be98bae17546134be797d22f9c2e98bee968f1fa496c4989a666229228bc98900ae2d1c28b85110cad2d1e62884d3208e14cc0ad8ec30c26157c2928b46931331449c089889d5300848994c51a08e015c7cb91c518a242cc067834d22ee14442f8912908260f3409dc5ad0a6e39f426a8a4d002204ea628d1c5018614ec7558ea90a222e74269936b18a13b2e40482789d9314ec06192de9d8b3d4c2694ec38c2615922ddc0990db60b4437182150dfa1bfc327863f249a1fa43c985bb0a6135fe36a80b7060623a46bf80b90e524ae437d4ebf818a14ec97d4ea18336438a74ac4d902013a4617c83c48fd71fac41646d38eba1b4a486c76304710bbe48682ee959b02545664d9f8a264b9258ec80900f5244e0158911122623c40478b1c846b1b6c156422d805601b2002c235000a08b23efc7f30fbd34fe59188e125fa4ad265ccd3f082e359234dc02b24611a163428cba8d1b14ec29846818d021a3465c867b197d1a3634a86891b3d1a0634d86810d1a32da725c5350a61391e1d983a5051d38ce0d0842c93eb1cd44fa4b318b6e2cc209dc6e90a610456829853324b604540f5912e822b015c08a412b8a2a29d208ac12b1d2204ec30d93c5217e3e8c08a84d31c22414c8c1841324c214dc2d68aad1499104e56c92c717f904ae095813b9c66144492d412b80ae04ec13c91c120a6392c7d18e3324b64e044b8925323ea011c095413b9d22392c8e0813b19b6104c9ea84ff0a263e8c92992651d8e391a09dc51124c2470482981771d7e3b0c40980571f4604a422384d32306193431e83cb0332209c96485c711ca04ea725ce4b1d2338cc92d4e4b9c96015c7d14e4b9c96019c0678e8f8a223a1629d86b09cfb180c728c5370ab9392e2ac84d30ab63afc76193629c8f1d3c9334e338a66414a714c311047d1aae3558a489c271ab45244e0590ca074a6fbc203098936ae29d855c920f10244834a55907636ac52a8d6e9bc307ac0a54db38c7a2b3a363c04709f21b1a6d8c02b04da4b8a69dcd3b1ae309b413b80529a773eac1378f7891a706644694c178a8e305a41dc8151075091601e82448bc700f42f140e1839203820d7ca25035d34a615a93ce88370f8c20d4d1981ca4242229c17708a5345e01e8d3a82df00f40b74af7807a2bda68ac5af1ca1190e2dd86428117222c04544138a6e104a44fc1b7113d344e0c690948f6700cc73e411f8f66047a464c029119115ae0e586590ad533ee31093c498a3184c0f58c5099af003c8724cd3905a333e2d88c978fd614c263ec51112e131460c985c8989f00ac9d14653807604f4329439d8a1e0e72085c04d104a150c394872305ba195408548d3879617e40b5812911a53106015826d00e1197e334887e879b0f3432f815a982709b49af4b91805643f49ae465f8a6641620c0c65f001e06021b4c73506d12dee39181f3124529c625182789447149c37d49dd8e7e29c2454c76308c50f361e680571f510f3660991351722471c5bd9187005222a406180cd218a492c82c89dd117a18ec1e6927c93bb05c445988db013a0b0c15c91fb245627ec1f586e2879b2e448e3861b13ba49ec28983cc93bb14e4609913516f6461c5c891c71152416406190c5019a492c30d827713ba13d44ff49dd82e2010401480db26ba229c45288db25962bb4052888d13f648ac16e8a2291532e448e3861b115249f429c89dc91532e448e3861b115230ee28885649153310493d8c3b218a2e448e388a924d613ec9eb8767249522a629a84ff115131065c891c70c36144c3af856498772e448e38c398c3614449e24c17812a2b14370830d003614c405c82290fa5304e5c891c7031a186c7658ec9180f4f84602c9a5155e27c25f5c21524992e460f58b9097b34eec45e4b9196f6461c5ec90c5039244d43098beb0326134c4d28b910b9d2fae27a851f1d8a3ea25ecc53b16f607240c986130a221ac426986f30b9d2e9627f897096f72dec935851100ae25c47d491fb173a14e493e942f065649ea5cec6130b66171c2888b9389a62e4637986b096f716cc309922f269a2d1e37985c6962314e4433489b8a76030c44d4a53806e294a046c0130032023256fca551b562a7652a8ade907720ec6d58a551539) (ReplayFast.packedGroup 6 0xdcc1a9835b018a03041858139009e1ba4535835888df00d4040878f075e11bc33a83590ece00d4042816f00ae059405f872f075e0e8c745804f0ec21d9477382951de209cc2b586591dc6318c19d87ce88df05bc04a803506ea0dcc2a092d5068a0cec09c830b0dd222721acc085006a1d9c76a431d8a8a181c0da881c82df00d43b380851c7602fc1ac8e9d0e5e00d40b782ed1c923a2c9d483ad01020ebc18e87611dce196423743599b0600d20b7c085017e00d403c8e3b1bb2385c0b783499d1608ec6c18e9c847729e4962828a82df00d46c18035017e021403c8e3b05aa02041d783ad1d3a0c741768b79007a0d620b2c7671bb102fe0408079010a3bb203cc767006b00d4445816f010202fc76e81650ebe3bf43b183a30f021f6c3ba8079075e378c14b827709f6144434286f518b905be04081650ebe1dd421d8034817f0eb43c5808102ca1d8c417875f00f200d41d783a30d2613341a4855b017e0a5c11d86b302de32ea11dc3a3075e05943af8035069202fc14b8559075a1d8c34984cd0f021f6c040877500f20dd41b986850dea1bcc6da846902720c5474c82e304750d261d183ad02ca1d8c3af87810fb602043ba8079006a14ec1d783750692003c98c83150dc636d475e82910dea1bdc5ab888b16e50d2601a888b07460eb40b287630d2613343af87810fb61e2c040882f0eea01e41d78297069232ec26b85550cfa2db4359c3a30f021f6c7408f010946327a26bc07902ca1d7c1d183af052e0d2465d83ad0ec61a4c26687810fb602043ba837506e6135c37a86f318c6319c62e846902721a1c766467d87460ebc0b2875f052e155427a87810ec61f6c1d6878b010220bc03c86f50de636d462f8c6916b619f2349c165187200d21a4c34915c919f67528f011dc227d46f4467b804e417a290c8190bf63122263c51319f501e601a888b02ca1d7c6e88079010200d40b2872f075e0e8c3ba8eb9052e05bc743846708763ab415484fb24e510ee27f850280f300d40b280810f020ebc1d1875f0ec61dd475c87db11160a5c31985110d0900d601a8081075e0eb418d81650f161e041d1875f0ec609943ba8eb9105e04543ed8077098d00d602b843b006a19dc03c83af075a020418d81650f161e041d185211b7a1d8c1328277105e1f6c7228077190608ec63f8555108631da290c43b006a19dc03c83af075a020418d81650f020e8c29082770ec609943ed8077047615645b04521887600d433b83af075a020418d81650f161e041d18de305ce1d8c41787db1bd2131e11d85550ab22e245c68843171d10ee04081650ebe1dd201ac1650ec600d40408165087615542ac83af075a0c6c397878107460ec43af82651dfa39042c587db1e0201dc0208b89171a210c9d9443b82ca10ec3af8e40887700d40b2843b0ebe377221dc03502ca1d7c02080810e5e3bf41978971197500d60b293a7006a10ec2908a7488770ebc1d6808106363bf47208edb00a6099474f8d2925fa230c977403580f2131c01a83498dea4a0a154cebb0cb23ab203bc0771d760d2471a423b84760aa46688d1f0dea19ec68d42a98cfa1a1c66c86f51a4508ee68e8cd51a4a1bd43498d2080f31ad404081650d660e8c1d78297274e0a4413183ad06361cbc21d86bd04760aa403c82379d7638d47568e970cb20bb466a4079847602041bc807714de08dc03c8b788d7b059435a83a3075e119414b443b9d723bf4720843b1db51ad60b286bd070a0ebc1d18465051d05960b2879f0d921ad2359c6b30ee91b261d783a30d920a4452f82968f3f021475880811dda0594131872f075e0eb418d8e3b05ce0c9c020804d1bb211be2378ed48d6b05941d783a311160a5c14786bd126914a629486b4898f00d45724165810a36840b28057098e37622d0c49f0665131e13b826d1dce345c74541659b4202140b2443b809a0cbe173832682cb020477684c70e5e0ebc1d683750eba1dd477385a11d3a3af41328db50dc6056c16e831b0dee1bd4745879f065e1fe421d84f502ca140c43d8c9b1da910ee44589111166385c0178dd9013a10ec48947f9994232f4661887b0cf6332a3cfc37506e622641ba8373083a10bc64245a181021d743ba8837075e0eb41ba837305360b8c18a8c6d18de315463d86f70dea320463c879f08461f8433e867b0ff231cc63f89bf10f6168419e8c7117aa4b0463a44c781021e2c1d783ad074620bc0428eed1d623bc464383151d3a0b8c6d18c551d160b642638cc102b5321e0428ef11d620eb41d1837506e63af46da84c702b61bdc24f8c87192a108c6504da381021cbc1d783ad05360b8c694831518aa320c98486f7121e320441f832e9983127c638435986b24a0a5b9ccbb16d92d5e18f83a3075a131c7808b571d9902065b9874f0102090e0428e3a81031cbc3a5874f1b46330404082e1010a3b9c76882431da93b466d18b73198202041d783ad063e0a6c18982e108df0164a14846f0dea29ba040c74b16e61d3c6d18cc1010a3b9c65b8e9d01323b440408ed49da31cbc121c04d04860c9a6e7c0851c2d33066d1874f16e61d2c397808519823b9c65b8e3b04ee373a6d1c74f1b453aae0428e6c9b9f01041934b738e9e2dcc6d1c7511b4302147584b738a8e02543a5872f0f1e0ebc1d683a3063e1d3c36a874d010a3b9c70b888b052e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa64976435986b20e36322851309a50d661a2915a8693032c8aa803f00be0cbc84740cb9ffe032c1a442fb8daa1d444c340cb8196053e0958f4e8197032c29a91590a76423c0a7916105f645447ff823b285e454c53e915e85f7032c29a91590a76423c293814f22c21d148af82fb070e072a065c0cb12810bee14592f10956454a065c2fb0aae032c7a780c5211e3ffc0a791610ece398c730897122a208ec8a980990db60b3c4dc8a7d0a621bfc31e864d22be1f9c3c9942f0ada456476c800f09d90bee3b385fe829f14e40a7915f06ae0d640a7915f0aae0bea1acc14f1b3e457a0a7c359029e3d3a1c2c5390ece3afc06292e906064b546bf435994ce4544139802b06b21b5429c876706b613fc8ac8071211e3afc0628d7e80e3011c1c6807086b71d6c29c86b086b31d6c29c84f50d610d26299915a868b14cc7ff42a9892a1f8c05586c085230f8c3ed4163899245b4242816282631eac1ee933a822304442b480f70afa2bc4098428f88a24492141c7eb03a61bfa122c6770e0a20dc398881903a6361c6d486870d1636b41308cc882270bdc4e54093819a11d2032c05700c901f60cd8b3e80cb01f403c8035017e01f403283a307623782032c07d00f201940498513006a1e441d8861302264d9a0b2c1650336066425d8e2e82cb38fc0cb84bb1ce1024e04983a3075e0ec41d6858b006a02fc0b28511006a39f20b2ce811c8201041d683b1038a3bcc58b88bd11b607ac72c83cb097639ca049c035055101f6032808506563b9a032c07900fa0e8c1d8837506e6024c032803302ca03443d98dd9050605a412284bb032a29944a8814b1ca6056c0948b3b1672107c20b86b92576076a122c0650066059471d8dd90f66034433b83af075a0e8c1d88e6d037a065c12282951d1609cc5a84283806638ec3d983ad0762228473681bd049305b40cb8b3e82cb0ec403283a303d6052c28880350f22184c2ae81139bea1692032c07d006a0dcc1bc80bf060e03541248677075e0ec4089828305ba0a3c01e8e4f02ca0194294428f80fa02146ec8e3b1d163a747298e6d004e010410982bd02e20e82141c07d048a02146ec8e3b1d163a747298e6d004e0af40b893e8849309140428eed1bb20d2471d40bf819a02fa049c67700f200d43c7878b0f020ebc1d683a3050603041488671012613544b8800f052a4c5c4c78599106a1f6c26193fe812701e401a82a909ea08dc33b828301820a4401a82a906e60de4183807d010a009c3c78677075e19c406083731ca63b541248047039619644aa8b99176e024c5ff4283806a0aa433b828f05220a0a154c51125d10a4602f8501262e1dd4281428f806619dc03e8035075e0e8c1d880c50f66376414181dd1352140401e814b1ca6140c14a8e8b0252114c3ba8273159a1b545e885b3130e064a141c0330cee1e3c1d786711daa013c124c8e91dd908de0428dd880fb021470b8511010a385c01a83af075a0e8c1d892e91bda39f42f88e1b1be608dc06580cd1b6e37ec0e283d100fa12ec45e93bb282908de04280351d86385a0b7c8190c6902fe3108c3a80f3368403c8e87070a02fc2f14165806a1e3c1d7837707620de433880650a5e1c9a05fc0791d0e00f42bd4079817e059403c8da1274e2b9c3ba407980f222f40b28ead017e222c75d83af075a38d418d90c302dd01e605f8079111638d203cd2f302ca3aec03c82b3075e0eb404f8a05063605be1328e9682cb02fc03c82b3006a381c017888b006e38d44518eb10a7214542b080c91cf6020ca148a0f007e3ab40b288bd116602740b4816d123505961ba8379162e028c9828e65032a25e475b40bf817e0cac75c413990762b7c6ba40bf843a01e423380bf0df2021475885110cee021475883af07460a3c6e88035027214d42ae8165010a3ac41d783a3051e374401a878b075a0ec44d4861f0c121884726811508fe39ec266814b025220ec5eb41658f020e8c45487da827319dc01a878f0f020ebc1d186711d5a166427d87db19521d5c15440bf8cee0ebc10e83a3051e374401a8781010a3ac4288868f0fb6187c3ab890d1d7650bc7564079874608741d78079052236d40428eb11c0e048c05f8139274e3ae401a8781075e0eb41d1888b0a2a0c4c2cc87db0eae08da09cc0851d6200d43c783af0eea19c429c80590a1615840648e7b010650a205fc21d1c0e048c0428eb107460ebc03c82911d7200d43c7846714a202fc29c86d5256e14c409c8c630ce213fc2df855c827300d463286830a22317205fc0791d72374410e8e07024636d474b83a3075e0a4423380bf0c661a6c4779309006a31943ba8ebb0d42318a05fc03518ca0ebc37e8c610daa18b4040c67918c501e6573821d075e0e8c1478a6900f227ac7564079810a3ac401a878f075e137433a85130c8a1b3a01ac035056601e40408af70245020601a80bf02720adc0408e0c827300d41598db51c0502fe03c8e068103442c01a82b31b6a01e401a83af075a0e8c1d882491c0d01e63b3803500f2360c0428e9d1d160af470b4079806a0acc1418244806b00d402b824500f2021401a87651de21d841d187810fb60eb43c58081105e3b9c3ba813902b60b5c02b8165017e0ebc14a8e8b04e6318c6358c670e16211462a834518b504e609c846f006a015c122413982de025405f803506ea) (ReplayFast.packedGroup 6 0x9b415a82868d5f1b6c158425984b21abc43749638e7a3a9a4a8c44b2445097e5cf8b4d08422e6a12dc7ef01561362011c25b04be008a277c35509dd1a3e2cc89c50d1d25264918c9708fd250627c8db0925b13f49c9491b83820972471c67f0d2e4d22451cfc904de3e0a450c5110ead1a0e3418888913b06547d744ed8a6a13fc2768ae909d5226604a8099062d223e22d84c481eb009c07a86b88b471f042d1488b832a2a8a43dc2a7062d0ff61d488e2872707f41c983fc90ef021474547e9874e0ecc6fb44858fd21214222840c90eb271c81982bb208521ce15f851690d7495c927865924b12196242840c901b095c723831a8f9316bc3e447ff8a5648da030c3b100c11d260b687488e2f1b6c38b47f9856e3a8a343c18f0d0d05960ca81648fcf0b5c9f241a9878e06a23dfc8490f7d092e16c824a8f4f14e44ff46ad8f4e1ab2229c53f08a509d6245886a823f09d408f40ed91e603b2034c00100d11f8e15d89728f931e2449642eb8eba0baa030c3a900c11b4636889488f7f1cbc54e47ab8a5629721f7c2c107dd1ea60d080708f3f125c3604797874e4c7a3c7c2c704f10ba601382e8861f1a644a3830e8f0314cc83443bb8f7e0edc1dd87bd06261cb23bfc64910061bfa3b5c21304da1b1a3a4c00b25924f420f4c3a903d11d1628084d28e43025c2d989aa8e2f100c169932285bf1b5429c82de8a5f04f40c6852e8d9f1cf408a41ed83da21bc39146cb801e004c2c0856f0a4a13b2356c875052117be2f786ad1a02210467f45a38f76168a364c279058a0452356c84710b2343a2f7cd071a16210c67e445f90ca1aa41d286c0820f041c22f93f08b970b6c2b5c6db0df512b6256916c8543031415045618d5a4e922afc5691619115622a91b48a3f0dbc381441b8f52106a1dac5ad0b950dc60fc81ef17cd097657d80ba83db1c8c12e8728828b1b543a58722823b144499f40c9822e07b2048ca2d248d015628f8145019218842d480910aca00d408e931b06e20ed402a411d823a147c0a286210b490476310851f019204742af877f10ed157e310851f019215942b0856b10e6157c59a405580aa294a2b5c51f0c4205142d545618c42147c0648565028a1b2404844b58ad615821dac6210abe15941d983ad076e0ed410584b5091616942f7877f0d931f242d545ef8b1a37d42f745a98f8216a22afc5250abd1af636a854726c2209c56646b384622b32350c67902d23ce42998f590d661a8235ac2d90e051ace6e48dc70c36301a350c67902d201c40bd8f391eae37246e386a08d6316c43f285cc8d43204c120c24104e11a4e6ca8d9710a23582343c61d10191a1641a88828d071c5c44146798a6605dc0b8807102fa19e40ad867d8c2e11aa33cc17702e201c40be81690c3611ac7348e67268614442d785b11d8919ae30d86358a7214444ff462d8db60b4c9ee45ed85860b8444745e38f821efc27545b7a6d61f62284c75f0a6a14222c5c2c3068915f632489fc8af71d4495b456d87520e940e2456b8ad633dc41c8cf48ad7211441f8d0c8ac3344467c88511a1d14be82288271b022acc2e64529902632aa22fc45f0205112e01d844a8a2b16dc741450b89ba19649d28da6860b0864182832489df391c4b144d7845217b2228c2b508a11326136802b074101d627e8074897717ec952427d8f3209f207fc0ff2771024e3b5809289571dac28992e888eb061c2d984711a320712237c2cf15aa264a233d24d0dfd0d660d086cb17f90a5e12b8467052d032e5fe81a101b642e2031c2c30196018c32885332351018e159835901960b14161865100c5119645e843391b605521e1c5370b6a14c2031cdb51cf2469431e864d00c6209c58840638786191402986db063e46bc21989c508ca469c29a84ff09de4ec403182af08020c6a232c67b00ae3d82219d097235e0b9c32280531cf236d436d8099064a08d49c8801b002a133c20280711ea610cc7258531234e14dc32c91ab037e068461e44338a4a15b427984d5234e13d49eb43c39b6a19140298e790db60264045853b1ec214c401385b7078646bc82f91a70876133c4e2832487871d3c18692b712ca10cc3a443598572032c16186512341032e16282b905860acc06543498ffe0c52144c02104364c4a125d38306b1032e06586db0e02075c40791a5007a27c410a87970512092a065ca3b234101c61a4915300e20acc06591551ffe0b0c8a883598db61b8c10a8651007a1c821a4c0710196455415c8ffe868b1cd413b93c0829f1ffc0e040719ffe0d148ad835922be032c8aa8e631cc201c404a808b0a763d3c0a7874f0daa2b341a49159126213ec02388a5129a139432a85b10b5e1c8c0f98f53146a4e2a1a4c34522b601c427f814f0e9e3a120a7c0cb22aa3ffc1a2915b1cc601c40458f4f06b2457c13b853b22c21cd433d915909fe0d2427784ed0712161c9a68a49138a0ecc0e089ca80e30d148ad835922be032c8aa908f00e245840a7915112e213d427f93d722b1053e065915505ce0d648af87351ffe0d148ad826f005e4f0419383311e9e0024488846511e22822038c34522b61d3c36a814f068a456c29c908f1ffe0d648af80cb22aa019c13b8027019e0f0c2b0915909ea01c2233c3a50635114e031866b09dd114617193a887bb24249704287850e34a21d0c04126ba)) (q (ReplayFast.packedGroup 6 0x16dc7a982b305a627c426d8f111e0a00941c0881109c1220e4048b730c3a4d3a43fc3cd171e40fa2e9c7330e824142270c26f0cb213dc4a9895f09c227e49c980090ba608ac386892711dd2046305899b112a0cd438686a5093220543e188828f5b16cc433457b87e22b0a103c6d50ea20be416789b9064a15ec1c187ad0c5e086c10347cf890624e22d3c9f317a10a2630a9358840f026417c8e9110fe3a5205ec4971c5100ce299832b040e00cc5ff907880670cac29984dd0066081c2d686070b92063c82d85c7069a02f418f80650bca3f8c71080531022011c535904115ee200c16786db05124932103c533065641cc3e7809f1022014c015804709f2137401980bd069a185c8058a93034222fc1cd892902424c742bc85a7147e063c8ba84b90e4a081c11286a8947f402c04f905b17a2032c7fc47cf865614cc7f184dd0a6600cc05e88110656014c01580470182014c1a688d50c2e402c7fc80db08d6416c3f181732082120617b82cf09010226131808885ff16b404a80c113c61f3c2a2831d0a620bfca00456781b6159a515d2cb129a29a49814a0394b649320d5c2cf035520462998be68c732b9c79e43638c72063c40841ab81822464a0982f700360d8c98c80b309720db40d58ae092cb438439b90de928319143b09340913b0224055476ba196259205ec0bd0a662f5205ec533171a137401980bd176e015c1958f190c2e0d3427c8047161a25043b5900b0992229c2bc8fe311b6262c83985f70baa41ec40485cf1a2605a45158ff88ed7250451f931c817b14cc50184dd00660cac7f180531c42387c82780950a8e02f478c8941114e236c36a85310c2e0d342d885af08d6402c7a9905b13e2136c7fc800f0ed6036c0b99041113a054a501c5330656014c26e803317ae413c4a0834d114a2ffc80592cb17fa41ca457c543009a4b2c4a680a526060b740ca8727140622ba47fc18322d623fa630c20f0d5d2aa624f8aa897df2fbc8264801962e17e44004c5f8bee153a4fec381006225644ab88f1129a08ac4fe823287e717e41f983ca98bb1b6c9ee846698934c140cb8bd8987b255c4b143f387e64e4a509c031009a1f8a3e8c0470fa11dae014804701b61dac3f1851692f309b44a082c112f11a461c0846d0d22284a4bcc38112f2229a61dc3a50721159e0188566984b08542334c078db64932519c04d14652fbe085811488cb0fc42324bd189062bfe83f82251ce91f4601487e28eb3011c1fa88a711e21a6a353c21307e21a9a383c19704e610b2140c74116e1077e3ac8afe806724e43838033171a2f441958e211fc61b5402b8bd709f200ac5ff90730bf2066c9388281272a2304090812904da11ec4368ff90ea2261c01d87d120b626dc83d84a117de077a5ffc0ab0ee611340e6907a97a302543598e2101562f5c56690730b5e16c42d98f53201627c45c4c8d31ff11ace2a386d50e9629bc56693610d652ba67818795812a02aa359c6b304622ba2383cbb70f2a027c49c854b0656015c5eb80d10e0e17f42fc907b0ee641ca383c4f90e0e41cc300844d0ee641ec39b94391782256c379808f13e24e1c7fc4707a4e24b2c4ab87068e2f16cc38b47958f2a2e345c48bd109f22f9e1958bd780ae3c625e8c54b176e013c5ea8bd112712f56195904e97a32edc195907300ae17e478c804716192ede1959078973317f42fc9076971f1b6c16981d68e2f062438b47958f2a2e261958fe28f2b151404a80330c0216b43ca8b88971b0cac0294b898a621f2657b87730f912dce36a8a3496b705e455f4b5784ce04542508516950716b454143b7907e2f2a0dec3bd076e06f47444b3b80621f8a59cc2e31a522426484899e9623015c7e44b0d98821cec67540f181e2310257bc80f08991f263e48adc94e30f5c1c8400b801608ca43fc5430fca2bda383c19b0a9e22fc460892912ee177438393488cc7198c43f4267893a29c2078c0f104cd2bee18682aa95ef150c9b092f90a612bc616786fe95d3204c37d4a05809a2812202c405055d2b9620282ac927314cc49c4adf88020c2415649399272015c7844ac785b23fc2502c2ed13ed1df615d8a048d671d2c36a8acd0d6608c488e877d0cc618c49b782da953b506c2364a7585da5062519ce6b152527f633f934881ff4fc407f85aa82171b543a6810a8fbf1f7c157497991e2284a3fcc7f907e250924b9c75d1469119e36d84668147011c2d687dd0c0a28cc0ca857901460e1c98e4939865627f449c897912e614cc01584f9006637f480f8fd3275609cca1788a5011e10b4810894d12b61b543a8931d158e150c80e85d50a9e1cf43e8902292e70cac4fe893912f225cc299901f20424eac47488a50caa3b4a537c6d50ec2151c47493610cc61aca065c173019529ae15d908094d3175498e4a5f857611b252ec63313e1263e2d68e0a927324e44c74a53822a283e3a687d0927327f44bc84f900ce14cc4a0826d011e256c50790210daa24e439787430e82408c58e901e92731b542a580d70a9e294c811874d10120e0c5b88a3500f624e2529c5f50bee407405585ad039a171a507d42f0656407a504c2c113ff127c19a49fd8a6628ec808494b93f6252c3fc49f58ca21c0a4c7c533202902b62a380ad0e4d1ace36a8547012a1acc55349798a6640624b9c7050a9614cc612428785c6) (q (ReplayFast.packedGroup 6 0x263c3ee8aef03621f5c17e87530cce077a056cb9f03f6353a051c74d16e502263a6888280671b648784025947614cc0568e011bfe00cc01287410e7a409c4809034804b13740128939015a14cc0809033014640bc2fc8089008e38046ff803309ee20042a78fd512b62b3404785b10b5e2bcc7a989f11fd9040604484dd004a24e429980ad1c0237fc01984f703963b1c4948fed12b627c4326863d12c6209ca0440a389ba009449c8533015a00cc27b80ab161202548008fd5260a042c9658c3d20690226056853300ae3c2a012c533015a015c78580251faa0404819803309ee114481785430156028c2d68607090640d49998fed114a00a4044935c88a302b4299803300ae3c2c0128fd5020240cc7008dff09ee283c1a6903520020a8644e84d117f9009629980ad00ae3c2c0809033012a02ac8178acd0b5e16c47008dff006613dc5078f53206a136c44e800f004a256c4f7808f11fa409a080c533015a00cc27b86590e6604047ea93b527ae28144a7895312aa24a4813902511b6266c462895b059e1b6c386870f2606153c16e85d7156e0ab4817802107d607442418a9520523fb45909000820300cc3998533015a13dc02b8f0b0396253c49493af11b6256c40a854f063a17d481788190bae40d41a688090e4a423480090291d263fb2056c10108a200cc15093ab114a4b2c05692d305ba229c27b894d26ea19544788085005609cc299867709ba117c36a87510e4e150c1038987207e0f3410982bb0eb208ac2a6c633070227c47fb445f820200cc15093ab114a4b2c0569303032a13dc4a6931d0af2023c4ad8273285e011c299867709ba41d42d6854d20fa1cf44b1854f127217d483f81d12686060c2c28ffb20ba05a4806844d01b60e04464845f1af9153601982a1275650bc299810120ea114445292cb015a4c0c0ca84f7129a4c742bc87650c0a20242a686ff0df618cc2998033054250bc22882b3059e1d64821410188a200cc15093ab114a4b2c05692d305ba13dc4a693750caa023c4ad8085285e14cc26e8bfd24e2227451589390a9e1cbc2e981010f7a24041a6900e8ba7389c4bc44518baa174c150806709ba152c0198677052609cc27b80ad013e034c4e993ab011e256c456860b0a6611442a78b710bea1d343ca8963127202ac39445d58542019c2a580330cee0a4c13984f7015a027c06993ab011e256c452889d145617522e9c2a100ce152c0198677052609cc27b80ad013e034c9d5808f12b62294a17853320a2174c4968b71145620443b740ad92f602b42f2803305424eac27b88a5129a4dd432a808f12b600ac139853309ba1b5447487511fc2150c58492790e463f5c41282131fce1b1c4b187cf26f125ee05685e500660a849d584f7114a25349ba8655011e256c0428533113a23a46f889011fcd227639e8c5e815b0a8403380330cee0a4c2f293ab011e256c139853309ee152c26e80ad1272035c4b189d30baa17e43ca874d16e21d04055904c8f2b02ac83b45d5a7262dac30a8114815b0a8401993ab09ee22944a6931d0af214cc05685d50e823f644c5904c8bab00cc27b82a12756023c4ad854f0bea02b4033867705261794456860b010a09cc299854b0baa1ca43ca889d1fcd1ca6826907708d628241e645d58daa1d345b880d30a8e4d8444140ad8bca00cc0428533015a1d0439e8e0914a502b62f286d50542019c0198677052613dc9d588a5129a4dd432a931d011e256c45388db010a09cc299854b0a9e17d42fb85d5015a1d347f38e2b159a0d342d885af08d6403c7a9827913e23a4c7fe40ad96e230cc05680d28bcb00cc150942f0a663f943948033054250bc2998e27010a179439e8979920241f22f2c72900660a84a1785331c4e4eac047895b010a13dc26e854f120241f44b185f71272179483a47298a6600cc150942f09ee4eac452894d263a15e4047895b115a182c13984dd20a2174c49687291272258c2fc907d10231dcc83a47298bea262c235907520ba17dc160907d0662202492382dd0b9e344c2928a8b1ff6003c4bc44518a6600cc27b87410e7a2fba150c53300ae36ec04284511e36283c78e82a11e2e138605581cd08990a8601980570a6602146dd84511e360a8426e867709ee013427082071e1a084c36a8751130e3c4415d8a0f1e3a1cf404f88010bee24e42a786170b4e27f478244e1813e19dc2a58f0f0526034c3a0826f13a62dc4055874d1e2e3c7440085f71272185c5b544518542013429980571b76021401984f70cb21ccc9da93d7140a254c4948f0f1e1a24044cd889512b627dc16786db1e3a1c342a782dd0556210c00a8a1113090a8629980571b760214781809505421b542a38acd0b6216bc22883030ea21ca47a98a0f09b64e2c00780bc88a314cc02b8f0305422b342d98f0715d23c5c2d785b11b76021401984f70cee1374787829304de3d4c4f88f0507e624e430b846b1e2205cc5078f1d0bee127c5b58bf703f23262150c53300ae36ec04280330cee152c78d865908a2013c150861708d6179446a8f111e2e3c141c089011e3a17dc40c8bbf172e2f144bd839088a300cc02b85331e361ccc32c86770a963c3c149826f08a23c340288f1709c23c743b785f716e232cc30b80d689c3015c29980330e6619642288f0d04de36ec04284f71012185492385b10b5e) (ReplayFast.packedGroup 6 0x227c303932d02020a648168ff5207a3f7c838817307020fc415d88af15862af449b885f08790a6636a92b3012a16b42a18993004a056c03d875102ea4ce414c88b1259222bc8438a2121590a6604e86b9005e00b431c410b804a056c03d831f00ca13740eb88ed02160a6410382a3205a40f415d80570e510a8e26e807b063e0194103802502b64ce415182592136429c86a90ad005e4dc459142a3804a000c94a85f10a321c1a14ccaeb021701ec18f806509ba0cac103810b04b31d44181854722ae025412c80a31292125c26d800f047d075e012815b00f60c7c26e80650656081c05b81d7201245bc99c8bd1004a4594017919521de19e404e88b9116a23dc047846d275618cc2248f5883af2f44085c02502b6042c7ef90a7210e42b40ba9339005e036c1f887fb0139042e012815b009a042c026802502b605d499c80030c6e482c8a0802f0fc502de3a8809501820c0c2a388e9016e1c7c8ab886f01464e2a001ca330c4e000c1ca410ba05a3fd459d903c80f701ec58481d680f7009403d900903ae150c03d802520960a6436a92b30aee025481e8fdf0d8a0b8445e92f30216238c15b82a283af075c57c829883af01ec01288c9203641ac82582991fea0ffc80485b3159a3f7c0268b170336230443686510daa028c0eb907116b6056a1ffc02500f63fd4464901b20d6385c82582990332036c1e5816b14664b247ef88e507fe1ea2464c29900f600948358af91191238e1f583f10dc640f2464c07b004a0a6436a8ff500ae3c5401488e31fbe23241a6900891c701ec0128e172096386414c86d5042e2b3455583ff20da16bc2d8903d20e209dc47e8641115a075c305815b056e1d4a464c02501b628cc0b9810a853301ec0128299119216cc5668fde919f2c2c1cc48c980f60094825829900f6015c0128fdf205a3c5470b9009008e00ac359906d09f623f445388a5129a4dd432a8811207a084c15a888d0e52036c7fa48118a8e025436a830d0e5a1c9c3a6825b2716125c467429980f60a64584832b00ae0094333902d20d63c54836802b09f60d349ca901a8533027c01286d50656015c149866705324acc06989d2853301ec012906b00ae0cac03d8025205a3c54804906d27560a645fe47a9957e41c235ec19b0f51042e085815a8d6f19e40ba90ee8c6f48e48b78637224116768b28a932415085e10b86b287ff028c3a6863f0c9e1af203dc05700f5020e26f8b2280f701ec01283ff237a020c06b8f9b004e3ad403c86d5256649541958a0f24ae28ec08a84fb23de0a4c33385fb10222da49ca8b6b114a42dc2cd894d159a4dd42d785b10caa3d4c5b643ff8656009403d8a3b23de204445388b3147647bc7cd8617110e0d34895846b0cf2056c16386b880f7238c06b83ff05860874012859d00f63ef414986670daa274c9598b5f1ed637646ed8a0f1f821cfc25189dd16e22d9c48886f50dee132c46d89f1088e25fa2cec8e301ae0ffc161821d0daa09b4195829316be274c9598047004a167446486b7114e22cc35c8a611026111c33c90ef02da440a464c047004a13d427d84d31dd23b9c8eb9143252a18f43268827104a23222cec5f113e213d431986f90d6e229c45988f10d7200140b4837b0b9e167408248e387fe0b0c017821d004a238c48d407b858600bc36a874b0c8a2bac03d89731e8a1fdc4098fc102b605f424f8923870202749f6843e923737646ed8617141e0cac1a68fc108d63ef4333888713ce056c04e930d0ea5238e02383ff058600bc10e80250c2e0cac1498887069a11ac0ad88e309ea310445388b30d7217840be90ee91c700940ad826d005e087436a85a309a6135431e864d00220e6495988e309f624c464488a7070222cc2f090ee91c73b9c94a91952286209c20988c9959a435a443c617050a063409e837326f64df460243ff804a0ffc51d8f7c87ff0ffc06b80250daa0cac4438a3b1d1646a41498e8d00a6444c33389d3141e24c40bb812925664844455920b094621b42fd81e0910f2be474591a905263a3433389d3141e09c413384cb16cd220e72a8e530f250ffe01380250c2e0cac51d834d08d6014c8b2815b1262251c2f041e582fa4f6a076c26d15da079407688be864709ac19188c7087a10fc49987e107fd03b6076806c90e7305c16d4825805a05dc5468b169023009492b93ab1f351c1e0128fbb2326482c8ea802b09f61c1a400c9f10daa150c9b081ed10522c7c7a94515a416145491c47c7809a009458b9305232514561c0821308da238c11542598ea2151c18191570daa4d8456688e9012a14543e685d504b221bc49183b9074e1f1c48d47dd85860ae48f347598eb222e23ebc60504de3c2a3e7c72703e60c4a3e6c09720ad1e5639791848eb3182c4ee47538e7e27fa394c0251e2a41b481e902d04e64eac01588a711e2297432d46c79a76145a358c6c702b5199e33386b11f791b1e5ab8e5d23791ad628892d08d63199c7cd826f1ef919d62118b648ccf35c492b827323dd18166b8847a8bcb0ad478645d5876621bc0f945d3831a04f401e8d8127ee185c9bd89a50d621f320efc65103bd16862d088731f0d168616282b91f1113de16285a089a315244c94023804619d222fd24d0b9911460bd817722710d261a4931883bf204c35a41d785b2075a085c81327dd040644f84c3110e)))) (q (q (ReplayFast.packedGroup 6 0x14cc01f804305263c3c78c87d702b2096478b87211e0e36ec04286d5012a017c566854d04e216c42d78f051ea6028c78e85f70e820fcc44e8f0912be255c3058895124a0cc416e823e84b32ba405581d1013e03444e9415980ae00fc299853f1e32010c78787d70e820a4c78882c101123c5c0ac820181a61ca20acc2c11b76021456685b10b5e3d4c0518f1d028b127c2fb80f18dda0cd2044c0ab0aee0b6c528404589ea0112021c03f00ae14cc04287a91e060bec7888f190e423c1c6dd853f09ca3c3410982bb07e2007478b81a100860b7414f890525fa13044618159000e02a2021c7211e0e0bec78880850a7e139478683f10ea236ec36a872722ae19a4497804314722b0c4f0873d01123c72021c53f0daa1cb44d5401d85f61d4436a80ab0b5a0bf4180801d0c9a18f49ef804281b30b6c4ea4043828a200c582403f8656010c299802b00ae01ec83284fd04e600fc7ee935d011e256c06c90490526034c3a089d316e202ac3a69063113a41a206cc533008601ec83284fd007e3f74139802b26ba229c4788085040e0bec81d844920aa084c34d822b0c660e044f88ff2807f010c03d853320ca09cc27e8e15010a015c36a8095159a040405585b10b5e401c83182591ea6412414980a313e21d048348ff3113a17dc469895f12ae03c449c860b112a249401f83ff047d010e0c0853f010a010c27a85e3008b1d14727864d0c7a00443658ace808714cc02b86cd00860a4c06986050e51010e36682010a6614fc36a875126c217441c182fb063e1c8401580850e0a03641398a0f086622744ac895b11b623c4979808f26ba0fd46f78deb1fb63f447eb8009000e010c02283f102b2068c15d822b053e0df417844339fce38cc80740d98056402c7f1905b208206845fe83f1073622f41ac84330242036406d816915823fe22a6cacd0b5e16c40428a25012a14fc36a82b31ea616dc552866909b60054318439d959a16c42d780850c910806299820109fa2a3c83942018d9a14cc0428057073a0a4c069860513a626ac05585b10b5e38748268fe120e63d4c6098201014622b443f90770c160b043a9439d8a7e00ac042875105f6139437e8273073a0104015935d114e229447892cb014a0b7418083cd207e084c15d822b0a9a2e421cec7211fc23f6c7e88fd705fa0c0410982bb07e218cc16e839d045d1bf617d87510e420214839900b20b64104055830105760fc49ef8a888d9b0214361ca250cc72b3432fc5b10b5e19267a9874484631b543a593610a624e2c11880a28b131bec4098a25012a14fc36a86fd154e473416d430185fa02ac00e853f0daa4d848ab8727105219a4326814485fb02ac00f801d0a7e1b549b086fb101e200c32f81458b5a292c3c940618a7e1b543a8936113da1994180814500c213cc41492ab05fa162432486cd0cc61b0a3d4c53f0daa1d449b0809511d22b34334872d8b5e2b3c3268aa68e5314045b445dd802a13522a3cf5313e1139636a875126c223ec1678e9113721f3449743ff85ba0c341ff8330847f17442a38095263208fc9cc8195036607bc2ee894919321cb442284e4829f098c03640b5829e02d228ac2bb1a7d0e0e28a82cf07050e7665688ee8387239c47288db2596070a02cc05907391c7e2b6916c8e0f0e9c26243ff87fe412415a903a8d9f14cc8324449889240ac8fb82bf23c91b16299902a88931124a0746a58a663f72348c60b0ea518e688682c5221d037e1c182db01be264a31bc7410d9d15ee16082bb206d14563a882cf1d22136447d44e58caa1a92202c2c70809112615e82c7244d1016161851687ff0af4161921e86071f5c78c42b784260aec1c0803115390a8e169840483af14cc781410b908a30c2080c5b3159901ee03d8a6700f61b543a889870202025c01286d50b664acc566810b205a41ac7ef804d03ae41b41a6901b162e22fc04793ab00ae3c520ebc025020216cc566810b1fbe013436a8097256641ac0ad834d20362c5c0cd88c110da075c838813f02f22bac7fa41d780f61d4436a8b1c827f17ec531410b8202025c36a85b3159a4acc012815b00f60c7c03284dd02160cac103933903ae04fc85390d7005e027445a808f2756015c79741d792a2298209fc02503ae22c404e86b9005e0a6409f8f7c83af013401292cb129a4c0c151819508e20a640eb809d117223dc28a8b17235246cc1c0821308da08ac33f869709c90a8e8eb8b172529075e8818b172281042e1a68101804a056c080900922ca0b1c017807b063e01943a886d5021623b4038809d116222d404781d72126015c5378f59275646520ebc94d259601343e3930325a6150c2d6819505ba1c9c32a84e70af218042f5410b804a056c080900922ca0b1c017807b0ea21b540eb89e3212622bc458809d0cf2120c877410182160404151807b0ea20c7c03284dd10010a8e57581018daa042c95980950b5a150c4c9802502b601ec3a88101056e05d499c82a30326273c4678a1714360ce41a79157143e0e7c20b8a1c8547227c99682a2856f40b47fa903d14263f7a151d2b300220254012815b02ea4ce414c809d117222c447b88af210e429c86b90ad0d2215ea14cc02f005a444a080c6d502164acc04a802502b604044768193139e2b9c06841018daa042c95980950b5a150c4c9802502b601ec18f80650ea2) (ReplayFast.packedGroup 6 0x2f044248bc485fb21644238bce85e32e5421c8bb285432e9c1db8bc8850320e46cc40f181e20a0442d8849179d0a7e2158b9a85032f1c4228bca84b32f245e38851174d095e5b1867516e9093e28b8f6704ee4722120c0ed047f353469b84231ad902b60568d61082e34f2103cc1f183a20e460d4201965e4d5c99641dd8d2607746cd885b1ac9077642a8853109a358a0d9c497129106765d88839176906063e089b082c3127c6b04139827232e46a84139827210bc2118d4a827334bc20e8d3281e32e9c5d48841175903b659b8d47082e354a06cc5bd02c102de46893291b2a21146b04089907604e452a87bf109a35ca03fc7f3081901ee24e85f901e1018602f85030b1e13ca022c1b710561612021c8f7119601a200ec50119cd005e02b807b002e007443b92031d1a40b47be853f004e1c8402191ef008a429c0208061102601fc04481690cf209048894089a3de3a3404e87dd0366264a03fc8b1259616742bb8aed23cd018602b8017003a3df402290a70082010c069902d23de01ec901872122ca009c29f815b0bc20b1445892cb0b3a02ac2bb80d8808b005c03d801d240621dc3614043803a005c03d92030e42459481680571efa009c29f88770ea21ea417d8043214e056c8f39339008205d404e88b1259615d4030859c803b0cac00b805700f600747d8802b1dae3b54830928904e60114149924f0586022486680d313a62d7c0559287141e01fc94684f50e7e10a42694089858601ec944827300561b540808acd231e16c4044923310220c343178afb0fa60b4c207815b0ed617843a688b90d224a32044c07b012a02ac9438acd0b5e16c4080918f058609cc0158ed71daa084c7a980a313e24a3489d873f0cf22a8c04e8199117222c48e7860b11ee4b243a98335045627ec0ad849906f60fac40991b8808b005c02b807b003a3ec4944827300563b5c76a9061040e0bec919844902b601148668a0f251a1384943807f09ea1afc269913b0c6605f4540846c80ff4e5421691cf03420d348c7404585f6056c03d8ed5040e48cc04a80b7020202ac8e7918f1a7e4a1a00ec181002e015c0228e171e2a3864836802b04e6007417d88130526412c03f8fdf01a601044e989ab04e216dc7fa82d301da40f203fc01700fd0076022853f002e056c00e82c10576412c021903c803b005c02b80451e2a067483682730056005c7ef815b0e4240248368e1900ae3c5470b853f003a0a4c825808920d62ff450788c30d2241c200ec7212012386478a8e170a7e010c00e903d20d60fc40d08359085a036c27a85f11fe9067600b804500ff386470b8662808b005c02b804505f6204c333829300fe034c4e989ab033a0b0c75a81b2833b0bec29f86d516be0b4c1dd819d075a0ebc0328cb706262d820cecb5f05a6274c4d585af0b6202ac4098b7505f600bc39086d5033a3d4c13880a30df61cbc0ee867922fa44ac2f6912083bb2d7c04e8b41116211642e0823f16ce215c5b5407f808a204c17d8a25159a01fc0d9c2b3024616da03fc017005e1c8403f809d0cf21b0c0ee803b1ca501fe02b8017005e011417d866710261b5445c88f70d8600d403f8e9d28561bea0cece6d0c91037e4a3809c808b00bc29f801700ae056c1638045033a199c14980d30112274c4d585b10b5e06cc0ba809d168222e445885c30b82182c47b820104621d4c11f874d01462fa406f86331ea608bc71d87490f6508fe86d8627253108c686b86272529080675a820083671c847368e6f0c910676022801702b61c8429f80570daa0c7c3a8804300ca4d8400e81b3058e00bc0ce82731e5e3d647dd81750c4e0e520d9c057002e1c840ad80450a7e010c0d986d50ea24d8418f8065003a08c20d9c1b31eb108c60ad82c7005e05d404e88b9116223dc11890ad0c4e48e2118c65b03e718cc3a241b3858e00bc849916f036623dc45688b926ba027427a85f10d6d06ce109865b045618cc1c089f121dd06767de90d7232a4a5491d8175034211945fe4045802e056c163802f00ae07cc333805703e60a4c0d9805703e60a4c56685af0b62289400b815b0a7e035c06f80450402067401a8648833b14fc0f980df012a02ac00b815b0e4206741868311265a0b6c62c8c650e7e23e2100c0790c9101160f98acd0b5e16c45128721002e3b9c92b9195253a3d4c2f0849f008a1e5445c41f3863e01943d441b390e62d7a0cec0950a7e272c8ab81b31291056602f92d51562035a021c5770705005e03d80170d8a060439080170a66400402b8f0b00a613f40ac9027052618140ce8fd501a6010c4e9874d015640d4150902e833b38041ce415980ae005c2998f0b00a613f4700808502b24b2c4ab801d205e283c44e903482b3015c00b85331e1602143d48fd500821d44390900115260294817806185ba0c02022c6d50b11010e6b88280807f066c0bd813e802f015c03d803f002e007e2998f12802f00fc042805700f61b54382853f0e4214cc6dc8f07008619dc4f6874b0d6619940f987231e0608c41cf8099002e13cc4b6801f1e1e034c3e789e913a2276c12782570cc206744e9898d04d64e5a00fc53f0daa19943a5872303e608c400b84f312da007c1cf87211e0e0bec03093fb1e2e068451c404380ae00fc2998dbb0a7e02140228533007e015c78c80431e1e1f5c149820100ae)) (q (ReplayFast.packedGroup 6 0x7346c58c31016236b43cd80b70e3235241e480f90ae625ac1cb81fd086e108431c8d55059e219205bc017106e074c02b831f1ade02dc31c82cf0df21d142698939094203ba05bcd6f08622f2c0e6805701a2009405b926d0cae3e9427e8588816f1d142a08aac80c320dc02b8a3b002e02dc4198a770fd6388c40f83b3074a4c9c37d8a490ef20d940688061009e24e411f8a18816f20dc02b8a3b002e36bc1418bcb011236bc2778343069e332469586ff016e1b6c36c88651aaa109c14e8f8923c609cc91640af802202b408c8085106e005c01281fb03a6088c2df85c51476073402b80b1051e042c38c80d9015e2ee45a68b81173610dc07c926f135244e2057c01701a2192405740d98e321214212853320b902be40789b9282624644c9863d0042105c05780d88217015c00b80f102160a04068428f804a1be4299874520cd0a0602b80250be6073ca0982f713260c14010835f0a820f94560893908a2419a058c27b0d5a0a3c0fc80d10df22ab4058835e844700942fb8bc1050236542ea834f06aa33f46598a3b0e3234f41118053240e1a7c2808d76850320dc31486a90d5a34f41e083e91ac22f746c487a501ee15cc4b5839703fa128449c89a9221107ee00b80ad004a004408c85f7106e07ec02b8281062220cc3f58e2307661bec12c8a490a6603440309066862320dc2fb81fb0502022451d8313069e1bfc36d81cf016f20dc05b428183f216442cd864d09aa1f6c00783a7004a1aac29984f120cd07ee41b81dd0352205414083e303f619a2008c0ad023220dc00b801110d1089e41b8a3b0c5209ec3568053250a34cc11382231abe1be467840118e6e005c39e8eff23c2021441b8b11004a4a4c3a289a90a02393c365863d0c9a453c0088acf02f215042ce896484070a443268982815b0cac05688190bee080a147c27b0d5a0d9c37c81f8851b19443bc42838c52167c2cd8591022235245ef8d8b1b0e363c27c87a304bb0f1c07b855e83bb20dc6cc8e2303a60772101c737002e185c10141118a1618a42cf859b03f216446a48bdf1b16361c1b78d8f199201ac0884203906e147c14681fa808700ac02141f98b36134a0d4c83703f102de68385f90c7102b619581a90bee20dc00b80ad05aa185c5e081fb06960d3c0e986f9196602dc6c886291a7a14cc113903283f720dc5e0834f03f30c440eec50b03b902b60d481190bee021400b8a3b0c2e20dc1418203101e0c7c67e8d991782073c14d89b90c7a02b4259871903f221e469e8c2b196610dc11181fa815b2f0441b80b70f7618a413d87db104e0d349a183a507820a3c05642038dfe1c0c36d8651039e33f45c082031481073e21989c720b906a639e832b002e198a08cc5f7010a20dc00b841505ae0a0c32781191032147c4098987138628b46d7864d0a5219d46c587a10322022422a84431a9235543f087fd137e0cf449e81a90ae22f7c2b485931b1d04660e7864f106e005c16b8283010a00944098987138618fc516836d0c9a015c274867501120c4c25784b7068603443248add04ba046462846758f7616442cd8add0ade004c26a466985221aa432687028be720dc2f986388ccb47848ce8fc911a6453a327c0170e7a1cdc32746638a6641e2327c533176d0f4e36d82cf0efe0f4a31fc81305ae28b42e344a78bf6449c0cc84a711c916ee95d803e8b3b066c1e88b2b027d147e41b859d1b3212640e9881f03ba147c1af457b82b639fc3d980170c720afc16391b323520f4c2dd857b0c9e2644236863f0a92200c32187928c93289476f416182c2472a11fc4a1047d19062658b571ac118e61418d0a80870e0415d87e307e205cc4fd88e10086237231bca3b214d18c69b6890e8c3f0bb4484877c8b3b36647118d608a9b185c2d341cf9026063c16b8a2d039d098606382611795129653b881f04690a360e98d9884c3031c41b8e23105a074c40f828d0ef60964130836488ef2ff4164c97d254907ee1e6881923fd02b60e481fb015a358467e8d991a7a4a1423b84a50446251448582c88a7f14fc2a6859d24ad17e641c8d088bb3366462385d91b1910962128c0119ca108467644258bf210dc2128d308bf3305420f8c0c8be7341c4228cf28bab234405b85d510ba212c6d645d5816e23446b788431ad5167639c929a8b1335646c288451b0d0a7e5c0829f174d042e617810b1831161629585b10b5e190437d457b8db60b4437f457585aa27d22a6c7310e7e496229fc7430c6e1cdc931407f80fe22ec996450b906620b41d2877b0fb510be2bf842e85fb142c17e8bc710862f2a285cbc5178621045e0420196660802272c52516f513862028638892f1cd4569446d85a23092232c6770d1d10e66b888a28867105443a43bb8f120eea217c5450be510ae163857a885314ac3ef439d875e0e72030c54100c10a8e37282a2873f1b8457d425b873e096a0d4c7a50351108e30f890c882f11145a3440f8e0a142a122c5d104890ffe77a88de823f1e6408f43f3832214a21ddc783120d0ede00b8ac886e3080c1b84111878e04421cec3b913450e0e04a868c86fb24e48e740179476005a1bdc6cf25110d663c0928c833b06745d941ed8baa25240f642819b2a0a046cb425984b20d6442a885b17990d665d4884d17550c4e5e38bcb10722f22188cd991b2e20fc6b043019746) (q (ReplayFast.packedGroup 6 0x4b2c5da883f03e23f9a11ec23d270a4c041ae40ad85fa14cc2a580ad1352393c28087451476003c365864d0c7a0e640c086170c2a03440c98127265e1bcc12f8280830318f432685a3255a3d4a093c5cd024e060441341cf8c3a202484640ad8a9616cc1a680d11352393c19585010e8a28ec92380130c9a0e641aa836505e2073c37a8baf050202b427e8bcb20e641e440c907a85e316cc2e29344839f0d542e68169039e13f480f905b20e63f8c2ce907a839f153c5bf895705e2073c965903905163f6a1b2c36517810bf617e83670a661b6c3f38b8f0cfa0d547278501002a1b2c55b82a31ea60b746f88e271bf238741018e2a86cf49040098e4e85fb0bf41b3839682131b6c0848021071d0e5e16786db072726a47278193002a0e3e214845e86cf0bf416786db1c9e185c00a924d0852171a1b2c6f3184d0d565cc901d0bee408a17ec2cf0db6393c32185010e8a003c00a8ab7055e0bf420484f10f823d4a19ec5331e1d09862808ce701ae098214bc6d91d89091e01e89b30ca20b4410a8297048d0c4e176899e862314cc78d42c98a820b240894045808a09aa181c3cd0efa3e3a180c64d0c7a005436582a30f25079e35e81e6851b1b6c5784109807627c4430828d02110bf619589c509a50b2604a84d7123101fe20687f100fd0a3e3c38a1484d709ac14742a184360aaa14ec2cf0db600f432889b3053a4fd214fc6cb1c9d0a761a08b14851f14045064283a0ca13f457983f51fe62be481540b385ee504c00d80b28503152c13c8011079909ae66b8966808b150c02285010bc507c683b8bfd201d011628084530c1a160c0228c2303e109862a0805f0b0e160c05a4259859e08d2129c7d50a461d7436986d10df20e9c1d984c51111093e0b987f884831bac298423fa15e0b8c86f4231883a4bd2113c39927e20e441eb877b0d0903ee1c0817d01f5088e17082e72085080e1648ae283ff005c3b741fd804a1a920fdc2c5005a05f49ec41ad8c0e06b4548840711fd07e624d826b065907be21a833283530e3c082406f835201ba0f3cf2303323c820e6c0251fb906a6444848b1101058630e9068823f062c54f41199ae20c0a088c1bf16a1043e18c800481e74b0c1f740f1807a393a077c745138a140a063c00b282d02de30a90a0816304a459e40ad906629dc3f58e23074a1bec146824080c30cac0088837002e02b429f8061103202c40e98a3b00ae0a4c3338cc88163005c41b853f03ba02dc057c82d0fda171a030c017106e02b429f80111dda3bbc92c929b015e17ec8ec80571f7e28ec235806104ee0a4c0ad81d31992127c4218c9d0d5a331a057c0172536496441b853f0162204c0ad849f1ac2015c7df932104ee32ca056c017106e02b40e98011102602bc40c80c70bf603bc80d91d70e6215ec02b8a3b17960d2c7b591a904e63322077c011015a005c41b81d3015e2064409815b147603bc3988bcb04c2030407980f10c721be41a7834b1b4a1754664867f0d5236a41d387450ce503ce0ad8f151fbe0d342d3900901963fd2078c01102b60b1c31b8f7d069a169c8b28413222503be8368053069a00bc163919502ea027445c88b125fa08c4a1981ab2475031e409815b002e20dc0e98bc503ba1cc483680c723ae12841138d67069e28ec2f782c700a5031e409815b14760304063805321ae3ef4163823b260e3402057c81302b6005c837929b015e17ec8ec8a3b00ae0d349078fbf232e00bc1638175013a22c445a8627011e43649d581ab01824a2c91e85410d4d02be409815b0fee005c05791d9094205ec07782b305aa1be490789f1005e248c8a240ef802e204c0ad8a3b241e0b1c2f786ad19e102be409815b002e28ec057920f0d5a0b1c17e834f0bdd02be00b929b106e17541808a3b04f6031c907928504e63efa056c31f00ca005c0568819015e077405b87bd00c102de41b8daf10ae213c6b782031b5902be056831f00ca00443988ee900c102b600b80111dde0c7c0328061a69e260a008c32b015e005c41b80ad03a6018400880b7102628ec02b84cb0526035c5d380f116e22d5c31481f9049e1be414f40b78c2e02be00b85f700c2077440c8837015a004405788130c82132c0b091be815f005c2fb806103ba206440d88170f6a2f040128837015a074c00880b700ae20dc05780ef1b2a175431e81ef03fe4c846c88c4717ba32cc34a810f24c63bec08f8fc881df20dc0578d950baa07bc0ff87972642311c5ee866f1966043c1ea8d930d12094c3308efb03cd02de41b80b700ae02ba05bc4151b2a175422e8457088a07bc0ff8c2b1a7a353c6238bdd01e60f1c3ce8392815f28ec13d942d1966140421c8d77016e498a056c32b004a005c2fb8061015a20640ee8011106e02bc02b811101ae0c4c71180ee821700949b240d98b961c0a056c061002220dc00b80d9015a132c02b80d701df20dc12c850b054102b600b85f70022018406c8617106e06a405684ca81b300940308011002e077c0578057285a035c14984e9135214045b88baf0cca10e405bc4fd1f4102c641b8d9703ba06a441c82031b2902be03085f7002e185c056c8371b2e07740d48bc1107220540f78d950bb20a442ca864d09a501860088837002e0cac29f4011865602b408c85f7106e005c00880af1032077451d805700c2074c40185bf0b8a) (ReplayFast.packedGroup 6 0x492b442580023ef2210c0012529107600091d68837000494e441780023ba2206c0011f19101e00092208803000491943fb800248e21fcc00124750fde000923e87eb00048d943e5800242b21efc00124790f56000928a8793000494343c7800244ea1e0c0011f610ede0009202872f000483043938002493a1c7c0011dad0da60008fc086cf00047cd43658002482a1aac00123dd0cf60009210865f00047be4311800246a217fc00123cd0bf6000911285e3000481642c98002483a15ac0011d190a8e000904a853f0004836428d80023862141c001210d0a0600090d884ff000484d42618002435212fc00121ad095e00090a684ab0004866424780023cba120c0011fbd08fe00090da840b000485b41dd903207720fec53d12d107c600081690306402406d81a1014207d20ebc79f0bd1073629b857682c300048384149859e2adc1a08466828b493422640f184aa231a042c2cd08023a42000c057000101ee3be83f714bd00961378246803f133c1798a48802316cc7ae400f801e3a6a000c0250022000400f40118a96005c0128001285a0094000832b002213f4367401180220004195854b147603c404c8017004a021418f81cd0292193431e807b0c5a1c5c3b785331c2a418c8038271104e3fcc34388d3127101ee000832b029218f432681cd002228ec6b8873b004a02142998e15205641548318827058201ec0a2893920d205843e24149839a00442a58a3b01e21b6c18f8d710e7600944f883b7171e0acc0a485331fe640ac82a906300f605141c0893920d20584489880906620b742e784db0b8e003c2928a8a839b004451d80f100a2052601281fd09921b12078c0250e7614cc81d82872055000607881cd0a96005c1888085039a07c42a58011063e034c00b873b03ae0b9c0008317047e2e2c5bc81118dea1d12000c01103ae152c00b831f06560a4c000862d05a61c5c3b786a310260044102854b063e034c12085331b763c6478385b704de068434381108003004418f829303ae1a8c00882e70e76152c18f80d3002e14cc78c8f1104de0b041988b5f16e22d8419789110dee21ec004800111e2052412b42418a663c5a114c2291e2d081651d854b002e293c008824113d6081412f42418022293c11f854b002e0c7c18b85ad0a7a034c39d81d705ce275c5c5824116f1097e79a8f1b1f0610e42f68f92848f084c15a836883e3021412f854b002e07c211fc23d0bca3c2a11ec2c305723dd2102c0110e761d047e441cd81e2152c008831f040a034c0e68017062e0cac2808d7105262d845b484fd047e0b9c1709242840b152c00b81cd010a07c6008831f0a020fec11e80d6839b27ac0088085063e152c00b81cd013e034c1238d71052614cc1028b710ede140430a8e4f03e21d120e6c54b002e27ac0088085063e14cc12f80d3048e3f8c6b882930399097e36d8099144a150432f8530840b1cec3a090788237185c0c69337027a235401c827f020608144db80210912046a11ac16d0d4108a67828f111e0e042c9aa4203893e07ea0accab7068e119a09cc8090eca0a32085c9e71e0e05cc78240b39006280a056c76501232024048403d94fe02b2008c011067a02cc01e8011021615042a5806513d603bc0ac823d04c100f600881390a66009401e8e4f209104e62a5801101a614cc0128011209204e423d8293209e073627e8728827319dc5ea412785760fe2056c2c9149e02b2008c011024e009400f41278166019400881270a6636ec09c8f02824f0194008823d0a6636ec78d81cd1e1a0bb42808e4f06561d14547890112e21b2c78b8f1d024e0d547858f530406187c4018f07088e3c420e6cdbb059e1b6c2808e4f0e8a00543658f53055e0a8c20483928213063432982cf0211004600880b38a96005a056c54100be044ca0987b9254e133c9fe81c080eb1d9430a863e802302b40e6853300ca28ec0088939004a3854833902b06562404832906909fa17f4a1c895712b624940478075024204a47f9803b054a26dc8318b2d200d004601280c1147640ac015801120ca09cc30b88d5069a11ac7f9900720aa0e04059903b0892084c1ef9432816702cc48c8ae10452171a008c54b12821d8417f90690022418a0e6c0ad00ca289409cc541012a393c28087450d9619346d940ef8a0203ba056c0ad027214cc0e682350a6600940209067207628ec145902b117e4204047844907ea26f483242358a66009402085ad20ce28ec1678a7d08de40ac8329069005609cc1fa84fd085a229c452808f032a236c965895b014a50e416e8939046a370c83f834d07d605a47f989fb200d04e654780ad80ca02b429981cd00820094831813912720f4445f808f06560a0a09cc02520c6385430b890108d641a42fb802520c6419c82a813920d211dc1a69006815b0194056423d9c9e14043a2861703e31b2c0c0413990121d942ba8138833b0a7c7a940ad815a393c28087450d960cac0c086150a66049a09cc4c30c3a22144448a7727e204e2093c72f024e1ccca0341278a9641cc008907a815b0bf4056854b102626f44d48e4f0a021d148ba84e91476003c365864d0c7a03440c081270bea18542e0853304be13f45d786e703e2388c20d84430fea06747158f5283e3204c16b823d03e2096c234425fa03e402c5c4907283e32e845d9854f12ae))))) (q (q (q (ReplayFast.packedGroup 6 0x145c13c851125de183c45e83cd11b62b641a68f56809303f40e4802d02fa0c0416282e7013a22e4458860b25964bbc87180a50a22375c6ea8fb9009601244b8860f1ef63ecc00581f9034e04ca180c17d01fa00b408a8c7d0a223ddc307830084cb0444382867d01fa03ac41b832505ba0b9c13289b31ba6145c7cc8f770c4214441c0832b1f3e19641e18f9d1032134c05793a515b635121e1c5110db602641e14325822219f407e83251f4a145c63e804d0e723de4161832706561b1a192c1110db6026407e820300ca374c7cc8511064a13647cf86590d0a3e741e1c53707862cc4269468584060c9440c8713069a26547aa88db15b1136607e8c7d0a3a1cea192c73106563e7a101c7390405044607e853509fe13644b8838d0cfa188411c872f022204547c28fcb0d9209e41738684822303f43108239071a1c1429a84ff27621cf416e811106491cf607e862104721cbc1c6870509da160c27f89710cfa1cec28b86c7079a3de4318c2c30c620cc239dc02d02fa080c7bb83019f3a0b1c1ca834d1ea903f633e80fc828b135418084d281fb28ec0ad8057002e1214016832f07020b1c0a286ed0cea22e445888f725964bbc97683c10012140407e414580ae0cbc0ad82370b9a005c242809f069a185c0a284d309aa18cc326863d0302004c03d88270d961c74268840c828b0cac2128017090a08dc2e6890106d21cc421b80db02b60b1c01684f50a020f0402693b514ea253c20688db111a0b3c36d8ad9041e051427c401f8c66007c56d800519c61a2c66f42cb85962fac2e346ff8ece1bfa0aec2cf1415044e2a08919022605744c947378b8a013c1cb473380ae121402783c08e5b164c027837c81c313f424480e107911ca615f82bb05e11afe16286988ce310043a383b6814f4bf4053403d94fa00f2335c32d04560b7463040858a721d6c47d92790dc20be43618085125e1e1495f87d30ce2005476c40858eb614e437086bf010a13fc3ab435b802e19ac1ad414f8242053a391ca8f07811c8630089f28e330c7c032871905ae1a9a38cc6d526c21f32383c5110e0d0d6e00b853906b6144404f870780ae033c6bd435b8a220d6a359c03b013e11ea347c0350ab911ee4db813708e9046608c847a8c0b019c302447d852600045a8408591f60be404286b308fd11e6309863f0c261dc202cc47d08f201621cdc989270d08261cd82088bb7066c2fd85da8807100c34746ff8c42395a312c6111ca1037e16180df045913663b186250ab907b600b85390d2a1b5432281ec821b043426c82de8dfb13649fc82de8ddb015c1b346e580ae13e236cc61b1c210e6e1cd820c872b34b41ca46d3869e2ad2368c38d002d1b3e66d8e7d0d9b1d9c06746c58b66264c4a8407d84921a8403e8f5a8d8714e43d646bf85f21b849f9862f24f11af601580291fd903968a580e52429121e5be848716f10ffe0168177028500ce29b80330db60ffc1e185b516491ade04c86db1c95199644c89d68807065c33241858a6e4b9a0afc3fb04760d92072c00b079903761668403262a14ac157801501ca47e40c2840305ea057c95880dc8d670b3457246b182ee2c4a355c15b0bd226d2354d42f086916d629b83c31661130648284c116450c8e16286b886430c841914159859e056201ec385007907e616081f889cb05d458d40618ba201821ddc52b09c90bce3c583ba84330864179442f8b6a10ba1cec3a707390b7e16f8016870b0e1400b46a7a5ee005a352c7a7002d1a8e96880168d2b1d3c00b432384a20c8a057c1d3015d1a4e36d92bd059e007a348c64d13e10e6e0908195004e0e6a347c6bd09f91a365c7815a80170b1c33a88b9116a23dc4658319001603ea344c2cf18b900467b784251f3e186c17382c300223eac0e88a7b1f8619e49bf8f5c80230b9c212817d0cea1d1c4588f912596026436d81cd25a63f0c7da93510022392a343cd7107411a16137930f0ce919fe0c78bf48ceb00bc51740fb805e03ea334c6f30ac917962f282ff05da2c0a296c49d05820cb2243c52d090e1c1a333c02b008209b455d466583361112331cae70a26033c9c7466196aa24745c3465f8ec61dda32bc5571b0d193e1dc866f26b5118e3b684628c93180c1da4641857604d231cc7670c590e1e9da8387218518de17382ed206d17ae535857283af075c2f540018002199a14cc0010531189e00086b08c0f000444145fd800221aa2fcc001177517de0008b5c8be7000499c45ed800245f22f4c00114c117960008a448bc7000494d45d980023b9a2e6c0011bb5172e0008e6e82b700040ad45c5800241ba2d3c0011dc5166e0008ed48b2700048ec45898002394a2c3c0011e2915ee000901a8aeb00048044573800240f22b8c001228515a60008eee8abf0004772454f800239fa2a5c0011c79150e00092588a7b0004759453380023aba291c0011d69147e000906a8a17000494c44fd8002475227cc0011f7513c6000912089df00048a044d780024512267c0011e8912de0008ff4896700048a344af8002395224dc0012205122e000912a8913000494b448580023efa237c001253d11a6000925488bf00048de445d8002465222bc00123b51156000916e88a7000484944518002465a224c00122c911160009192888700048cc443780023d6221ac001231d10ce000917a8863) (ReplayFast.packedGroup 6 0x1946e489011ebd037e10180e5034a004402081290a22184c63e80df0656043c029800b01fe09941e69189273e3b2c6134265821e099453d917084cb18e400840df8022144426a801518fa03940208129040606940bb802d1d8e037c16e82ed04ca066c1e8939f104a22fc46082b3011e21b403681db04c609cc24c92090eda0d7a132cab72469080e09d801083f3144473e40e58022039409dc5110275039602b81a506b603949478fb7008207e2072c01106b631f430985110d62013407581f923363f1453d812901c907e60088b17104a23044bb851109aa004c26986130b4631f418f80650ece240431e864d030218fc413856f0af2176c3c7921c834f027c0a2c613028906960088613001a027c0a2c5110e0e015c2698525019e19a42e3413395ee2b72088c015156d037e0948041005a4bc417488c3117e266c047806d0d3a1a2c38740119476004400681330222013406f8011001a00b40758057046e173419783c10e4614043a284f90c7a19340cd882715fa491c2068369028a056c2dd86aa822300440888057065d0446008800d022204ce02b83ec8223037c008800d005a03ac0bb80ff021e015c20684370e2e16cc0ad86ab248e0b1c1c088b906d2209449d84a109f2266421f410f832e2f6458c40ff85da4bac53c40df80220d6c02b848480230d6c006802d0082004451d80ff02ee04a408782c90a8609b406f410f801a004407f81291476010401680eb021e0d5411d840706aa148c032806706560004218806d273a229c1c988b30a020514355410f801a004407f81291476010401692ed117e023c036832b1ae103fe1ad859308be018c1a2832b0839004600888bf011e22f497988b3063e0194020835b001a00b4075832b147603fc2a7841d0b260c44a1792ff14f21aac1be84f5028a0fd207fca3b0656004445f808f1186266c45e92f311660c7c032804106b6003401680eb013e05dc09486b9270e01b415984f5015a135426980130c7a193402580ff082e014c4138a790d560fe4402814509a103fe51d8ec70d3a09cc345833d076e1c34547881906c9012e2f1827305910046020835b001a00b407580110b260f44244832b0bc628ec22682c91026056c0d286aa8023003404f806701a20a2c97882dd00220fd419583d107f20fec7638a8f080100464f2831f00ca019c53e86db059e0a7455b82190042005410d836114b200441e8804b15421132025c19506b6027c2af804b0805004620e83111c9e50bc1be400d865600441ad810f0bc6003408880410266069407f411180220d6c091810f82220bb400881a707f20b9c218841700ca0b741ad800d013e096455b810f07d6008400a821b1162296496592c913ca0654025867913f61172025c04b0b7a1e4c4c98e4f0e3a15220d3c11105da004400681a714760bfca178401151e057c209834d08a907960d28674834f004407f811105ba26cc36d8011001a0104016817d034e19d435c82b3069a28dc22441a782220b744d982e70022003402088b1129a072c0d28355076e2adc28085dc834b22d404788b911ee09cc163838125fe001427a83188223003408889a10267004400b867d02b619d4091ca3b05910446008800d25e222f4459810f001a4bc445f8929039622f445980110cfa056c0be86b90cea0d3451d85f308920edc527841306c9043e33e815b147619d402940ff8cfa056a025c77b0f0e1024754877b05e50046288813b01fa0124008862106b61444006834d18fa134c33c85a30c66012c92f928f1dee4854161826d0d7222e445a88f7011e00149d5838101fe0d8c1e6404b98fa03f40248011001a012c92891f1285e0cac07f40fd8a22188411c8535006a134c07e818081ff0124008835b24ba012c9504011869a0034209862106b614442d18111009639dc08780ff22ea16c42d7918b002222e447b8c7d09a615f48b4863307de4672088c51106b60034209811100ca188437f8c7d0656134c26a916322fe0604a1786cb22f1044637f9180821f144402580ff0a4a2e4a07fc00d082618841ad86790b92171c0c787f723160b1400888b9116224ec96592f113020b748b992471366467c554916881fb16042d7918c809719f4006804125da22f4459851100220c7c3108c7d069a19e426985a309aa1ae4326863d002a0acc15c82c30246209c8f18c070b8d00460be8322801b03f402a80fd0cfa0034008804b02fa012407f851112e20d6c3108de31f423e4c7db82e1084608e40228fcd0e5e1cea07fc35b1f424f6c7c94011801a19f407e80490c4231f4288801101fe3ddc7ba81e51ef103fe16d85a1013e1c1418b810f0a2e3e1c0be838105da2fe407f8ccc821f4bbc45e88b325e619d453c8f88802303f433e800d00920724087813302223e24012838d002104ce07e800d00923e1c7cc82ed08461cf408a411182fa0b9c3a382031f16108c7ca410f81fa012463e8f771ef60b9c211873d1f09003607e800d00931d9c05f400d8cfa03f40168049009605f4006835b18fa3e847c182c5093e0e0433a88b90c1623dc49d843d07d60cac21c866a801b19f4024804b053603f40be802d06b631f4288800d1bca3e847e68f830c1e0b1421183810cea3f147db88b911620e5447b893b25964b4c98182e5034a0c84087404b86b63eb2024c67d01fa044413280491f4a)) (q (ReplayFast.packedGroup 6 0xc0208013001a027c00f81bf01260f348828b19117a22cc06f809a812705340c9800d17fa23044bb809321fe12ec30982790a222694231409397fa22f446d81a1004e05d41ca8155084e107c20c8bed17c209a45f2401f80fa00e40018013001a18840668093003e2ff40d088bd117e22cc46d892901ba05d406f84e502aa0fac9bb80e3039631f402940e3a23e1b8c88840dda26e072c9c09130803f00e403e80030026003400f91230476026e63e9114803f0f340a6801f01be44543b3846c803f024c8a48705116225340e5801f227901f601c8003004e0104009800d01ba22c445a92cb011e0a2c9788bfd13ca3b0416e819500fa026c8919105059a188406684b906ba053c10540dd8072000c03e861301ba033425c818f041213d437f40dd813600e403e80030026003406e80e318fa43e2071c00d047618e487d40dd80fa00e4001816d0d720acc3b380b790260db448a409b83d600e203ec039013e19f40a2403f8c26044201cc00300fa03745fe88bd1166026c06f815b0cfa000c06e807d17fa22f4459809b013e00fc06981a1147600e400681bf08fa2bac24d848b02da0b0c35c409b813e00fc069807d000603745fe88bd116628ec01c8027001a0bf41aa811b0bc206fc188815b0322092201fc07d000603745fe88c110da22f49798a3b0072004c006809f01360bf405b815b15fe17941888139007e0cf205bc00d05fa2ff44608977016e0cf425d93890621026e03e800301ba2ff445e88b301be026c0ad40df858e05d435c409b85ae02b433e807d000603745fe88c112ee068401c8013001a027c06881bf16a6026c59f8191093612ec25940dd947600e40018013001a0ca42248aeb13521aa422e407d801a13bc03e8af906c901f601c800d09de0874001844501ba056c0ba82c70d7222c4965807d13c903760098003043a057c04c855f0b4e003413884ee80fb065483f84028073003401c84ef013e043a01cc09f069a01f42388475030e11ec2b68137007204142749403153101f61a68003004e003424d83d1117a22cc0068a3b09d21aac17e400381c605bc06f83ed013e0344101840d00060d9c00684cf01ba06fc0c8807c81c700340b784cf01be1acc0b780df07da056c0bd84f90336080c206800306ce10dc0e1803f02720da206fc16f040610340018367046e003426785cd021204f408f82cd031606a401080e701c6041446c84410716037a101c00d02de133c27c8013040609340d08653086d080e0b78013001a133c27c83ed03362bf457c832e800705bc27c801304060fb4001819b081a093657e823394760cba101c16f013e0c7c069800d0236133a001c16f07da004c0b784f905ce0c7c382809f01a6199411b800d099e173410183c10a9208cc21b816d00060b14138815a84671b6c11b800d099e17343e689f0840700344d484ce82df05bc009800d013e07ac7a38f43002200342118f4d174a3cf428886210dfe142411c8f3f049a1cbc1738630834b184c31f416f809a004c00681eb18fa3d1c79e81a51e7e0cac0b78f48834b00340f58dc51b82144437f87671e762c5c4608613120218fc4368f4d007e3d020b7c00d05ce0b0c1268735064d044640990b08027004c1ad8111004e05bc0f5803b0912393c5fe8aeb07aa22fc2f1808f26162be4025416f8222003426b914b1cbe14445fe861318fa22fc88c84d509a6023c1958181229e1b2c9d5913e8223003404f80eb021e135c8a5834d0c2631f42d99109223217241e88189117a44e445982c70d31043e01d865308f503ae22881eb21e9004e1ad800d1e9607ac2424011a7021b34917400d80260044006809f00d503962fd816e80d714d491787670e0d007e33b85350a0e4ec43b3840b0d262adc2ae84eb067e16442324013801a007c009835b01d6039403584fb0082004404f8c7d235e4bfc45388b30cea472c07fc613028a1d9c31f40eb86b6474a035c35b001a007c009832b23c1004e008800d003e0cac075861323a20394020851118fa04ec02984d309aa477411d86330026104c8db807124824724005867507020b1c09088b91162169447b894d00d503ae07280ff039613ec4aa88c525e20b741c3942f01d6007c00680110a2231f48d0811109a903fe075801f001a004430987670c7e470c07f88bd116619d408740ff801a004400f80e501d60a2c97891b105ba03fa087cc7d234d03fe3098767257a2adc31f89b30c66083c8e180ff234d03ae006801f01ca043c07591ba821f018c1a240eb81ca007c008800d285e19ec63e91a280d700142bc806b09c5039600f8057001a3da400881a50ece003401680eb0c2618fc9228f6701ca22f4459809d0cea4e8414e8f6081cb00340088613034a1d9c31f8f6706b63dc496990c305ba3d8c4d98ab7257a3d84107863301fd037e10c83be803f037c008801f009a1444004820301ca069463e805709a63dec7d9863303362bf47c580ff0c723e9207fc2c70cea4b0c119401f81be080c07281a5002203fc087861318fa015c5ce8c270a4e007c15980ad04ca4e7c13c82c71f0909961e682c71efd007e0088c7d00ae1444269870502ee00b4075809d104a22e41e68f7f11ee4bf419586f907020c0c00f8fc2821f03fc2d9801103122c0207fc10f01be080c07f80571eb503fe072810f01be06949cf8057063e) (q (ReplayFast.packedGroup 6 0x83c10f868905560abc0a4924d19221d8416e892f191620f4084409786b6000c2e280db02e6224445f88dd015205441f5811e80f730dc67081b1036e179c1df8ce9097e212c66e404d8006010402680a480b3000c00f857b06b6171409c8809112e01d42b98d130c66056c03d84b68097000c28f801f0af6185c0b080590ae6384402540598006007c2bd861700c21cbc1ad85c50c3e0c4c0ad899d0eaa23144f285868097000c28f857506b617140b08819003e15ec30b821d013e1b6c16784a50096089433e815b0a9a12dc1c8803101b605cc1c081f50142304446d8041009a078c4ba8587072e177c287938c80971b6c16782190c2e0a346e7821d20fe12dc025818f09724a9c767404b843a056c1c080e71885007e1ad80030b8a027c0e4801f072e01642ba8197012e0584074804b0ae61b6c10c80b30a3e06fc2528a7d10320a7c3398659189902ce001804b0ae61b6c074809702c201642ba819703920a346e78af70b5a049c0ad84a1026a2c7c059844c826b17e40ad8003043a027c25b8193119e0e0460484ad17c1049e0018601009615cc36d80e900b215d40cb801f072e01344098111076a12dc0b4803101b60282025c00300b215d40cb801f072e01341ad85c5043a084c1768a29194e1ca445e815b0096147c30081110ace12da074c00300b215d40cb801f072e01341ad85c505660b3c09a8572812f000c02c8575032e007c1cb804d06b6171409c80ad0ae60acc09a404b86b6000c2e2807502c2039402584b680b313a4001801f072e01341ad85c502b617ac0ad80030b66007c1cb828d06b617146e7809f0db60b3c09c8993043205842a484a115ee03a402c8673012e1ec41f38ab2812f373c14680e900b20a7c3008af7027205841678097089a196439888030de6038c6b48d9305520a446d48843081d01663b083d2803f0724001828d06b617146e7809f00b2056c00f85b30406147c0cd820915a2049c2b982cf027212940b084a11032082c0a08471030e03442b681631759082e001851f06b617140b0881902b6087404f84b70702082c56d87af0f61082e69c871f1885049e001835b024e1712104c00306b6171436d81270ae5080e3218133160d007e02c815b0392000c1ad85750bf209ac001835b0b8a147c1018161027202b42b984c1003d080e001851f0b3a015c2c340598392000c1ad85c5013e204c16b807502c213a42ba8203096e04441f9826b0bea016428f84770b0d080e1ad80030b8a0394226851e807f28ec01f41fd8006147c20a82a3013e15ec24e819b0cc1070e02b80d2834f184c404876317d21614923403f807e04ec00182f0807f000c1788003205e0d6c819803f2022069c3b3934b245e3c2c81583d1117e24a40e58b8c834f069c01fc003013e012481381c3007e15320e1c00300aa3c2c35e832b063e000c1ad90330c2637fc30280530d0e4e7427a902b037b1d142768581030106a624990ed0635062e5de87fe82df09b4296415fa0d23c748118ffd1d8e41ea0aac75f0a6e144c3128662829f156c664414380060d140e59055058240aa09bc763026d04f639c8a96826f1b6c16993e2823f000c16e82ed04b215ca082c003020a0a8a087c9a9096d042614f83970ce619646938341198901f61c0807c820b0b9c31d8ae300ae10da075c26f0839039e3d78adb0e01038e46c82a10f250376188837d285e1072066c35b00061714151863b25de0292025c35b000617144d48aeb00ae0e5c14f804b0b0d02962c390d3072d0286505815305ba028203ec00305e2027c15182e704da2d8c4068b848097072c4aa88c50082000c05290c3285e0b742b989b305e1007e00182d5059e0bc43be85728007012c001400d8a221b3a001c0570006003458f801f0b9a08dc03e844c803f003400f870500ae027c01380cd01a626a451d85f115d627c4149800109ea15845b783a10bf9033618f806500ae000c0068b1f013e180424189f3089a06f403ec8030a8d003600f8057001a133c06e80cd117e24a407183c7039601f2071c057151e000a06ec057001a133c0018589095e007c382809f0916034c173863b0cca22fc04780dd078e1f240fe40dd804e23f403e40cd80ae0034267801f0e0a000c14592f109e20b7436d82cf04322adc4d9801b04360bf428683c7285e01f619585708097015c09d800280731cbc0fc401f80ae000c09d805700060d6c00684d7003e120c2c9401f86b6003426b8057090a009c00f80eb032e2bac2f884f5085a28ec025401f86b6015c001800d0e42135a009c02f0285000e03e801f0072003404f81eb0006024c8754003819a00e428886ff0ece31f403e806503d6000c009800d0c2616cc1958a7b245e172492384d302d2060468a857901c6037488090f9285e441a071d115229250bc89e40dd804e00341e888bd118222cc4bb809d0bb6446c13c40cd807214443b38c7d03d6007c0018013001a439c11d90e90c720b3c2ee84668137184c53d407d8026000c01c801f00fa0c7c04f8093869a051203ec00d03d631f4873858b065643ca00fc003004e004c03e8093079a007c31d92cd0bc1007e049801f007200340f5912c812700e463e800317fa22f44598027001a00e403e801f0026024c2f0800d03d60cac2708345226d024e28b80df18fa07ac886401f807207ac03e814d0072) (ReplayFast.packedGroup 6 0x202444488850faa109409c840d165e0adc07640c786320c7c02b8587058e133c018838102f2052410e84150392081c5fd8323181212841b48615181607640ea86ab168a2f4c5f088b9116a0ce41a591ed07d223dc4658c0317e2303c063825104f90c8e0e48337069e4b5400b8732840f133c0bc841527e21ebc1c8839907ae0e943bd85cf0c0218541b4847f0942081a18cc057099e0e040bc821d082a07241b380d7093a05040c98b4514e22d220a0c31902f605e42c38141096d0c6602b81490632005c3998321a5aa0cac07743198b0e10541b3849d05de133c163802f013a22e449d8367093a0e0421e83eb11ee182c10e8017090a1d1c206866b06560002177c5b3030e491c490422d961e02ea003c12911ea23dc46688ad282e001c11641efa5fa4c2445c890f03de0272001c00305dd0c5e00185ec8627000c7e7430380063f4a180c0031c7d0bfe0018f3485eb000c2a542f380063ca2176c0031c590ba600190d085cf000c86442e580063f42170c0031e410b360018452855f000c71742a9800642ea153c0031fb50a8600183e48517000c7ee428380064212140c0031c7109fe0018f2c84d7000c851426980063caa132c0031b7d098e0018f2484c3000c841425f80063c8a12bc0031fc909560018fe284a7000c781424d80063f9a124c0031fb1091e0019088848b000c845424380060a0a120c0031fc108fe00190bc8477000c84f422980060a02112c0032181088e00190c6843f000c13f420b80060982104c0031e61081600190dc83fb000c85a41f58006433a0f8c0032131078e0018f1e83bb000c12f41c380063c9a0dbc00321bd06c60018f328353000c84e41a18006095a0cdc0031fa9065e00190aa8317000c84b4189800642920c1c0031e6d05be0018e3682bf000c6de41598006090a0a8c00304a9052600182468287000c1204135800637b2098c0031c81049e0018e44823f000c11f41118006390a084c0031c610416001820481d309bc073c7350669033622682a512dd032e39c8b38816720249a740a9802e14fa052c0a50af619e424d40a5814a15d40b584b6814b19e40b68328814311440278434813f0f1c00b804f09ad025e616818909962d5c6b340938b8214c2046c2b907ba125a026c7050ba217ec0ee404b831614c2020c769106100fe3098c7d0a2204c426985ab07b64e1200fc52b0dd2171a001c35b003e01043b38003013e184c9a5922f0096280404d85b3007e3c6c8338ffb069a408402685370d9e13d41cd404d80060d6c810905d02f2389c7128901009900fe025834d065600fa03ec3bd0756052c2d4403f809616cc00f809b140201043b3922f2696184c1ad803f000604ec2888b01184e134c9238169101e4e940af807d011a024c82d8f190b3a41ca049d42f048a3c5a046d063048a4192025c0410096007a03ecf09203250bc80f404d80063c6c83a902120ba167483e404b8c261d9c0f58511017e15744d2863f03250106025867d0081012e195807d007e087404f80410a9a013400f805506b6000c08c8293011a417478d8ffb201a0b040659075039a088c025408d80fa01341ad801f007e087400182e7011a132431d84f5117a22fc97989291a52024c82d9039068a050c1598535276210a435b4093809a0b9c046801f0082015401f821d0526000c08c807d013e15341ad82c1068a012c7fc900b039a032c839408d803e010402a803f043a0a4c001811900fa027c2a6804d06b63c44160804b039a08a203ec09f0126007a026c32b008219f4001801f0082015401f821d05260464026904d1e1e0d6c8288621013e153428b8fef0702032c801862b1012074c3d781151032324a02cc0e718ad012e18b804a809b000c1ad9051003e010402a803f043a027c28e81d1039a046414985170c6e0c5c215804b85b63152020c09f028a007e01f800306b6171400f82a300821804025857b019a22f49798d290ae6293c1cb804d0e2e04442ba8c49096d0136020800306b6171400f82a30096033445e92f31a5215cc52788c30c16027c2bd860105ce070c0ad82c1093a05bc48b852d090e161c39c873504c60584129829e8097000c0208af7013e007c0e1835b0b8a087402b88d503a2161c25b815b073201f2020c35b0006171400f82a305ce027c0e1828d1b9e087428f804b0aea041445e92f31a5215cc026861700ae23542c384b726a2010433381f102b604843168b8f264a290c0ff404d86b6000c2e2851f003e012c08288c112ee230c30588bd11b615d415182e7051a373c2bd84bb0796058425b861502220bac0ad829f0e6a245a025c0030a3e0d6c2e2801f05460b9c04f81c30b66012c2bd8ea1117a230c979860b1a5215cc4c987170a92056c160849d02de07f429684870b0e0a9c0d482630a1e02340b3404b800616cc04f801f03860d6c2e2821d0c2e015c46a818314f6161c25b88cf00fa056a00fc003003e15ec025804d0a3e06841a68574809b000c00f857b069a000c0258195003e15ec10e907f096e07440ad804d15ee0a346e78575167615cc02c802104361c743c9807b9006113202cc6db059e086430b86890556056417a92688097000c02c8161003e15ec30b828d06b617146e7821d00962bdc0e884830732056c25b80310702013432085730db60b3c52782190aee01ec1a68575012e)))) (q (q (ReplayFast.packedGroup 6 0x142c102853b001204bc8ef400981163f1c0e092170586071495181bb229a00a428581770d7222d4004808f11fa4a420e2c1c1242e06ec8a6808b1f8e00a4102850b038a477c09484ab022a09b40e39291008e01b445388b307fe41da0e3c2050a1612ac08a81c523be070490b808b1f8e06ec8a69077001309b40948029058605dc00988b9116a23dc047806d001208bc319934c838b142c2638204838331f4285408b8a16081477c808a837707ac28541b380ae0da20cdc6a302821d8c0b781eb164e113c0c0c18305fe082407281e282df28ec0c08f5f1e0e1a840a08f5102de1d9c3af8f551eba0b0c1378759002505be0a08613028205bc170418182820b840b9c7630c3205be2888daa82cb0254055810c821700fc05c810b1d1e057e0c987670ec6132c5ab815f0ab22d220afc75f0ece25c41498bf30d8e25c429d809509a6135437386f515b60054298842908220c2a0aac10d0a7600fc27f843b245e05543a2410b8216279c78841558dce049a098c23d0211049e512863d0c8a2714327866f0eea272c1d987cd0381043634a922f11421b4456686d5070a1a5404a81ed07761a9c37d862f102604345658a9a807f30e401f40338db602642da87630c1e036427f8807006500fe01f82090c9605540d882f30c2214dc12984830b5a07442bb81e304d2070c36c82e107e2045c17f8e830d2a171c100880915861cfc0c1411787e205f44a5403f98720cac30d82530cfa09a402482f3058a09940af85d1036214440f58c7d007e02f435281e304c60a4c26984d50f121e342d782ff04de0e0405986cb105a19b42e38c57030609fc37b86de82133e1c15e8f76820f206465141039af2367434f8cb481ab36ac067856481730fb428883ed04be14ec04a8dcb0172157400f85310b5e02f60c084d28173184c1f640a387da028c7b8825f0172180c2d680c51eca14ec4c983571ec628ec7b780251ec102e659383ec8147028c080825e8147028c12f8acd1b9a372c9b540a3817a01c412f83851eca1b5434a80b91ec60fb429d80951b9a372c37d87e501463dcc37e821710263dbc7b384cb0e7e0fc424f8d4c817b1b5412f8095256502e6370825f012a02e49598f6c8173097c1f6853b0ba202f405c8866817b097c18680d50036040c05e82de82070fb412f8f0901aa085400d8faf032a086c00a8021018a3d9403185d11b9a372c084807103822a8c79d8117061a1b8429d80950d2a2b3416f81b30e4e04dc49783fd02060f142e08aa5020e1a0a084c6c307d90356370825f061a0ac406a849105bd03561f686c304be0fb429d886704be1b8418682b1073e1fcc169891e81730c3456280b90036016c9b4934703810236046800913ed01de41781bb033501be5e28bb50aaa2f2a020c03503f2010429c80351229010603280410c2614ec288868e80830c7c1d6878b106a00d41d783b102220c6c06a8109038a010409887750e6a059461f8c4b0e16314a020c0d500ee049c18f83ad0c261e2c41a803507461f54020806f1016131206ac05502be01dc09381110602184c1d6878b106a00d43c883b106e60354142922f03ee0abc0e382ed050216340b78173002219ec5ac813106e2010203bc31f075a0ebc18d811106021e2c41a803506ee0dd440c87391a561abc03b419d8a020672063c0c707d9081e1c78523082e417c2b440dd81ba164a101c2fd09e20a1c26b41d5a49220d40cdc495017105ae1a4805b03820c5405c4143802e08a207cc283285e0982039c0950021001e1c0800703a900460088c7d028500c634a922480230cac0a181eb007e01cc181819b00ae094c018824904da0c4c28880110516095414984fb191232941c080f90cfe0a9a039c143006207240a24031828607ac189803102d201cc181816b05ca16cc58040738092050a018c0110516015c12980470336050c0f583130062144437f876706061b3c09482410656095427d8273189e01cc12b88a7115614e445086a511b621b412685f50796078417284a10e320a9a09ac621047100460a184ff026a004430d81d9871a1a940de401182860044095814283ab0aec9f5414180ae031c0ad8813088e10dc0e4814106ce05242c380d702da075420682d300a213e40cc81d9065e0b0c5a18aa30322133a0ecc0c702b605041b385871026111c21b816d03aa092c20641d5802e12143a3823282831734063815b0292005c2428813012a08dc13884cf088e10dc0a0836901ca113427c4141818e01d40ad40c780ae031c119413f944a0e3a073c0951505031e0e480c700ae0524073801713521cca073c0c700ae161c01782c702f608740e4836701ae027424e8141117222dc21b860b10da015c1b385cd029208dc00b82a5090a13e4893836905d60004073842481db4e6c21b40c780ae087420a81c90b0e0b1c18c80c70326050407693f10f5e0e441cc8adb07ae0e9444b8369002e2bdc419808906a612d2076c0570b0e133c01884150392031c0c981410d5622dc4368319058e0e040bc85cd029208dc07681d503b20da400b87330406272c27c8195027d0766076861500ae133c1c08587006210540e480c703261aac45c893b02f20b1c21f87f7184d07561a1833919b903b602b84a106d20c64056805709420da430a84990b0e133c01884150392031c0c981410d5622e447b831906a6) (q (ReplayFast.packedGroup 6 0x840638017090a10940228415043a187440481cf0c56133c21b83812736103436d81ab146a01e4149800115b61cd4647402180421d8c30c88090bfe14942e34021812e008c29c80330042060c29b80d10a4a10540e4817b094200e4040847514ca061c1d48a7702c6307a040c0210306008c29b82090bf6128429c81b105fe14d413f86590e6203442928415043a078c1c08081010a2b6c3d785c70aa2288a042cd410aa23522040c82d1c461dec3c383990cda34d201cc1c904120bfc0c181bf03ce43dc30981d30a41008e010818300660b1c01c86950daa026401f80b902f61284568816f004608240df85fb03ce02145688415038608041f88c4517c628e404940238132105435d80ab0aee008c0e183f10da629ca01cc021036200cc163821d007201e4149826f012e060c03c849f039205ec067800916bd00e63b3803f017200840c181f9041206c417f87310c260132010c53b12c2008200dca470036504a010c033007e02e40bd8073058e00bc20a821d00f20a4c24e809d1172182c47b803902aa00846f18de71f9210e44ee83351f9a1cbc05186db0dae0b6c7c9866d0102196a010c039006600bc01f80b9058e05ec03c809d1172182c24e84150e8e03a46ee8ddf1f863e4401086db0ec6028e30c80b3146900e6019802f007e02e4163817b00f2027445c860b093a00e43a380e900a23e4201cc033005e00fc05c82c702f601e404e88b90c16127410e8073087200e419a40338022161c0198073870a030a019c53b12c23c6c78c8db71b7600fc05c8415043a01e414981190582127439a80731e2e028c3b1803305b63192051c4cb18b6040400440739e323c6c03c873502320a4c01f853b012a17440aa8f130cb201cc3b18f1d19a6132c083407398ca327465f93a50ce603641d383b3111d00860618fc90ba214ec04a8cd309963f2c004881919f1002603c832b0186022437586f50042002405c807305fe3f147e480950a7617ec29880a30aaa156c2d9819a814704d42ac810d126a0a4a039c08900f2030c37586f5004200240518f17103202e42fd8073002214ec0a140a3817201e419580c301121bac37a80210012045405181b11f86025440c85fb0287334c0a193d3169e156c61641439ace156c5d64115817214ec2a98551041217ec09a40a3817201e406180890dd61bd4010800913e2028c10480cf030217ec09a816f0aa22b42051c6f513e202e4375853b15a205bc0af82d305b2028c7c780251efd028e40c84a680130acc0c18f1d001214ec5688f5f007e02e40cc8aa313e23d32010c0890dd6008407381828043022408a800f01461bac0bf819b0aaa14dc37b80c300f215dc2d680e7004219240e1853105fe4f4c17183ce826b2e8c9e98b4a822b003c04486eb01ce033a086c10d27a6355c6af8697193104365fb8c290d2e3082078c0f11f961cd47e641098946099c7e581091f9904060b487ca8113022400785370202158c06780e70dde1bc44c141018c120222078c7390e7e3f22044c0c3065601e40788101021a025c25180891f8a3f242fd873f0c263582044c4a30e7235b456b81c9174e033c29d8cd3011235bc314883d1a6e35843d185910b3e356c6ae825d17b5043630981831d92042e28880d482130b4c16c8f95004a3e12080c0f1007e4f4c30985ce81e3030c195807903a61be474782ff0362060c10480f1027a116c99086ad09961e5c34081350ce503c62518096818718d404c86090219026635a803f019d01e61b38079012f00fc05c4079812e3e7403c86db05e60d9c29d810d1f4214440f588a91e7e04540728ad11ea9025e1b382f30a7615dc03cc2f3012a0d9c6e98079012e06140dc93c70ee6293412d880f0f55025e179836700f2025c06182f306ce039c30180991c1e25bc526407986ce0bcc04b80c3017201e47878f9d021a3e840788f550332026479f80e5154604540d3810881e30bcc1b3853b1739026e584848c812f03c417983670a76197c08086c50136025c0118820812f3c3c79f82f306ce226c05c81771f42045404a853b1f3a334c2fd88190c26025a04dc09b06cd03c60788f5506ce00fc05c82f3012a14ec03c8dd30cbe204c0b28271022a3e8479f80e5149a3e72078c2f306ce042c04cc1eb06cd01fe29582ab055a006c1f5822c808b015c0a4400d801e2a3c0068150801f1dcc00740218a6e16b42ca81d70b8d003e010813b001d008e29b825b00fe123c9e3400f801e0a841a682cd001e120c12181d102b6015c0a48159008a28ec0a887d10341008600780f10276050c00780110e0a003c02b81490132293c0e889b315ee05440ad848303420b1c1218399070206b40828ab704b20b3c01080150436096c666802319d21c2c67141ad8cf604be19581dc81e3073416e800f023e0044078812f03a2056a097c00f05f208a4097800f05f208a402b8149149e1b6c1678151147a0a740ee8ef50342196413982c71a060d04631412f8e6229f40ee40f1801e015c0a48011004e047c08280d303a206b40ad82cd0bc222e430584f70e72050a007c31d0f7a16b42a280950a62003c2178132801f1dcc00783ad0f1620bc18e40878f6e03c2007c12f036a1834744842f012a16b44d781bb010e003a0ddc0950b5a1b7472d85c6825f010400b40d18306082440c82fe8117015c0684009a0ee) (ReplayFast.packedGroup 6 0xe4019802f000a0cac1234005801a00441a6867900ae134c0048c7d171a001419582a8800b18cc0238027001a186c0e482c304da004c45c88b1116a182c47b894d08c2023c002806d06fe0e04090812501ee16942d5857909ce00f49e5833108e61c2c0438943095220dc057836f195d00f6006861b0e5e1ce4384933d065a14944d284990b8e063c70282230c4609e201cc00d00aa008a019c049001900be09d800d80ae00bc00b800c805f00cc01780110c2e11ac708815b007a090c01c82b3057e0b1c15081a10db60b2a01ec02f0c2e11ac51d854c807300cc017861708d6056c70882cd0416005c114801102ea011435c88b1259227ec1f583f105420b3c09c8259094a047c40c8061068e2e0a019c02f008a005c1148011004e015c08280d30066185c08d846b1c22090c18b815b059a2a8c08b80db0d72065415088b9116222d430588f72592232c4fd83eb0dc60684136838101f623ac3354033820a00bc00b801105660b1415c82c302b60a840d0818f0e4a2e3c3238528805f00bc166803309d2056a017c03302b600bc08280170452022c10f80110416056417a814d033205b40df8b3f0322090c16b881301ca16dc01c4033805e0414045821f0022082c20a817b00660b340df8199167e064c57c81a1058e14545a982cf054100ce2d9821f002e08a4008817b0116082c0198a65030e29dc5a78819007100ce10f80170452011412181290022011451d832b03420774005942f0a020542017c08b043e00441058045063e00bc0ad82c50d3212740bd88b710da00cc2d982ef04864ef42fd8039a48e047a019c21f002200bc0ad820b00ae01141628699116e21b445892c9063e022c0ac82f5059a06fc0cc8b23224e2d4c150811f05a20bac23e402f8116087c008820b02b20bd427482cd037e06644e88271048628c41618a3b03410036011802f001228ec006942f034100be09d812e804b0afc34c40238022008c11f800904521d9c51d81eb0a2202fc0cb8245047604a400582e70ece0692011c31f0452051431081110012144401280230ebe06f4174402584720ba4011c04703d6091463e81970cfa0cac17381e5036d00660b380190e350086309811c801328ec004401b89be24fa004c02f004a008c05c81410042098c7ba853b00e61b6c1c1800914ee1fb49248835061226ec05d4009804602e40a0802100123e143b1803f00361864442401b8072008c05c8141004200247c2876304c614ec0128f75003600fc019832b00a60a4c039803d10fa042a01fc021001220247c2403d8ec6036444085570fd229242cc4009804602e40a0802104c614ec0128f75003601e478580391ef20b1424e817b065601cc7c18095005e3dfc41b881919a600242658cf8807300cc01080230172050413180731f0614ec0128f75003601e419580530e6a1b6c1c1802f1efe0a4c04a813719a63e1440c84a30bf600f401c87c310c627244928b290b6605ba01cc4f50072053c081403d8bf6206401e8657009900f62ac855b1af100e627a869f0206156c6d640338042008c05c814104c601cc7c1853b004a3dd400d80790656014c39a82930db602540178f7f006604dc1698cd31f0a2b7c40c84a30bf601bc5bb8bad0d3e13341f18bce8067008401180b90282098c039853b004a3dd400d807906563c2c7bc817b093a0b14019800911ad00ce29d865e8037031400d402f804200bc131802500a23dd2012c0230172050401280210c263afc51d8262804b01e401180b902820cac061802501e20a6c010802f04c63c2c7c280531f0604c425182e30666243c4938497150e3dec32a843a805f008c05c8c7d0281009601180b90282030c195807900421d8c30c80d509ea08e451d8f0b00a63e0c7bd873505c619640464023807e08cc010c32b0041002605c807902120022010c0230042087401980b9004a01cc01c8079007a3c6c7e48fad087200bc16181731f9a277448888b3013a08d40bb844b1e9500f6012802302e600e403c8023004a01cc29d8033017203c401e8081010a01fc29586e921ed01fe161802f012a2b44298823502de02743a388b91162182c964808909463f2c7ca826f150a01fa044c33301d20b7403f8f90810b02e403c86eb021200245688234810300f401c8079004a00847888f1d01020b4c3758f0d01ce032c78b408180423c44409803900f2008c01280730a7600cc040852b21ed020605c8f1d0946087408c8293012a039c5688cd31e2e05bc065881901ca06647868ca31e0a30d456f84cd01920f5c4ae403d807201e4011802500e603c40108089016e08741498f11080a1b1c632403980462704012c023004209a401282ff05f60262012c02104d2204c0198023004a1d9c16b836d08f1009601082690362094c10e80790526033c161826f16be009416981c2806700fc011c0210282056c33e80b880430084063800f002e121401982c7082a087401180390c3a20240e787650c56133c03c8293000210dc1c08117081a1b6c02c86f5007a1d1424284250782196464689df0cda19cc1d9828e807b30ec113403980460084063800f0dca005c2428425008a00cc16381ff0366206401c840d0db600f416782190782129433986591a0900e601080c7008a030410e88d5069a03b426740238042031c00786e5004606cc30b80608047))) (q (ReplayFast.packedGroup 6 0x1aa015c9f10076015c00484dd0056005c34886450c7a027c297401589f6007439a8a11002902a626e805700122be44f880170c8a0372043c1c9010e00e45b3400d8f8a20244384007800e0032002c00702d60012051c1d5000901de03b8004814304fc002409f800e081a04dc383000902660738004812f001c04d8004812b001c376409381de0012047c00701b1023600380a88003001c000408b800e189a044c0b50009021e0038b56810b001c2fe4083800e1b22040c00703d101fe566800480a30144002407d95620012005c00b04e101e6503800480eb28940024073800e2bd2037c00b159d01b696a800480d7002c557405f9516001202ec00701ad016e05d800480b301740024055800e07fa027c0070a850136003853c8097001c2994049800e148a022c0070915010e00384688083001c22f403f800e0c5201ec007086500e600384ca8067001c218402f800e101a012c0070725008e00382928043001c1aa401d800e0a8a00dc545000900662a08004802b09dc93b81ca802704ac004801300ce00540028cef0c9a18f40f58511187201042ad86e700fa209c1c140159d1e0012009c0210009004600280070772016c1a44007800a27040028385000a004400380c10641001e0028057001200641ea8047000e11440088013043a030400a80270c2e235423584d702b619e406d804309020f7a00cc01306560044007831f00ca001c02b80090032006c2e58445086a240432e844280370014009805700120cac00c8273043a004400780c1063e019400a801b027e0f2430b88d50cfa24041e3815b06b202bc163939b070220640308401003e0b3c182805919d20f6414a401b80ae00241958013285e0066002821d00220304007831f00ca015c0048015004e001c22e8421082e0dec02380190c2e235433e89010ae2056c20d80db273601841fc801f05ee057200cc005000e004406080150cf223542b8401382460cac008800f063e019402b800914760d941db82b500a6240432e833c8023001400c801100260e1439640138022005c0094019800a0044003801900360e14228401b800a006402b8009002a0044013816d002e006c244838907aa28ec164832b0bc64eac45388b3013a01442fb401b800a004400b801502da006402b80090046056c00e83df05ee26cc48c82c907d6006c06f40238022005c00c831f00ca0b5c01184d70016005c2b482708047066400b801502da015c00483cb259202b4472846f0bf64b5a00ec01500ae0024041802480331c1400c8013800a1404281801d0b020e242a0801100260c7c0328297024e1d1200cc0050016004438280150032004c027805700120c7c0328a3b1202008c1ac802f01c220642fd80e51652027c4ba82711166037c0ad402f800a0c7c0328007019a370a00ac00513820052011c0050592013c1db4019800a001c050401580460e5c01780050032149c29280570012008c1cb8047000e15d400a800f0356261c2b9815b0066058456a89d905aa06341788b3b096d00660028023072e005400780c1002e015c004803302c2130c96e81d510460062019c51f002e171432e832b053d00be00a800f0a3e005c2e2805700121d943b081610cba0a7a011c00b000a0c7c00a800f0a3e005c2e280c100ca150402f81af134e4b541ce89cd097e065416e801925ba058440c80230e2226b44cb85f512ee01842ef833b003e051c2bc8531041a339c27985c31c261f62011c005063e005403281af097e005c007854100be273400c92dd02c2171439889eb053d00660058ccf1069005600a81610ee6147c00a81610af6001c2ba813900ea0d442b9815b0a2a0bc200ac017006615ec00385750b8a005428f80e5021d0056002800b106e005c01985410b0616b4300804a800f0d340028007002a16cc00884e902b6008c02b8009002e28ec4a8872d005e00cc04f84a10bd217cc0948699116e21b40f081db0bea17ec0ca85c701c200642a2881c800f005400884e902b60cac0118057001226a451d8039000e10742bd849b06220fd401385f304e6084c1c0822b11ee22e435540079476002401e8029000d00f60ad8009096e165c17e84f10ae21a6445c88f703e61a6a003c15b007a0a7c17880070ae500f6002815b02f204a425080170be61a6445b886d03b6065407789ca8073115c20d816107ee12cc19e8027000f09cc0034015800a044c00285b30e5600bc008801305ee0c7c03280512826246416780e1002a102452c80e31a2a136c26a858f0b8e1bcc03040338e6e001200cc0050b7206e43f780190d8100be0028023002200bc237401380260012017c04f06b1008e2d99246802704fc027856880232704002400d8ca21914149400b812a001600281eb00190016002800d0c2618d2002c00d000a01ac0098005001a015c004800b03e231f40c5942f065606a2005c02300ae00240098005001a31f4288801101f23b1c0948189001603fc112402380ae0024195800d0022144463e8005048e014c094800b01fe088a009c057004500160028033002600e419581f4802700342888c7d0082186c00981d90311004e006861b005e1444269863300220d3401c82830cf219f400980f3044900e607e800c805f0034288804103b207f2002c033001a00e40028c7d00ae0024008867b285e09aa002c00d0a22) (q (ReplayFast.packedGroup 6 0x60008057000e001434a80150006012c009832b082d00060098001000a0cac14480548003002c2e181690002001c00685af0b62001434a8035065628ec05e85b71ea635c427a8501056603d435c8047117222d401083d5076e01bc47b88cb00d20e04346400d801616bc0028035010a02f2005c005003e026c002924700130cac02a400780ae0cac00380050d2a004c005800500aa202434a805d0c3a006452b809300be173a003c0070052004c0194007800a1a5400985c5053e014c1cb40058026002431688130002005c002800f0022001c22b81b3005e11bc1fb817705721d1c00d833d0e6a2b1c20d4007801218b400b800f0002001c012803b02821ce400e8074800f00243168017000a003c0008007001a0fd41ef8141094604a439c805d174e020459e400d801218b400b8005001e004400082b9001a164c0a084a302ee04a402e86b9116e21b40f081db0bea17ec0ca8489009a01ec032400d800200243168017000a003c00882b90e72003400d8140801b003c006801d83be002200dc00105c6005c003805d050e2e2c5c0803f00e60b6403380b106210046000800702c21714019857b010e02342b9873905c604a45c58b3d007e01cc033400f8cfa0022002c0090e4a224c00280090af60094016802b0c5a0fd40ef800f062100164498005002e0024409814100ba4ffc04886ef166a026429285b1014500360068310801f005c2c9800105c6289c48188f30c661914075865a800b002425e8005001a077c188400d802e164c004862d07ea00042bd874709d2013a002c009096212f400b862d1026050402e861514f6024422c83b512561494008800500b20222004c0090392003c00980070c2a0032007c0090392004c000815b093a050402e801700722e9c007846f0e6a0cac20d400f86560112004c0130012007400d800f0a3e108430b80408037056c00b80010086002400e801b0af600ac01284fd0b261074016809900a21cd437783f51a120b8c0fd81ef04610026009801b0c8a1c0c15980310ad60074000815b011e008c2bd802509fa164c1fa811700e201ac00489708047000400780490a3e00f424483fb004e05f408b809d088a22e40538078803b004c003801b00c225c4047864515b6056c00b801d0046185c02d402392e2006c0478645004600dc26a406180860074003832b02b6005c3288adb0c2e000420e80250b260c4402d83810e6a008c1b580771a8619641be405b80021074012859306221cd413782208087006c536808e803b0cac009801b0002005c0ad8061003a05846e7828d0b8a00cc2bd862b0aea093c2b980b30ad5007600e80418002056c16280170036173c51d81690b8e260c02185b10b5e18cc326863d00c6015c35c806d11723d4c47b83ef10ed007600d80130002005c0ad841d0bc60a7c020862b08ba045c1fc856b00c2106c20b85d90165006e00988090002005c0ad801b03660584017846f010605f435c88b90c160cac20d801d00961cd419a83590662022c52b801905ba01f402d888b0885006e195800100fe018404b801b02b6127c4078809008a0254148827b174e327402e801d001e108200dc0171012050402487b30a9e006c27e4097802e20246e7828d0a3e006e04c85ad003615fc0994095808a056c000849f002e01fc4048803012a17545d3882d001e017204ac00102b60b1403f8061002e202413a80390bde003c37c848908421d1402583c880ff200c40485bf00fe180441686130c2e022c51d8001007202540a0832b004635c402e8b66801301740044095800200e404584fd0b2604f422b408181020f84033408d80ba021e0a0857a807f0e9c1d2803e80cf019c0a5405d80ce0172011c0670045002628d8008810b146400440778a0a002202bc057001100de01b800880eb001c101406f8ce20002036c075013d006e00d81d680cb006c03b4063800e181a029c01d273900ae0158000809f001c052404d80362072025c67b0001012600786e4808b20dc0464043800e0a62020c0070ae100f600384ee8077001c26b4033800e12da017c00709650096003849a8043001c1e3401d84ee000200ac0130141000e00985688003004c00a804100020d3401e40018026012403280010032000c31e864d00de1e240ce40038e8a000600980150082003c021832b0066001c022801d02e2036c01d804f012a00a401280470396253c46d888d02a6055c0cf81a307d628ec10780130076013c01980150082025401281cb12a6266c042800f0086015c00380450096013401080010046313c1098211025a00bc00186af0e2a185c77a85d7196100ee0098016802b004c00b832b0026013c0e4814100ce0174003804500663b1c012800b812601b2003caeb002a001c4d48024800f0054050803b03920504033805d13520dec2cd827713e21a4400580070c7a209c9238086807726a400a888706f900ae031857a802b00ec01580a90282014c575829f002a005c2e2406b8036025a029c06b005602a40a080470be213d4029826d05860c3c07a815b02da112c2e58eab0015014e01580a915f201ac0a082b510ee014c45388b30d7e002c0ad4053805602a457c806b0282009c47e8aeb00a501ae57c802b015205040108017009e50bc5758032805700ac2e9837906e60c1a015c9f1031a00ac15a88771572) (ReplayFast.packedGroup 0 0xa000430986150011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38507 : (runProg 6 (evenMask 217) (s38507,get4 s38507 0) p38507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h98 h108 h110 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u118 Z3186 118),(R Z6918 u70 70),(R u1 Z3 1)⟩,⟨Z822,(R Z4086 u106 106),Z7521,Z822⟩,⟨Z1475,Z5098,Z1475,Z1475⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z6048 u70 70),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩⟩,⟨⟨Z180,Z3311,Z7038,Z180⟩,⟨Z1022,Z4362,Z7728,Z1022⟩,⟨(R u27 Z1571 27),Z5338,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2652,Z6334,Z2652,Z2652⟩⟩,⟨⟨Z506,Z3519,Z7193,Z506⟩,⟨Z1183,Z4622,Z1183,Z1183⟩,⟨(R u108 (R u98 Z1846 98) 108),Z5493,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6698,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z700,Z3761,Z7341,Z700⟩,⟨Z1324,(R Z4809 u8 8),Z1324,Z1324⟩,⟨(R u108 Z2198 108),Z5779,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2934 121),Z6802,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3236,(R Z6944 u70 70),(R u65 Z31 65)⟩,⟨Z885,(R Z4154 u106 106),Z7570,Z885⟩,⟨Z1506,Z5150,Z1506,Z1506⟩,⟨(R u108 Z2479 108),(R Z6088 u70 70),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3339,Z7081,(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4430,Z7844,(R (R Z1065 u5 5) u53 53)⟩,⟨Z1622,Z5371,Z1622,Z1622⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨Z565,Z3570,Z7219,Z565⟩,⟨Z1202,Z4686,Z1202,Z1202⟩,⟨Z1863,Z5572,Z1863,Z1863⟩,⟨Z2852,Z6732,Z2852,Z2852⟩⟩,⟨⟨Z739,Z3830,Z7398,Z739⟩,⟨(R u27 Z1377 27),(R Z4849 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),Z5854,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2952 57),Z6827,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3269,(R Z6967 u70 70),(R u1 Z89 1)⟩,⟨Z927,Z4222,Z7626,Z927⟩,⟨Z1528,Z5243,Z1528,Z1528⟩,⟨(R u98 Z2577 98),Z6154,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z387,Z3386,Z7119,Z387⟩,⟨Z1106,Z4494,Z1106,Z1106⟩,⟨Z1651,Z5409,Z1651,Z1651⟩,⟨Z2688,Z6491,Z2688,Z2688⟩⟩,⟨⟨(R u108 Z606 108),Z3615,Z7267,(R u108 Z606 108)⟩,⟨Z1234,(R Z4752 u8 8),Z1234,Z1234⟩,⟨(R u101 Z1997 101),Z5637,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2878,Z6753,Z2878,Z2878⟩⟩,⟨⟨Z773,Z3879,Z7433,Z773⟩,⟨Z1394,(R Z4885 u8 8),Z1394,Z1394⟩,⟨(R u110 Z2359 110),Z5962,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6862,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3288,(R Z7001 u70 70),(R u65 Z129 65)⟩,⟨Z985,Z4286,Z7681,Z985⟩,⟨Z1544,Z5321,Z1544,Z1544⟩,⟨Z2619,Z6234,Z2619,Z2619⟩⟩,⟨⟨Z429,Z3447,Z7169,Z429⟩,⟨Z1151,Z4558,Z1151,Z1151⟩,⟨(R (R Z1786 u33 33) u39 39),Z5436,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u101 Z2742 101),Z6598,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z666,Z3696,Z7305,Z666⟩,⟨Z1250,(R Z4785 u8 8),Z1250,Z1250⟩,⟨(R Z2060 u102 102),Z5734,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R u118 Z2898 118),Z6779,(R u118 Z2898 118),(R u118 Z2898 118)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4014 u8 8) u106 106),Z7484,(R Z803 u8 8)⟩,⟨(R u91 Z1426 91),Z5060,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z6021,Z2414,Z2414⟩,⟨(R u57 Z3112 57),(R Z6896 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u118 (R u110 Z3198 110) 118),(R Z6924 u70 70),(R u1 Z10 1)⟩,⟨Z827,Z4102,Z7538,Z827⟩,⟨Z1493,Z5116,Z1493,Z1493⟩,⟨(R u108 Z2466 108),(R Z6056 u70 70),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z188,Z3316,Z7049,Z188⟩,⟨Z1032,Z4378,Z7772,Z1032⟩,⟨(R u91 Z1585 91),Z5342,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2656,Z6369,Z2656,Z2656⟩⟩,⟨⟨(R Z510 u106 106),Z3525,Z7200,(R Z510 u106 106)⟩,⟨Z1188,Z4638,Z1188,Z1188⟩,⟨Z1850,Z5504,Z1850,Z1850⟩,⟨Z2813,(R Z6716 u70 70),Z2813,Z2813⟩⟩,⟨⟨(R u110 Z707 110),Z3784,Z7349,(R u110 Z707 110)⟩,⟨Z1331,(R Z4819 u8 8),Z1331,Z1331⟩,⟨Z2207,(R Z5798 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z6807,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3251,(R Z6948 u70 70),(R u1 Z37 1)⟩,⟨Z901,Z4174,Z7580,Z901⟩,⟨Z1510,Z5172,Z1510,Z1510⟩,⟨(R u57 Z2490 57),(R Z6098 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3353,Z7091,(R (R Z326 u5 5) u39 39)⟩,⟨Z1089,Z4446,Z1089,Z1089⟩,⟨Z1629,Z5377,Z1629,Z1629⟩,⟨Z2674,Z6450,Z2674,Z2674⟩⟩,⟨⟨Z576,Z3577,Z7227,Z576⟩,⟨Z1214,Z4702,Z1214,Z1214⟩,⟨(R u101 Z1897 101),Z5582,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2856,Z6736,Z2856,Z2856⟩⟩,⟨⟨Z745,Z3858,Z7403,Z745⟩,⟨(R u91 Z1381 91),(R Z4856 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2274 108),Z5865,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2974 121),Z6834,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3273,(R Z6973 u70 70),(R u1 Z99 1)⟩,⟨Z933,Z4238,Z7635,Z933⟩,⟨Z1532,Z5297,Z1532,Z1532⟩,⟨(R u98 Z2581 98),Z6179,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨Z397,Z3413,Z7126,Z397⟩,⟨(R Z1117 u54 54),Z4510,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1655,Z5414,Z1655,Z1655⟩,⟨Z2692,Z6514,Z2692,Z2692⟩⟩,⟨⟨(R u108 Z611 108),Z3619,Z7283,(R u108 Z611 108)⟩,⟨Z1238,(R Z4757 u8 8),Z1238,Z1238⟩,⟨Z2009,Z5649,Z2009,Z2009⟩,⟨(R Z2883 u54 54),Z6760,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z777,Z3887,Z7440,Z777⟩,⟨(R u27 Z1398 27),(R Z4899 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 (R (R Z2377 u102 102) u106 106) 110),Z5968,(R u110 (R (R Z2377 u102 102) u106 106) 110),(R u110 (R (R Z2377 u102 102) u106 106) 110)⟩,⟨(R Z3076 u44 44),Z6879,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨Z149,Z3293,(R Z7008 u70 70),Z149⟩,⟨Z999,Z4302,Z7697,Z999⟩,⟨Z1548,Z5325,Z1548,Z1548⟩,⟨Z2632,Z6252,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3471,Z7175,(R u65 Z450 65)⟩,⟨Z1160,Z4574,Z1160,Z1160⟩,⟨Z1799,Z5442,Z1799,Z1799⟩,⟨(R u118 Z2781 118),Z6616,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z671,Z3713,Z7318,Z671⟩,⟨Z1254,(R Z4789 u8 8),Z1254,Z1254⟩,⟨(R u57 Z2067 57),Z5743,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2902,Z6784,Z2902,Z2902⟩⟩,⟨⟨Z807,(R Z4030 u8 8),Z7497,Z807⟩,⟨(R u91 Z1430 91),Z5066,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2429,Z6026,Z2429,Z2429⟩,⟨(R u121 Z3138 121),(R Z6901 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u110 Z3203 110),(R Z6932 u70 70),(R u65 Z20 65)⟩,⟨(R u1 Z833 1),Z4118,Z7545,(R u1 Z833 1)⟩,⟨Z1498,Z5126,Z1498,Z1498⟩,⟨Z2470,(R Z6060 u70 70),Z2470,Z2470⟩⟩,⟨⟨Z192,Z3321,Z7056,Z192⟩,⟨Z1037,Z4398,Z7790,Z1037⟩,⟨(R u91 Z1592 91),Z5350,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2660,Z6388,Z2660,Z2660⟩⟩,⟨⟨(R u27 Z522 27),Z3546,Z7206,(R u27 Z522 27)⟩,⟨Z1194,Z4654,Z1194,Z1194⟩,⟨(R u108 (R u98 Z1855 98) 108),Z5508,(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6720 u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u110 Z716 110),Z3799,Z7366,(R u110 Z716 110)⟩,⟨Z1354,(R Z4826 u8 8),Z1354,Z1354⟩,⟨(R u108 Z2255 108),Z5839,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2944 121),Z6814,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3260,(R Z6955 u70 70),(R u1 Z43 1)⟩,⟨Z907,Z4190,Z7587,Z907⟩,⟨Z1514,Z5189,Z1514,Z1514⟩,⟨(R Z2537 u97 97),Z6110,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z336,Z3372,Z7106,Z336⟩,⟨Z1094,Z4462,Z1094,Z1094⟩,⟨Z1636,Z5398,Z1636,Z1636⟩,⟨Z2678,Z6462,Z2678,Z2678⟩⟩,⟨⟨(R Z589 u44 44),Z3591,Z7239,(R Z589 u44 44)⟩,⟨(R Z1224 u8 8),Z4722,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5594,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2864,Z6743,Z2864,Z2864⟩⟩,⟨⟨Z757,Z3862,Z7414,Z757⟩,⟨(R u91 Z1385 91),(R Z4865 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5872,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z2981 121),Z6848,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3277,(R Z6980 u70 70),(R u1 Z104 1)⟩,⟨(R u27 Z941 27),Z4254,Z7655,(R u27 Z941 27)⟩,⟨Z1536,Z5308,Z1536,Z1536⟩,⟨(R u118 (R u98 Z2586 98) 118),Z6198,(R u118 (R u98 Z2586 98) 118),(R u118 (R u98 Z2586 98) 118)⟩⟩,⟨⟨(R Z401 u70 70),Z3433,Z7143,(R Z401 u70 70)⟩,⟨(R u118 Z1128 118),Z4526,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u98 Z1754 98),Z5421,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2698,Z6530,Z2698,Z2698⟩⟩,⟨⟨(R Z639 u5 5),Z3645,Z7293,(R Z639 u5 5)⟩,⟨Z1242,(R Z4768 u8 8),Z1242,Z1242⟩,⟨Z2045,Z5691,Z2045,Z2045⟩,⟨(R u118 Z2889 118),Z6765,(R u118 Z2889 118),(R u118 Z2889 118)⟩⟩,⟨⟨Z783,(R Z3982 u8 8),Z7457,Z783⟩,⟨(R u27 Z1402 27),Z4905,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,Z5982,Z2382,Z2382⟩,⟨Z3093,(R Z6885 u70 70),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3300,(R Z7015 u70 70),(R Z164 u8 8)⟩,⟨Z1003,Z4318,Z7704,Z1003⟩,⟨(R u27 Z1554 27),Z5329,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2644,Z6274,Z2644,Z2644⟩⟩,⟨⟨Z469,Z3489,Z7183,Z469⟩,⟨Z1173,(R Z4590 u106 106),Z1173,Z1173⟩,⟨(R Z1815 u97 97),Z5457,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 Z2788 118),Z6626,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z676,Z3722,Z7328,Z676⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4795 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2138 u34 34) u44 44) u46 46),Z5750,(R (R (R Z2138 u34 34) u44 44) u46 46),(R (R (R Z2138 u34 34) u44 44) u46 46)⟩,⟨(R u57 Z2916 57),Z6791,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z812,(R Z4046 u8 8),Z7507,Z812⟩,⟨Z1455,Z5075,Z1455,Z1455⟩,⟨Z2433,(R Z6032 u70 70),Z2433,Z2433⟩,⟨(R u121 Z3149 121),(R Z6906 u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3219,(R Z6937 u70 70),(R u65 Z25 65)⟩,⟨(R u65 Z868 65),Z4134,Z7562,(R u65 Z868 65)⟩,⟨Z1502,Z5144,Z1502,Z1502⟩,⟨(R u110 Z2475 110),(R Z6072 u70 70),(R u110 Z2475 110),(R u110 Z2475 110)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3331,Z7073,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1041,Z4414,Z7811,Z1041⟩,⟨Z1606,Z5366,Z1606,Z1606⟩,⟨Z2664,Z6406,Z2664,Z2664⟩⟩,⟨⟨(R u91 Z550 91),Z3563,Z7213,(R u91 Z550 91)⟩,⟨Z1198,Z4670,Z1198,Z1198⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z5533 u106 106),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨Z2839,(R Z6727 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z728,Z3823,Z7376,Z728⟩,⟨Z1358,(R Z4833 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2259 108),Z5849,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2948 57),Z6820,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3265,(R Z6960 u70 70),(R u65 Z69 65)⟩,⟨Z920,Z4206,Z7607,Z920⟩,⟨Z1518,Z5215,Z1518,Z1518⟩,⟨(R u98 Z2570 98),Z6134,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨Z350,Z3378,Z7113,Z350⟩,⟨Z1098,(R Z4478 u106 106),Z1098,Z1098⟩,⟨Z1646,Z5404,Z1646,Z1646⟩,⟨Z2684,Z6478,Z2684,Z2684⟩⟩,⟨⟨(R u108 Z598 108),Z3602,Z7246,(R u108 Z598 108)⟩,⟨Z1230,(R Z4738 u8 8),Z1230,Z1230⟩,⟨(R u101 Z1987 101),Z5607,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2868,Z6748,Z2868,Z2868⟩⟩,⟨⟨Z765,Z3873,Z7422,Z765⟩,⟨(R u91 Z1390 91),(R (R Z4872 u8 8) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R Z5955 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6855,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3281,(R Z6987 u70 70),(R u65 Z118 65)⟩,⟨(R u91 Z971 91),Z4270,Z7665,(R u91 Z971 91)⟩,⟨Z1540,Z5315,Z1540,Z1540⟩,⟨Z2600,Z6218,Z2600,Z2600⟩⟩,⟨⟨Z406,Z3441,Z7150,Z406⟩,⟨(R u118 Z1139 118),Z4542,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5428,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u118 (R u101 Z2734 101) 118),Z6582,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3690,Z7298,(R (R Z644 u5 5) u45 45)⟩,⟨Z1246,(R Z4776 u8 8),Z1246,Z1246⟩,⟨Z2056,Z5713,Z2056,Z2056⟩,⟨Z2894,Z6771,Z2894,Z2894⟩⟩,⟨⟨Z796,(R Z3998 u8 8),Z7466,Z796⟩,⟨(R u91 Z1422 91),Z4975,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨(R u108 Z3098 108),(R Z6889 u70 70),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨Z173,Z3306,(R Z7032 u70 70),Z173⟩,⟨Z1011,Z4342,Z7711,Z1011⟩,⟨(R u27 Z1564 27),Z5334,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2648,Z6296,Z2648,Z2648⟩⟩,⟨⟨Z478,Z3508,Z7188,Z478⟩,⟨Z1178,(R Z4606 u106 106),Z1178,Z1178⟩,⟨Z1825,Z5463,Z1825,Z1825⟩,⟨(R u118 Z2797 118),Z6688,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z683,Z3755,Z7334,Z683⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4799 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z5773,Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z6795,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z817,Z4066,Z7514,Z817⟩,⟨Z1468,Z5088,Z1468,Z1468⟩,⟨Z2444,(R Z6040 u70 70),Z2444,Z2444⟩,⟨(R Z3180 u54 54),(R Z6913 u70 70),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u118 (R u110 Z3192 110) 118),(R Z6920 u70 70),(R u1 Z5 1)⟩,⟨Z823,Z4090,Z7531,Z823⟩,⟨Z1481,Z5102,Z1481,Z1481⟩,⟨(R u110 Z2463 110),(R Z6050 u70 70),(R u110 Z2463 110),(R u110 Z2463 110)⟩⟩,⟨⟨Z184,Z3313,Z7039,Z184⟩,⟨Z1027,Z4366,Z7729,Z1027⟩,⟨(R u27 Z1572 27),Z5339,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2653,Z6341,Z2653,Z2653⟩⟩,⟨⟨(R Z507 u106 106),Z3521,Z7194,(R Z507 u106 106)⟩,⟨Z1184,Z4626,Z1184,Z1184⟩,⟨(R u98 Z1847 98),Z5499,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u118 (R Z2805 u102 102) 118),(R Z6713 u70 70),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u110 Z701 110),Z3762,Z7342,(R u110 Z701 110)⟩,⟨Z1325,(R Z4812 u8 8),Z1325,Z1325⟩,⟨(R u108 Z2201 108),Z5780,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2935 121),Z6804,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3241,(R Z6945 u70 70),(R (R u65 Z34 65) u97 97)⟩,⟨Z894,Z4162,Z7574,Z894⟩,⟨Z1507,(R Z5161 u106 106),Z1507,Z1507⟩,⟨(R u108 Z2480 108),(R Z6093 u70 70),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3341,Z7083,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4434 u106 106),Z7845,(R (R Z1066 u5 5) u53 53)⟩,⟨Z1626,Z5372,Z1626,Z1626⟩,⟨Z2670,Z6445,Z2670,Z2670⟩⟩,⟨⟨Z566,Z3572,Z7222,Z566⟩,⟨Z1206,Z4690,Z1206,Z1206⟩,⟨(R u108 Z1864 108),Z5574,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2853,Z6733,Z2853,Z2853⟩⟩,⟨⟨Z740,Z3833,Z7399,Z740⟩,⟨(R u91 Z1378 91),(R Z4852 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R Z2270 u106 106) 108),Z5857,(R u108 (R Z2270 u106 106) 108),(R u108 (R Z2270 u106 106) 108)⟩,⟨(R u57 Z2953 57),Z6828,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3270,(R Z6969 u70 70),(R u1 Z90 1)⟩,⟨Z930,Z4226,Z7628,Z930⟩,⟨Z1529,Z5246,Z1529,Z1529⟩,⟨(R u118 Z2578 118),Z6162,(R u118 Z2578 118),(R u118 Z2578 118)⟩⟩,⟨⟨Z388,Z3388,Z7120,Z388⟩,⟨Z1107,Z4498,Z1107,Z1107⟩,⟨Z1652,Z5410,Z1652,Z1652⟩,⟨Z2689,Z6492,Z2689,Z2689⟩⟩,⟨⟨(R u108 Z607 108),Z3616,Z7268,(R u108 Z607 108)⟩,⟨Z1235,(R Z4753 u8 8),Z1235,Z1235⟩,⟨(R u101 Z1998 101),Z5643,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2879,Z6755,Z2879,Z2879⟩⟩,⟨⟨Z774,Z3880,Z7435,Z774⟩,⟨(R u27 Z1395 27),(R Z4886 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2365 110),Z5963,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3052,Z6874,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3289,(R Z7004 u70 70),(R u65 Z130 65)⟩,⟨Z989,Z4290,Z7683,Z989⟩,⟨Z1545,Z5322,Z1545,Z1545⟩,⟨Z2621,Z6236,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z434 65),Z3460,Z7172,(R u65 Z434 65)⟩,⟨Z1152,Z4562,Z1152,Z1152⟩,⟨(R (R Z1787 u33 33) u39 39),Z5438,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u101 Z2745 101),Z6610,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z668,Z3707,Z7308,Z668⟩,⟨Z1251,(R Z4786 u8 8),Z1251,Z1251⟩,⟨(R Z2061 u102 102),Z5735,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u118 Z2899 118),Z6780,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z804,(R Z4018 u8 8),Z7490,Z804⟩,⟨(R u91 Z1427 91),Z5061,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,Z6022,Z2418,Z2418⟩,⟨(R u121 Z3132 121),(R Z6897 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u118 Z3199 118),(R Z6928 u70 70),(R u1 Z15 1)⟩,⟨Z828,Z4106,Z7541,Z828⟩,⟨Z1494,Z5120,Z1494,Z1494⟩,⟨(R u108 Z2467 108),(R Z6057 u70 70),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z189,Z3317,Z7051,Z189⟩,⟨Z1033,(R Z4386 u106 106),Z7774,Z1033⟩,⟨(R u91 Z1586 91),Z5345,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2657,Z6370,Z2657,Z2657⟩⟩,⟨⟨(R Z511 u106 106),Z3531,Z7202,(R Z511 u106 106)⟩,⟨Z1189,Z4642,Z1189,Z1189⟩,⟨Z1851,Z5505,Z1851,Z1851⟩,⟨Z2824,(R Z6717 u70 70),Z2824,Z2824⟩⟩,⟨⟨Z709,Z3789,Z7351,Z709⟩,⟨Z1345,(R Z4822 u8 8),Z1345,Z1345⟩,⟨Z2214,(R Z5813 u106 106),Z2214,Z2214⟩,⟨(R u121 Z2941 121),Z6809,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3257,(R Z6950 u70 70),(R u1 Z38 1)⟩,⟨Z904,Z4178,Z7583,Z904⟩,⟨Z1511,Z5174,Z1511,Z1511⟩,⟨(R u121 Z2516 121),(R Z6100 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z332,Z3355,Z7093,Z332⟩,⟨Z1091,Z4450,Z1091,Z1091⟩,⟨Z1630,Z5378,Z1630,Z1630⟩,⟨Z2675,Z6452,Z2675,Z2675⟩⟩,⟨⟨Z577,Z3578,Z7230,Z577⟩,⟨Z1219,Z4710,Z1219,Z1219⟩,⟨(R u101 Z1901 101),Z5583,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2857,Z6737,Z2857,Z2857⟩⟩,⟨⟨Z752,Z3859,Z7406,Z752⟩,⟨(R u91 Z1382 91),(R Z4857 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2275 u106 106) 108),Z5869,(R u108 (R Z2275 u106 106) 108),(R u108 (R Z2275 u106 106) 108)⟩,⟨(R u121 Z2976 121),Z6835,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3274,(R Z6974 u70 70),(R u1 Z100 1)⟩,⟨Z934,Z4242,Z7638,Z934⟩,⟨Z1533,Z5303,Z1533,Z1533⟩,⟨(R u98 Z2583 98),Z6182,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨Z398,Z3415,Z7127,Z398⟩,⟨Z1122,Z4514,Z1122,Z1122⟩,⟨Z1656,Z5415,Z1656,Z1656⟩,⟨Z2693,Z6516,Z2693,Z2693⟩⟩,⟨⟨Z612,Z3620,Z7285,Z612⟩,⟨Z1239,(R Z4761 u8 8),Z1239,Z1239⟩,⟨Z2011,Z5656,Z2011,Z2011⟩,⟨(R u118 Z2886 118),Z6762,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z778,Z3891,Z7442,Z778⟩,⟨(R u27 Z1399 27),(R Z4900 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z5970,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨(R Z3077 u44 44),Z6880,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨Z161,Z3294,(R Z7011 u70 70),Z161⟩,⟨Z1000,Z4306,Z7700,Z1000⟩,⟨Z1549,Z5326,Z1549,Z1549⟩,⟨Z2639,Z6258,Z2639,Z2639⟩⟩,⟨⟨Z459,Z3472,Z7176,Z459⟩,⟨Z1163,Z4578,Z1163,Z1163⟩,⟨(R Z1812 u97 97),Z5443,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u118 Z2783 118),Z6621,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z672,Z3715,Z7319,Z672⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4792 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2080 57),Z5747,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2904,Z6785,Z2904,Z2904⟩⟩,⟨⟨Z808,(R Z4034 u8 8),Z7499,Z808⟩,⟨Z1447,Z5069,Z1447,Z1447⟩,⟨Z2430,(R Z6029 u70 70),Z2430,Z2430⟩,⟨(R u121 Z3142 121),(R Z6902 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u118 (R u110 Z3204 110) 118),(R Z6933 u70 70),(R u65 Z21 65)⟩,⟨(R u1 Z836 1),Z4122,Z7557,(R u1 Z836 1)⟩,⟨Z1499,Z5127,Z1499,Z1499⟩,⟨(R u110 (R u108 Z2472 108) 110),(R Z6066 u70 70),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩⟩,⟨⟨Z193,Z3323,Z7060,Z193⟩,⟨Z1038,Z4402,Z7792,Z1038⟩,⟨(R u91 Z1596 91),Z5351,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2661,Z6393,Z2661,Z2661⟩⟩,⟨⟨(R u27 Z531 27),Z3547,Z7207,(R u27 Z531 27)⟩,⟨Z1195,Z4658,Z1195,Z1195⟩,⟨(R u98 Z1856 98),Z5510,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2831 u39 39),(R Z6722 u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R Z718 u70 70),Z3818,Z7372,(R Z718 u70 70)⟩,⟨Z1355,(R Z4827 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2256 108),Z5843,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2945 121),Z6816,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3262,(R Z6957 u70 70),(R u65 Z63 65)⟩,⟨Z908,Z4194,Z7597,Z908⟩,⟨Z1515,Z5204,Z1515,Z1515⟩,⟨Z2541,Z6118,Z2541,Z2541⟩⟩,⟨⟨Z347,Z3373,Z7107,Z347⟩,⟨Z1095,Z4466,Z1095,Z1095⟩,⟨Z1640,Z5399,Z1640,Z1640⟩,⟨Z2680,Z6463,Z2680,Z2680⟩⟩,⟨⟨(R Z590 u44 44),Z3593,Z7240,(R Z590 u44 44)⟩,⟨(R Z1225 u8 8),Z4726,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5601,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2865,Z6744,Z2865,Z2865⟩⟩,⟨⟨Z758,Z3863,Z7415,Z758⟩,⟨(R u91 Z1387 91),(R Z4866 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z5879 u70 70),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6851,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3278,(R Z6981 u70 70),(R u65 Z115 65)⟩,⟨(R u27 Z945 27),Z4258,Z7659,(R u27 Z945 27)⟩,⟨Z1537,Z5309,Z1537,Z1537⟩,⟨(R u98 Z2587 98),Z6202,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R Z402 u70 70),Z3434,Z7144,(R Z402 u70 70)⟩,⟨(R u118 Z1130 118),Z4530,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),Z5424,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,⟨Z2699,Z6532,Z2699,Z2699⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3649,Z7294,(R (R Z640 u5 5) u45 45)⟩,⟨Z1243,(R Z4769 u8 8),Z1243,Z1243⟩,⟨Z2047,Z5703,Z2047,Z2047⟩,⟨Z2891,Z6766,Z2891,Z2891⟩⟩,⟨⟨Z784,(R Z3986 u8 8),Z7459,Z784⟩,⟨(R u27 Z1403 27),Z4908,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z5984,Z2388,Z2388⟩,⟨(R u108 Z3094 108),(R Z6886 u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨Z165,Z3301,(R Z7027 u70 70),Z165⟩,⟨Z1005,Z4322,Z7707,Z1005⟩,⟨(R u27 Z1558 27),Z5330,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2645,Z6278,Z2645,Z2645⟩⟩,⟨⟨Z471,Z3491,Z7184,Z471⟩,⟨Z1175,(R Z4594 u106 106),Z1175,Z1175⟩,⟨(R Z1817 u97 97),Z5460,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 Z2790 118),Z6674,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z677,Z3750,Z7330,Z677⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4796 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2139 u34 34) u44 44) u46 46),Z5751,(R (R (R Z2139 u34 34) u44 44) u46 46),(R (R (R Z2139 u34 34) u44 44) u46 46)⟩,⟨(R u57 Z2917 57),Z6792,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z813,Z4050,Z7508,Z813⟩,⟨Z1457,Z5077,Z1457,Z1457⟩,⟨Z2434,(R Z6034 u70 70),Z2434,Z2434⟩,⟨(R u121 Z3150 121),(R Z6908 u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3221,(R Z6938 u70 70),(R u65 Z26 65)⟩,⟨(R u65 Z875 65),Z4138,Z7563,(R u65 Z875 65)⟩,⟨Z1503,Z5145,Z1503,Z1503⟩,⟨(R u110 Z2476 110),(R Z6082 u70 70),(R u110 Z2476 110),(R u110 Z2476 110)⟩⟩,⟨⟨(R u38 Z267 38),Z3333,Z7074,(R u38 Z267 38)⟩,⟨Z1042,Z4418,Z7813,Z1042⟩,⟨Z1617,Z5368,Z1617,Z1617⟩,⟨Z2665,Z6417,Z2665,Z2665⟩⟩,⟨⟨(R u91 Z555 91),Z3564,Z7214,(R u91 Z555 91)⟩,⟨Z1199,Z4674,Z1199,Z1199⟩,⟨(R u98 Z1860 98),Z5545,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2841,(R Z6729 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z733,Z3824,Z7390,Z733⟩,⟨(R u27 Z1365 27),(R Z4834 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2266 108),Z5850,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2949 57),Z6821,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3266,(R Z6962 u70 70),(R u98 (R u65 Z70 65) 98)⟩,⟨Z922,Z4210,Z7608,Z922⟩,⟨Z1519,Z5228,Z1519,Z1519⟩,⟨Z2571,Z6138,Z2571,Z2571⟩⟩,⟨⟨Z352,Z3382,Z7114,Z352⟩,⟨Z1100,Z4482,Z1100,Z1100⟩,⟨Z1647,Z5405,Z1647,Z1647⟩,⟨Z2685,Z6486,Z2685,Z2685⟩⟩,⟨⟨(R u108 Z600 108),Z3603,Z7257,(R u108 Z600 108)⟩,⟨Z1231,(R Z4739 u8 8),Z1231,Z1231⟩,⟨(R u101 Z1988 101),Z5612,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2869,Z6749,Z2869,Z2869⟩⟩,⟨⟨Z770,Z3874,Z7425,Z770⟩,⟨(R u91 Z1391 91),(R Z4876 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),(R Z5956 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6858,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3282,(R Z6988 u70 70),(R u65 Z125 65)⟩,⟨(R u91 Z977 91),Z4274,Z7666,(R u91 Z977 91)⟩,⟨Z1541,Z5316,Z1541,Z1541⟩,⟨Z2604,Z6219,Z2604,Z2604⟩⟩,⟨⟨(R u1 Z411 1),Z3443,Z7151,(R u1 Z411 1)⟩,⟨(R Z1142 u70 70),Z4546,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),Z5431,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,⟨(R u118 (R u101 Z2736 101) 118),Z6586,(R u118 (R u101 Z2736 101) 118),(R u118 (R u101 Z2736 101) 118)⟩⟩,⟨⟨Z654,Z3691,Z7299,Z654⟩,⟨Z1247,(R Z4777 u8 8),Z1247,Z1247⟩,⟨Z2057,(R Z5721 u106 106),Z2057,Z2057⟩,⟨Z2895,Z6774,Z2895,Z2895⟩⟩,⟨⟨(R Z798 u8 8),(R Z4002 u8 8),Z7467,(R Z798 u8 8)⟩,⟨(R u91 Z1423 91),Z5008,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6000,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3100,(R Z6890 u70 70),Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z174,Z3308,(R Z7033 u70 70),Z174⟩,⟨Z1012,Z4346,Z7723,Z1012⟩,⟨(R u27 Z1565 27),Z5335,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2649,Z6302,Z2649,Z2649⟩⟩,⟨⟨Z480,Z3510,Z7189,Z480⟩,⟨Z1180,(R Z4610 u106 106),Z1180,Z1180⟩,⟨Z1828,(R Z5476 u106 106),Z1828,Z1828⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6693,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z685,Z3756,Z7335,Z685⟩,⟨Z1307,(R Z4800 u8 8),Z1307,Z1307⟩,⟨(R Z2193 u44 44),Z5774,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2931 121),Z6797,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z818,Z4070,Z7517,Z818⟩,⟨Z1469,Z5089,Z1469,Z1469⟩,⟨Z2445,(R Z6042 u70 70),Z2445,Z2445⟩,⟨(R Z3181 u46 46),(R Z6915 u70 70),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u110 Z3194 110),(R Z6921 u70 70),(R u1 Z6 1)⟩,⟨Z825,Z4094,Z7535,Z825⟩,⟨Z1482,Z5111,Z1482,Z1482⟩,⟨(R u110 Z2464 110),(R Z6052 u70 70),(R u110 Z2464 110),(R u110 Z2464 110)⟩⟩,⟨⟨Z185,Z3314,Z7044,Z185⟩,⟨Z1028,Z4370,Z7732,Z1028⟩,⟨(R u91 Z1580 91),Z5340,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2654,Z6350,Z2654,Z2654⟩⟩,⟨⟨(R Z508 u106 106),Z3522,Z7197,(R Z508 u106 106)⟩,⟨Z1186,Z4630,Z1186,Z1186⟩,⟨(R u98 Z1848 98),Z5502,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2806,(R Z6714 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z703,Z3763,Z7345,Z703⟩,⟨Z1329,(R Z4813 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2203 108),Z5783,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2938 121),Z6805,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z35,Z3245,(R Z6946 u70 70),Z35⟩,⟨Z896,Z4166,Z7577,Z896⟩,⟨Z1508,Z5165,Z1508,Z1508⟩,⟨Z2481,(R Z6094 u70 70),Z2481,Z2481⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3351,Z7086,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4438,Z7848,(R (R Z1067 u5 5) u53 53)⟩,⟨Z1627,(R Z5373 u106 106),Z1627,Z1627⟩,⟨Z2672,Z6446,Z2672,Z2672⟩⟩,⟨⟨Z567,Z3574,Z7223,Z567⟩,⟨Z1208,Z4694,Z1208,Z1208⟩,⟨(R u101 Z1895 101),Z5578,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2854,Z6734,Z2854,Z2854⟩⟩,⟨⟨Z742,Z3835,Z7400,Z742⟩,⟨(R u91 Z1379 91),(R Z4853 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2271 u106 106) 108),Z5859,(R u108 (R Z2271 u106 106) 108),(R u108 (R Z2271 u106 106) 108)⟩,⟨(R u57 Z2956 57),Z6830,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3271,(R Z6970 u70 70),(R u1 Z91 1)⟩,⟨Z931,Z4230,Z7629,Z931⟩,⟨Z1530,Z5251,Z1530,Z1530⟩,⟨(R u118 (R u98 Z2579 98) 118),Z6166,(R u118 (R u98 Z2579 98) 118),(R u118 (R u98 Z2579 98) 118)⟩⟩,⟨⟨Z389,Z3390,Z7123,Z389⟩,⟨Z1109,Z4502,Z1109,Z1109⟩,⟨Z1653,Z5411,Z1653,Z1653⟩,⟨Z2690,Z6502,Z2690,Z2690⟩⟩,⟨⟨(R u108 Z609 108),Z3617,Z7270,(R u108 Z609 108)⟩,⟨Z1236,(R Z4755 u8 8),Z1236,Z1236⟩,⟨(R u101 Z1999 101),Z5646,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2880 u54 54),Z6756,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z775,Z3881,Z7436,Z775⟩,⟨(R u27 Z1396 27),(R Z4888 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2371 110),Z5964,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3063,Z6876,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z139,Z3291,(R Z7005 u70 70),Z139⟩,⟨Z990,Z4294,Z7684,Z990⟩,⟨Z1546,Z5323,Z1546,Z1546⟩,⟨Z2626,Z6246,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z437 65),Z3469,Z7173,(R u65 Z437 65)⟩,⟨Z1156,Z4566,Z1156,Z1156⟩,⟨(R (R Z1788 u33 33) u39 39),Z5439,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u101 Z2746 101),Z6612,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z669,Z3708,Z7312,Z669⟩,⟨Z1252,(R Z4787 u8 8),Z1252,Z1252⟩,⟨(R Z2063 u102 102),Z5736,(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨(R u118 Z2900 118),Z6781,(R u118 Z2900 118),(R u118 Z2900 118)⟩⟩,⟨⟨Z805,(R Z4022 u8 8),Z7492,Z805⟩,⟨(R u91 Z1428 91),Z5062,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,Z6023,Z2427,Z2427⟩,⟨(R u121 Z3136 121),(R Z6899 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u110 Z3200 110),(R Z6930 u70 70),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z829,Z4110,Z7542,Z829⟩,⟨Z1495,Z5123,Z1495,Z1495⟩,⟨(R u108 Z2468 108),(R Z6058 u70 70),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z190,Z3319,Z7052,Z190⟩,⟨Z1034,Z4390,Z7775,Z1034⟩,⟨(R u91 Z1590 91),Z5347,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,Z6372,Z2658,Z2658⟩⟩,⟨⟨Z512,Z3539,Z7203,Z512⟩,⟨Z1190,Z4646,Z1190,Z1190⟩,⟨(R u108 Z1852 108),Z5506,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z6718 u70 70),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R u110 Z710 110),Z3792,Z7352,(R u110 Z710 110)⟩,⟨Z1350,(R Z4823 u8 8),Z1350,Z1350⟩,⟨Z2222,Z5819,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z6810,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3258,(R Z6951 u70 70),(R u1 Z40 1)⟩,⟨Z905,Z4182,Z7584,Z905⟩,⟨Z1512,Z5177,Z1512,Z1512⟩,⟨(R u121 Z2525 121),Z6102,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z334,Z3357,Z7099,Z334⟩,⟨Z1092,Z4454,Z1092,Z1092⟩,⟨Z1631,Z5379,Z1631,Z1631⟩,⟨Z2676,Z6458,Z2676,Z2676⟩⟩,⟨⟨Z579,Z3579,Z7233,Z579⟩,⟨(R Z1222 u8 8),Z4714,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1902 101),Z5587,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,Z6739,Z2858,Z2858⟩⟩,⟨⟨Z754,Z3860,Z7407,Z754⟩,⟨(R u91 Z1383 91),(R Z4858 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5870,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u121 Z2977 121),Z6837,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3275,(R Z6977 u70 70),(R u1 Z101 1)⟩,⟨Z935,Z4246,Z7642,Z935⟩,⟨Z1534,Z5306,Z1534,Z1534⟩,⟨(R u118 (R u98 Z2584 98) 118),Z6186,(R u118 (R u98 Z2584 98) 118),(R u118 (R u98 Z2584 98) 118)⟩⟩,⟨⟨Z399,Z3417,Z7137,Z399⟩,⟨Z1123,(R Z4518 u106 106),Z1123,Z1123⟩,⟨Z1657,Z5418,Z1657,Z1657⟩,⟨Z2695,Z6518,Z2695,Z2695⟩⟩,⟨⟨Z618,Z3642,Z7286,Z618⟩,⟨Z1240,(R Z4764 u8 8),Z1240,Z1240⟩,⟨Z2028,Z5659,Z2028,Z2028⟩,⟨(R u118 Z2887 118),Z6763,(R u118 Z2887 118),(R u118 Z2887 118)⟩⟩,⟨⟨Z780,(R Z3974 u8 8),Z7443,Z780⟩,⟨(R u27 Z1400 27),(R Z4901 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R (R Z2380 u102 102) u106 106) 110),Z5972,(R u110 (R (R Z2380 u102 102) u106 106) 110),(R u110 (R (R Z2380 u102 102) u106 106) 110)⟩,⟨(R u108 Z3090 108),Z6883,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3298,(R Z7012 u70 70),(R Z162 u8 8)⟩,⟨Z1001,Z4310,Z7701,Z1001⟩,⟨Z1551,Z5327,Z1551,Z1551⟩,⟨Z2641,Z6262,Z2641,Z2641⟩⟩,⟨⟨Z462,Z3475,Z7177,Z462⟩,⟨Z1164,Z4582,Z1164,Z1164⟩,⟨(R Z1813 u97 97),Z5450,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u118 Z2784 118),Z6622,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z673,Z3716,Z7321,Z673⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4793 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2102 121),Z5748,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2905,Z6788,Z2905,Z2905⟩⟩,⟨⟨Z809,(R Z4038 u8 8),Z7500,Z809⟩,⟨Z1449,Z5071,Z1449,Z1449⟩,⟨Z2431,(R Z6030 u70 70),Z2431,Z2431⟩,⟨(R u121 Z3143 121),(R Z6903 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R Z6934 u70 70),(R u65 Z22 65)⟩,⟨(R u65 Z862 65),Z4126,Z7559,(R u65 Z862 65)⟩,⟨Z1500,Z5134,Z1500,Z1500⟩,⟨(R u110 (R u108 Z2473 108) 110),(R Z6068 u70 70),(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3326,Z7067,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1039,Z4406,Z7808,Z1039⟩,⟨(R u91 Z1597 91),Z5352,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2662,Z6394,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z541 91),Z3548,Z7210,(R u91 Z541 91)⟩,⟨Z1196,Z4662,Z1196,Z1196⟩,⟨(R u98 Z1857 98),Z5517,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z6723 u70 70),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z724,Z3820,Z7373,Z724⟩,⟨Z1356,(R Z4828 u8 8),Z1356,Z1356⟩,⟨(R u108 Z2257 108),Z5847,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2946,Z6817,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3263,(R Z6958 u70 70),(R u65 Z64 65)⟩,⟨Z909,Z4198,Z7600,Z909⟩,⟨Z1516,Z5207,Z1516,Z1516⟩,⟨Z2556,Z6122,Z2556,Z2556⟩⟩,⟨⟨Z348,Z3375,Z7109,Z348⟩,⟨Z1096,Z4470,Z1096,Z1096⟩,⟨Z1642,Z5402,Z1642,Z1642⟩,⟨Z2681,Z6464,Z2681,Z2681⟩⟩,⟨⟨(R Z591 u44 44),Z3595,Z7243,(R Z591 u44 44)⟩,⟨(R Z1227 u8 8),Z4730,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1985 101),Z5603,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2866,Z6746,Z2866,Z2866⟩⟩,⟨⟨Z759,Z3866,Z7418,Z759⟩,⟨(R u91 Z1388 91),(R Z4867 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R Z5953 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6852,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3279,(R Z6983 u70 70),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),Z4262,Z7662,(R u27 Z954 27)⟩,⟨Z1538,Z5313,Z1538,Z1538⟩,⟨Z2594,Z6204,Z2594,Z2594⟩⟩,⟨⟨(R Z403 u70 70),Z3436,Z7147,(R Z403 u70 70)⟩,⟨(R u118 Z1134 118),Z4534,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),Z5426,(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,⟨(R u118 (R u101 Z2729 101) 118),Z6570,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3651,Z7295,(R (R Z642 u5 5) u45 45)⟩,⟨Z1244,(R Z4770 u8 8),Z1244,Z1244⟩,⟨Z2054,Z5704,Z2054,Z2054⟩,⟨Z2892,Z6767,Z2892,Z2892⟩⟩,⟨⟨Z787,(R Z3990 u8 8),Z7463,Z787⟩,⟨(R u27 Z1404 27),Z4938,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z5993,Z2389,Z2389⟩,⟨(R u108 Z3095 108),(R Z6887 u70 70),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3303,(R Z7029 u70 70),(R Z166 u8 8)⟩,⟨Z1006,Z4326,Z7708,Z1006⟩,⟨(R u27 Z1559 27),(R Z5331 u106 106),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,Z6285,Z2646,Z2646⟩⟩,⟨⟨Z472,Z3493,Z7186,Z472⟩,⟨Z1176,(R Z4598 u106 106),Z1176,Z1176⟩,⟨Z1818,Z5461,Z1818,Z1818⟩,⟨(R u118 Z2792 118),Z6681,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z679,Z3752,Z7331,Z679⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4797 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5752,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2927 57),Z6793,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z814,Z4054,Z7511,Z814⟩,⟨Z1461,Z5078,Z1461,Z1461⟩,⟨Z2435,(R Z6035 u70 70),Z2435,Z2435⟩,⟨Z3155,(R Z6909 u70 70),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3232,(R Z6941 u70 70),(R u65 Z28 65)⟩,⟨Z883,Z4142,Z7566,Z883⟩,⟨Z1504,Z5146,Z1504,Z1504⟩,⟨(R u110 Z2477 110),(R Z6084 u70 70),(R u110 Z2477 110),(R u110 Z2477 110)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3335,Z7078,(R (R Z268 u5 5) u8 8)⟩,⟨Z1044,Z4422,Z7814,Z1044⟩,⟨Z1620,Z5369,Z1620,Z1620⟩,⟨Z2666,Z6418,Z2666,Z2666⟩⟩,⟨⟨(R u91 Z557 91),Z3566,Z7216,(R u91 Z557 91)⟩,⟨Z1200,Z4678,Z1200,Z1200⟩,⟨(R u108 Z1861 108),Z5546,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2847,(R Z6730 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z735,Z3825,Z7393,Z735⟩,⟨(R u27 Z1369 27),(R Z4838 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2267 108),Z5851,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2950 57),Z6824,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3267,(R Z6963 u70 70),(R u98 (R u65 Z71 65) 98)⟩,⟨Z924,Z4214,Z7610,Z924⟩,⟨Z1521,Z5230,Z1521,Z1521⟩,⟨(R u118 (R u98 Z2573 98) 118),Z6140,(R u118 (R u98 Z2573 98) 118),(R u118 (R u98 Z2573 98) 118)⟩⟩,⟨⟨Z384,Z3384,Z7116,Z384⟩,⟨Z1101,Z4486,Z1101,Z1101⟩,⟨Z1648,Z5406,Z1648,Z1648⟩,⟨Z2686,Z6489,Z2686,Z2686⟩⟩,⟨⟨(R u108 Z604 108),Z3613,Z7260,(R u108 Z604 108)⟩,⟨Z1232,(R Z4747 u8 8),Z1232,Z1232⟩,⟨(R u101 Z1995 101),Z5634,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2876,Z6750,Z2876,Z2876⟩⟩,⟨⟨Z771,Z3875,Z7426,Z771⟩,⟨(R u91 Z1392 91),(R Z4882 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),Z5958,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6859,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3283,(R Z6990 u70 70),(R u65 Z126 65)⟩,⟨(R u91 Z980 91),(R Z4278 u106 106),Z7678,(R u91 Z980 91)⟩,⟨Z1542,Z5317,Z1542,Z1542⟩,⟨Z2613,Z6225,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z417 1),Z3445,Z7166,(R u1 Z417 1)⟩,⟨Z1148,Z4550,Z1148,Z1148⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨(R u101 Z2738 101),Z6594,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z660,Z3692,Z7302,Z660⟩,⟨Z1248,(R Z4783 u8 8),Z1248,Z1248⟩,⟨(R Z2058 u102 102),Z5728,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u118 Z2896 118),Z6775,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4006 u8 8),Z7479,(R Z799 u8 8)⟩,⟨(R u91 Z1424 91),Z5038,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6014,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3105,(R Z6892 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z178,Z3309,(R Z7036 u70 70),Z178⟩,⟨Z1014,Z4354,Z7725,Z1014⟩,⟨(R u27 Z1566 27),Z5336,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2650,Z6318,Z2650,Z2650⟩⟩,⟨⟨Z484,Z3512,Z7190,Z484⟩,⟨Z1181,(R Z4614 u106 106),Z1181,Z1181⟩,⟨Z1837,Z5490,Z1837,Z1837⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6694,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z688,Z3757,Z7338,Z688⟩,⟨Z1318,(R Z4802 u8 8),Z1318,Z1318⟩,⟨(R Z2194 u44 44),Z5775,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2932 121),Z6798,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z819,Z4074,Z7518,Z819⟩,⟨Z1470,Z5090,Z1470,Z1470⟩,⟨Z2455,(R Z6044 u70 70),Z2455,Z2455⟩,⟨(R (R Z3183 u46 46) u54 54),(R Z6916 u70 70),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u118 Z3195 118),(R Z6923 u70 70),(R u1 Z9 1)⟩,⟨Z826,Z4098,Z7537,Z826⟩,⟨Z1487,Z5115,Z1487,Z1487⟩,⟨(R u110 Z2465 110),(R Z6054 u70 70),(R u110 Z2465 110),(R u110 Z2465 110)⟩⟩,⟨⟨Z186,Z3315,Z7045,Z186⟩,⟨Z1031,Z4374,Z7771,Z1031⟩,⟨(R u91 Z1584 91),Z5341,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2655,Z6354,Z2655,Z2655⟩⟩,⟨⟨(R Z509 u106 106),Z3524,Z7198,(R Z509 u106 106)⟩,⟨Z1187,Z4634,Z1187,Z1187⟩,⟨(R u108 Z1849 108),Z5503,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2811,(R Z6715 u70 70),Z2811,Z2811⟩⟩,⟨⟨(R u110 Z704 110),Z3764,Z7348,(R u110 Z704 110)⟩,⟨Z1330,(R Z4815 u8 8),Z1330,Z1330⟩,⟨(R u108 Z2205 108),Z5785,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2939 121),Z6806,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3246,(R Z6947 u70 70),(R u1 Z36 1)⟩,⟨Z898,Z4170,Z7579,Z898⟩,⟨Z1509,Z5171,Z1509,Z1509⟩,⟨Z2488,(R Z6096 u70 70),Z2488,Z2488⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3352,Z7087,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1070,Z4442,Z1070,Z1070⟩,⟨Z1628,Z5376,Z1628,Z1628⟩,⟨Z2673,Z6447,Z2673,Z2673⟩⟩,⟨⟨Z570,Z3575,Z7226,Z570⟩,⟨Z1212,Z4698,Z1212,Z1212⟩,⟨(R u101 Z1896 101),Z5580,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2855,Z6735,Z2855,Z2855⟩⟩,⟨⟨Z744,Z3854,Z7402,Z744⟩,⟨(R u91 Z1380 91),(R Z4855 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2272 u106 106) 108),Z5863,(R u108 (R Z2272 u106 106) 108),(R u108 (R Z2272 u106 106) 108)⟩,⟨(R u121 Z2973 121),Z6831,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3272,(R Z6971 u70 70),(R u1 Z92 1)⟩,⟨Z932,Z4234,Z7632,Z932⟩,⟨Z1531,Z5294,Z1531,Z1531⟩,⟨(R u118 Z2580 118),Z6167,(R u118 Z2580 118),(R u118 Z2580 118)⟩⟩,⟨⟨Z396,Z3403,Z7124,Z396⟩,⟨Z1112,Z4506,Z1112,Z1112⟩,⟨Z1654,Z5412,Z1654,Z1654⟩,⟨Z2691,Z6504,Z2691,Z2691⟩⟩,⟨⟨(R u108 Z610 108),Z3618,Z7271,(R u108 Z610 108)⟩,⟨Z1237,(R Z4756 u8 8),Z1237,Z1237⟩,⟨(R u101 Z2000 101),Z5648,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2881 u54 54),Z6759,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z776,Z3885,Z7439,Z776⟩,⟨(R u27 Z1397 27),(R Z4898 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 (R (R Z2376 u102 102) u106 106) 110),Z5966,(R u110 (R (R Z2376 u102 102) u106 106) 110),(R u110 (R (R Z2376 u102 102) u106 106) 110)⟩,⟨(R Z3075 u44 44),Z6877,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨Z141,Z3292,(R Z7007 u70 70),Z141⟩,⟨Z995,Z4298,Z7687,Z995⟩,⟨Z1547,Z5324,Z1547,Z1547⟩,⟨Z2627,Z6250,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z441 65),Z3470,Z7174,(R u65 Z441 65)⟩,⟨Z1158,Z4570,Z1158,Z1158⟩,⟨(R (R Z1791 u33 33) u39 39),Z5441,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u118 Z2780 118),Z6614,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z670,Z3710,Z7316,Z670⟩,⟨Z1253,(R Z4788 u8 8),Z1253,Z1253⟩,⟨Z2064,Z5737,Z2064,Z2064⟩,⟨(R u118 Z2901 118),Z6782,(R u118 Z2901 118),(R u118 Z2901 118)⟩⟩,⟨⟨Z806,(R Z4026 u8 8),Z7493,Z806⟩,⟨(R u91 Z1429 91),Z5065,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2428,Z6024,Z2428,Z2428⟩,⟨(R u121 Z3137 121),(R Z6900 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u118 (R u110 Z3201 110) 118),(R Z6931 u70 70),(R u65 Z19 65)⟩,⟨Z830,Z4114,Z7544,Z830⟩,⟨Z1496,Z5124,Z1496,Z1496⟩,⟨Z2469,(R Z6059 u70 70),Z2469,Z2469⟩⟩,⟨⟨Z191,Z3320,Z7053,Z191⟩,⟨Z1036,Z4394,Z7789,Z1036⟩,⟨(R u91 Z1591 91),Z5348,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2659,Z6386,Z2659,Z2659⟩⟩,⟨⟨(R u27 Z518 27),Z3545,Z7204,(R u27 Z518 27)⟩,⟨Z1193,Z4650,Z1193,Z1193⟩,⟨(R u108 Z1853 108),Z5507,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6719 u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u110 Z713 110),Z3794,Z7362,(R u110 Z713 110)⟩,⟨Z1352,(R Z4825 u8 8),Z1352,Z1352⟩,⟨(R u108 Z2254 108),Z5834,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2943 121),Z6813,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3259,(R Z6954 u70 70),(R u1 Z41 1)⟩,⟨Z906,Z4186,Z7586,Z906⟩,⟨Z1513,Z5187,Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z6106,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z335,Z3359,Z7103,Z335⟩,⟨Z1093,Z4458,Z1093,Z1093⟩,⟨Z1634,(R Z5389 u106 106),Z1634,Z1634⟩,⟨Z2677,Z6461,Z2677,Z2677⟩⟩,⟨⟨(R Z588 u44 44),Z3589,Z7237,(R Z588 u44 44)⟩,⟨Z1223,Z4718,Z1223,Z1223⟩,⟨(R u101 Z1903 101),Z5591,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2859,Z6740,Z2859,Z2859⟩⟩,⟨⟨Z755,Z3861,Z7409,Z755⟩,⟨(R u91 Z1384 91),(R Z4864 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5871,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 Z2979 121),Z6838,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3276,(R Z6978 u70 70),(R u1 Z103 1)⟩,⟨Z936,Z4250,Z7652,Z936⟩,⟨Z1535,Z5307,Z1535,Z1535⟩,⟨(R u118 Z2585 118),Z6187,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R Z400 u70 70),Z3432,Z7141,(R Z400 u70 70)⟩,⟨(R u118 Z1125 118),Z4522,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1658,Z5420,Z1658,Z1658⟩,⟨Z2696,Z6525,Z2696,Z2696⟩⟩,⟨⟨Z621,Z3644,Z7288,Z621⟩,⟨Z1241,(R Z4767 u8 8),Z1241,Z1241⟩,⟨(R (R Z2036 u8 8) u39 39),Z5689,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u118 Z2888 118),Z6764,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z781,(R Z3978 u8 8),Z7453,Z781⟩,⟨(R u27 Z1401 27),(R Z4902 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R (R Z2381 u102 102) u106 106) 110),Z5974,(R u110 (R (R Z2381 u102 102) u106 106) 110),(R u110 (R (R Z2381 u102 102) u106 106) 110)⟩,⟨(R u108 Z3092 108),(R Z6884 u70 70),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3299,(R Z7014 u70 70),(R Z163 u8 8)⟩,⟨Z1002,Z4314,Z7703,Z1002⟩,⟨Z1553,Z5328,Z1553,Z1553⟩,⟨Z2642,Z6264,Z2642,Z2642⟩⟩,⟨⟨Z465,Z3488,Z7180,Z465⟩,⟨Z1169,Z4586,Z1169,Z1169⟩,⟨(R Z1814 u97 97),Z5452,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u118 Z2786 118),Z6624,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z674,Z3718,Z7324,Z674⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4794 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2112 u97 97) u106 106),Z5749,(R (R Z2112 u97 97) u106 106),(R (R Z2112 u97 97) u106 106)⟩,⟨Z2910,Z6789,Z2910,Z2910⟩⟩,⟨⟨Z811,(R Z4042 u8 8),Z7504,Z811⟩,⟨Z1450,Z5072,Z1450,Z1450⟩,⟨Z2432,(R Z6031 u70 70),Z2432,Z2432⟩,⟨(R u121 Z3144 121),(R Z6905 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3214,(R Z6935 u70 70),(R u65 Z24 65)⟩,⟨(R u65 Z866 65),Z4130,Z7560,(R u65 Z866 65)⟩,⟨Z1501,Z5142,Z1501,Z1501⟩,⟨(R u110 (R u108 Z2474 108) 110),(R Z6070 u70 70),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3327,Z7068,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1040,Z4410,Z7810,Z1040⟩,⟨(R u91 Z1598 91),Z5361,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2663,Z6402,Z2663,Z2663⟩⟩,⟨⟨(R u91 Z544 91),Z3550,Z7211,(R u91 Z544 91)⟩,⟨Z1197,Z4666,Z1197,Z1197⟩,⟨(R u108 (R u98 Z1858 98) 108),Z5528,(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨Z2837,(R Z6726 u70 70),Z2837,Z2837⟩⟩,⟨⟨Z726,Z3822,Z7375,Z726⟩,⟨Z1357,(R Z4831 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2258 108),Z5848,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2947 57),Z6818,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3264,(R Z6959 u70 70),(R u98 (R u65 Z65 65) 98)⟩,⟨Z913,Z4202,Z7604,Z913⟩,⟨Z1517,Z5209,Z1517,Z1517⟩,⟨(R u118 Z2568 118),Z6126,(R u118 Z2568 118),(R u118 Z2568 118)⟩⟩,⟨⟨Z349,Z3376,Z7110,Z349⟩,⟨Z1097,Z4474,Z1097,Z1097⟩,⟨Z1643,Z5403,Z1643,Z1643⟩,⟨Z2683,Z6474,Z2683,Z2683⟩⟩,⟨⟨(R u108 Z595 108),Z3598,Z7244,(R u108 Z595 108)⟩,⟨Z1229,(R Z4737 u8 8),Z1229,Z1229⟩,⟨(R u101 Z1986 101),Z5604,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2867,Z6747,Z2867,Z2867⟩⟩,⟨⟨Z760,Z3868,Z7419,Z760⟩,⟨(R u91 Z1389 91),(R (R Z4871 u8 8) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R Z5954 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6854,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3280,(R Z6984 u70 70),(R u65 Z117 65)⟩,⟨(R u91 Z967 91),Z4266,Z7663,(R u91 Z967 91)⟩,⟨Z1539,Z5314,Z1539,Z1539⟩,⟨Z2597,Z6214,Z2597,Z2597⟩⟩,⟨⟨(R Z405 u70 70),Z3437,Z7148,(R Z405 u70 70)⟩,⟨(R u118 Z1136 118),Z4538,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5427,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u118 (R u101 Z2732 101) 118),Z6572,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3689,Z7296,(R (R Z643 u5 5) u45 45)⟩,⟨Z1245,(R Z4772 u8 8),Z1245,Z1245⟩,⟨Z2055,Z5710,Z2055,Z2055⟩,⟨Z2893,Z6768,Z2893,Z2893⟩⟩,⟨⟨Z789,(R Z3994 u8 8),Z7464,Z789⟩,⟨(R u91 Z1421 91),Z4951,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z5995,Z2392,Z2392⟩,⟨Z3096,(R Z6888 u70 70),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3305,(R Z7030 u70 70),(R Z167 u8 8)⟩,⟨Z1008,(R Z4334 u106 106),Z7710,Z1008⟩,⟨(R u27 Z1560 27),Z5333,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2647,Z6286,Z2647,Z2647⟩⟩,⟨⟨Z475,Z3495,Z7187,Z475⟩,⟨Z1177,(R Z4602 u106 106),Z1177,Z1177⟩,⟨Z1824,Z5462,Z1824,Z1824⟩,⟨(R u118 Z2794 118),Z6682,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z682,Z3754,Z7332,Z682⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4798 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2143 u34 34) u44 44) u46 46),Z5770,(R (R (R Z2143 u34 34) u44 44) u46 46),(R (R (R Z2143 u34 34) u44 44) u46 46)⟩,⟨(R u57 Z2929 57),Z6794,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z815,Z4058,Z7513,Z815⟩,⟨Z1467,Z5081,Z1467,Z1467⟩,⟨Z2443,(R Z6038 u70 70),Z2443,Z2443⟩,⟨Z3158,(R Z6912 u70 70),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3234,(R Z6942 u70 70),(R u65 Z29 65)⟩,⟨Z884,Z4146,Z7569,Z884⟩,⟨Z1505,Z5147,Z1505,Z1505⟩,⟨(R u108 Z2478 108),(R Z6086 u70 70),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z300,Z3337,Z7080,Z300⟩,⟨(R Z1063 u5 5),Z4426,Z7817,(R Z1063 u5 5)⟩,⟨Z1621,Z5370,Z1621,Z1621⟩,⟨Z2667,Z6434,Z2667,Z2667⟩⟩,⟨⟨Z560,Z3569,Z7218,Z560⟩,⟨Z1201,Z4682,Z1201,Z1201⟩,⟨(R u108 Z1862 108),Z5548,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2850,Z6731,Z2850,Z2850⟩⟩,⟨⟨Z737,Z3829,Z7397,Z737⟩,⟨(R u27 Z1372 27),(R Z4845 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z5853,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2951 57),Z6825,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨Z88,Z3268,(R Z6966 u70 70),Z88⟩,⟨Z925,(R Z4218 u106 106),Z7611,Z925⟩,⟨Z1526,Z5231,Z1526,Z1526⟩,⟨(R u118 Z2574 118),Z6150,(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨Z386,Z3385,Z7117,Z386⟩,⟨Z1103,Z4490,Z1103,Z1103⟩,⟨Z1649,Z5408,Z1649,Z1649⟩,⟨Z2687,Z6490,Z2687,Z2687⟩⟩,⟨⟨Z605,Z3614,Z7263,Z605⟩,⟨Z1233,(R Z4751 u8 8),Z1233,Z1233⟩,⟨(R u101 Z1996 101),Z5636,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2877,Z6752,Z2877,Z2877⟩⟩,⟨⟨Z772,Z3876,Z7432,Z772⟩,⟨(R u91 Z1393 91),(R Z4884 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2358 110),Z5960,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6861,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3284,(R Z6991 u70 70),(R u65 Z127 65)⟩,⟨(R u91 Z982 91),Z4282,Z7680,(R u91 Z982 91)⟩,⟨Z1543,Z5320,Z1543,Z1543⟩,⟨Z2616,Z6226,Z2616,Z2616⟩⟩,⟨⟨(R u1 Z424 1),Z3446,Z7168,(R u1 Z424 1)⟩,⟨Z1149,(R Z4554 u106 106),Z1149,Z1149⟩,⟨Z1773,Z5433,Z1773,Z1773⟩,⟨(R u101 Z2740 101),Z6596,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z665,Z3694,Z7303,Z665⟩,⟨Z1249,(R Z4784 u8 8),Z1249,Z1249⟩,⟨(R Z2059 u102 102),Z5732,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R u118 Z2897 118),Z6778,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4010 u8 8),Z7482,(R Z801 u8 8)⟩,⟨(R u91 Z1425 91),Z5053,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2408 u39 39) u45 45),Z6016,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨(R u57 Z3106 57),(R Z6893 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z179,Z3310,Z7037,Z179⟩,⟨Z1015,Z4358,Z7726,Z1015⟩,⟨(R u27 Z1570 27),Z5337,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2651,Z6320,Z2651,Z2651⟩⟩,⟨⟨Z497,Z3517,Z7191,Z497⟩,⟨Z1182,(R Z4618 u106 106),Z1182,Z1182⟩,⟨(R u98 Z1845 98),Z5491,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6696,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z698,Z3758,Z7339,Z698⟩,⟨Z1321,(R Z4803 u8 8),Z1321,Z1321⟩,⟨(R u108 Z2197 108),Z5776,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2933 121),Z6801,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z820,Z4078,Z7520,Z820⟩,⟨Z1473,Z5091,Z1473,Z1473⟩,⟨(R Z2460 u44 44),(R Z6046 u70 70),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R (R Z3184 u46 46) u54 54),(R Z6917 u70 70),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38507 ok38507)
