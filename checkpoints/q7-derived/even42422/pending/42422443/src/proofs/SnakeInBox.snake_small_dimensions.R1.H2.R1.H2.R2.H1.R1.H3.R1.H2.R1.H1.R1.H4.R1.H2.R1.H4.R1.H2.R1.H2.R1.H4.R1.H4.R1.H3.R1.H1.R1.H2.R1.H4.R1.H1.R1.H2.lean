import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s39680 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980549845) (lf 114362498310214) (lf 155653)) (node (lf 10625612834976808796184) (lf 3408249) (lf 6936741473815424745508) (lf 10625612834976808796184)) (node (lf 9002857885867424759956) (lf 98965710766132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 9371954888128416448552) (lf 15101255833) (lf 15101255833))) (node (node (lf 1171595) (lf 141304358756543) (lf 8560027915313891016712) (lf 1171595)) (node (lf 6641602578041397330052) (lf 1026906486276390940) (lf 1062977067220271152) (lf 6641602578041397330052)) (node (lf 9224218816401005428890) (lf 8412471985918548705304) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772442787) (lf 1144009971320029230) (lf 15772442787) (lf 15772442787))) (node (node (lf 117110136316053) (lf 3547567) (lf 15838855182) (lf 117110136316053)) (node (lf 129205167038635) (lf 963869285632622644) (lf 129205167038635) (lf 129205167038635)) (node (lf 12953575611) (lf 774704902646890524) (lf 12953575611) (lf 12953575611)) (node (lf 136904835916005) (lf 1080989262411497544) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 8043618171440365453450) (lf 3506485) (lf 90170288537626) (lf 8043618171440365453450)) (node (lf 26941189365801) (lf 1144046256076603504) (lf 26941189365801) (lf 26941189365801)) (node (lf 180324806475784) (lf 8264898036627138740254) (lf 180324806475784) (lf 180324806475784)) (node (lf 132507192107241) (lf 1112485874916261908) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 729663413244969092) (lf 13872528070710259515448) (lf 140754065948800) (lf 729663413244969092)) (node (lf 106113677893785) (lf 83572548526104) (lf 999913477492162596) (lf 106113677893785)) (node (lf 1564839) (lf 123154966773832) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 8486285994806401679404) (lf 16846119067) (lf 16846119067))) (node (node (lf 7600842263877932630150) (lf 70927023808577) (lf 8560136001704948105224) (lf 7600842263877932630150)) (node (lf 11745419399) (lf 1026907585788018718) (lf 122059079008326) (lf 11745419399)) (node (lf 35738221912093) (lf 8264952076524132401176) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241445) (lf 9298023803242437673012) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268893319) (lf 3293455) (lf 8191075026037589147668) (lf 10268893319)) (node (lf 4094009381) (lf 1135009370007896122) (lf 4094009381) (lf 4094009381)) (node (lf 70922862567457) (lf 8264952078723155656732) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906726115) (lf 9298240000213807661152) (lf 15906726115) (lf 15906726115))) (node (node (lf 846764701413228692) (lf 3440961) (lf 13959905306) (lf 846764701413228692)) (node (lf 106114751783085) (lf 963856091828633628) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893165199) (lf 9150449838557864919070) (lf 13893165199) (lf 13893165199)) (node (lf 141303419314385) (lf 1112492472791433248) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4764803079) (lf 16980598971) (lf 1112519965414375528) (lf 4764803079)) (node (lf 2885984291) (lf 136349106659448) (lf 9445525692740786323498) (lf 2885984291)) (node (lf 8120639529) (lf 1080990364070707302) (lf 8120639529) (lf 8120639529)) (node (lf 122610245099679) (lf 9298023798844391161900) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 936845490254913678) (lf 141304359002337) (lf 9445777875628221857800) (lf 936845490254913678)) (node (lf 89464347826477860678582280) (lf 1035920282600914984) (lf 1153043564357222494) (lf 89464347826477860678582280)) (node (lf 103916399665309) (lf 9150611964845915668504) (lf 103916399665309) (lf 103916399665309)) (node (lf 131407143526599) (lf 9150593969139103825978) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 88520954929301) (lf 3408159) (lf 8560054943508725055508) (lf 88520954929301)) (node (lf 26941189349391) (lf 131950724382792) (lf 26941189349391) (lf 26941189349391)) (node (lf 141300197728441) (lf 8486367050803601473564) (lf 141300197728441) (lf 141300197728441)) (node (lf 1135039063399416036) (lf 891787497708085256) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86441664369572614550765582) (lf 3408215) (lf 8191120068630932701216) (lf 86441664369572614550765582)) (node (lf 132504104607913) (lf 1134993977180651550) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916691) (lf 8264916056523206393896) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 806241101328810020) (lf 811059) (lf 811059)))) (node (node (node (lf 40134926082057) (lf 141304224653501) (lf 81372987424776) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 1035911486507892760) (lf 8191201142220318539824) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665770) (lf 8855139800492854706200) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821471) (lf 9371954890327439704108) (lf 17248821471) (lf 17248821471))) (node (node (lf 29139004497941) (lf 9482770506747171700960) (lf 9445498655749859262478) (lf 29139004497941)) (node (lf 6789194545579406164104) (lf 1144008872681259052) (lf 140753461313646) (lf 6789194545579406164104)) (node (lf 9298023808194401697964) (lf 6420223628153316507676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129454243881) (lf 9298185939426093072448) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10404224882845128286226) (lf 3522857) (lf 1071971070456479764) (lf 10404224882845128286226)) (node (lf 131404458762415) (lf 1035951068926492768) (lf 131404458762415) (lf 131404458762415)) (node (lf 1736836) (lf 8855446047466539712540) (lf 1736836) (lf 1736836)) (node (lf 132507192058031) (lf 806241099852414990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8191075032088930599054) (lf 3408231) (lf 999913477223727136) (lf 8191075032088930599054)) (node (lf 1466531) (lf 864785696119324716) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 9297996775047603634216) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1071955129014272042) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 286739) (lf 16443416757) (lf 1044943977214443590) (lf 286739)) (node (lf 10625756967207516209176) (lf 3506553) (lf 936845490522554404) (lf 10625756967207516209176)) (node (lf 466967) (lf 963872584503050298) (lf 466967) (lf 466967)) (node (lf 16711852185) (lf 9371972902526925963304) (lf 16711852185) (lf 16711852185))) (node (node (lf 1171471) (lf 9445881521099734106334) (lf 936842190108573704) (lf 1171471)) (node (lf 8412526040113556504708) (lf 1134992877333479452) (lf 9445804919216218685488) (lf 8412526040113556504708)) (node (lf 35738222026797) (lf 9297915701458217795608) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604255219359170596) (lf 8855473078959908634670) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 117110136283269) (lf 3227913) (lf 9445804900524521013262) (lf 117110136283269)) (node (lf 8633913991695816810634) (lf 1080962875944468532) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12819325103) (lf 9150359765465805717532) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915945) (lf 1117019159478976584) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214830107) (lf 3424567) (lf 936842191316533274) (lf 2214830107)) (node (lf 62125695688745) (lf 702645114417414168) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925327) (lf 8264916051025648255006) (lf 1925327) (lf 1925327)) (node (lf 141303419363561) (lf 16577101844) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2483101701) (lf 17249018089) (lf 16577790056) (lf 2483101701)) (node (lf 123708011454621) (lf 94567664803884) (lf 122056797306916) (lf 123708011454621)) (node (lf 2023591) (lf 138548129792072) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 6862999537914772619308) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 97316511015049) (lf 70926889590897) (lf 8560181037701221892104) (lf 97316511015049)) (node (lf 1384489) (lf 1134993976845107230) (lf 140750776959046) (lf 1384489)) (node (lf 68723570810925) (lf 9150449835259330035736) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547813) (lf 9298167918430513791028) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671546503) (lf 3277077) (lf 6936714443421567451156) (lf 10671546503)) (node (lf 103915460059301) (lf 963875882702389312) (lf 103915460059301) (lf 103915460059301)) (node (lf 96718788228421268288241696) (lf 9297969746852769595420) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846282987) (lf 9372081019704308629600) (lf 16846282987) (lf 16846282987))) (node (node (lf 103364831715476) (lf 3162439) (lf 130852219371546) (lf 103364831715476)) (node (lf 97318524493969) (lf 1080949682140479516) (lf 97318524493969) (lf 97318524493969)) (node (lf 8781650092566125265038) (lf 1144001175227007006) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 12013797408) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 9597689991) (lf 16846250171) (lf 135805659873390) (lf 9597689991)) (node (lf 11476983971) (lf 711652313336627224) (lf 9445624771932588654634) (lf 11476983971)) (node (lf 12416622745) (lf 1144046256412147824) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 1026915279751938092) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1812111379) (lf 141304358904033) (lf 81373390077966) (lf 1812111379)) (node (lf 128104447402149) (lf 1144006673658003496) (lf 130857723101294) (lf 128104447402149)) (node (lf 139100906021021) (lf 9372062965723380514840) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266394310) (lf 9372026955618059157562) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268893321) (lf 3178785) (lf 8560081965106489327636) (lf 10268893321)) (node (lf 61026049810447) (lf 1008922874092453972) (lf 61026049810447) (lf 61026049810447)) (node (lf 106115288670369) (lf 9371810766343270563868) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135039063399366828) (lf 16577003528) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 122606352326811) (lf 3211615) (lf 7305703374689027883040) (lf 122606352326811)) (node (lf 8855301943827497320616) (lf 837761899331797032) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 981902380739747986) (lf 9150359772062875484200) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007267) (lf 16577232932) (lf 2007267) (lf 2007267)))) (node (node (node (lf 84122371432583) (lf 1153060609606975676) (lf 6272586614173472079880) (lf 84122371432583)) (node (lf 125905424130211) (lf 1143997877564981272) (lf 8560181059691454447664) (lf 125905424130211)) (node (lf 105016045559963) (lf 6198817661073102192664) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490593) (lf 9372026947921477763116) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 83417800140907063963435012) (lf 9482770504547611443392) (lf 8191147080333092323342) (lf 83417800140907063963435012)) (node (lf 8560118009301034123400) (lf 95666840338478) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9298023808193998979228) (lf 756690504137375772) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66528037642341) (lf 9298239982621621616704) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1270046982769172498) (lf 3309867) (lf 130851816718356) (lf 1270046982769172498)) (node (lf 105015105904783) (lf 1144037459983581280) (lf 105015105904783) (lf 105015105904783)) (node (lf 1630279) (lf 8855464061865049227292) (lf 1630279) (lf 1630279)) (node (lf 9372026984762366017710) (lf 16577052686) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8191210140077751713934) (lf 3162479) (lf 127554087092256) (lf 8191210140077751713934)) (node (lf 33538661720085) (lf 1080958478233501740) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038163) (lf 9150449844055423057960) (lf 14967038163) (lf 14967038163)) (node (lf 8121131093) (lf 114361223217200) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1204357) (lf 974935) (lf 2023632) (lf 1204357)) (node (lf 123705863954589) (lf 3375485) (lf 1062946280088928292) (lf 123705863954589)) (node (lf 1515699) (lf 1135009370343440442) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 9150666016837537234984) (lf 1117015867253227672) (lf 1117015867253227672))) (node (node (lf 1215997190170861574) (lf 9408965512754617893054) (lf 8781415865796572561416) (lf 1215997190170861574)) (node (lf 6912548903) (lf 783713205909569566) (lf 127555966140476) (lf 6912548903)) (node (lf 33539064504349) (lf 8264916047727113371672) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676963) (lf 9372026949020989390894) (lf 15906676963) (lf 15906676963))) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 6936669407425293664276) (lf 7822230220957683957892)) (node (lf 26941055131685) (lf 864793392365174842) (lf 26941055131685) (lf 26941055131685)) (node (lf 17114325167) (lf 8264925057125391384604) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803241) (lf 1135043453861691464) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 4093878299) (lf 3391803) (lf 96767358402586) (lf 4093878299)) (node (lf 62126769446957) (lf 756690508969213980) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925259) (lf 8486285987109820284958) (lf 1925259) (lf 1925259)) (node (lf 141303419363505) (lf 891811142845382682) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 10000343173) (lf 9445854497302812360888) (lf 16577839214) (lf 10000343173)) (node (lf 123708011454609) (lf 105562781081664) (lf 140748495257636) (lf 123708011454609)) (node (lf 4362543157) (lf 1008923973939626070) (lf 4362543157) (lf 4362543157)) (node (lf 1576312652513853470) (lf 9297969755648862617644) (lf 1576312652513853470) (lf 1576312652513853470))) (node (node (lf 114910844559503) (lf 70926889525313) (lf 1071971069651173384) (lf 114910844559503)) (node (lf 26940786647049) (lf 810740301231980584) (lf 14899871838) (lf 26940786647049)) (node (lf 95509714830349899919622172) (lf 1143997876692123672) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 108203214782563847118798886) (lf 9372026952319524274228) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 18143619768329) (lf 3473689) (lf 8560027921910960783380) (lf 18143619768329)) (node (lf 130304007577765) (lf 1080969473014235200) (lf 130304007577765) (lf 130304007577765)) (node (lf 106115691421873) (lf 8855274910680699322396) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507057873125) (lf 9372026979807314968678) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 18144022421519) (lf 3342663) (lf 6493992592248802672672) (lf 18144022421519)) (node (lf 132503030849681) (lf 756691608480841758) (lf 132503030849681) (lf 132503030849681)) (node (lf 123159329751184) (lf 9150611968144450551838) (lf 123159329751184) (lf 123159329751184)) (node (lf 9445818464106941382832) (lf 1112516662047604768) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10134610055) (lf 14020102025499227619388) (lf 78074452492296) (lf 10134610055)) (node (lf 29139809902627) (lf 810731505138958360) (lf 1153035865225691178) (lf 29139809902627)) (node (lf 16711688377) (lf 6198808653873847435288) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 1135001672419442732) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10403111059) (lf 141304224751841) (lf 87970459942926) (lf 10403111059)) (node (lf 101716705222821) (lf 864785695783780396) (lf 15839510622) (lf 101716705222821)) (node (lf 106115557073053) (lf 6641539521041959993372) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870067985174806694) (lf 1135012667535720512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12416393365) (lf 3195173) (lf 103364025614356) (lf 12416393365)) (node (lf 91277957943850287122137102) (lf 1144030862913814612) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7121298999747529801888) (lf 1080949679992668188) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826572574767) (lf 1071955126732570632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122606352326799) (lf 3375457) (lf 8560081971703559094304) (lf 122606352326799)) (node (lf 8855301943827363070096) (lf 1026913083681701928) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1531287650685304852) (lf 8486285992607378423848) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2023651) (lf 846775147645337642) (lf 2023651) (lf 2023651)))) (node (node (node (lf 92919001325701) (lf 2089087) (lf 8559982879317617229832) (lf 92919001325701)) (node (lf 95119098552453) (lf 783712106397941788) (lf 129756332163120) (lf 95119098552453)) (node (lf 138001394393243) (lf 8412426949922274918424) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345375905) (lf 9150422825756193669166) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 83418980840616371656237060) (lf 3219847) (lf 9445579720543152078862) (lf 83418980840616371656237060)) (node (lf 32438747488291) (lf 1080959577409585198) (lf 32438747488291) (lf 32438747488291)) (node (lf 4362592287) (lf 8486258964412544385052) (lf 4362592287) (lf 4362592287)) (node (lf 66527500738601) (lf 9372081002112122585152) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 120409073885339) (lf 3440943) (lf 9445732846229017837588) (lf 120409073885339)) (node (lf 131404458745999) (lf 1135032459752079460) (lf 131404458745999) (lf 131404458745999)) (node (lf 1468229559387742214) (lf 9150666010240467468316) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9372022478413690945710) (lf 1071955127135223822) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 53328528793629) (lf 3309935) (lf 8560289137286418513952) (lf 53328528793629)) (node (lf 93091568007182266614972436) (lf 810743600102408238) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038103) (lf 1026913080728682536) (lf 14967038103) (lf 14967038103)) (node (lf 8389566517) (lf 1112511165563125808) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1335431) (lf 2023639) (lf 15839396019) (lf 1335431)) (node (lf 106113677910161) (lf 3359103) (lf 1062952877158793252) (lf 106113677910161)) (node (lf 2023609) (lf 1116998270368809024) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 9372062974519473537064) (lf 14967070931) (lf 14967070931))) (node (node (lf 113810124972175) (lf 70927023841377) (lf 9445525674049088651272) (lf 113810124972175)) (node (lf 11342766215) (lf 86870747316254) (lf 13960265798) (lf 11342766215)) (node (lf 68723570860061) (lf 9371720692151699734552) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 9297996781644673400884) (lf 15906709733) (lf 15906709733))) (node (node (lf 5838659603) (lf 3162383) (lf 8781343814799604269076) (lf 5838659603)) (node (lf 4094009387) (lf 1026922978950807610) (lf 4094009387) (lf 4094009387)) (node (lf 35738356260913) (lf 9297942725255005323292) (lf 35738356260913) (lf 35738356260913)) (node (lf 1117020816129425576) (lf 9372026971011221946454) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 4093878293) (lf 3309885) (lf 103364428267546) (lf 4093878293)) (node (lf 11216124826914795126824) (lf 837755302262030364) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040730831) (lf 9150395795362336374814) (lf 16040730831) (lf 16040730831)) (node (lf 132507057856689) (lf 1112511164086730778) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1220741) (lf 8523833403) (lf 129757271711838) (lf 1220741)) (node (lf 8265006124671624773776) (lf 123154967126112) (lf 8191147095726255112234) (lf 8265006124671624773776)) (node (lf 4362543145) (lf 1080987065535823968) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195679) (lf 864785691287486508) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 114910844690577) (lf 70926620958785) (lf 130851011411976) (lf 114910844690577)) (node (lf 89462576903014139050622984) (lf 954855489308098600) (lf 17181573248) (lf 89462576903014139050622984)) (node (lf 106115557187757) (lf 8855446045267516456984) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108608643239) (lf 9150449853951027707962) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10330428900450345598996) (lf 3277083) (lf 7305676346494193844244) (lf 10330428900450345598996)) (node (lf 1062946280693907620) (lf 117657073008712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 141300197744817) (lf 864776895194464284) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091621) (lf 9372081032898448162936) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86440483642843358226989070) (lf 3490121) (lf 9445471644047699640352) (lf 86440483642843358226989070)) (node (lf 106114751766673) (lf 963857191340261406) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 6862963506918730334248) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1071955128343183392) (lf 958547) (lf 958547)))) (node (node (node (lf 13356032135) (lf 1711438235534524476) (lf 5903624711100845686792) (lf 13356032135)) (node (lf 55528894308389) (lf 954846693215076376) (lf 130853293113386) (lf 55528894308389)) (node (lf 9150449853405299277976) (lf 6862891440528599253016) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1585337444088922144) (lf 9371909854331165917228) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 1220629) (lf 141304224555201) (lf 936838891976294414) (lf 1220629)) (node (lf 128104447385737) (lf 1035922481624170540) (lf 130857453863016) (lf 128104447385737)) (node (lf 139100905971885) (lf 8855148809891132719132) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273498697) (lf 9298167925027583557696) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12416393353) (lf 3408169) (lf 8560181044298291658772) (lf 12416393353)) (node (lf 131403519221931) (lf 1117010364661170262) (lf 131403519221931) (lf 131403519221931)) (node (lf 9445602264933327044768) (lf 8265096193911231774748) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1648386740367253550) (lf 806232303759261710) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 122606218076303) (lf 3539297) (lf 108862389141536) (lf 122606218076303)) (node (lf 417827) (lf 1134999474738790440) (lf 417827) (lf 417827)) (node (lf 2007253) (lf 9297969753449839362088) (lf 2007253) (lf 2007253)) (node (lf 2056371) (lf 12013879338) (lf 2056371) (lf 2056371)))) (node (node (node (lf 756683911430455428) (lf 115457138711704186634616894) (lf 6936714436824497684488) (lf 756683911430455428)) (node (lf 125905424130181) (lf 85771235688476) (lf 15839133744) (lf 125905424130181)) (node (lf 138001260044443) (lf 6420223625954293252120) (lf 138001260044443) (lf 138001260044443)) (node (lf 15504023779) (lf 9150449847353957941294) (lf 15504023779) (lf 15504023779))) (node (node (lf 117110136283283) (lf 3416479) (lf 13959806990) (lf 117110136283283)) (node (lf 1342104577746755618) (lf 837768496066019380) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 8523341883) (lf 9371702679952213475356) (lf 8523341883) (lf 8523341883)) (node (lf 62129453998121) (lf 1117015860944044104) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 120409073868947) (lf 3309873) (lf 8560009910810986151962) (lf 120409073868947)) (node (lf 8781505959783715651726) (lf 1135033559263707238) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 126458200121478) (lf 9372062967922403770396) (lf 126458200121478) (lf 126458200121478)) (node (lf 70926084202545) (lf 806234503185203220) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 35736342732825) (lf 3482023) (lf 9445777888822361391136) (lf 35736342732825)) (node (lf 134702859460773) (lf 963865987433283630) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101255893) (lf 1144006672785145896) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 1071955129416925232) (lf 16712114405) (lf 16712114405)))))) (node (node (node (node (node (lf 286725) (lf 16980549813) (lf 135803646296134) (lf 286725)) (node (lf 10625756950164884652056) (lf 3424633) (lf 936842191987621924) (lf 10625756950164884652056)) (node (lf 9002839869819446395028) (lf 1008905282241953844) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868569) (lf 8486529186987256873000) (lf 16711868569) (lf 16711868569))) (node (node (lf 1269899) (lf 140204578824415) (lf 8781388844198808289288) (lf 1269899)) (node (lf 8412526040113757855906) (lf 1035913685531148316) (lf 8781695110963702595632) (lf 8412526040113757855906)) (node (lf 9224227823600260169882) (lf 8486258962213521129496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1053968771944571042) (lf 9150593962542034059310) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 99516339626117) (lf 3383707) (lf 130851414065166) (lf 99516339626117)) (node (lf 129205167055019) (lf 1008905281906409524) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953575599) (lf 8264916049926136627228) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659625) (lf 1117018059967332424) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 8043618172539877081226) (lf 3522869) (lf 9445471640749164757018) (lf 8043618172539877081226)) (node (lf 35737416622125) (lf 1135043454868357240) (lf 35737416622125) (lf 35737416622125)) (node (lf 1477237857281687560) (lf 8855193846986918133790) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 141303419363565) (lf 891811142442729492) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1089541) (lf 13872496543863466164280) (lf 14899634270) (lf 1089541)) (node (lf 123705863938201) (lf 85771571781660) (lf 129756332064804) (lf 123705863938201)) (node (lf 1564823) (lf 126453501706312) (lf 1564823) (lf 1564823)) (node (lf 1126021967331868826) (lf 9150368781461153497132) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 7600842271574581174410) (lf 70927023743073) (lf 936857583271591944) (lf 7600842271574581174410)) (node (lf 15503581351) (lf 1035914785042776094) (lf 127556637229126) (lf 15503581351)) (node (lf 68723839311917) (lf 8264979098121896673304) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 9371810779537410097204) (lf 16443613413) (lf 16443613413))) (node (node (lf 14429659287) (lf 3326223) (lf 1062937482922033172) (lf 14429659287)) (node (lf 97318390292645) (lf 1144016569262653498) (lf 97318390292645) (lf 97318390292645)) (node (lf 70922862469153) (lf 8486313007608072929308) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846266603) (lf 9372026976508780085344) (lf 16846266603) (lf 16846266603))) (node (node (lf 87971467575444) (lf 3506497) (lf 122056126218266) (lf 87971467575444)) (node (lf 97318524526737) (lf 1008892088102420508) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845519) (lf 9298023791147809767454) (lf 16040845519) (lf 16040845519)) (node (lf 141303419314353) (lf 891811143248035872) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1543626759) (lf 17114816747) (lf 1153049059969204328) (lf 1543626759)) (node (lf 11208532131) (lf 138548129915004) (lf 1062952877561446442) (lf 11208532131)) (node (lf 8120639513) (lf 1144040758854008934) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 9371810775139363586092) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7674638256168252850312) (lf 141304359002305) (lf 1071986462813962248) (lf 7674638256168252850312)) (node (lf 89464347826477860678565896) (lf 1080956278874701864) (lf 129757943038056) (lf 89464347826477860678565896)) (node (lf 139100906021045) (lf 9150666008041444212760) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143526567) (lf 9298167921729048674362) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10268893333) (lf 3440927) (lf 7305703368091958116372) (lf 10268893333)) (node (lf 61026184060971) (lf 136348770959432) (lf 61026184060971) (lf 61026184060971)) (node (lf 106115557105825) (lf 8855301932278463594524) (lf 106115557105825) (lf 106115557105825)) (node (lf 1080994218402152620) (lf 891787500996575240) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 88521357615255) (lf 3424599) (lf 1062942981285560352) (lf 88521357615255)) (node (lf 132503030800529) (lf 1144001176435408926) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698602707) (lf 8412490009113151242280) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 891811143516471332) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 9740061028098481635332) (lf 139104664527037) (lf 8191020976244990836744) (lf 9740061028098481635332)) (node (lf 88255274414894044026257412) (lf 1080947482781679640) (lf 1062952877964099632) (lf 88255274414894044026257412)) (node (lf 94905178124558541550665754) (lf 9150287705672744402968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321377) (lf 8855473077860397006892) (lf 15101321377) (lf 15101321377))) (node (node (lf 46731190542357) (lf 9482770506747171700928) (lf 6936768483318561112078) (lf 46731190542357)) (node (lf 8560118009301034123428) (lf 810743599766863918) (lf 1153051261878141022) (lf 8560118009301034123428)) (node (lf 9298023808194401697948) (lf 6641584557038233780252) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500755017) (lf 9371972915721065496640) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1270031589472165906) (lf 3162411) (lf 122055723565076) (lf 1270031589472165906)) (node (lf 131403519221903) (lf 1080987065200279648) (lf 131403519221903) (lf 131403519221903)) (node (lf 1867908) (lf 9150593952646429409308) (lf 1867908) (lf 1867908)) (node (lf 140203907735727) (lf 891811142040076302) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 1044949473497514016) (lf 8191210140627843104918)) (node (lf 1466515) (lf 94567664255020) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 864783492264230952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 1153014971685560362) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1161947396767268868) (lf 991351) (lf 129755661099078) (lf 1161947396767268868)) (node (lf 88521357631641) (lf 3539321) (lf 96768029491236) (lf 88521357631641)) (node (lf 516119) (lf 1008908580776837178) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 8855473075661373751336) (lf 16711950489) (lf 16711950489))) (node (node (lf 148436083138566) (lf 9445881521099734106302) (lf 93467615510536) (lf 148436083138566)) (node (lf 8412526040113757855876) (lf 1144000076588236828) (lf 108864268189756) (lf 8412526040113757855876)) (node (lf 35738222026781) (lf 9371702677753190219800) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307766132963) (lf 9150620984139798331438) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 6641530511650192507012) (lf 3260681) (lf 5903651739295679725588) (lf 6641530511650192507012)) (node (lf 8633913990596238000266) (lf 1116991672963498036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12819325087) (lf 9297933718055750565916) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803301) (lf 1144040757645852744) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 33537319477275) (lf 3506487) (lf 93468823470106) (lf 33537319477275)) (node (lf 62126769446959) (lf 774702708455473176) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695883) (lf 8855211861385427648542) (lf 1695883) (lf 1695883)) (node (lf 132507192074449) (lf 1112516661242298388) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 172037) (lf 141303956185273) (lf 1933491) (lf 172037)) (node (lf 106113677861009) (lf 95667176431662) (lf 127554355527716) (lf 106113677861009)) (node (lf 2023575) (lf 139647641436232) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 7084360466799689891884) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 114908697059465) (lf 70926889590881) (lf 9445624753240890982408) (lf 114908697059465)) (node (lf 26940786663433) (lf 1144001176099864606) (lf 8560289158177139441734) (lf 26940786663433)) (node (lf 68723570810909) (lf 9298023787849274884120) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 9371954894725486215220) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14429708439) (lf 3375385) (lf 7305649324896429572116) (lf 14429708439)) (node (lf 130303739125925) (lf 1008911878976176192) (lf 130303739125925) (lf 130303739125925)) (node (lf 96718788228421268288176160) (lf 9371756723147742019612) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943787) (lf 9150621013826612281444) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302559) (lf 3211591) (lf 140747824168986) (lf 1302559)) (node (lf 132503030849705) (lf 1116978479159509020) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595473) (lf 8412724190796216795166) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014896) (lf 16577200160) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 10134560903) (lf 16846119099) (lf 140753327513728) (lf 10134560903)) (node (lf 15235113123) (lf 756688309610414104) (lf 13960036394) (lf 15235113123)) (node (lf 16711622837) (lf 1135043455203901560) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 1035922479140896812) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10134659219) (lf 141304358904001) (lf 8559955861018387841038) (lf 10134659219)) (node (lf 97318121824393) (lf 783720902490964012) (lf 140753327751296) (lf 97318121824393)) (node (lf 106115557138605) (lf 9372080980121890029592) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870068535266394278) (lf 1008911876090298432) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 101715631349909) (lf 3211553) (lf 1062946279015186452) (lf 101715631349909)) (node (lf 61026049777679) (lf 1080980468130512980) (lf 61026049777679) (lf 61026049777679)) (node (lf 141300197695665) (lf 1008892084880998428) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 1044933528968298504) (lf 1957999) (lf 1957999))) (node (node (lf 88521357582479) (lf 3277151) (lf 936845490254118944) (lf 88521357582479)) (node (lf 8855234388183685070992) (lf 954855489643642920) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 9297933724652820332584) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 129754385907748) (lf 2007251) (lf 2007251)))) (node (node (node (lf 92918464454791) (lf 1153060609606910140) (lf 7305604282303086018568) (lf 92918464454791)) (node (lf 99517413499043) (lf 711654512359882780) (lf 9445624775231123537968) (lf 99517413499043)) (node (lf 138001528627387) (lf 6641539518842936737816) (lf 138001528627387) (lf 138001528627387)) (node (lf 17248821457) (lf 9298276000423524368428) (lf 17248821457) (lf 17248821457))) (node (node (lf 83418980732527781374738436) (lf 9482761497348356702400) (lf 8560081961807954444302) (lf 83418980732527781374738436)) (node (lf 8560118009301034107016) (lf 963865987097739310) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1564735) (lf 7895963154052764991516) (lf 1564735) (lf 1564735)) (node (lf 62129454227529) (lf 9372026958916594040896) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 102815008792731) (lf 3326251) (lf 140747421515796) (lf 102815008792731)) (node (lf 131404458746027) (lf 1035953267949748324) (lf 131404458746027) (lf 131404458746027)) (node (lf 56630687899719) (lf 9150611967044938924060) (lf 56630687899719) (lf 56630687899719)) (node (lf 8855513644349823500462) (lf 999897533097164814) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1318945) (lf 3211631) (lf 15839002656) (lf 1318945)) (node (lf 93089501971846011145191444) (lf 1116987275252531244) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134471) (lf 9298023796645367906344) (lf 14430134471) (lf 14430134471)) (node (lf 8121131061) (lf 135803646115888) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1335429) (lf 2040055) (lf 122059750793310) (lf 1335429)) (node (lf 88521357598865) (lf 3391869) (lf 103365099356196) (lf 88521357598865)) (node (lf 1564857) (lf 105562780532800) (lf 1564857) (lf 1564857)) (node (lf 136353804877976) (lf 9298239969427482083368) (lf 136353804877976) (lf 136353804877976))) (node (node (lf 87420906365063) (lf 2105473) (lf 936845488643506184) (lf 87420906365063)) (node (lf 6912598055) (lf 810734803673841694) (lf 15839232060) (lf 6912598055)) (node (lf 68723570860085) (lf 8412490000317058220056) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497681061) (lf 9372062977818008420398) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1237015) (lf 3244301) (lf 936833394820726804) (lf 1237015)) (node (lf 3288703019) (lf 102263910105146) (lf 3288703019) (lf 3288703019)) (node (lf 17114325151) (lf 8486285986010308657180) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664621465828) (lf 1144050653250650184) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2214830101) (lf 3440955) (lf 8191147086930162090010) (lf 2214830101)) (node (lf 62126769446953) (lf 774704907478728732) (lf 62126769446953) (lf 62126769446953)) (node (lf 128657491869834) (lf 8855220868584682405918) (lf 128657491869834) (lf 128657491869834)) (node (lf 132507191877809) (lf 135803645935642) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074084997) (lf 2056315) (lf 17181335680) (lf 11074084997)) (node (lf 7084274890716363292816) (lf 9664815176) (lf 9445732855025110859812) (lf 7084274890716363292816)) (node (lf 3825639465) (lf 1117010364996714582) (lf 3825639465) (lf 3825639465)) (node (lf 1576329145255452702) (lf 7084387488397454164012) (lf 1576329145255452702) (lf 1576329145255452702))) (node (node (lf 97317584773257) (lf 70926889394241) (lf 122054918258696) (lf 97317584773257)) (node (lf 57727649128485) (lf 837761898996252712) (lf 15570960488) (lf 57727649128485)) (node (lf 95509714816837451367415836) (lf 9150548914451132366872) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 108203214782563847118569510) (lf 9372062981116543303732) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 18143619751945) (lf 3490073) (lf 1062939681945321492) (lf 18143619751945)) (node (lf 130304812916909) (lf 1116998270033264704) (lf 130304812916909) (lf 130304812916909)) (node (lf 106115691421857) (lf 9150422815860589019164) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104396091627) (lf 9298276037806919712880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 52229017165839) (lf 3375433) (lf 90170691190816) (lf 52229017165839)) (node (lf 106114751766697) (lf 774706006990356510) (lf 106114751766697) (lf 106114751766697)) (node (lf 131955422773392) (lf 9372026940224896368670) (lf 131955422773392) (lf 131955422773392)) (node (lf 9445818463007429755056) (lf 129754385874976) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 11208351879) (lf 14020102025499227619388) (lf 8559928836122088685576) (lf 11208351879)) (node (lf 29140078370853) (lf 837753102903230488) (lf 122057199960106) (lf 29140078370853)) (node (lf 12416524441) (lf 6346382606463792283672) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 1144008871808401452) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 14161207443) (lf 141304224751809) (lf 1062937482519379982) (lf 14161207443)) (node (lf 97318121808009) (lf 954857688331354156) (lf 130856782774366) (lf 97318121808009)) (node (lf 139101174472877) (lf 7084261378811794538524) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908841) (lf 1144019866924679232) (lf 1908841) (lf 1908841))) (node (node (lf 101715631349897) (lf 3227941) (lf 8191201126827155750932) (lf 101715631349897)) (node (lf 97318524510375) (lf 1008923973604081750) (lf 97318524510375) (lf 97318524510375)) (node (lf 9445602264933595545776) (lf 1116978477548503068) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438291503) (lf 1153019920025387016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122608365609119) (lf 3440993) (lf 9445525687243228184608) (lf 122608365609119)) (node (lf 1466419) (lf 1035920282936459304) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 6862999535715749363752) (lf 1745107) (lf 1745107)) (node (lf 2023603) (lf 891811143919124522) (lf 2023603) (lf 2023603)))) (node (node (node (lf 92919001391241) (lf 70927023726687) (lf 87970057289736) (lf 92919001391241)) (node (lf 125905692598437) (lf 810733704162213916) (lf 1071971072335527984) (lf 125905692598437)) (node (lf 105015911211163) (lf 9150296712871999160344) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564843680) (lf 8265006131814288850990) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 99516071190675) (lf 3227907) (lf 108861181181966) (lf 99516071190675)) (node (lf 10994520702001000833058) (lf 1116988374428614702) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 8523358271) (lf 8855193845887406506012) (lf 8523358271) (lf 8523358271)) (node (lf 57731139051561) (lf 1144030862041055304) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 102815008776339) (lf 3178801) (lf 6051252716781923729434) (lf 102815008776339)) (node (lf 7010555477762724118670) (lf 1144039659006836836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 126458200178887) (lf 9298239962830412316700) (lf 126458200178887) (lf 126458200178887)) (node (lf 1974385) (lf 1153019920428040206) (lf 1974385) (lf 1974385))) (node (node (lf 35736342749209) (lf 3342703) (lf 1062971568588308512) (lf 35736342749209)) (node (lf 103916265447589) (lf 837765197866680366) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 1035920280117641256) (lf 14430036119) (lf 14430036119)) (node (lf 7852564533) (lf 1044933531652653104) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1204363) (lf 2039929) (lf 130855843815534) (lf 1204363)) (node (lf 123705863954577) (lf 3383707) (lf 936857585150640164) (lf 123705863954577)) (node (lf 1564851) (lf 1135012668878323776) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 9372080988917983051816) (lf 16846151899) (lf 16846151899))) (node (node (lf 113811198713999) (lf 70927023841345) (lf 7305757404690416893960) (lf 113811198713999)) (node (lf 15503532199) (lf 954849991749959710) (lf 999913479773864006) (lf 15503532199)) (node (lf 35738221977645) (lf 783709902878392344) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307766132901) (lf 8265006135112823734324) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5838725143) (lf 3211535) (lf 6493974571253223391252) (lf 5838725143)) (node (lf 33538393350181) (lf 1035930178205564986) (lf 33538393350181) (lf 33538393350181)) (node (lf 35738222010417) (lf 9371729701549977747484) (lf 35738222010417) (lf 35738222010417)) (node (lf 1117024664621465768) (lf 9371972933313251541088) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 88521223397525) (lf 3350935) (lf 8191201130125690634266) (lf 88521223397525)) (node (lf 11216124835161333678124) (lf 864776900026302492) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448463) (lf 8264979101420431556638) (lf 14027448463) (lf 14027448463)) (node (lf 141303419347153) (lf 765699901006102560) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1351813) (lf 17114833147) (lf 1153057309192093790) (lf 1351813)) (node (lf 8265006124671624741008) (lf 125353990381668) (lf 8560081977201117233194) (lf 8265006124671624741008)) (node (lf 4362543129) (lf 1117015862554853472) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 8265006130714777223212) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 792721505079378056) (lf 70926084087873) (lf 140746616209416) (lf 792721505079378056)) (node (lf 89464347826477860678582308) (lf 963862688562855976) (lf 1044957173300133982) (lf 89464347826477860678582308)) (node (lf 106115557187741) (lf 9150593950447406153752) (lf 106115557187741) (lf 106115557187741)) (node (lf 131407277777095) (lf 9298023806540972556346) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10330428896601853558792) (lf 3293467) (lf 936842190913880084) (lf 10330428896601853558792)) (node (lf 1062952877965025450) (lf 123154631229512) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 141300197744801) (lf 7896071240443822080028) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507057823917) (lf 806225706286743560) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86441664234464075638292494) (lf 3391829) (lf 6494019613846566944800) (lf 86441664234464075638292494)) (node (lf 132504104607917) (lf 1008893187614048286) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 7084324435803647606824) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 1112519960582537248) (lf 958515) (lf 958515)))) (node (node (node (lf 7305658333200028598407) (lf 141304224768237) (lf 6051198663690790535176) (lf 7305658333200028598407)) (node (lf 55528894341157) (lf 963853892469833752) (lf 140748897910826) (lf 55528894341157)) (node (lf 1531963) (lf 7084252369413516525592) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 8855446056262632734764) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 15944596496403) (lf 141303956250817) (lf 90169483231246) (lf 15944596496403)) (node (lf 101716705222793) (lf 1080958477897957420) (lf 140753058660456) (lf 101716705222793)) (node (lf 139100905971869) (lf 9297870667660967264284) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731273498665) (lf 9371954901322555981888) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6789122479188201341064) (lf 3424553) (lf 1062958373643272212) (lf 6789122479188201341064)) (node (lf 97318524477583) (lf 1135024763170685014) (lf 97318524477583) (lf 97318524477583)) (node (lf 9445602263833815416992) (lf 9298113862040845713436) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13503584177088541540398) (lf 1112477078420455438) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 122606218043535) (lf 3391845) (lf 8560181050895361425440) (lf 122606218043535)) (node (lf 417811) (lf 1144006673993547816) (lf 417811) (lf 417811)) (node (lf 1745045) (lf 9371756729744811786280) (lf 1745045) (lf 1745045)) (node (lf 1859795) (lf 1112511165160472618) (lf 1859795) (lf 1859795)))) (node (node (node (lf 756688309476966532) (lf 141304358985951) (lf 7305649318299359805448) (lf 756688309476966532)) (node (lf 99517413499013) (lf 954848892238331932) (lf 130853695766576) (lf 99517413499013)) (node (lf 7010609527555859234970) (lf 6862945483724127797272) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15772459235) (lf 1026916379263565870) (lf 15772459235) (lf 15772459235))) (node (node (lf 99516339658901) (lf 3449251) (lf 1153035863346642958) (lf 99516339658901)) (node (lf 102816082665643) (lf 864790093830291508) (lf 102816082665643) (lf 102816082665643)) (node (lf 4228243487) (lf 6641602571436743295004) (lf 4228243487) (lf 4228243487)) (node (lf 66527500509225) (lf 1135030259721961544) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6862900449933387776138) (lf 3375413) (lf 6493992588950267789338) (lf 6862900449933387776138)) (node (lf 8781505959783715618958) (lf 1144040758518464614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1035945575865442438) (lf 9372080982320913285148) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 70926084153393) (lf 1112479277846396948) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 53328528777241) (lf 3391859) (lf 1071986464424575008) (lf 53328528777241)) (node (lf 134702859460757) (lf 1035923581471342638) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711868629) (lf 8855446054063609479208) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 16577429564) (lf 16712114389) (lf 16712114389)))))) (node (node (node (node (node (lf 155655) (lf 16443547861) (lf 13289021510) (lf 155655)) (node (lf 10625756967207516225564) (lf 3449251) (lf 93469494558756) (lf 10625756967207516225564)) (node (lf 9002857884217955877012) (lf 864793392700719162) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 8855464068462118993960) (lf 16711950549) (lf 16711950549))) (node (node (lf 1400971) (lf 140204578824383) (lf 9445471630853560107016) (lf 1400971)) (node (lf 8412490009117514285188) (lf 1080949681804935196) (lf 9445777897618454413360) (lf 8412490009117514285188)) (node (lf 1548349) (lf 8855193843688383250456) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 8486529190285791756334) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670533) (lf 3178761) (lf 140747018862606) (lf 117108525670533)) (node (lf 6862972516324592599178) (lf 1026919680415924276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12953575583) (lf 8412490002516081475612) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803303) (lf 1144039658134208584) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1286173) (lf 3359031) (lf 6494019610548032061466) (lf 1286173)) (node (lf 62125695688749) (lf 1144050654123114616) (lf 62125695688749) (lf 62125695688749)) (node (lf 180326886875144) (lf 9150341752166807830558) (lf 180326886875144) (lf 180326886875144)) (node (lf 132507192107217) (lf 1112497969544347668) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 73733) (lf 13872528070710259417144) (lf 16577708126) (lf 73733)) (node (lf 106113677893777) (lf 86871083409438) (lf 1071971071530221604) (lf 106113677893777)) (node (lf 2023615) (lf 131951059927112) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 9297942734051098345516) (lf 1826911) (lf 1826911))) (node (node (lf 7600842271574514024582) (lf 70927023743041) (lf 108860778528776) (lf 7600842271574514024582)) (node (lf 15503515783) (lf 1080950781316562974) (lf 15839313990) (lf 15503515783)) (node (lf 68723839311901) (lf 8265006119719660945432) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 1144013269854912564) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10671546515) (lf 3178773) (lf 6272631656766815633428) (lf 10671546515)) (node (lf 103915728511147) (lf 105562444988480) (lf 103915728511147) (lf 103915728511147)) (node (lf 96716463925156082222497824) (lf 8855247889082935050268) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726059) (lf 9298276029010826690656) (lf 15906726059) (lf 15906726059))) (node (node (lf 103364831715482) (lf 3522881) (lf 127553684439066) (lf 103364831715482)) (node (lf 132503030849709) (lf 1026906486611935260) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972559) (lf 1008893184392626206) (lf 14966972559) (lf 14966972559)) (node (lf 132506789224625) (lf 1112497970349654048) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2617368583) (lf 17114816731) (lf 1153057309863182440) (lf 2617368583)) (node (lf 11476967587) (lf 139647641542782) (lf 108863060230186) (lf 11476967587)) (node (lf 12953526453) (lf 1117024658647875696) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 963864884029227052) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 936845490254913672) (lf 141304358969585) (lf 5903624714399380570126) (lf 936845490254913672)) (node (lf 97318121824421) (lf 1116985075893731368) (lf 1071984268622545000) (lf 97318121824421)) (node (lf 103916399599773) (lf 9372026936926361485336) (lf 103916399599773) (lf 103916399599773)) (node (lf 127008828350631) (lf 9371954898024021098554) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 88520954929289) (lf 3490079) (lf 96766955749396) (lf 88520954929289)) (node (lf 61026184060943) (lf 138547794247752) (lf 61026184060943) (lf 61026184060943)) (node (lf 141300197728433) (lf 9150449837458353291292) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135039063399415980) (lf 114361222889480) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 88521357615247) (lf 3490135) (lf 8781415878990712094752) (lf 88521357615247)) (node (lf 132504104607889) (lf 774711504548495400) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134419) (lf 8486276985408123666472) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 114361223118884) (lf 2023669) (lf 2023669)))) (node (node (node (lf 9740205143286557491204) (lf 1153060609606975724) (lf 8559955857719852957704) (lf 9740205143286557491204)) (node (lf 88255274414894044227608580) (lf 1116976279800709144) (lf 108863462883376) (lf 88255274414894044227608580)) (node (lf 94905178115550791936065562) (lf 9297861658262689251352) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 141302345490641) (lf 9150666019036560490540) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 46732801155093) (lf 9482770506747171569856) (lf 936845489046159374) (lf 46732801155093)) (node (lf 8560081976655523119240) (lf 837765197531136046) (lf 1071986469256413288) (lf 8560081976655523119240)) (node (lf 9298023808194401632412) (lf 6862945485923151052828) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500754985) (lf 9298194946625347829824) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1270046982769180699) (lf 3195179) (lf 127553281785876) (lf 1270046982769180699)) (node (lf 96218744414351) (lf 1117015862219309152) (lf 96218744414351) (lf 96218744414351)) (node (lf 15302557828) (lf 9298167905236374257692) (lf 15302557828) (lf 15302557828)) (node (lf 140203773452463) (lf 114361222938638) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140627843104910) (lf 3539303) (lf 1153035864554602528) (lf 8191210140627843104910)) (node (lf 1482805) (lf 1008900884195442732) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 8265006128515753967656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 1153019922307088426) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1106053) (lf 1040503) (lf 1071965574978715718) (lf 1106053)) (node (lf 88521357631633) (lf 3187075) (lf 8191147092427720228900) (lf 88521357631633)) (node (lf 319511) (lf 1035930178541109306) (lf 319511) (lf 319511)) (node (lf 136354475983060) (lf 9150620980841263448104) (lf 136354475983060) (lf 136354475983060))) (node (node (lf 148437156880390) (lf 9445881521099733975230) (lf 8191120055436793167880) (lf 148437156880390)) (node (lf 1368103) (lf 756691608145297438) (lf 13960183868) (lf 1368103)) (node (lf 68723839311931) (lf 6641602569237720039448) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241507) (lf 9371981913024715604014) (lf 15638241507) (lf 15638241507))) (node (node (lf 7822122132367603810436) (lf 3293449) (lf 6051225691885624573972) (lf 7822122132367603810436)) (node (lf 8633913991695749628042) (lf 1135006071473012788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 17114325179) (lf 9371720694350722990108) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388457) (lf 1117024657037197384) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1946378261) (lf 3522871) (lf 6936768489915630878746) (lf 1946378261)) (node (lf 35737416605737) (lf 1116976280136253464) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925339) (lf 9150359766565317345310) (lf 1925339) (lf 1925339)) (node (lf 132507192074417) (lf 806232304564568090) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 303109) (lf 17249018041) (lf 2023660) (lf 303109)) (node (lf 123705863905425) (lf 98965711314996) (lf 15839035428) (lf 123705863905425)) (node (lf 9076653869361316282518) (lf 1117009265485086804) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 810742495758942252) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 97317584773263) (lf 70926889590849) (lf 13959757832) (lf 97317584773263)) (node (lf 57727112241161) (lf 774711504212951080) (lf 9445732873716808532038) (lf 57727112241161)) (node (lf 68723570745373) (lf 9371810764144247308312) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 8855473082258443518004) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 3408153) (lf 936838892378947604) (lf 7895918115861830975622)) (node (lf 130304812884139) (lf 1026926277485690944) (lf 130304812884139) (lf 130304812884139)) (node (lf 96718788228421268019740704) (lf 7084387479601361141788) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15772442795) (lf 9150666049822886068324) (lf 15772442795) (lf 15772442795))) (node (node (lf 18144022454287) (lf 3227975) (lf 1071986464021921818) (lf 18144022454287)) (node (lf 106114751783057) (lf 1134992877669023772) (lf 106114751783057) (lf 106114751783057)) (node (lf 132506252353681) (lf 8855446048566051340318) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 1112511164489383968) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11208302727) (lf 9372081034554964132026) (lf 5460875831733246869512) (lf 11208302727)) (node (lf 8338730055520019054755) (lf 774702708119928856) (lf 999913477894815786) (lf 8338730055520019054755)) (node (lf 12953526441) (lf 1144050654458658936) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 1080958476085690412) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 10403094675) (lf 141304358772929) (lf 6493947546356924235790) (lf 10403094675)) (node (lf 128104984289447) (lf 810742500255236140) (lf 1153052360450244718) (lf 128104984289447)) (node (lf 106115557138589) (lf 6198817663272125448220) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076843046387410583718) (lf 1080969471201968192) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805780629) (lf 3277089) (lf 7305757411287486660628) (lf 10805780629)) (node (lf 91276186993368266130636814) (lf 1117009265149542484) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 141300197695649) (lf 1026906483658915868) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826572574823) (lf 1112516660436992008) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122606352326807) (lf 3318163) (lf 96767761055776) (lf 122606352326807)) (node (lf 8855301943827497320592) (lf 963862688898400296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 186924762046546) (lf 9371720700947792756776) (lf 186924762046546) (lf 186924762046546)) (node (lf 2007219) (lf 1153019921904435236) (lf 2007219) (lf 2007219)))) (node (node (node (lf 84122371432581) (lf 1139548161054703804) (lf 936833394015420424) (lf 84122371432581)) (node (lf 125906229436579) (lf 756690508633669660) (lf 13960085552) (lf 125906229436579)) (node (lf 103916399583387) (lf 7084261376612771282968) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101206689) (lf 9372062976718496792620) (lf 15101206689) (lf 15101206689))) (node (node (lf 83418980840616371656237074) (lf 3162371) (lf 9445525677347623534606) (lf 83418980840616371656237074)) (node (lf 1400875) (lf 1008901983371526190) (lf 1400875) (lf 1400875)) (node (lf 4362592315) (lf 8264898035527627112476) (lf 4362592315) (lf 4362592315)) (node (lf 62129454227497) (lf 9298276011418640646208) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 120407194837147) (lf 3359023) (lf 8560289130689348747284) (lf 120407194837147)) (node (lf 131403384971407) (lf 1080989264223535204) (lf 131403384971407) (lf 131403384971407)) (node (lf 1468220762355195910) (lf 9371972895929856196636) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9372026984762365821102) (lf 1044933529370951694) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18144022470681) (lf 3260783) (lf 130852622024736) (lf 18144022470681)) (node (lf 93091568025198314593337380) (lf 1135001673762045996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 9371810772940340330536) (lf 14430134423) (lf 14430134423)) (node (lf 8389566565) (lf 12013928496) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 1138823) (lf 2089207) (lf 127557308932200) (lf 1138823)) (node (lf 106113677910169) (lf 3416479) (lf 8191201135623248773156) (lf 106113677910169)) (node (lf 1515687) (lf 1008911879311720512) (lf 1515687) (lf 1515687)) (node (lf 136354475983000) (lf 9372026945722454507560) (lf 136354475983000) (lf 136354475983000))) (node (node (lf 96216999387271) (lf 70927023841401) (lf 96766150443016) (lf 96216999387271)) (node (lf 11342766243) (lf 837756401438113822) (lf 130854501072956) (lf 11342766243)) (node (lf 33539064438813) (lf 9150359763266782461976) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369789605) (lf 7084387492795500675124) (lf 15369789605) (lf 15369789605))) (node (node (lf 2080579607) (lf 3260685) (lf 84672327663636) (lf 2080579607)) (node (lf 33538124898341) (lf 963872584167505978) (lf 33538124898341) (lf 33538124898341)) (node (lf 9371810785588751483038) (lf 8855220867485170778140) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9150666052579048063144) (lf 1144052852273938504) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 33537319477269) (lf 3506491) (lf 8560081968405024210970) (lf 33537319477269)) (node (lf 11215908654132681343016) (lf 783712106733486108) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027448519) (lf 9371729702649489375262) (lf 14027448519) (lf 14027448519)) (node (lf 141303419347177) (lf 12013748250) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1122437) (lf 8523849851) (lf 17181892736) (lf 1122437)) (node (lf 8264866511433774596240) (lf 116557897359444) (lf 936845490925207594) (lf 8264866511433774596240)) (node (lf 3825639449) (lf 1135024763506229334) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932668993566) (lf 8264979109117012951084) (lf 12913288357932668993566) (lf 12913288357932668993566))) (node (node (lf 114909770817673) (lf 70926621089889) (lf 127552476479496) (lf 114909770817673)) (node (lf 57727112224777) (lf 864783496760524840) (lf 1933520) (lf 57727112224777)) (node (lf 95509714830349899516968988) (lf 9298122867041077215256) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407277777123) (lf 8265006138411358617658) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 31338296188937) (lf 3162395) (lf 9445471637450629873684) (lf 31338296188937)) (node (lf 130304812884133) (lf 1135012668542779456) (lf 130304812884133) (lf 130304812884133)) (node (lf 141300197744829) (lf 9297996768450533867548) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104127639781) (lf 9372063014101892137072) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 52228882915343) (lf 3424585) (lf 8191093047033168429088) (lf 52228882915343)) (node (lf 97318390276241) (lf 837756401773658142) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898670224) (lf 9298275992726942973982) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007733) (lf 135805525032992) (lf 1007733) (lf 1007733)))) (node (node (node (lf 13355835527) (lf 1711438235534573628) (lf 9445372551661757775880) (lf 13355835527)) (node (lf 55528357437477) (lf 864774700667502616) (lf 127554758180906) (lf 55528357437477)) (node (lf 16711622825) (lf 6420169582758764707864) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 8265105209906579554348) (lf 1843297) (lf 1843297))) (node (node (lf 14161240211) (lf 141304224686305) (lf 9445453619753585475598) (lf 14161240211)) (node (lf 128104984289445) (lf 1008900883859898412) (lf 140752387571806) (lf 128104984289445)) (node (lf 139101174472861) (lf 7895918118056491204636) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129454243941) (lf 8855446067257749012544) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805780617) (lf 3309861) (lf 108861583835156) (lf 10805780617)) (node (lf 105015240155307) (lf 1035945571368353878) (lf 105015240155307) (lf 105015240155307)) (node (lf 9445602264933595545760) (lf 1134992876326420508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1648386740367253606) (lf 806229005224329230) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 87421577519247) (lf 3490145) (lf 103364830920736) (lf 87421577519247)) (node (lf 434227) (lf 1080956279210246184) (lf 434227) (lf 434227)) (node (lf 14295916693) (lf 7084360464600666636328) (lf 14295916693) (lf 14295916693)) (node (lf 2056419) (lf 114361223168042) (lf 2056419) (lf 2056419)))) (node (node (node (lf 6198790635083801870468) (lf 70927023595583) (lf 1062937482116726792) (lf 6198790635083801870468)) (node (lf 99517145063557) (lf 837755301926486044) (lf 122057602613296) (lf 99517145063557)) (node (lf 138001528610987) (lf 9297870665461944008728) (lf 138001528610987) (lf 138001528610987)) (node (lf 1859683) (lf 8486367060699206123566) (lf 1859683) (lf 1859683))) (node (node (lf 99516339626131) (lf 3293443) (lf 8560181040999756775438) (lf 99516339626131)) (node (lf 1342097980676988962) (lf 1135002772938129454) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 4228341807) (lf 9150341751067296202780) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642313) (lf 1144031961552699464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 120407194820755) (lf 3211569) (lf 6272613645666841002010) (lf 120407194820755)) (node (lf 8781505959783715651750) (lf 1080990363735162982) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117661570228358) (lf 9372026939125384740892) (lf 117661570228358) (lf 117661570228358)) (node (lf 70926084202601) (lf 1112473780288176148) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 53328528793625) (lf 3375473) (lf 1062977066146529312) (lf 53328528793625)) (node (lf 101716973625493) (lf 864786795630952494) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 1080956277062434856) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 1112516663121346608) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335435) (lf 13872528070710259515496) (lf 135805659644014) (lf 1335435)) (node (lf 123708011454623) (lf 3408255) (lf 108862657576996) (lf 123708011454623)) (node (lf 1466535) (lf 1144019868133081152) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 783720897994670124) (lf 14967070875) (lf 14967070875))) (node (node (lf 6420178585566483398790) (lf 70927023808625) (lf 936852085713371144) (lf 6420178585566483398790)) (node (lf 11745419427) (lf 963857191004717086) (lf 129756332343366) (lf 11745419427)) (node (lf 35738221977629) (lf 8264925054926368129048) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 8855301945472603127860) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268893331) (lf 3244303) (lf 936836693355659284) (lf 10268893331)) (node (lf 3288703013) (lf 1080966174479351866) (lf 3288703013) (lf 3288703013)) (node (lf 35738221944865) (lf 6862999529118679597084) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117024664621449384) (lf 9150621011627589025888) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 103914654638235) (lf 3375425) (lf 108861986488346) (lf 103914654638235)) (node (lf 11216124835161333678120) (lf 85771571232796) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14966972615) (lf 9150422816960100646942) (lf 14966972615) (lf 14966972615)) (node (lf 141303419347121) (lf 806237802525442080) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1105927) (lf 16980599019) (lf 129757942800488) (lf 1105927)) (node (lf 8265006124671490523280) (lf 126453502009446) (lf 1062946280491581482) (lf 8265006124671490523280)) (node (lf 8120705081) (lf 1135030261064368224) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 8855301941074556616748) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 936836693155233928) (lf 141304359002361) (lf 8560289124092278980616) (lf 936836693155233928)) (node (lf 89464347790445215167578120) (lf 1008898684836642856) (lf 129757271949406) (lf 89464347790445215167578120)) (node (lf 139101174472891) (lf 9298167903037351002136) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407277777063) (lf 9371810782835944980538) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10330428900450345598984) (lf 3326235) (lf 93468420816916) (lf 10330428900450345598984)) (node (lf 1062952877965025444) (lf 125353654517832) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 106115557171377) (lf 8265006121918684200988) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091565) (lf 806234502379896840) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86441664369572614550798358) (lf 3490133) (lf 936842191719186464) (lf 86441664369572614550798358)) (node (lf 132503030833297) (lf 1035914785378320414) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430150867) (lf 774711499716657192) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 1153057305031344160) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1122313) (lf 139105067180221) (lf 6493920521460625080328) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 1008889888743620632) (lf 9445804915917683802154) (lf 88253503491431971867082756)) (node (lf 33539064422427) (lf 702645109585575960) (lf 33539064422427) (lf 33539064422427)) (node (lf 193522637217824) (lf 9150593961442522431532) (lf 193522637217824) (lf 193522637217824))) (node (node (lf 29138736029715) (lf 141303956119745) (lf 936842190511226894) (lf 29138736029715)) (node (lf 128105521225897) (lf 1116987274916986924) (lf 15973843054) (lf 128105521225897)) (node (lf 139100905906333) (lf 9371657643955939688476) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642343) (lf 8855464081656258527296) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1269787) (lf 3457321) (lf 13959856148) (lf 1269787)) (node (lf 131403519221927) (lf 1144031962425442390) (lf 131403519221927) (lf 131403519221927)) (node (lf 15369674885) (lf 8265105201110486532124) (lf 15369674885) (lf 15369674885)) (node (lf 132507192090799) (lf 806234502782550030) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 122608365592719) (lf 3457381) (lf 1062958374448578592) (lf 122608365592719)) (node (lf 1482931) (lf 783720902826508332) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 7084387486198430908456) (lf 16443416725) (lf 16443416725)) (node (lf 1859763) (lf 1044933531249999914) (lf 1859763) (lf 1859763)))) (node (node (node (lf 756688309946753158) (lf 141304358887647) (lf 936838891573641224) (lf 756688309946753158)) (node (lf 125906229502117) (lf 963856091493089308) (lf 140749300564016) (lf 125906229502117)) (node (lf 9224227824150620029098) (lf 7895963151853741735960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772475619) (lf 1035923578652524590) (lf 15772475619) (lf 15772475619))) (node (node (lf 117108525703317) (lf 3482023) (lf 122055320911886) (lf 117108525703317)) (node (lf 129204361732267) (lf 98965375221812) (lf 129204361732267) (lf 129204361732267)) (node (lf 8523341871) (lf 6862963500321660567580) (lf 8523341871) (lf 8523341871)) (node (lf 108807456308923179341512744) (lf 1144037459110920264) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 8043492070650799079562) (lf 3391797) (lf 6936714446720102334490) (lf 8043492070650799079562)) (node (lf 8781505959233624260750) (lf 1117024658312331376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259986953) (lf 6346436652957855711262) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792662138928) (lf 806237801720135700) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 53330676293661) (lf 3252619) (lf 9445804910420125663264) (lf 53330676293661)) (node (lf 6936804533563976614036) (lf 1144009972528431150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150809) (lf 9150593959243499175976) (lf 14430150809) (lf 14430150809)) (node (lf 16712114357) (lf 1112511166368432188) (lf 16712114357) (lf 16712114357)))))) (node (node (node (node (node (lf 286727) (lf 16443547829) (lf 16577511494) (lf 286727)) (node (lf 10625756967207516225560) (lf 3473785) (lf 1062942981553995812) (lf 10625756967207516225560)) (node (lf 516153) (lf 102264245649466) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 9150611973642008690728) (lf 15101239449) (lf 15101239449))) (node (node (lf 147337511141380) (lf 140203773386943) (lf 6494019600652427411464) (lf 147337511141380)) (node (lf 8412526037914533249156) (lf 1116978478823964700) (lf 1071986465498316848) (lf 8412526037914533249156)) (node (lf 35738222026805) (lf 9150341748868272947224) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604255219359170596) (lf 9150611976940543574062) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 117110136348821) (lf 3211529) (lf 9445777878926756741134) (lf 117110136348821)) (node (lf 8633859947400709554314) (lf 1035926879670681652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 17114341567) (lf 8855211860285916020764) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404841) (lf 1080990361923141704) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 18143888236565) (lf 3408183) (lf 6936741468317866606618) (lf 18143888236565)) (node (lf 35737416622121) (lf 1144052853146370172) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794255) (lf 7895981169550786134046) (lf 1794255) (lf 1794255)) (node (lf 132507192107185) (lf 12013699092) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1409359877) (lf 16712114409) (lf 15570722920) (lf 1409359877)) (node (lf 123705863938193) (lf 92368641548328) (lf 1153035864823037988) (lf 123705863938193)) (node (lf 1368215) (lf 136349106503752) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 9371729710346070769708) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 88520417992841) (lf 70927023611969) (lf 8191246156226359771144) (lf 88520417992841)) (node (lf 8486285992611741450374) (lf 1116979578335592478) (lf 130855172161606) (lf 8486285992611741450374)) (node (lf 33538661785629) (lf 8855301930079440338968) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676901) (lf 9150593965840568942644) (lf 15906676901) (lf 15906676901))) (node (node (lf 14429642899) (lf 3227925) (lf 6493992585651732906004) (lf 14429642899)) (node (lf 130304007577771) (lf 954868683447631936) (lf 130304007577771) (lf 130304007577771)) (node (lf 96718788228421268288241712) (lf 9150395794262824747036) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040943843) (lf 9372063005305799114848) (lf 16040943843) (lf 16040943843))) (node (node (lf 103364630364308) (lf 3547567) (lf 15838953498) (lf 103364630364308)) (node (lf 106114751783081) (lf 1035913685866692636) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714383) (lf 1116979577060130846) (lf 16040714383) (lf 16040714383)) (node (lf 141303419117745) (lf 114361223086112) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4764852231) (lf 17114816699) (lf 130857722863726) (lf 4764852231)) (node (lf 15235063971) (lf 702645114081869848) (lf 8560181056392919564330) (lf 15235063971)) (node (lf 12416622761) (lf 1135039057157390448) (lf 12416622761) (lf 12416622761)) (node (lf 140202699514015) (lf 1008900880974020652) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1204243) (lf 141304358969537) (lf 936830095883141134) (lf 1204243)) (node (lf 92919941079177) (lf 1134999474403246120) (lf 1153049061915361384) (lf 92919941079177)) (node (lf 139100906021037) (lf 9298275989428408090648) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143297191) (lf 9150666026733141884986) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805780631) (lf 3522847) (lf 8191147083631627206676) (lf 10805780631)) (node (lf 25841409253391) (lf 139647305891912) (lf 25841409253391) (lf 25841409253391)) (node (lf 141300197728417) (lf 9298023790048298139676) (lf 141300197728417) (lf 141300197728417)) (node (lf 1135037413930598572) (lf 12013600776) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 105014166282395) (lf 3162463) (lf 9445498665645463912480) (lf 105014166282395)) (node (lf 7084346957107568115856) (lf 783718703803252776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698569875) (lf 8855211866882985787432) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 135803646017572) (lf 2056437) (lf 2056437)))) (node (node (node (lf 9740205152082650513412) (lf 9445872513900345131196) (lf 5903651732698609958920) (lf 9740205152082650513412)) (node (lf 95119098552483) (lf 1134990678310223896) (lf 8191246178216592326704) (lf 95119098552483)) (node (lf 105016045559979) (lf 9371648634557661675544) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025113761) (lf 9298239971626505338924) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 46732801187861) (lf 9482770506746634698944) (lf 96766553096206) (lf 46732801187861)) (node (lf 8560118005452542083208) (lf 864786795295408174) (lf 1153052362329292910) (lf 8560118005452542083208)) (node (lf 9298010295745849426076) (lf 7084306414808068325404) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731273269289) (lf 9150666030031676768320) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1270046982634954770) (lf 3244331) (lf 15838904340) (lf 1270046982634954770)) (node (lf 131403384971431) (lf 1135030260728823904) (lf 131403384971431) (lf 131403384971431)) (node (lf 15302557828) (lf 9371954881531346681884) (lf 15302557828) (lf 15302557828)) (node (lf 9372026984762366017742) (lf 12013649934) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8191210140627843072142) (lf 3309929) (lf 122056528871456) (lf 8191210140627843072142)) (node (lf 33538930286629) (lf 1026915282704957484) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248573974) (lf 8855301938875533361192) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131109) (lf 891811144321777712) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1138821) (lf 974951) (lf 1704115) (lf 1138821)) (node (lf 106113677910173) (lf 3219847) (lf 8560081973902582349860) (lf 106113677910173)) (node (lf 93696104730989123072213014) (lf 1116994971833925690) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123159665344664) (lf 9298194933431208296488) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 148437157003279) (lf 9445881518900173848766) (lf 1062942979674947592) (lf 148437157003279)) (node (lf 3154452519) (lf 774706006654812190) (lf 122058407919676) (lf 3154452519)) (node (lf 33539064504365) (lf 7895981166252251250712) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474425509) (lf 9298239972726016966702) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7822230218758660702340) (lf 3178765) (lf 6272586620770541846548) (lf 7822230218758660702340)) (node (lf 1417261) (lf 1144013270727770164) (lf 1417261) (lf 1417261)) (node (lf 12819226783) (lf 7084333436405832597532) (lf 12819226783) (lf 12819226783)) (node (lf 136904835899561) (lf 1144046255204073544) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 33537051025429) (lf 3359035) (lf 936845489851465754) (lf 33537051025429)) (node (lf 62125695672361) (lf 711654512695427100) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794187) (lf 9371720695450234617886) (lf 1794187) (lf 1794187)) (node (lf 141303419363537) (lf 1112477079225761818) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2483200005) (lf 16712016057) (lf 15973376110) (lf 2483200005)) (node (lf 123708011454617) (lf 102264246198330) (lf 130852890460196) (lf 123708011454617)) (node (lf 1515577) (lf 1135023663994601556) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452758) (lf 8264952087519248678956) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 114909770817679) (lf 70926889525345) (lf 1044949471886901256) (lf 114909770817679)) (node (lf 31339370061861) (lf 783718703467708456) (lf 1071986466974711878) (lf 31339370061861)) (node (lf 95507501207548606221221916) (lf 1080947480969412632) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 61029942616135) (lf 9150666023434607001652) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1253401) (lf 3424537) (lf 90169885884436) (lf 1253401)) (node (lf 103915728511141) (lf 1035933476740448320) (lf 103915728511141) (lf 103915728511141)) (node (lf 96718788228420168508112928) (lf 8264979100320919928860) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16846250155) (lf 9150666050922397696102) (lf 16846250155) (lf 16846250155))) (node (node (lf 52229017165851) (lf 3293511) (lf 6272631663363885400096) (lf 52229017165851)) (node (lf 132504104607919) (lf 1144000076923781148) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430990) (lf 9150593953745941037086) (lf 131956429430990) (lf 131956429430990)) (node (lf 9445818464107209818288) (lf 1044933530578911264) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 13355786375) (lf 2072701) (lf 936826796945555464) (lf 13355786375)) (node (lf 1351717) (lf 783709907374686232) (lf 129756332113962) (lf 1351717)) (node (lf 12953526425) (lf 1144052853481914492) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1116987273641525292) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 14161191059) (lf 141304224751857) (lf 84671925010446) (lf 14161191059)) (node (lf 128104447402121) (lf 837764098019508268) (lf 127558247841886) (lf 128104447402121)) (node (lf 139101174472885) (lf 6346391615862070296604) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076870068535266164902) (lf 1116998268757803072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268876937) (lf 3178789) (lf 936852086518677524) (lf 10268876937)) (node (lf 91277957943850287122169894) (lf 1135023663659057236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 141300197630113) (lf 1035913683047874588) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856897071) (lf 129754385678344) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 105014166282383) (lf 3342687) (lf 8191147090228696973344) (lf 105014166282383)) (node (lf 8855301943827497287824) (lf 1008898685172187176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531287650685304852) (lf 8412499016312405999656) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056439) (lf 806241101731463210) (lf 2056439) (lf 2056439)))) (node (node (node (lf 92918464454789) (lf 1153060609204256956) (lf 84671522357256) (lf 92918464454789)) (node (lf 99517413531813) (lf 774704907143184412) (lf 1044949474571255856) (lf 99517413531813)) (node (lf 138001394393259) (lf 8264852997332330070040) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821409) (lf 9372080991117006307372) (lf 17248821409) (lf 17248821409))) (node (node (lf 83418980840616371454885892) (lf 3195139) (lf 103363622961166) (lf 83418980840616371454885892)) (node (lf 32438747504683) (lf 1035923581135798318) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362592303) (lf 8412471988117571960860) (lf 4362592303) (lf 4362592303)) (node (lf 66527500738633) (lf 9372062987713613070400) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 102814874558611) (lf 3408175) (lf 1062971567783002132) (lf 102814874558611)) (node (lf 131403384938639) (lf 1117018061242564708) (lf 131403384938639) (lf 131403384938639)) (node (lf 1468229558448218118) (lf 9150620974244193681436) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 9372026984762097385646) (lf 129754385727502) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 35736342749213) (lf 3285391) (lf 140748226822176) (lf 35736342749213)) (node (lf 93091568025198314593337364) (lf 1144008873016803372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 1008898681950765096) (lf 14967038151) (lf 14967038151)) (node (lf 8389566549) (lf 16577331248) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1204359) (lf 2023655) (lf 135805256990824) (lf 1204359)) (node (lf 123705863954585) (lf 3539325) (lf 8560136017098110894116) (lf 123705863954585)) (node (lf 1515671) (lf 1080969473349779520) (lf 1515671) (lf 1515671)) (node (lf 136354475966616) (lf 9298275998224501112872) (lf 136354475966616) (lf 136354475966616))) (node (node (lf 96217938927759) (lf 70927023841393) (lf 8560081958509419560968) (lf 96217938927759)) (node (lf 11745435815) (lf 864777999202385950) (lf 140750105870396) (lf 11745435815)) (node (lf 68723570860077) (lf 9297933715856727310360) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081112293) (lf 8264979113515059462196) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5838675991) (lf 3293453) (lf 8191048004439824875540) (lf 5838675991)) (node (lf 3020251173) (lf 1008908580441292858) (lf 3020251173) (lf 3020251173)) (node (lf 1581121) (lf 9150368772665060474908) (lf 1581121) (lf 1581121)) (node (lf 1080992019110461608) (lf 9372026969911710318676) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 4093911069) (lf 3522875) (lf 9445525683944693301274) (lf 4093911069)) (node (lf 91882494649641645491191848) (lf 810733704497758236) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14966989007) (lf 8264952079822667284510) (lf 14966989007) (lf 14966989007)) (node (lf 132507057856721) (lf 16577151002) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11074183301) (lf 8389615675) (lf 1112516666208354398) (lf 11074183301)) (node (lf 8265006124671624773784) (lf 117657408987222) (lf 96768432144426) (lf 8265006124671624773784)) (node (lf 8120639541) (lf 1144031962760986710) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145188270110) (lf 9297996777246626889772) (lf 1576329145188270110) (lf 1576329145188270110))) (node (node (lf 114910844559497) (lf 70926621089857) (lf 15838806024) (lf 114910844559497)) (node (lf 57727649128457) (lf 92368305455144) (lf 15973613678) (lf 57727649128457)) (node (lf 106115557187765) (lf 9371909843336049639448) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608643271) (lf 8855301948771138011194) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10330320810210796666888) (lf 3195163) (lf 6494019607249497178132) (lf 10330320810210796666888)) (node (lf 846773498580123812) (lf 1144019867797536832) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 106115691323553) (lf 9371783744745506291740) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307900350637) (lf 9372081028500401651824) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 52231030431759) (lf 3457353) (lf 1062939682750627872) (lf 52231030431759)) (node (lf 132503030833321) (lf 86871082860574) (lf 132503030833321) (lf 132503030833321)) (node (lf 131956429430928) (lf 6420241649148895789096) (lf 131956429430928) (lf 131956429430928)) (node (lf 958563) (lf 1071944679626792992) (lf 958563) (lf 958563)))) (node (node (node (lf 13355901063) (lf 1711436586065756220) (lf 5682263782215928414216) (lf 13355901063)) (node (lf 29139809902597) (lf 83572212432920) (lf 15839084586) (lf 29139809902597)) (node (lf 16711622809) (lf 6641530511643681980440) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329633) (lf 8855401020266358947884) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 7748434236364146507923) (lf 141304224686273) (lf 6493992582353198022670) (lf 7748434236364146507923)) (node (lf 101716168319113) (lf 1026915282369413164) (lf 15839592552) (lf 101716168319113)) (node (lf 103915996946589) (lf 8264852999531353325596) (lf 103915996946589) (lf 103915996946589)) (node (lf 66527500755045) (lf 9150593972437638709312) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12416458905) (lf 3375401) (lf 8191246162823429537812) (lf 12416458905)) (node (lf 97318524510351) (lf 1080981567642140758) (lf 97318524510351) (lf 97318524510351)) (node (lf 9445602264933595480224) (lf 1144000075715379228) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1648379043718676526) (lf 720654009127665678) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 105014032031887) (lf 3514795) (lf 936857584882204704) (lf 105014032031887)) (node (lf 483379) (lf 1116985076229275688) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 8855247895680004816936) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 135803646066730) (lf 2056403) (lf 2056403)))) (node (node (node (lf 684626317392527492) (lf 115457138711704186634747966) (lf 6493992579054663139336) (lf 684626317392527492)) (node (lf 125906229469349) (lf 864776899690758172) (lf 127555160834096) (lf 125906229469349)) (node (lf 138001528610971) (lf 6346436649659320827928) (lf 138001528610971) (lf 138001528610971)) (node (lf 6913040483) (lf 8855301942174068244526) (lf 6913040483) (lf 6913040483))) (node (node (lf 117108525670547) (lf 3318163) (lf 9445624756539425865742) (lf 117108525670547)) (node (lf 1342104577880981547) (lf 1144009972192886830) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 4228341791) (lf 9297915703657241051164) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642281) (lf 1080987063388209224) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 120409073901723) (lf 3244337) (lf 87971265249306) (lf 120409073901723)) (node (lf 8781442908838841073806) (lf 1117019160754192486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 126457663250566) (lf 9298275991627431346204) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856913457) (lf 1112477078823108628) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 53330676293663) (lf 3457393) (lf 8781695102167609573408) (lf 53330676293663)) (node (lf 103915996881045) (lf 95667175882798) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1116985074618269736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 129754386006064) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 1335443) (lf 113643749955258445950943288) (lf 140751448465536) (lf 1335443)) (node (lf 88521223381137) (lf 3441023) (lf 13959987236) (lf 88521223381137)) (node (lf 1466519) (lf 117657408553032) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 8264925065921484406828) (lf 14698569883) (lf 14698569883))) (node (node (lf 7600770206283894702214) (lf 70927023808609) (lf 103363220307976) (lf 7600770206283894702214)) (node (lf 15503515811) (lf 1008893187278503966) (lf 1153035867104739398) (lf 15503515811)) (node (lf 68723839311925) (lf 9150368770466037219352) (lf 68723839311925) (lf 68723839311925)) (node (lf 134705812644005) (lf 9150449850652492824628) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10671562903) (lf 3260687) (lf 87970862596116) (lf 10671562903)) (node (lf 4094042157) (lf 1116994971498381370) (lf 4094042157) (lf 4094042157)) (node (lf 70922862567473) (lf 7084360458003596869660) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040960235) (lf 9150666047623862812768) (lf 16040960235) (lf 16040960235))) (node (node (lf 103914386186389) (lf 3408193) (lf 8560181047596826542106) (lf 103914386186389)) (node (lf 11216124835161333661736) (lf 954848892573876252) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040714439) (lf 8265006123018195828766) (lf 16040714439) (lf 16040714439)) (node (lf 132507057660081) (lf 792721498770374688) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1006706695) (lf 16980599003) (lf 1071984266676387944) (lf 1006706695)) (node (lf 1335331) (lf 131951060148336) (lf 8781442906086034505770) (lf 1335331)) (node (lf 3825541145) (lf 1144037460319125600) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 9150449846254446313516) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 936845489248256136) (lf 141304359002353) (lf 1062971566977695752) (lf 936845489248256136)) (node (lf 89464347826474012186542088) (lf 1026913083346157608) (lf 1071978771064406110) (lf 89464347826474012186542088)) (node (lf 103916399665325) (lf 9371954879332323426328) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108608413863) (lf 1144016568389795898) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10330428900450345582600) (lf 3359007) (lf 8191120062033862934548) (lf 10330428900450345582600)) (node (lf 1433647) (lf 126453166161992) (lf 1433647) (lf 1433647)) (node (lf 106115557171361) (lf 8412580074508629049372) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104127590573) (lf 806241099449761800) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86441664369572614550798350) (lf 3359063) (lf 93469226123296) (lf 86441664369572614550798350)) (node (lf 106114751733905) (lf 1116979578671136798) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698586323) (lf 7895981175048344272936) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 806237802793877540) (lf 811091) (lf 811091)))) (node (node (node (lf 22541666164743) (lf 141304224719085) (lf 7305577260705321746440) (lf 22541666164743)) (node (lf 88255274414894044227608610) (lf 1026904287253135384) (lf 103365904662576) (lf 88255274414894044227608610)) (node (lf 94902964506261946789871642) (lf 8264843990133075312664) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101321425) (lf 9298167914032467279916) (lf 15101321425) (lf 15101321425))) (node (node (lf 29139004465171) (lf 141303419248833) (lf 93468018163726) (lf 29139004465171)) (node (lf 128104984289417) (lf 1135001673426501676) (lf 17181802624) (lf 128104984289417)) (node (lf 7084401006900703232156) (lf 6346436651858344083484) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62129454243913) (lf 9150611986836148224064) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 32437673631771) (lf 3506473) (lf 999913476418420756) (lf 32437673631771)) (node (lf 105015240155279) (lf 1026943869671735392) (lf 105015240155279) (lf 105015240155279)) (node (lf 1867988) (lf 9371909845535072895004) (lf 1867988) (lf 1867988)) (node (lf 140203907735783) (lf 806237801317482510) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7010483411371519295630) (lf 3359079) (lf 13959954464) (lf 7010483411371519295630)) (node (lf 1532083) (lf 837764098355052588) (lf 1532083) (lf 1532083)) (node (lf 16443416725) (lf 8855274917277769089064) (lf 16443416725) (lf 16443416725)) (node (lf 1728691) (lf 129754385956906) (lf 1728691) (lf 1728691)))) (node (node (node (lf 756688309946753156) (lf 141304358887615) (lf 90169080578056) (lf 756688309946753156)) (node (lf 125906229436549) (lf 1008892087766876188) (lf 8560289146082511536176) (lf 125906229436549)) (node (lf 9224227824150620029082) (lf 8264898033328603856920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 1116988373153153070) (lf 15504007331) (lf 15504007331))) (node (node (lf 99516071190661) (lf 3514795) (lf 127552879132686) (lf 99516071190661)) (node (lf 102815948431523) (lf 954862086377865268) (lf 102815948431523) (lf 102815948431523)) (node (lf 8523341855) (lf 7084324429206577840156) (lf 8523341855) (lf 8523341855)) (node (lf 132506789404901) (lf 1035953265466703944) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 8043618172539944263818) (lf 3424565) (lf 936838892781600794) (lf 8043618172539944263818)) (node (lf 1450033) (lf 1135039056821846128) (lf 1450033) (lf 1450033)) (node (lf 180326886875206) (lf 756691603649003550) (lf 180326886875206) (lf 180326886875206)) (node (lf 1657395039200673840) (lf 1112482576381329428) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 53330676293657) (lf 3375481) (lf 6494019616045590200356) (lf 53330676293657)) (node (lf 9002857885867424759972) (lf 864790094165835828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950551) (lf 9298167911833444024360) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 1044938479656304700) (lf 16980549861) (lf 16980549861)))))))
set_option maxRecDepth 524288 in
private def p39680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41622c1c6d30b16020c359858306fe413c3d285b30b5e2d045618b7d15e202e430586050bfe0a3c5318b4b16ae10fc03081170582257447e89310276036407181a31509413e2c186b30b22162c0079395209e1e345be939f0ed54e9e47f8932a72b2bcc9d38af0a09f160c827939516f94efe5c1938f163d4ef632281e8a7772d942c7858b16664db44598815170620ec444888b0a26192a9cac799001e0de42b0868d0d3a174c9ca8a41077a0f1456e8b3305de2c7c9dd8b8511362e0c4208864a7770f7c40a88470fc14e56042924ea09f160c0079395209d2b5e56b825504a62c1256bcad704b22b329dccb2d04aa2b429d5c3dd07fd413e561904f274618245a0806114c54e8e007856088070f74201504f81060054007904f00f202cc97e81a3150a42c68d0818d22b9413e04280812162413c1a490888b071acc9d1808301024eac3c5858300ba4e9c5628b4314822bcc03085ad017629945b2822b0426087c599936d154e2a1c1c388b3102a2e0c41d888b0a1a2c7c0af9190a76f2b1c55a88b315794ed652e8a67116629529d9ca33276301845104583a74e160a97ec015001e053c03d4959810a257a2c1d3b127561e5c3698085158a2ddc5a1871915e60a3c2c18add070225644afd211062e48f24accac515e62b741c0828f010a020c00e800f049e0a0415e83dd12ae240c4b6898f12b2257c1778b1f08f64e3c97d850117062e1444d8b3292bf021491e495995ba2bcc1fb8959150e136c26084cd17062c7c59988372609256624283dd15ba2bcc0c289591706257c59984b7163e13d489bc2ef1ce320dc230c3d708c1257e5c180830a2e13bc44d84e5170a211c97e4959890a2bcc04284cf09862ccc7388b1f07ae0bbc22f818d226d160e042833b06721214127827d16160f5421982bf12b2257c47c88ff12fa26e41f683eb0b061fc43fa856b17062d345ac84dd0bfa2a1c0708a64a7634eac3cb87050dfe2bcc9d993b116ca16b452053b396de2b1400e800f050a2b7412a838124214ec6042801d001e0cec19c82870996136459993af91662e0a9cac70b0ac51ace9ca86b327461e2c9d553ad80c228ca9d5d3a727564e9452053ab810200540078a41275301ec05f53a78e160de29d2c081017e055406053a38b16020400a800f16fa4e8c03d80790c1605542d780c0a747162c0408a3f017602fc9d0c66d0b5d4e764ef8a1b12551ace9ca858f0b1602041b0878d15862df440986b300ba2d040308a63147e180c30583ad0b5e2d8c59880bd114e22cc1098b8116fe192c41d888c8d671e345a088130f1a2b0c1b0837f0e961b4c2c8858b06f21c043b38b75101e0a4451f83ad166210e4160895712ba240c47e89df12621acc2b58b570bfe180c5b18a63116607fc5bf813d10760454446864515494e664538b30a72b0214040800f06ee4e649ca939d16fa4e7e3808562a73b0ec43828a40a7330214040837716820ec45195395810a02041bb837f0da60de49ca8ac316fa2dd41488813101e28fc1d68b3108724e645b1860b0c0a17fc5318b4b16ae018408b856b0b760b042f289572737286c4df53999166229c5bf8b810a224e5e41d888aa72b0ec43858a4086f3003c2b1437786ee10841bc53938e4a4e460428245060d24a64f7892887fb0f741fe486f90de1f1c435538f87be2104240538d8ffe21b49c5c7d50d554e261ef847aa70f2004436538589de14b42079383a65226722adc817053e19fc36545578ab6104c2ab53819bda379444f8de8a6ff3b6c79188b71e4d4df6209842105cd4dee7738f3311363cd29bcc8cd0a0e22329bbc45305d1152e2a585390859279e2f7857491ef23dc4f35375889a0ba49b9c4210aa54dc640885e6a6df0d442078971140a26229b6cb8516ca229c599536b889a114c11d536985361b3a172c2e5082a0baa9b3c11f023a192c2c78020a6cb020405053638dc61bec560536185464d7e33c86caa6bb2adc3728b3ea6b72b643728aaca6b30e649abc911141e25d297fc081013e028403c80770256143c22992fea66715f49995355941a258a4b2c3590ed523c6478896505e94d4e0d69351808e022a9a7c7ff0fc14d3647b8968a6971e7c2da4955939a25529a4c7850e3e1d0a9a3ca0f12c94d1601f808ca687011c9a0c34501194cfe046930fa61e259299ec6ff0d561e14365533b8b3616ca99cc61d0b254cde2cc878b0b654cd63cb8742a6670104033533186860bd2997c2df00f14cb603c807713f7114c17149c1889e15623e1c7c3138228544fd49a9941a26a2995c40f12f64ca650d8984a64f0b4c03c53258d7615da991c0130ac54c864b18a0d121d4c7e023808ca63b1e1498dc5990b654c06289883b26014c664879317941a246298ac14508594c4e5068934a62324dc987ca0f1235254e4fe8952a61b166c050530b8b1216c2984c409081614a2983c7ef10a527564eb89d4a60b13b41eb82ef09121182981c5bb0bc54c0640a863d1182223297fc817053610b297ec8150a1a120c44582ed0e960d3a97dc50d108e11fa13cc5a7014909a6134827900414be627881f70a594bde40a876525eb0a8c36852f385361b2a091c5f70246185a978c3b506794bbe21883d504b6126c1f642cd85ba0b342164e7189da13bc73852ed8862121c29352eb8cee1ac2974c26704e2008240ec80b1039) (ReplayFast.packedGroup 6 0x42449ec50638102006c007907727ca4bf483188a51656182c3028a5527b22c9c59280bd00c2198c10d8227152e46bc53b50638102006c0078b690c1618149ec8a6916a22d1c05e80610cc6086c1138aab021a418c54553e59176228c59b52fd946222945225077a0ee182c30192fd279f29144518a38a5fb163c2c58649010602049d2822b27ca0eb497e814903c2068c9e788a315162aac5ae81f10c5247829e7c7730b22162c3b6858f0c922a7c5768b6916a61d4431692d2a0ef0214041808127b241dc9e780bd044a08641d683b90a6e08c42a1938927b6228c53f8a9f15da2b548c38b16a7b702140418a8b15562bdc570918716454f3e0418a21148a228c44b8a391486181451980610d6608a49d9c4d503491ace51a8a210036003c511810d0d66038c331821d209a289283bc0810036003c05f8a451442228c44b8a391486181451a8a3300c241dc2ab8663043a08a45128a23235f04348315077803a003c26784d3050228b45148253071e41da8c3c15f092a428e1779186a13b20542c8858b003a00543b582a7111e222c9f590698fb210b282bc43f058204f44ae89f912610af68d793d9057a415c28390830b064fa484e8b3b14ba01849d990a3010a020c2a19389162e28e41128219075a0ee453f8a9f15da2b540af82ef20d14ece04080bf1471428e04080bd1471427641793d90a0e02140418081115e428c423883b14ce2d14590806127da41b4844845d213a150c05e8a42a14722bc41793d90a0e2054446888b27b616442c587730ed600544f393b327da0eb41ae842d0be24fac9e78a3300c2428c51e856b146d4fb6040801d001e154c05f8a21148628cc26784d300c228b41408a2904a641f29f5c01b002a17c49f553b3810a020420e8f4506e60eb49d953eb839a04b29f4d3d9102a1dcc5b2861514ca185c38d871d168622bc40285bd0cf201845c18f4527bf20ec3f053d9802a003c03d51af857a415c28385830ee6020c0408015001e113c9f4814902aa01e40ef85590aaa0ee41d693df27b22d9445791aea7bf20542c8858b111a223c3ec93df0ed546be042801d001e2a9c56e8af31706133c26a84bd16160a045438b1f04a607c417791aea7d3420c82b93e5057a141c40a85831482180c843888d107628e44578a42a7cb020411580bca5ef2d4c5b0856b1675421e2c7858b0106020400e8015001e192c9b3821503bd0af682b85072106160c3b9858b01020054843822f089e182c30386010e361c742ba855916b22d3433c837f25ee2bcc14782bd017a290215ec811102a1b4c041808100ba4bf40a481df154e046c15e8957120626fc9818625111a223c3ec93df8d7a10b215ec2c1057a10cc1278b0b279b201c2015087802a003c03d90572106020484380bd1482421c283801b001e20bc3028555278e04349e693cf810202f451053cd810202f49d68081017a28d43598a22a78f020c00d800f099a043c0d150878462198c10e82291482006c0078605021a28845198a35144a288c030906381c6413282bc583279a4f7c9e793e50cc64f1c843504d810602048269063036a415a9f3c8150a22223444787d906ba10b2843c8150ee602145998a650e3a2d0c1c988b100c22e0c41d87ff111a2194288850d0e7e2bcc58f83c915ba0bbc84353e5845a4f8e3058a40a7bf005400793d182aa01ea9e7c5832796430c41393cd21061dcc9e793d127bb4f241e453db8e020de29e8d3cb10762054288888b111a1d941ae93d1105e163c2c5800f07464f6c9ee88bb27be192c9f0c5fb0ac14f7e52e8ad5003a006c00781cd041a10b453f83dd07be12841408b030216137c12980e122514f764178a55165e162c00a8577164a01847a290a3085a15ac2f88b28a7b7163c2c5821327ab180c32553cf810202fc9e853cd902a420c2c193cd0a224f5486193cb107622349e793d98b1e162c0418081002a003c03d81490c06077c32553cf810202f49e7808127af02f451853d5a79a420c2c187730102005400793d527ae209c305807b017a0f4451888b127b14f162888815111a1f649e253d9810202f49e48a42a7af144440a85830ee62ccc4588b831076222c3b2871aa7ab020406093d4a79b420c2c193cd27a24f569e38a40a7a718142b053d194624f3e45d8a38a79b160c3b98081002a003c05e80c100f60f2484790c3104e4f249e5d3cb117622bc59a53cb965622c45b353c9907621941998868a1872ccc45d8b64a11f003c84850838b061dcc369858b0b6616bc336865f27921c6c38e88172106423c599839311622e0c41d87ff11122194446874b0eca1cfc275850d15e61df456e8b1f051e27d4177890312da0d3a847c7730e36205c5a18591010a020400a800f0a0e4de4447884710761d9458f8af3218601ec53280bb00c20ee456e874505de423a861c7730b220214227855907722b743a282ef24ad420e2c187732792162c2d7866d0b66003c5c288a51666420c848c6070ac1420e5c28b430ee61c742c8858b010a020400a800f00f6299405d8061075a0ee4579876d15ba1d44848831721861a6c84153c98ee6162c2d793c78c0a4e8a9e2c0830102006c00a8511111e07941ae93c3825a10b2359c0e30d654f06153842ca73f020c00d800f021e04340d284d7099a0f229cac0e320b34454827c189223d1ace04190570312)) (q (ReplayFast.packedGroup 6 0xf5c3ea88190bde17c444186c9085a2ddc1468abaa26f020c040812b27793ff6222880907ba007400792469fb71f0c9f68b7d16ca0f742c7858b010a020c2f09137084a1f3c40a84830c922e149b68b1f1132189c5c18fdb1f32133c22e8ffca7db2d9440488af1146430c5c18b85099e4f7641d8868a26f1f0c5b2880907ba179c15e801d001e4f742229137170a22645c19247899e0ffc43787390e7a0a1289bc811101202140408507248e299408b93ed1116211c58f898715e60ebc1bb498787ae10fc22283dd051e13d42078985130e240c47c892b132244dc2aa840103d64fc606c8138a7db29945b280850ec62bcc9f684cb099a12dc56e8a87163e0e0417781fb246e4fbe2a191bea7db111440483dd0bb6100289bc4f5090a133c2658b83226e2b72923c507088a178440483dd0b16021400a8101210e10045a18575111e132c25b875f0ec62b7458f8b7715e60bbc2b586e7248d4f762f08b6510120f742c58085002a2ccc9b693bb11661d7c3b18b8316ee15ec579883b05220e1c27793dd27da2994080840116861364261856b0dce2b7458f82ef248d4fb62f0812f0c294fa63c38864a7bb10e440885e116ca0f742c7858b010a020c0408413082e1124241888d14ca2c7c325811703fe0f5c0ef840f130a240c4ce852509162904574c20d150d1f0e2f382bd0b16005400788130f86178457493b1274618243fd86050aea2bf4528807b10622c0c030841508a22c4c57d8b071176229c3678b090ebe2c3a9ecc83b10c94ec640987fd089620c2574c813057a003c57488310ff21fec2b353838ebe29825bacb75027142a69cd892aa0a71ce44324b75a78224b2574c45708a21054209841107ca1f0c40885e11026179c15e858b003a0054007807b0aea4e8c30293b1022e2ba40308b1316ea2cbc840828727062cb25bac0610b1600542ba8417082a104c2c7808301022dd4854864903d2414c8408b61114e2dea840c6790d99414e1f2801d001e0a1c82986f316e6229c5af5053810602048299071217a42040da825915412dd60078b7511762d8436686790ac52dd61f2801d001e2dd43668679050e2db49c1c25925f942a620a8413082210cc1ea808501062cfc5b081ff116604f45bc892b1076240c241888b130a2c6c3b184ed15de0a3c2074b3f8ebe1b3a589c6e70ad642a2574c43307aa02140418b25167622cc45d88a703fe2d145a08b471076120c4458b130ebe1d8c2768487167e2ba41488387081e4e0c29253b18bc2162c00a8575010a020c52a93b514ba295c45d88a714c629a441d84831116294c3af876314c2293c373856b070e42a4934924727620bbc1de8a4ca78b267c9e0ca1512f94ede20b8413010602040ef866303d1418e423888c96ab10cc1ea82b5055a4cac1f84b399206261420747c3801e4f4c15e8813272a20c4831840d0816112c22b8451085e104c2f393a30bf62c045948a5b16a62ce43e188b31176229c0ff8061090e2d6c5ab8b5d1076222c3b1875f15d62d541c386e70a4a0b044d0895b940a256a9cfca1b13bd4e563fc8378a5fb1bcc8405119803a0054445888d0ec61d7c2f893c0a0c7204c2f38413085e114422b9063274617ec3028b391652296c3e18b5300c213b424388bb1166229c0ff8b5716b62d7409e883b125e222c47d876313422bac1c38524a0c7112c22b8451085e104c2088813010a020c5288afb160217fc57e8b0300c222ec45988a703fe2c245868b0f027a20ec49584831116240c57c87630ebe26141eb84ed15c62c1c1478abb901e103a3e1c413082202140418b150906211c4208b5d11362d6a2f3c2bd010a020c562881320c62b0c88c8abd0f862ad49db88a70fee2b24418883b0822104c217845708962234445848314962ac431287630ebe2acc0ff83d5155e2b04276880f0526179c55d85fb0c8a2ae454680e5022a04e455bc40f265224aa2f3c80f022e103c4c588ff138a179c2b58ab68f87446455e90631586204c0428083003a005422888310f8e1f343f187f90fee1fec3fe8abf158e2ae4558889907aa2b24283888d1116120c31287630ebe2acc56082a7106e203c33b842d022617c455d85bb0f864c0a88cd06315860054007860b0c0a17fc525807b15722aec08b9119144d46be15187610d9d446604085ad017a02fc0f582310436089c1bf83bd156a2a345368aad087613c407184a10272149484ec92f140a2682831c813002a003c8318abd0c16289c03d9077213a2ad422888310f8e1fdc9bc8ac7112e2b2284ec813116222945638ac90fee20ec4188413111941de040865f0cc602f2831c813117622bc55a8ac708a2160e3fb8830857b160c15e8ac520c6427483b8a2693ef27e44fb509d9026182c3018abd117622bc55a8ac72107141c41d9087111941de3b9906320ee209c417859101024f6405e80bf21062af445d88af156a2b1c28383ad0772150c41d909d10ce1c043a150838ee6006c00a85ff0462198c10d8ab5025a22c49f393dd158d41de417858b010602042d7866d0cbe182c30285ff14964f6455c80bb278a4e7c0d1939514d9418e3b985910b16020c0408ac91146229455e8ab50c16181452593d91572289c11880bb075a1db4557939f03461d4453680e3209e446215ec58321060af48318b85114622945b28b33148202040078231017a) (q (ReplayFast.packedGroup 6 0x1b94148838105de13d41a7896d12e2240c47d89ff13c6208c3db86b0a42f094ca0586f70dca44bc070938314c5428e007801b057a2dac26a84cf021612f45258abd14da2ac445a889f01c22b249f98507107614fc9f54b6b861e020c00e800f25fa428c45a88ab113e511c5b58ac715662b24437883b28921ce443481a7050a2afc4018a6d1562125412d921296d70c3c85188b51156227ca2392fd242e2c84591850716d5485e18790a3116a22ac44f9447003a003ca25944d0a0e2dac5448495241e154c2228281281a094c909520f878a290a5b5c815061e0074007886f10761ce4434888b050a200c3af87870f022b5c90786e50de22daa907d20f063e485aa26c30f003a003c5458b87092a21bc39c828516e60954909544b810606941128a450106069411281a71486512600d800f107621a44008803021d511e2c88b8116fe21bc41d874328731ffc43450a3a88e50e4851544596c622745b450a3a5fa2c5c55e8085010629fc24a944516c6510ca2484450aa614142818a9f15da057c851544994fe2af4187801d0036003c1408b030216094c8be5447a5fa2c5c55e8083034a155c53f849528862d8ca22c89d11521bdc5b48b67281620ec9fd8b02a8870f1451c5441878a2912a1fc8b5113e2e041dd8ae0a827135426e9412a87b07d454b543b90065062a1cc225147150de09e9435a74e2822202c3dd080950ce5258a5114c6294c247940b0e721bc452f5431947628b451786f1285f123ca05542d913e2284595542b8ec60dda9f5c085003a00545258ab315622b0c5648a6d102a2234070888b27d61d7c3b182a7155e10b41778f7ca5fb021404183df25f945f60419129031a45f2a14c3b91471509e1608823284b25744fc8a06a847021400e800f066e1cfc1435421810a2e04a108ae0a8330f742228400a8075064a0154218e7a0ceaa0fc73b050d507654283bb14dd506e52683bb14c5506645a889f11722cdc5688b3110761cf44335417890a020c0408afb15a22cdc52a8a7707aa1fac26380e103f62c441f7910b12fa057c47c8a97125a144c0ef81130271505626784d928272b4445c8ad4a823057c1779174a81f2af44558ac6a81b2c0c4558b0ca817110440583d50fd6094ca04c82307da501e9e08a00a80b500c5b388ad1655500e45588b91669500608f93ff8a26077a9fcc11f130f14140ef41e183c2108c0f247c3877a1eca15ec7c301060af44c3926983462a1c841d3f303264fb24c3c5db27450fae40a9082857b003c1f582bd0bcf17f42b042bd87d61f0c15e85e7130e4fe45b2858b002a003c5ac84331666430c9b693bb11662df45c1875f0ec620ec5bb857b15e60e1c93493ff10ca1ffc2b353ff801e4ff639c8566a4d320045a188650ad61b9c3c39268886708ac52043eb8f860af42f3898727f218543e185e7130e0af49fc83eb150e29945b281eb1616020c00d800f28022a9c08a940327fa2ccc45984f1170620ec21981a710d2177408744338866121426e8add071a14944d088fb125e4ffc09e5403a7fa4db2a00c20f28010fae53281eb161610cc0c280e1277e0fac4be88f9125a04e408b811514822d64553821928034db489bc513226d0fae242843307aa02141f583ef049e094c12c87f115ba2dbc5c184d30e7e08f48618339077a2df29fcc1eb161610cc1ea93f9150e500453280e1277e1214a01892d11f225f41f583ef049e094c12c87e30fe22b745b78b830e7e4e2c4325403827e4ffe0308b42a77f2a1c585808501064ffc2558491277d50061168a40a7ff2a1c585801b001e299408580e122a14ff61128a40a7f7200c43453f9844e29029fbc90113494fd61e280c0a7e7020c82c53ed8106447c0c69176930f261c9d153bd8a0e1562923d1a5031247a27edc08322ca06348d24abb940a24ba4c3c3dd0f86179c15e858b010a020c00a800f10122aec30385f914ca2d0c2ba807b16b2045c030881116262ddc7ed9247216a261c58f92fd8a0211ea923c061101212dc58f90b5130f205c37c86f316fa2dbc8d7908115e610844c350979012133c4344fdb8f860af42f38abb0bf22d645a1858b002a15d4007860700f629940308b1316ee205c4088117101200745998fdb170a229444d84f316fa2e0c8d78af3051e0e1c84b886910ca136439c8add16de0a1412a92fca12f205c21f87d510821b3458f841507ae103c4c289031256255c09d82b901b2093c2014fdb8f862ccc15e85e70bf22d645a1858b002a15d4007860700f629940308b1316ee205c08b8fdb212e1d7c44587d50d91425e15e85e70f86181c5328b430bf2162c00a857516b2045c007807b00c22c4c5bb8b331fb6205c5be88b10df20e4c5c1909710764f24446907707a13f6e40b8061084214442898b3f15e62a9c5be8389051e07cc37c9056957720241ee87c30bce2d949f68b7d1fb62d6440c85fd0b7a2d0c532806115762ccc9b688b303fe2e0c41d87e1248e14442898af3154e0a3c1c3811520ae1b9c3798b770cf22dba923c061103244dc4458aa70ebe1d8c08a8b7715e60a44373838720ad2aee2f387c31fb62d642fe8a65087e2d0c030881927da2df45b2880907ba0af42228ffd170622645c285072232211c58f9137154e04540fa813d1256240c4c28abb111e1d7c3b18b7715e6203c4c34abb908e2c7c89b8aa709ee) (ReplayFast.packedGroup 6 0x23ec4ab897105820d3c02e874b20ee223a846c9e3057a435ca3582312852020400a800f00f602ec1e28ac3154a0454846546d81c64fca846c381051e278c11894290a0e508c15e8443102a202c0428081002a003c03d80bb20ee0f1444793eb154a2d043a583d705de13d437d8061211a4dbc0d99056a8d7141ca1184431016289c5218a2f0fca125c41b82ef09ea11844c7890313fe208c37d8a32a853020c040863d03c14f0e40a801b002a222c4469119289618f49e15423810a020c8bdc3df108e120a86bd3ad0a0e278c15e8a671152298ca288a4f281a2934525838121ae0f1451050d7949a292c0418081003a003c2ac8445276e0a045288a4904a6435c8d881ad22f54eb64f182bd01020054007830f275a299c454941b281a01ec05d8a20a81b08c451053ad801e006ca0684cb09a2042c25c848513c60af422193ad27d60f5ca3587eb28da0384a2b83ef046225f447c8a01147e508ca14546d951222a4542546b961a22a458453ad801e006c26584d1021612e42839451077650a49d68559276e519c5498a7328d307b49f654678886202c1ea87eb28ae29c453a8a6b051e13d408a840f130a240c4ff882328cb1bec53c545781c24fca9d6c00f0036042c00a86630462087403a8a23145a289407093ad209950a6007801b02162ac453680e127e608c4513540d8a0e0af4a2b940d158e22a456183bb2851515e1878a671152298ca0d9429959a11142a9540d857a141ca2b89e3285211142aa855307765032a31c117022a2a72a14cacd28aa0a3ca148117022a2b4c4548b57226e2a92a2bc08501020e841b984150aa5515657888a915e92b3604283bb159a0ceaa14c44125fa202c04193eb07ae13d42078985120625ec4ff940d034a508c5bf8b09150a1f9424980e107dd508e220880b11521bdc58687eb10455036118932b948622a451f4acd810a007400783bb0e760a1c19b49e3857a021400e800f13c62b3455e8a5d15aa1104a21945528465014a23850728a20eec576828f26560cec19b85530e761114143532b96ce1f94a02880b090a132c26884b9281a29fc58b83d501c213d499583eea8472b54a218a5d157a007400d800f1076508c59588b716c61cf44358865282a504c3ff8b0314fe042c1438b5f01c20964897542389a621bc43488032852508aa21d45316d22274a16946316c52b364f182bd116a22ac44f9457155a2b34a1f944315c2134ca104aad958e2ab4561946389a6518639e886e959b515c28382bd1156278c4058085010611045668adf288e299ca288af5051e2b4c9ad946128c624ac4818985081e13d459083df097211eaa31c083027a04ec0f581fb01b2068c5445461810a020c1e983d507ae503459084cb08f54d6e0308b4495a7045c08a8b5b226e2aa2566d457057a22d44f18083003a003c41d8acd15b6134c97e886f289221a40d38b1d0e7e200c542828716da2c24248825924252b36a2b8507102a20ec44589e3057a206c00e801b001e1d7c569861110023ff443488652826134c39c8781021629bc526935b05022b3456b80e122612b4ea2b8507102a20ec445875f13c60af40408015001e44dca308ad3100221a4432807b09a61e1c3c280bf14515186283881507ba111488c4ad38106007400d800f021e518443781a70e7a1ce43c08ad314de4d6c1408acd15ae039c89854618106504c25e84d315a629bc5678a8f159a517e073815f2229515e15e88b9113e22d44f1881b0036003ca028ad116622ad459b873d088220ec435886509ba5054400810b0c22505c89b823693c70af44f1942d28ae517659b88b916d1515e15e89e3280a20ec5b58abd14ba2cac45b8b6328ae0e34220880b281e2c0c401886910ca121426184db0e722c5c53f8b5f09da07e43f385251046516e4d09459940a280aa07c49b28152dae15e940510760c3c0428083116a22e45988ab516d62bec9f7940b090a123c9c78b10a7df205436986e50de22cbc59690a38ebe19e4365842111152dae220883b102a202c2c7858b07ba200c432873927722cb437887e71046280447c89db0d0e19d433b87e1165e1d7c44588890a2617a432549e3857a2dac4f1945328b222ac85184cd096e11149f78a88a147511ca29945115ea141c40a940f08822dac242940d21460f543f5825328162a241f686e5097625ec5bc8b2112061d7c17784f5131e222c4198460a8b30af44f1940f16d61214a2c940d28ae502aa2cd453099a12dc22293ef14fd515e37d8b3aa8ab045c08a8b53226e2a7aa29d44316d222545b354439156227c5c353efa88e503c04294431156299c59081fb28a22bd417793ef289d51460428081075e50aaa21c507010a020458b94430a86513ca158aeca89f02141c082ef246d512e00e80150ebe1d8c1535443a8861562a23d44716c622ac5bf5447915222d45b353eb964222a458e50a3830a503c5b58485061e007400d800f0502042ca0684e727d6485c2808815108e222a4f1c2bd16d61214187801d0036003c26a84cf097a0a0408590a327d62054283883b13c6222c53a921715f14fae007801b02164e0ca23889f14ba4fac581544794d22c3c9f5c0e104a644ba9c1ca7f113e2a2a4f1c00f0036042c40a85071076222c3db940b242e1bdc3728a850ebe2a0a3dbc74b0882202c58188b516121d7c3b18b0715c6)))) (q (q (ReplayFast.packedGroup 6 0x2a7453e9448953b020c0d1946914ed29f652a8085010629f457d84db098613641fb8a7716222b440f6815f22ea0c5c8b94a7d890a006c00783e52816042c26e8ad094b31bdc41d801b001e2964a318aad14fa200484b88691526121426a84d302162a7252cc83b102a141c4458083157e51242aa81a510d21114523880114a24fcc0738a58957f007400d800f090a135426784d30216291c5288a4d0502485a556c6f71076020400d8015001e045453e8801212e21a403d848509aa134c05e810b145a2a76a2b940b14dd29f641d88150a0e222c3a594230882006c0078a7d09aa133c0868aa3155a0f543f594570eca2a745414a7d8a0e20ec4058083289215540d28869088a1f8c41189ff120626fc551945714f64c0c53e4aad8106068c267946715472bfca368a7295370d2c0408015001e2a6a550c081002a003c45b8a9b947e01ec05e49df907620549bc888d111213ac28685130a221d2c4358a9b13be295445b8a6295372ad445b8ac293bf0454221880b010a020c4ef87ff10ca1cfc1e48a9b116e2c745788adb07ae0a3c1c382ef26de46140da923895372c44573944f15a1296e53b84db15f5277e4058a5b116e1bdc5888ae7165a0f5c14789de94b7202c58e8af116da0f5c14786f113bf1f9c86b486b952e22dc552434b9076205400e801b001e0d2c0f586630cda4de4446888909d6143428985110e961d7c52d89df155a21ac40187ff151a2a5c5518a9515362a4c0878aa1050e1b9424380e5281e0964547912909ba1cf458949df9016292c52a8a4f14b22984220828f070e1fa4372882313fe280c48188fb13be2684975852514be12144c5c73910dd21ae3368a5b0e9607ac405801b001e110c08a8aad10061ffc087886b155e2ae45608abf1562039414986770dae04e49ce86b090d70074401800f0ffe0a1c3f18443160e262c4358b13044e1374a188a289627021411984df077a0ce24c5c3d50ffe200c3f180830e7a218c56b81a7131603848974aad94b6003c9fe886494b7162c0408015001e20042fc886500f615d43c38781017e28cc51b8a27144228f40308b12869720ec0418015001e50a4556834b0fc61f9c3f5886910ca1ce45968abf1542297c58281f309b6130c03d8b3d15022c64030815f20cd262e220880b14e22a0c14786e521ad0f1e0418081218a44840da910a86972ab4a14883b102a206c40580850102262c275850d0a223edc44486250cbe18ec52d8a4b156a2acc5578a8d0886518c1eb81f30696240c49589ff027a208c02e86d3017a1ec43d4873d078d0d2e49f89850382103c1a3834b2389296e41d88151036262c7db88890c76197c288850d09d62ab4a14880b08823d5c7cd882313fe240c4c28f9f1492293c52d828f0236103a7cfc83b102a222431d942928c63e7a7dbc423107620542c58015110e1d7c33987850aee21943e588010bee184a7cfc4410a2213aca14883b102a202c04088890cbe3e6c41189ff1412240c47f89851266103c1478ae7152207cc09e805d017a28aa7cdc6d30df61bc43d4873916793d5e042808107aa0f5c5888a5315ca2a5457c838703e6200c7cf8f9b1eae21941a487871f6d262e5569429107620544059423111622343a5875f0ec6189432f863b1316110ca31935b26560f541eb8b0716222b9454a8803070e07cc43287871f3d4d6e0418081156a2acc5578a8d15820f5c27681f30526103c4c28989120623ec4958943027a04e40de805d01b2057c05e81a314452ab6a1487731076213c40a880b0102141c9bc94512846222c312865f0c761d2c3af898b0886518c4e2935b155a2acc5578ac105de0f5c27a8293081e262447d8971069e0dfc0608a26a6b720549bc863b28a2141ca11862511161d7c4c5946308861d2c99583d307aa4f0c2228b06a657202c54e8aef16360a3c27a840f130a240c4ff88230df64d7254ec80b0dca0a4441189ff120626144df89df081e1ac43df85e3162a13dc54e4b0790162b8c5838af9051e13d437283d721af103c411898520af286c4ff49c58fc61f9c3f5886910ca133c39c8b049317202c5258a49149e29845298a5b08820a3c27a86e507ae046c20789851316240c47f89ff138a208c3dc85e2870b0e1415e9057211b423445688a9166142365bf88b71669415e4f182bd21ae42349af8ac714ce2cd41c6946b26b651542208ad3102a202c09e9057125624bc36986e50de2240c47d8b7916e226144d0875f26564d8457a546b83d607cca148aa8a8ab0214040828d05220a3c5bc8af5284f1d7c288837ca6bf0af40428081115a1f9455a8a55284e4ee49af837f070250ac57353b980c22c929afc4411016208c50388fd12ba20549fa82c3051a0a449dc8b2f0dfe1d7c9af5427956a1bec59253f58882202ca1350d7857a435c9f5ca43115a28c29d6c9f912b94ea60428081074a50aa995c08309de0a3c292840f090a0f4c1eb92fb1641435e4f18081002a003c2d683bd2751423656888ad15bd0e164f182bd01024eb41c28adf11522b6c514823121ad0e1628389e3057a0e14846932b057a278c2838385211a5144515508d810208c4846945521af16b49fa508d810a02041d690778ab210541b943858a0e508c15e90d7088620544f1880b28d642343b988a9070a4fac5638ad307ae0bbc27a828f0dee103c4c289891206) (ReplayFast.packedGroup 6 0x3840c98b0d027a11144048931080623f4127895d05860dfc521823110eb16b4060486b8f722a245a780e327e608c452147b9810621d2359c0bd0886202c0418ac9170e22b43f28b370d6617e43dc8b4716ba018437d81171046282447f8933027a07ac0c981a315151ace5a8886b01ca038c58786b3151521ae041886b10eb08a40d1486b8106020454593f3222a4324331821d22c606d455546b3810608a426681a082270af41a58075017a278c00d800f01b2044c5648b87115a22a43f28b3717021acc3dc810d04521334a2085568f73110c40585f9168e2d7403086fb022e208ca1a813a8d67020c00d800f02162c3c11481a5168e121426886fb070b502c5704113857a0d2c03a80bd13c6020c00d800f113a228444a8b7f166a2b1c0898b0d021608a40d28b45090a134437d940b15bd044e00d800f0226043411484cd241e155a089cac701b2110c4058015001e17e403d8b4516b6018437d8117216a04ec4958933120623fc4df8a0910461ee43f385e516e215ac37f8b78817b299c44a8a6880eb0d2c4f182bd0036003c1c281ed00ea29a444e8a63017a042c7fe810c817b2a6ca068a511496295c37d80bd090a134ca058a4c817b4bf42ab886f2866506a03ac9e3070a07b41a582bd1016110c03a8113153602f40f58231043a28b43f58a271446291451280e109fe04545aa8139286a208a05ec2bd13c60d2c1c281ed00ea02f40898a9b0d66515c55140bd80ba0204545889d150a288c2d680bc8d670e140898a9b00ea278c0f685cb10ea018457e945714f1044e4f1838503da006c0078113021507b61148ac0822701d41c2834b13c60af400d800f022608a4118810d1ffa2ab40308a26822701d41c2834b057a006c0078ac1021a172c7fe887500c22ab203ac2bd08860e144f1801b001e01d43598ac102260364085810d0276133c22285f90aaa1414a31411393c60e1415e844300ea1acc560808301022a6c0f6813b022604549f9898714d507b64f18385057a110c03a86b315820d2c041808103da4edc28281df0aaa044c24284d314fa04f40c98a7314de5194a0541ed8886163c2c581ed151629cc44e80e5150a29ec2fc8653144616b433941ed81c22a4c08a81ed02791ace0f58229043a04fc09e80d9022a2a6c53580e1152501d615e8443070a0d2c4f1880b002a003c496893311f223fc4be8a0910d6172c3f4882315e22964114823100ea1aca52cc5cb0036003c560810d15362962578c89d0dee2b2252cc7e90886172c55183d528ae039453683ef07e21214129941d0aad21ae1c2886b14b22b0400d800f021a29ec54d945715fd2a6e1ee84cf088a200c2004a5990d621d449988ff14120af422183850696278c40d880b002a003c400807b14b21dcc44e86f7104642d43f5871d161e0f74267844507fe1a6c4374a59958229645458b810bb63ff4a2b8b0e94b32b042fc8a5915352b0604193b294b33ff449988ff1412110c4058a5914e629e43f586fb10452a6e49988ff141224ac48189bf0886202c041808115422d5c41181170f72178c312862d03c22a9252cc5f9126623fc504892b120626fc221880b0106020400d800f1ffa042ca2b8b0115fa045c37d88230f722a6c2f1862503c121d61c2834b057a020c00d800f15922ae444e8ac314fa3ff40d28a5890d70e144f18231144e278c1c28231043a0d2c15e886b10ea2d4444e8b4a90eb24cc47f8a091256240c4df8443101617e4a318aa110461ee455f8b8116ae21d45524abf913a2912556cb47113a2d02550c6f70df62d02435c015001e08c403a821d0452198c49988ff141224ac48189bf0886202c00d886b1542208c37d8a351ffa2bf454c8a79021603848264aa1843a08a4405801b001e1ee43f187eb1536043457f84cf28312a6e2fc8ffd28c62a4c58088758c5a178a435cb5115363ff43f58b0e870b0d2c4f182bd10160054007838503d621ac45b88a1087a2e045648a6910ea2d442fc807b168e2d7437d8061022e04f44958a9b12061ee43f389bf0bca2dcc2b58b7b0dfe42d243ac43d03d61fa443a8a9b027e04f40718115151608445554a9b901624cc47f8a091046296e37d8b4690eb01845a3486b90d6278c1c2866d03d60d2c15e8b3714aa2ad444e8b3110ea2c9c4ef93b90fd2110c4058a5b027e2cb449986f111fe282441149df8106038c4ef81a714ed296e3f4844310161ffc39c886f10ca1214419884116220f5c27c89df027e24ac4968933120623e447f898f12fa282423083ef10462bec36986e509b21ea45978ad10ec20bbc57349df81c6039452d4875913a2cc4221880b0b1600542fc8575164a2ca437d8061022e04f44958933120623fc4c289bf1412208c3dc87bb0fce178c2f28b2d10ea15ac2078b2f051a205c37f908090d7278c1c2886b0bb6006c007810d044e28c2435c9e306960af400d800f1142176c086822714890e161a589e3057a0e142ed80830036003c086810f09b606921c2c08301020054007838514aa2a7454b81e10cbe01ec9eb43858106068c4508a69151607e49f6434b857a278c1c2834b0106277c32f8663154221ac5258ab50a0e29f4a248555034a11145369457156129f6525801b001e13542678a5994da2ac4085945690d70af44f183850696277c32f86630c7a189431d8aa115361bdc52c886b14aa)) (q (ReplayFast.packedGroup 6 0x2f41ee844710060ffc13b826f0b221d0c43740bd801e02f42b04a7d911a1acc534c5110ed5296e52d8b6316fa22e45984a5ba186296c45a8b2a94b722dc45c8b6294b3006c0078111210629fc53b88b9150d257651c88b914610e1652c936c817b01d4041801d002a003c40080bd10d221bc0d381a50f9e20ec07e895d070a2964226822513161ce439e83c10512154c210807705c1262ea2288b5113e2e024aec0750b22162c042845510621c4438785af0e86262c19b83b313c62cac4ae8b6893c74f949cc8b809317020416c82d5017e28e452288a3147d0e160418085271e163c2c5801d001e2d9458f8b0b170a4db4451820f16fa2a9c32787390e7a18ac5b78add0512096c2479214817b20040418085271e02f49ee80750b1e162c00d800f070a4db440984550c1217ec418810b0c921c4438489e313162cac4aec8a516c50e1603a858f0b160054226838512ba204c30485fb106215d432487110e12278c4c58b17160629fc52e92f7092203848a649e38b1600542ba8b23161e2a2c5ae8b4714d22dec24880e10ad645324c5c8a314c62d5c5848a85163a0384313849122a52576226858f0b16020c5b28b1f16162a1c5c2849111462df41e085530a0a2a9c32788fd8c56057c8cd43eb8d32158a1c2c0750036003c0858609029a2d945c2855711460f045be40bd9002020c042938f00ea163c2c580810036003c47e80bd021617f40a683eb0c92155c53e81e1074e0f049ed889d113e2d8a05ec80111fa01d4434886f10764e0c05e8b03113e2c3a05ec083010a4e3c00e800f070a22d444f8b8116460f0439c873d0922508414480bd16e50e160418085271e00740078b1716d2124444e838492af22d451c48fda7ba29623dbcb0311722bea1c2cb630e721cf41448b5f15aa02f612d917c80eb021404182bd017a292c49688fd1172257403a8a59156a20ec1c2938f16224fec57d895714ee1edc24888012816500a4abc08303491ede5938afb0036003c53b81110922039c8a8438594960af405e807514b223f445c8ab5116a2cc44ae838515f62daca0a4385890a1104405808507aa1faca05882315a2280439e88f912fa0fb41278339077a28c203ac95d057a23f444f88b5125a292c05e8075089e0e145618b81102a141c41d94231116155458e848509a6133c56d940b0f6d0e164ae82bd11fa227c4968a4b109e02f403a80850106262c56483851536133c07d938f0aae2c8ca26943e870b227c5648957161e12142698384937f202c3f493031046415c4df495d857a23f445c889f116a24b452580bd00ea25744f1898b14b62b224f1caa11585262e227881507d6141c41d9137111615644f193e892af0214041938f12ad257652c8b31156a20ec9f74957913e22d4042801d001e113c2ab85550a0e140c5648b81161e2c8ca1f8af7159a123c12982ef0502480247ec92d149602f403a82bd003a003c55e88fd12ae2da444e8b631316257436986e50de22d845af86790ffe1ce4355828109a62b324c5c0bd057a01d4525892d157a23f44ab8b69113a2d8c227801d001e0f7440184cf0aae0ffc53e898b0509257655e8b0312ba4bf45668b17285e2b524aec48509a6502c56a4957889e141c2aa8b3b090a134c26786fb15aa502c58148fd857a02f455e8441149601d4405808514b22cac41d88b716c62ab455c8ac11526208c50388fd12ba0aec12789571606503c56a873d06720ef451c4957849e0f74401844907fe505412a895695271f8c3f38957a0a62d7a496ca4b017a01d415e880b02ae05344968a5910762a4c55e8b2b088222dc5b18aad15722b0456b87bb0fc61fa43f58ab116922c0c10985fd08062a7c5a9824f09e2046c15d840f2652255a56bcac110762ae422081eb101602140418823140628e447d821f0426268453f8a9f09e21494242848b271e2c5a560c387071a2bb49d48ad49573205436986e50de22d848518b5e9567200c2014ab1952602f451c4aad810a02041468291051e2d84a138aec95270af449688b914620af445c892d00ea02f45258a59116a2cc441d8ab527de0534042801d001e087c53b8fdb16d62b441de873d06760ce443294150d3e0a1a52cd42d28b924b603a814d149602f415e8a9b044208ac10a8a59090a12f42698a23155a05342fe8a93146628b44968a2894b301d410a822102ae292c05e82bd14b229fc9c188b50a0e20ec54289e310d1296603a822b149602f415e8a59155b0fac551ca39113e291252cd2fd00ea08541158a4b029a2a6c05e82bd0bfa21bc5498a59147222d451f4a9381062ae45588a8d28be2aca53ec30f287e510a52cc01d001e1ce439e828715ae45f40cc912e949702f403a82bd280a511ca298a4b14a2141c40a844f14b2051c53c9087111a223c3ec944b085929e600785e694b3141ca11844f001e15542ac83bb09ce420c080856094a329fc4558a8894970af405e940500ea020c0078221034603f42b049e3902a163c2c587c70f9a223488c864a93071434a11492d8df6502a480c3d50fd6208ca0383ee90d724044c147b987aa0fba359c815107622221a5c8151076222498e8864858707bc5184113942a26ea05ed08f00eb0af40408015001e278c1a58075017a110c08986b3113a228444a8b7f166a2b1c3dc8a8910d617e403d8b4516b6018437d811720c2) (q (ReplayFast.packedGroup 6 0x255c369859109a61d0c00784cf003a0a2425e8485059e137c5268b0b138a2dba526c8b5162e2c0c5af83d70fd62b224abc58b0b5d137e56e88b515a90b3e03a80bd05d610cc2c884d30e86003c267801d051213542c580850102204c38485af09be255c2998a4d017e0b3c1b9876b272e29644ac8ad511462b8252cc77925912936007801d051228b451d8a29138b096c9114971802a003c4b7c15500ed255e007801d051201d42268081002a156406084210a0e0b8403b814f1472420c4518a8a89bf162c21987091026164429883a7077e1dac9cb93ce8867134c00784cf003a0a24226843305c60efc51f84df11f7204c2c144df92ae2902219c5910b161084214829705361dac9cb898b0b062df41a7cb8511462d92175c0bd00ea00740078ab9086611341e084d3099e0d3c3d587b10e720a2417182eb08421edc2ac434f817a10cc26784d509a612f403a83c1089a0d3c55c84850b22163c2c5801d001e137c42e88630e72271414482e305d610742108429052e0a6c2ac87710d062b040aa888d0fc217a4325821911f60f5c4b78971145a28ec042808104b6293456c8acb01c21b5c8a090cb068245224b8ca7314de096c540496f801e00741448a2d158644bc4b78a810dae2a0a4b7cac301c2298436b8a5e91f7003c00e8289159e29d457c8a5316362c64070825b0dae44c226fc0bd0866133c26980750782113455c85910b16007400787b309be1edc17282e905120a5c14d87ff27b21dc23dbc58b016a16c226fc07508660f0405e84d5089a23f400785590a0e2ad42b085db210510ce1a78ab900ea23f405e80850102003c1c28a9313062ab43db84210a2610cc47d84df0e7a0edc19c895d84e6158a47dc075017a0d3c55c8081010a23f41c28a9313062ab43db84210a2610cc47d83d7107625ba47dc8150b1e162c3af8b3f0d6617bc325443389b65054219895d046e08e447d83c326ed2576042808312ba2cac5738a9705de07c40af917492bb021404188b9153e2bb40f7941091f7055411b47b780ea23f41c2883b102a0d3c05e85910b1e162c040801d0036222c446875f11f62a8c32581cd0f6e0f74223880312e210b42e488650baa1e143c38ab3058e02fc4ae47b791fa0e144c18aad07ae20ec242808512de137c39e83b70672093c1398a590f6e1f9c3f58b04954723ec03a88fd070a20ec40a888b0ebe22344c18aad07ae0d3c05e8591003a17a489b897112de29e411b4a5994b222e459686d7165d29665af86d716c125be242896e91f72a8c00e858f0b2201d405e8ab911fa0e1441d881511161d7c446858b11f6192c2f489710c4a260c556834f285a02140408ad7061e1cf426e83390f66296413985fd0b6202ec02e8af711722d7c52e8a9f16c207cc36b8ab095ef003c00d810b16562bec21b941692e320ec40a83dd100625c43f087390d052b5e03a88fd070a1d7c4c18aad07ae20ec1a780bd090a137c4b7d413159a25ba551c075069e0f0c4ae49719076200c432496f92e222e45968afb12de2cba4b8cb0316be2d844b7c7eb04b61b5c3db48fb80ea23f41c28083010244dc4b7443394fe22e453b434f80ea23f4041808108660e141a78983155a23ec55391370a2625be0ef811f0c2923ee03a88fd16ca10cc59981f7069e0204042838515262bcc41d80bd11f62b7439e84d909ba2964481c80110c923ee042838305de46ec1e18a40869f01d447e8081010a10cc1c28a9315e620ec59980bd090a020c0f58aa309b613642618a8715ba2ab41c182ef069e2a9c11c815f078646121a7c2ef16660e0c2778385102a44dc28993bb16b222343a5875f102218945bb8293069e25b44b78971120623e447d899d1322270c292930508121ef42f14aa380ea23f42198b33010202141c28a9315e613bc41d8ab9017a121458583d508622b5c55191370a264eec5ac94230ebe204426f8b770e7a0edc19c8293049e09cc5b787f307da25ec4818985081e045c532821314812b5e599843103d613bc1c2883b090a13742648add155a0e0c292899d133e240c47c898f12fa4c143da92ef16de2b363ff905295472a9c5858385102a01d42c7858b010a020c5438ac1046e08e4229815507860ba420e842109062234556864b0bfa517c5a6443380ea23f405e844d078212f426984d5099e2c7c56e8a8708662b345518b8516ca163c2c580850ab21414281864f154e2bcc31581f105de4702566cb0b150e113400d800f14ca042c0708ad7159a2bc6282855895af2e145b2858f0b16020c3278aa70c56057c88b443391fa2c2c54383c1089a021404180811526141c579855905de2b042198a6501c2443c0af8aa7159b08645204ac984b62b0a3dbc7b71587202c21b9408954708ac5514ab9957201d2551caa314812b0600d800f029a042a55cc70d06f12ad69c18a86956313dc4058443022a04f44958933120623fc49f8a09037a208c0af87eb14e52a4e2888763052e0df247ec81308aa1fdc3888830817b01d405e8a9311fa1c449d848fd817a200c9ee88fc955b2c7c58888b9162d23f654980bd00ea0f74223880307fe09bc2008083010a4e3c1c283c10aae154c0a685050a0623f4083861691fb162c2c7864f010a020c9ed8aad11fa4e0c44f8ad5153e461c5764aad963e227c58b48fd81062b745b28aa7150e125447e4a9380ea) (ReplayFast.packedGroup 6 0x1aee04081eb018202ec2d6807316ca07fc532434781020214549851713060d1c06080bb0b5a01cca028615226e1aec4808a5d12fb07dc524490183e607fc54f48ff96ce07fc53346bb8f52021404090d5238e474c47e834115e90d1e21e880b130602040428a930f5207ac1a386bb016a23f45908b4511f214a44d08a051406209441086d30dde1fac1728b7104ee2c3247cc085090a121c2448b0d11f22b7a47ec43d101602143f28821140628144d08529090a123424f84a315f22b3c47cc26f066d1ea627684ef15c91aee1a381eb087a260c04093a5017e017435d8a03141228144eb89a112661ea45298a6709da123429447a9930604f408b930915a604542468b15226e2a5235dc80b104a208436987e50f622d143af86e316f10d1e0f5843d101602040428a930a2e260c456940516422bd433684df0436089c1eb84ed017e299c5548a8900ba2b4c0af848b027a24ac50d8985127e263c20781b9068e117a31dc50f06e50d2e1a593a28587288c1618a248b730f0c06044df878616b49d243ff902a1c1c3af936886970d2c05e8075078e20042fc866d07fd0d2e05e8607100201d41e388fd0b7219cc2d6834b0c760f0426f463b8ce616b41a588fd0036003c5208a45114228c40f68557099e23e451145b9817a17e44008075078e197c1ff44df946229044508a4487ff003c2c58591002a15d42b187390e1a21943d987a90f9e20ec1d5863b0ee10f1e05e80750b22020c1e383ff16624e8c30288010c0e17e45be8a6316ae110c4508117170220ec980886910ca2a9424281f30b72136c26e8b090e861fac35d86630346036426f46bb9076205444689c5083610843818a828b73181c5319301154a260c58e8801107621a443288150b222a140af85db2106198c336888d0b72104c0708b091566136413b87428b73020c88944339266118c47f899487ff0214041801b001e07b45428433169616e49c78b1d07fe08bc10e8a63021a2a940718a9b02be2c24248911087ff21bc22685910036003c2aa90830836044440183fe8b7307b4542801b001e133c08885b8886707b4542801b001e181c21984cf021616e68418231147d10ce3038a63100207b45428591010a020c00d800f271e21a44378b1d0fb20ffc0858b0921060384248866d229d0f1e05e80750b22162c04280810036005400782eb03da4e8c30288010c0e17e42ba86bb0b7221a443787d907fe042c1e3850308650ffe226834f07fe09bc3a143c7810602149c781ed078e003c54d9083277e08742b1889d0e7e4f6a2dcc1ed078e006c00784cf0b7223e608590828d77205441d850710d22194219939709a61d0c3b587030c770a6c84045b984622afc52043c7950e2274545434f8ffe11341ee84cf04ee0ffa175c2eb017a003c1a78a9726022cdc44e83c6869f0bac05e800f069e0f1e9e98b32869f0f1c36982eb017a01d42c8880b113a2cdc40a883b069e2004303886910ca295424284430b72198c4e28703165a1d0c3f384d909ba208c57d8a771402038447c897d0f7116e62fc8b290b1600542ba8b250c0e2954400886510d2164400d800f153a17542dc8a5f0e86136408545b98e061cfc34d868b165e2b443f0856b14990d3e41d88150da616442c7801b164e16e459485c902360d3c31289bf086e2bec401886910ca13643a183dd0ba31a2c3f0434f964e16e459485bb0036163c2e487e91036202c3698083138a0d3c401861315f610dc4118a0111f226ec2e880d901ce29dc11181a28b731fa441d881510161b4c300863b14aa223435989c50886108c35d88230bee28042dc88f91376174406c89de878f0bac05e8075001e0de4599889d166e29f49808a9713062c4441d881506f22ccc0078b250dea0f1c44689c5083610845418562878f202c041866310d212141e38a770346136c06c8afb086e24022c1d4070f710f1e041815f23490de6409858285d702f403a88b705d620541bc85831076164452d829b078e198c446841308362a04434886515061d0c19a93c905c52a0e2c580150cf242043f085eb0ae92a060078a7d900215821e3ca5b1686260c58f883b102a162c00d8015001e50a45538a7d13ce15d444686b30bf218042f5841b0d822d3453287e103e6200c585810f01ca0f1a53ec0830d9a42043e48b6f0dd6297c54381ef02be45e252fc5910106069443284dd0e85296e4e286630c7618f452d458388aa160a52dc0150b1615dc041808116862ddc5ac8aa70dbe15ac8ed919f035a43d21bcc83b102a163c2c58083003600541bc87ff0e1e1c0c5a18b770aee2714331863b10ca2d6439f869b0d1615ac56e8a4d0fc217242ea9268949b02147e183171fa5271641d88150b22162c53e498b81c2137e5ba87b8869f20ec40a888d0d66106c35a87e085d7229445b8075001e2e1422a87f7059e158a05ec07505d602f452d84550fee0b3c1bc40bd85d601d422680bd0ffe0b3c1a78b7d09be262a1a7c075089a02f43ff82cf05d6137c4c5834e89bf16442c580850102005440a883b0a0e22349cb84330ed60a6c38189e7210110ce14b83a706e50b3e409870f106102f605e84cf09aa134c25e82eb00ea0074007828912ae0b3c5848b1d16da2b6c12d8a3f150a2c2404180810036003c1df93a50182042c531821901c22a940af910c859f0bac03a80bd0866))))) (q (q (q (ReplayFast.packedGroup 6 0x162c324800f27c223920f2c43114922404466895703ca44dc4628614920325f4595890114b925f6551897d14a92a8e0ff943c83cb10c40f588cd12ae2924541800f002a020405d807b153a44dc427927d03ca4ed4a1e8b2a953b185430788c5152b1fec549c71113892a0e4df8a30949307ac21888cd12ae213c5248a83130e232c525ca5f24fa11345254a8383d6020c04081e1147a28924c3c58f0106162c040864f130e1922524c1eb086223344ab858f0106003c00a858b010202ec03d844d14be29f444988db0c2a292432789878be2261a524c43103d6020c04081e1147a2a7c5248aab154e07ec40688350fca110c4108a6b140228545098853090a069253ec43103d6163c2c5927d11fa193c51e8a9f11322aaa52fc50711961562466c431109e07ac2c8858f0106162c0428081018228e44668a5f14ce29f451081f51466296c28288fd0aa2077c26884bb084e17c45148a2f06e6192451588cb05de1d1491e4a7d94ce23342188a790b1e162c84385070c91299e0f580830102078451e8a3294bf02040f580c1146e288a466c431010207ac0608a39109e163c041858b146222cc4df898503fe49f447281e11442180c324443183d6020421888cd14be299c531c65f147923365338a3d119a298c0f5858f0b1629f42ac85070ca62a0c51b865f0aae02040608a230bf24f1a541ca630b1e299c51e858b119a07ac53e85590a0e2a06300865294fb233493e844d00e900762268445089e07ac00e800f010a28dc53e8a27145628b451184d1097628a41408a2f04a60bbc8ff4a7d801e0054040807b0175299e466927d14c610c40f58a97146628942d68aa5112e22a45558aa70a0e11442ac4959810a02042819076919b298c21881eb0102233446eca31152e03043328a3c919b298c0f580830102237c46e88cd0cca28f45128aa5154e02ec54c86f5146e29ac0d2884f0b22007400784d1099a2a3c3a2895925020b641404a37810606248c848cd91ba23344498a6303d6020c04080c1146629145208a37101a13fc41a87e510f2286450e8a1b142a28444c88a67034a4bf45118a2f0932118e1eb815f08c5299e242885294cb0f5c2314a6383d6020c04081e10cc207ac041808103c210c447e865f14bf03045184a5b81060204527c4170826077a47ec083010223f2218c1eb0102293c93e88b1113610c4a148b8114b603045224a5b83d650a42d68a448863293c93e88b1086228cc55285ad1449293e3358a4e94a701cc05d4a4f886207ac0418081146619840f04a4d94362862218c51703d6020c04081ab09e228f452688930cca030447c82c3034a068c24280d901f603f45168a3508621fd43dc93c50a4d293651e927d115a197c0d581eb010203049f188f8946707ac0408a32947b020c0408a37232606b48744a37810602040d781b3219928ce0608a2493c7145c9e58b6716c6226c0f28b6893bf501459949c59026115441849a5836a058a4c7c4230ab125fe1c2883100ea1c444f18b6292d308942ab492f939a25a417b48fd8a0a156420b81de88674c4c48743ef8a1e0dcc21381de868f26b44fe891c83cb0d1c03a927d068e01d4041800f002a02040f281eb07de0e1c51380c1017616b403d8abd029207dc9ff8a8c87df07ac1ff8083001e00540408aaf07de030405d85ad00f62bb40a481f727fe2a420f2c3ff0866260c3d488fd15ca2abc1eb848d106e10e41f7838d0a522b2c4d0899d134a281450d89a712fe24bc4c789d908c62714538815f152244dc57581e50426293c08b818d027107962898083010250a44ef81e4938b260c1ff8ae507ae020c04089c514662a4410681e12852277e31289de946702040da8a33018216b44ef4a33844e277e32d8aec938b020487890d509ae087c1068ae3149e2a443f883ed022a0ac409e48fd810a0204882834124b510ce563838715e90ffe042808128550fbe1c6838714524ea45154347868e0ffc1f789830102021454987a9102a28e45218a2f116623f4219883714821c4422a93b1106228b43fd8431146a14a498387e3934a269c50b43ef87fe0d1c4c18081010a2a4c3d48815148628bc47e83d70866290438884550c0a182c2ff93b1106228d45108a37145a1f8c21d811701ca2dd41f748fd915a23f21ffc347010202145498517002a162c0f589bf285223e4300860b0aea0ffc2c580150aea02140408a33145628dc51e8a410ad64fac9359249068243da4dfc1eb0106007400780150b1602044c281e10c8a144c0ef9367147207fc5104985944a07dc51c48f9944a07cc51045b9829e01da26fca0512fd0d1e1a38711102a11549ca88308867123447c4347930602040428a930f520d1c58f8b8307ae123441b86bb130a22cc5b285ad09be16e405f8a650436089c02e843b154e2a1c08a815f086604f24ddca1b131d261635d8081010a2a4c5798985137643b4870834322121d7c87d80150b16020405a878b168615dc82a91070afa43da4ddc6bb010202145498af313062c7c3d489bb248211841c1834513222b7492e8a15133e14a4218843b1616299413793a50f0a0ce24ddc985010602041a08349232e14ac94489a10ebe281449789bb274a02fc532805d087604f409f8115031a2ba455349bb802a162c05a878b168615dc84c92850afa49aa4c2c085010243548e3834123a5) (ReplayFast.packedGroup 6 0x29ac53f858f0106162c042864f151618ac930919308ba48e2107ca8911260bac52a84510a0e154a0f6c0bd03ca08c4112822b001e006c2a3853f24fa07b453f8a8914a2291c54388af150a083c3fd87fd021a29ec53980e52289083e40988310e2224b20f6c1ed017a079411282190456020c00780850036464491b818d228a042c1fb84cb24160c5c567815f151d07b605e81e50462163c11282190456003c2c5801b130612dc327810b01060204873919124ea45140da818d14d5079605e8a4303ca08a4117821d03da28945118083001e006c8c8818d02be10c48a241e594860af4107927d017a020c0078085003628e41c28899115e11445228a3f1306141c1ff8a2f0aa628ac3d48a23232248dc0c682ef03ca451451482150996042a3d4c08509a228a41779234886328bc25b810a857b162c15e85b087df244c03383c793fa24221c2ca41115628e2175ca51150d0af633680bc84430fdc172420f817a151c97e8591010a290c51782eb041e28941c28493092e28b45148337067609f43a088db1482088415e4385944a151c0f6858f0106162c040918d21c608840da8a4124c2231c32742eb9486288c24c925e84431f94405854725fa28bc449801d0106057c51182211442045422188211412275c499813901b2069a15eca430b22020c042918d0926125c5168a29066e0cec137827d144e1d0451d87950de246520f6d2fd145e020c114821d1446289424c815f231907965128a2b145e057c1778a2309a228a205ed1cd003b079400e8a43017a0af40f584d50aae07b400e82bd03d6162c46188d7130e16d453341ed803a079452181ed003a0af40f588d911fa28920f6c1ed017b28dc05e41ed947a007415e81e503da07ac4c38a4309aa230c2ab41ed803a0af40f281ed148502f6511801d857a007405e88d9078d02f600e82bd05d6235c05e927c85d707ac161c08112ae030200ec08103d6030415e82c305d600744ab89870f1e292a00ec2eb058602040f580c1057a16442c584310cca155c4ac801d277a1db2175c2c3010207ac06082bd03ca02141bb8af505d610c43328b7f0aae28dc00e8a890ab2134425d850715be2c845c382ef0ea248fa175c081058607ac05d80c1057a003c00a8957130e297c227844d00f50b0e0f281eb010602040f088be857b07940f5858f0106162c04082bd058607841f78649070a2cd45b382eb170e229c4be927c8d77415c50c43858d760e1451846bb870a020c0f58081058607842c782bd0b160fbc32486bb14f2288235dc1ff14710e1604181eb01020b0c0f0858f057a162c1f786490bde0d2c93e812b03be108440c83850182255c3c7879b0f42233c36787a925021aec0ff8b6516761b8c5b046bb810207ac05d887516861aec56286e716ed21d643a935d00e6295a43ad3630dc601cc53047a9966e2b9c5998b25165e1d4c37192828697224c1a543ef83d60b0c041808103c2230404181eb01020b0c0f081e5148619841e3c34b24f90e16041808501020fba161c2bd03ca0b0c93e83850f5249f40f2858f0b160f1c51e865303d6020443a88c18cbe030243ac60111f10f1e1a58aa8870b0b0c93e82bd0b1e162c3278a3d153e2a5c4538aaa85870af40f281eb0b1e162c0428081058624043278a3d14ce2a5c5548957130a233c3c787a1017601cc553837715322a3454886fb07090b0e0f5808111ba07ac04082c311f219ac06042c3912607940f58083010219ac0608a330586290c27881a3034a132446880d901fa03ec2428a2f148228d4516843d0fd24bb49e287b885d723fc59a42bd857a07940f5808110ea0f1c0608a3f14862304175927c878f07ac43a942903ca0f1c4608665117f28f455443c783d621d4a1481e5078e298c55443c7a4fa0af41e34875857a07ac040895701822a0a15ec1e503d6020c04082bd117e232459a8b6703ee23fca008aa8857b07ac007801501020af443a8901150644dc05d8a9d00f521d60f59429086223e451842bda4fa07940f582bd08620d2c5214431810221d215ed27d03ca10c415e87a986962cd215ed27d03d602044df88b9017601cc15e4431a4fa07941a58b6683e31b042bb41e583d602044278431119a07940f8895714922cac4bf8983137e0ffc05d80730f522af459d8a0313c649f2501c43913062c5c2468893118a149c5b289a110161f9437d8a051406207a4bfc1f10862292459581eb03ca213c2c780830b1602045b48a5b113607844bf927c949307ac21888cd03ca255c04180811492232c9fc8a5b83e210c42c7858b153e193c51e4a4983ca113c0f58a5a83e307940f581f11492113c52dc5590a0e29f2524c1eb03ca07c493e88b311322924218884f0b1e162c54b89df27aa28f2524c0830102047c47e81df0a262cda0f8c1e50862213c0f5858f0106162c04081f103c2047c0ef88810a0a25fe324897d8c0623920f8c8cd0862255c3cd878f03e202040428377152225f491b8349250d25f604090e683e30794466843103d6163c2c581f703e228f432780830b1602044ab88cb0b6229dc0d1814f01750e1691d90eb06924a0a0f2c8cd086207ac2c78083001e162c00d808112ae1dcc524890103c2296c0f28649103225f493e897f070a1fec3fe810f146e068c52aca7f11322a2a4bec84f0b1e07942188a49120207ac041808103c2)) (q (ReplayFast.packedGroup 6 0xd0498f4b2f86924d12596c5890e852cae19f83989653168402a80ad06ae4d92593c09f00a210b2592c5db0acd2c8e391872116312c8638f8b1f8f0e1d0a58ec71f0f021d0a58dc5a50c9d2c662e985d90fc1054e0a99314962f1a6c3a14b15848a0c2a589c509147d2c460b8861f0c420c2c12587e0961f1a8c3a388010acd2c3601a8b0b8bb61582584c80110d12c1e2b78b0593522412581c7990d321d0a580c04f00ed0bd600182f48253212c23f4125885a0494094802095ff4c5c0454afd91f2247c0454afb8192058a57cc91b01152bde00b807695eb090417a4af38a2e08da06fc0df04b92bb62d1933895d720143554ae9809e0082573c56100ee17f42ba4ae58bde15ca571c23f08b60c32570c15500f92b7e01f934095bb19bc30a4adb8dd61bb40334ad983362ae256bc0b305be0f3a56ac34905e92b4e294899f9322267a3c8c54f0f220f3a568c0390acd2b3e35e876a95931a5435487e08e031fe43808ac78cf21aaa0a2c14514492b1601a8ac3809e01e250fc40f143d2b060648166957f1abc2b74abd8eae27c44d74ab9819a05f253dc53714f5052e01f808a828305040a5842c956b167c2ba4ab3815a0d8c2d380a294bb168402a80a4949306d44d28005011528be02a899a944b0b2c16d842c9437168402a809e942b4c5c0464a1380924bfa507c6792679048e40c8122941b1fac561487f8b4e21fa502c66b144927f604288c693f3063482749e78b3a279a408c80f25d51ac640786b088bf0f5c22f45e39022178a410c80b104120964058824903f202c40f48239016208a2f2c8110bc921e6406887890ef203443b446587ae11921f6c3d507d90fc61ea83f093d313b4976498387be260a4eec5a714b9275e2d28a48934f0214517499b8b3e4c924cbc9a7132d25864d38960928f269c4a3440f940a103a4b5c99b12d524f64cd893c9247266c491400b941e002a4a8ca0f12a126f64eb89bc9373275c4dc49db93f227724dbc9f9136d273650a8a12938f28544ed4991942a26424b6ca1b12d924fe50d893e933327344cc48f393fa23ca4d6c9fd135923b650688ec931328344f448ef941a271a207c989081d002e477800a91eb23d400548f391e6002a476c8ed00152ac6041808103c11ede33687b6955b20549cb42cf88aa0b3a555c817235d2aa640b9080954f205c9b04aa5902e4da20bfc08302fd05ee041817a8303020c0c041838106060a185c08506150c160428304813b020404e4279810209e2052c0810149222640a888889070f7c241448187be1202448c8151121222e40a888a88fb0f7c23e4309810a0c22186c08506190c1e042830682fb020c0be4831902620c2447c815111d035e1f180d688030f7420046cd902e1b32551c81725e91b4640b86d08d93205c3644a9f8fe64bba54cc81725e51b2e40b86ca8d9f205c367424d87c20932051c0810145027e040809e952f020498645f7903217da050c5a70141261e042898691fb1f4c47e4a2b8b3628aa03ac89300e927be195939293db27b44e5c9ef13952a46041801f05fe0602547c32327212a362cf8592951700cc122802095070d6c21649f1939a27c234ec68d0d3a1f8253fc8730eb129f62d383630ed529ee2a48a79809601342164939810a24e203fc2df00fb01f4006807e94ef00ec2b0428b810a1cac1ac830685070a2c009828281430204029836f014129ce3ff886c8b7f16fc3114a6783aa10b2531c9490409263620789a71319298668582251c8124de507893694bb0db451b49878e5a261a52dc71d0e3619e43684a49810218740ec8a4894af241c488ca0f1221295601d856294a3009451c4933810624ca525c3df25f525e60428978949305f400b809e948f211443a4a459c2e37fc44f8e1a94870da4216487f90fe0dc43b6447f87be142c23f4a41983a305444f8c18947f0f7c23f4935926a03ac5068924947b1cbc3f04a3b8b7a1f8251cc2b7266528de395876c946b0064142494593ae2512484c39f121227f44bb49b5940a26d2519c78b0b5d249e4fe8926946351644e949c3940a270a517c72d0b2528b6397872d0fc128ae04080490156027a514c24b004128963d085ae9443080449a8a0d12911e263c4882911c128662c98a038e521c9c3f0482b91a210b441588ea93c70cec67f49df819203a24dfc0830b25261e125830c930b21f43b64983908211f24bfcde1090e37624bec8d1047525364f7894c92c7258c506897292f31cac2c9495986da1cac9c8495781020124053809e92731cac1864933819a18740be492d80c2082248cc819102a194a47fc819102a192247ec41d0fba1b2a47cc9ef1271237601a807a91b3013c2bb48d78652091414248d18a76153421648cd87c60f8401048c9939a25e2463c7250b25230e0e581cf0859230601a85628ca300ec2b2464d8ca2161c32648bf8b121634325488d902a14348314875902a22323d4c0cd004111ee01a856488630f7407d8449080107961ef81e487ff42345998b8311622df21c2c5d70fc10af6045821d80ca083e48c8a0d120907b64ef9405275e2d920f2c50b08f502f60f680bd03ca064492f41e58106464205ec1ed25fa02f40f2821904560894118801d0b1602045448a4714d629d408a820f24fa087446588c7150e202c3f28443104228244eb8933027a01742d780be843b) (q (ReplayFast.packedGroup 6 0x4eee2cb85b085fb0bf42c953b980da15929dbc3b90aad4ed600f8286a76706d40a553af83324ea61908086a47b166c04f52198fd22082719c63d1c53144c44746519592194224ac4a1094e125474a4df79c5237cc67d848719fd37ce714848b092238aa370c6e11bee1b746f94aff807e2bfc0334e2999fa38a424e8e329c6f0c6418f923c95172a2c7208e31090e38da545ca8b1c66124c7154a8b891a127c714436b8202486208ec121023a008210ec03f043a02321b3c36706d610b22c7c58f15154e8e0da88f894934c4c98b8a48a73b0acc1f48264a7331e0c91d539785660ac483253959222021a47cc02b16b6063447c8915010d4e4e2c68587270b205c40a8770a43320242015211943a498c1909210943b0c7c18e921890ef20d443b8853139a2872888ca4d13a137c61c3828f2709024602380909a43348469784931ac91bb66f886ec9e131fac8884a1193762842370c6f70dc23c229c7c6df0dea1be470653838b1a161c9bcc817102a1d9a9bbc03f00cd4dbe009830a9e07015c2bb4f019ae634942498d3096ff2dfc702d311134937c66f88e050df21bac7034e059be238443798f2c9be31bd437d86ef1c091bb66f886ed1e021bc478646ed8dda1bdc7814df19bea37dc3748df0a6db0044006812ca6d3445c4f3805501754d9e2cc878f0b5d4d8e0d5864aa6c301544f3535f808e15ba9aec58d02ee0c329adc84108fd4cf603b8079052e4382900c181240205f2995c59b0b6124be497893aa653150c1e6456d808e15b2992c61d0392192a509c03514252b9e01a8ae6a6431c94185531583024c3600f830aa60701dc03c811f14494c062d39364a5ff03342368180a5fb0a4436d82bea5f71f9c40e52f785461b2a387c70f05c54bd630e817e853b0084466829d08594bce08a81f502794bbe41e883f0b254bb6109809703cd4bae027899aa5131fac411528790722992942c501147d4a0e11484cd0aa94a0602a85a126c921de41a8876a4d71fa409c9435104149a64018841147e4e3c209850913de4eaa930c75f111d49762788528a493136c2185241822a039409c447f82d611fa77fceff1bee37cc36b8df09dff490437886e51dfd490678486db1e0548fe456843d1042516c294523b8e3e1d1290bc83b10e948562ca855f0ac21bfc0068576a41f1e5c2d74afd8b46164a47bc04715f91bf637e88f7135d48062858982a3ff02b40e8823a81431e3405051db867e4c7a032c02700c90e162ef8384a3a7055c0a3842c95ff2bfc4824ab98336072455c471590261c525bdc7490e8620f45bd4b1d8d322c728e2c5a503a2027a8ddc54f07a12be60648af8a35f1a9c198856716461d0a8cfc24104c1466e2d2864aa32f198c325519583a22aca58dc1d11635463698b8972a30f23241cf51858c3a079a8bec71f0ed924ce0ec8932a263201c8984b698e562da28bcc00700cd45d64208a3e83b7076c04f4005800a018a8b9c6790fc1454e30d872f0b25453e30d861921ed453630d8592a26f17cc2ba513184fa4eaa50cc59f143144861a2808ea2331cac5764a138b42013c2bb8a130ae9445e02789e6a22310dc40f510f86924c7a886c1ad008e032457e4163923624dc0b150878192421a286c8470a1a222a573c0490b422b9a885c9cd10a144262c991078c42187c87b50fb8d0a098a87bc6910d461f8287ac041004e15f455f8b0500c943c63ab89f1124143b60d6814aa1d71a841434af9808e06b40058af8a1c700d446085610d222c8c84c8b18a1c305640a4842ca1ab1ffc3554a83813e2a0c9b250cd88921002865c23f266143160968a4286df0dbc1b8842ca1870914195828494870d945214a838a1e2a0a851c033009202a499350998c42164a346c5610ac61a3458c5097885a20bc38e508f84da0082846c41303c5421e0d78162a1030144029842c94cf075c533507796fa164a833c50d108e11f2585c03916152bf657e8162a0c7280c57650578eda1bfc3b8505582a2050c216505386922dbc827d30f011d41367db8ffd84063f6e4a6891e9fa701642164fc3835a022a7dbc1b301153e7e2f485c89f371c7c576c08315d93d5e1258682963f1a9c58f4e17856a4cca032c13300c9378614b83749bb30c1c1858297170f14241bd4b858682023206ec2410622097406e88f2925324a448a4b838d3223025c0c44d05c50d4e1a9830696ff06d4047495783a216944ab4b7d8e462dee39087e096f320249d54b77900e10125bac0c9031a26925b9c281050a1a942004b718ade0cfc356876a96df0c5c56ac24115a92db638f85a70b252dae3778cf496d30db41864b6795be083c0314b65803e0a125b1c6a714a92d863928327060d2d7e0e280a493c3187c3f040a1815a2acc1b180a1039e072c46182cd0a920f3a4e3c36d13dd1a1e4f089c70d0d2d760e28ad896b7063457d4b1f8e3e0cc458f4b59836a022a5abc725064e2c0a5a5c5630ac22d2c2c94b01806a2c025aac85f0fc12d4e35388c096a300b4120808726424cc2598c0b3006a055458042f586822cc448d8911268e0bd40434b4f819223b64768b4d921e021a5a5c61b0d222c625a4c447101210025a2c8290cde23aa5a1c03b0d4e159a5a0cb190abd2cfe98c8086967b23ac4748b3b9076224259bd365041a029259ac50d108e22422e8c6970ba12cce33c86ca9663) (ReplayFast.packedGroup 6 0x549e056936501460f2c02881cf0599549639283270e85548e40b857aa7d31e649f455218e4a0d5c184551f8e4a0d5c9ff551d87c60f7c0c0551b802e027a219c2451625059e2198166aa3319ac2d7548b8156522aa8bc62113c12c4e1858b13060d49a614492690e8d4c36392930caa2b007c0bd55138b1a1d1aa88c5a503a2028aa87c5a5014954361f98282aa1703340c155098b121d1aa83c80727552c9e270819d0905230e4618b26aa0b2064095842caa0713840b584e8aa03218490b4715902e1c52a7fc8731cc1527e357877510e63cc2a45c59b27f9012e059804aa73b00bc9ce4df1887237c2588c58d162137ce359949e95ab0d2456a47e3915a1f8a24ac4951be549ae221926aa48310d49204b5186262d42507c817141d515621b948aa71f19a4a2a5363804a4d8a370d38f0dc14a0e2229282a5db143c9764a0d87aa2832a6cc32b29b1539619694e4a95702d4a5554fd816e52a23a7c6d50e9d51fe279947ea8ef13e4a3b54038fd6500a332c5970cc94fbe19493eea4d3130c9345289886e4a22943c4f9250d3e7e30c8f9ea9f716940ee8511014950660559418a913133ca4453f58e4a4fd27abc72d1ead0dae224836aa493200c92442cf8ff20b3aa7cc5890e8953de3cf8742989f313460e88ad189d53d6059854307a153ce2ca94eea69702e49a554f18b2e4d2aa77c0b729bd53b6281837aa9d711142ac530d88da4c340bd54e990ea1db2993c033264d539e1ac93fe94d329a43b35485806652128a9c08522a5504e33c87031531054e01b9412828b067423481c702f5012e0258077028a01e2025c04d0096054c512807ca9cb1c942338308a67b02ac99e54e38ba617da993c0b7264d53863578756a9bf1e7c2d954dd815628aca0c94db8a1e0dd2a6cc03305b2091434d828492df0124053896ea65f00d499754d7838610b2a6ac5950ae9534ea2c8992a9a3012c9eb8614a99f03cc01054cd807e3eda4d3c9a70fc128ce2cc8a32a99717e42ba5087830e421aa64c72b0611531e2ca85b2a98b2dc448254c380c6001c13054c1810a164c4d3872f163152fe3508a548c7b1dac3b485130e5218f443a54bd8d0a157a592c03916492ae630e8ab8a9774bbc43454b98e4a0c1aa5bc6990abd52d601a8560825305dc09454b3856200fc01494af00cd52c62f7860ea95f241498b8b84a95b165c2da54ab809228ac01a932b042e01da55fc57d157d52a63c9931aa60301240549300a94f0c74043504d8366413299ec04914564cf4a0c409181920242a52c4c705f61dbe28489828ed31dbc2c48768a917522ca038f08a94703340bd54a18332427aa4fc88f111a141c272549d906e2142a4dc7f30f714336404810121991d3e149874f102152663f386f1292f110440f549588864862a49c4410dee2092a48c1170271523e4dd897aa91b018416047e3887a1f9424688370a521f8c428548b8fd60fb2a44c445290f200c9d553db8fd64f6aa42c2d30509520e41b8a64a9031444447547f913651f641a8878a8f7142424154798d4e0a2217bd35505ed413e4e68a0095ab413c56a523f8fca48faa3bc83910f151d63c285aea8e7111c4038277080551c63538742a72b246c0129394a8df010c022840e956f14142aa4ab1956e04f2480c1eb15622402a36c44b080151ae22587fd275551a698b9344a8cf1e74a32c8610e89518e0c481ad14d50bd618982f4a67b143c99e545f873651769ab80868b7300c42dc545785460deaa2ac88103a6193a4d2c0b5277518be3ad89ed0c5d02460da89a526220242a29c4d10aad514601983f305ae0a02a27c241266151362168a4308ce0c12a25c2b1063a0e7aa24c46d08d20dd297fc19f25fd511e02a8020a88b02bc99542f984820be2a21cadf068a4632a20c341170a46368c68398a87f3f6c0a5543d852e0ba2a1ac45305c150ce21382e095f7061c57d543188920ff2478c241073223c44ba4ae58b3a2b92a17c0b315c150b60238abea8570d8c940530186c64c02a14c8a71d9d28d60068a34935f00642ad85768eab26bc4f887549c2f00a470b4abd957a15baa13c6c90d9e1f544c389a70842187451f49f38eae25ae4b589f2a847165446c54218cf21b22a0ec66d0b61506e2ca85b0a833012454b54179f6e195c43981b3123e272c31953338306007c1824b05808215f49998b05157d24ee49d934d05f1070e06881c302f9505622383fca8270fdc140541186524e42499c19f1265503e19a872527dd1a9635286930fc150362d2809ea817089c1088a1aa813029410d9364a80b151c2a187b0a80710dc1f8498d87ae13dc4c6540183662bfa0f8c5a700aa07c29ffc46d061142660419098a7fb1e5c2d953f9816a19b40aa823aa7eb0cac58a4b71808e4c5c4d48b7101194eee32f93baa6c7065c043456d93524c5c023856d011617849b153f3918608ea9f7c24508da0c2a2b7c0410add4fb61228304a7d7027c11d805100a623429f4c69b0e914f9637f8aa6a7c702e42db53e181aa1722332c6650f3616ba9eec1d1143504fe4308748826f04fc2048136a7b710dc4104add90522b727e9c0571fa54f66039845302b54f5e2ca85970bed4f564398754a7a70fa418d8cfaa79f1e9438e53cb832229229e3c14f0c2d4f1615d93c3a84a208a9dfc6f127e9435e37882ab21ad4ef602a85a10ae9)))) (q (q (ReplayFast.packedGroup 6 0x1d520cacb0b03290be612082f8832b0654b0d50fb83b202920cad15d032a477c87a92b2832b0654808900f21f64ad28cdc61d03b2466a7cfc0d51f3d43ee1988fd6a10f1a8438e4195832a487a7ebd4b716462c0a0cac19523bd2afe0208abe939302941d4809e835f06bc4e49086832b4574b0d96072a4201040998195256a4acc19994b70f321a645ab90fb062e54d47eb8966a1f7172c014808712260f1c493806301e20aa412c871d0c12324a0cac1332c0e00a4946832107d24d8c48b891312aa249c0ca80f10012172c87d855eac3702a485649678d321e64a5b85d32bdd23ce0d788f885f3032422e88f312ce0be2a90c0292a4155160669554aa430ad45825301864a4ffa37ec6fd0add428e22082ba95f7200c202496f81624cea3e8c93715f502a685180a88b7300d44b740a98b7240440548049265e16e43e887c50b362304a6f86aa8b73012404093031ad216e249ec93d210d16e62dc9301256d16e602480810b724c0e01a88cc9277161c0c145b99276012405485b894270c9ca90493b92760124a93804a939f4d1c57a404b806a012a49dcd69127524f6aa2893d139d24ee0548a132532477cb0d86af127658740548049013a284c01a93010ac64c0cb03942103ae068c5d3561d815201241ad835f006a438403b561b92764aca4f9c9f315e9586637586f9233d35a601a933c958335a467982591a490656017819507d203a249dc0a900924cba0c7c18f08ba090418a893b1581098e1f4826283b716940ed56178066576a4e4c937139218cab0ac60700f9584ea18807ca33306348cc5049a08e41242164233838a08cab08d15103224452b07cfdf062e3f2ab06cfb31f6a10b2b05d3cd09c158262638180ac0f064c8ae50698f9e41a24c1c983271237da4c1ccfb030233fc4c19605893e342aa9bd53725193c1e839818920dd37d63708f0d1e0e1b946fa5603a6260592b00c6d526bd019601f8064abff46140c0410f89ae043aafec2d1058a10b2afdc4bb030557e64c48a7ea9ab013ca6a4e2d9b7a096471655f781aa0602afac29d054210b271cd09f064241fa609ce39077a0eec6094e3997c60f1471c55f38cda4f8aaf8c5950b5d57be199874910c62deaaf6c5970cbe483aa58c663296104fe199813eabd7092418655e98f3e5492af3c65f0b5d57968c583172301578e92b8317245957863cc8b2cabab37ec70088a51bc9447688e928c86bb0d74aea55df8a6229e2aeec81710261c6aaedc3dd07c20a02aecc5a503b2027aaebc7a72b4125963958964abab0d8421655d383264182ae8c197213d573e15a919eab9b19f42c95097859a425aae5c193225d561e1ee9586946f0d6451b55c983324a32ae3c871148222844538c3aab8b07140c14233833a08caae1c3df07c20c32ae0c191234147fe3118592a38b02b4a88835f0cc60744abd91c500a616948ff53c588824f128ffd1d3118615248ff55bd816656f2adfc019002601daadec2d315c156ee0278578ab731f5c43255b78d6e3d5a7a6cf4d1e9610b2adacd43115a35c2ad9c19925210af601f82bcab6320543b455af833245aaad6c5870b6552b633394acab57204c40a88e8ab5307240ce846d25e9569e3d380b90d3d5696a8b81828d3f19c42db468f8d3e1a3c3f055a38f42568633585b6947b54b48034987861a261c51e42f788ba0bdaacfc66f11cd5676414866f11d1566e28482fb06e95666a718616ab2f134c11b5595856e2c12ac9ca6714b9081e32b8523040d5646236833caacf559c7eb558f86da09e29b6c2a30d9d44462f8936c90f321e432cd1110cb156361f98458ab171cbc1835589838a4fbaac3c445085956164178614ab07068c6805207863a0c4c90355818312063489154db80aa16842bb92810546536aabfc5a503a202929f7d3ef08da55f60ce858d02fd042e04f801702161114119497d8cde25f2abdc819102a1932abcd4fb108a222aabbc5a10aed55d6417842caae7091418649df902618520c5c18b02660fa44ef51e58a3e4792510c1af1442421aab6c507111d17562ea956caae3164c4248480aadf3d5c3f0556d819e3e7aab5c2b128a945e68bc825c8d63091c341468788ba059233bc6770d0e1ac2ab4c24506520fcc14455678b4e205440b956586da1cac3b855638846109c1ba5561893e51520b0c92f02c1557e20a8374aabb0f741f0828687fb09bc22384d707f9556ea039402aab31abca9f55578b4e0db49b25555833e0602aa9c11f0859054e1228152819700840658a4282a70ca40a955518a120dd2aa7c01f050154b62d0952caa3716940ec951b030555361a18758a98725541e394c2aa970dc40ee827890fb21f4330864eaa9320a438c42058a46195c102554781a2060a49ac133210e061c0648934aa8b06bc318554390e63baaaa0c46d09c9536e50d94db250154fe1a18756aa7b148c1cf511d832e066488e553b8102012401988cca0b34684843915c93f327e482c819322ed423e13f908e96cb00445b25539832e477aa9bc3190642480aa85c1a92a1606920edc05103b554d67e283171fa954ce2a184e8aa6316343a24a8380a62a0aa97c35f014554b640b881900aa15eaa95c1c502fd0b7619887990d360b5438a828307ba0b72a94d1d50332447aa93c0ad06be073c04e42dd815a2cb4a93835b06be230c2a482dd07a1) (q (ReplayFast.packedGroup 6 0x444451251799102143c327510b8fd63c248858a0092ef00a44ba897712a20f1c8bc42658e4a0c2212fc02900c5000e132800304bd5a46b75920b2d2241fab75d6eb24ee0ac485a56eb85660ad484a55cf8cd6506a9c5c7c727153aa675484871db147fe3ed87d50c451a0601495ce849b09343ed87d50d0247fa6cad37d079d364e2cd85929b230d246ca8d910e9a364ab74c5950b255b9e27684ef17e55b96210841305c15b8e8a79076a9a300e487b8562a62353444604b7596ea4c449d956e18b2e16ba219c7250865438603e8079009a4382b6fd14d0d19534605a80350ac2174c3368155283a01f4b5482cf29a15a9e1b882789c63188430f869c9c5709a4b6644ad8c96193430d96a6894f38c471584ad094e3a82715ce311c8212ac7154e318942129424e8e30adbb20dc4288a1114c95b6e37882592ac15a362239486954b1c1c5524859852e5a3242ac8550f6a216259dc3dd088e10b2297c511167514ae29784070a555b6646296a6adaf22947944e958952125c74a568f8b3616ba72cc479130d39562c385891099160e3f585831e11363e45088a51c21361e6c38e551b1218b47304d879cb2361c3138d8e9cb318a43158e589d331224251849b1d314deeb45937b2d1e3baab6ac415084e5b4e585815aada3013c01a8b0100f217f4a0995baad9f0154940957f01895b3601a804f00f5428685096cb85625a4615b922aa14342841599078a487064c8a84e379c6e490aaabc5a72aad5a2e4389690acdb2284b4542d580760b523f8c4930fe159a621d96688b6b16642da565783d6065249ac02712694c36196930caa3f0c94a8f47e389da1f8aa27c311289d51e6228966ca1d700ec875428780760a1a3fac03b28f10fc63fa83f089f313e4b2b4d69ac4a35a209fc79d027d539e39594e6a7d30cc49f452ed823e4bb286bc80b21ad1d5655f86af0ea95b264218592a6cf19ac9b356c79b9a37043158d7cad8b02d4a0d56c390961f822ebc5d70d390af609982bcad8307140568a1a90fb18740ec887ca4c719b4a225243a4860c4c931559f8a9e567a573c0a715cd5afe4cd800d07d55af63ed86aaa6631ddc99856bb8d5e2f4ab5cc76714d2291ab5bc523252d5ad62c48740aa7b1deca9e55198f365462b59ca552d63158434a8b18ad5f116c9fa55578102555c395836d0032164c051812912715ab601c85608fa31f4448d53e58ec24f9286ac73921a95aae2fc857292f316644bc54e7864a539ab54c03500ed1a7e05a87a10d3d2bde0088af6962b0ca458a56a78ec65a96288888aad4713a417d84e295472a8c15187dd08595a86008801700f15a7e12c9233913248cab4ec019002601e2b4dc31d24595a661bb850906155a5eb47937b2d275a3cb495691ad2e4decb479690ad2f227445288971dd95a56287837aad2722c479c568f916e2284b475691913a2254774568f915a3cdab46c50f2a095a2e44a889f1db138f671e8e67113639a2b44c5bd2d0f4f5c2d8568592aa09828c6d18d01190af60d982bc8283195c4398bbb1c5230fa085c09f0146003415081410216230aaaac6212aa918462fb86108f2302b41b18790ad0719ec35556818e46162402794b52cba16f42ba4b4b801a00545a5567f8c3a020c2cb8592acfb542c97a50e38106438ab3dc04f0aee504c03c567993ce2b94b3bc00d00b22ccc2b156758e4a1cb4355492f925e0592b39d5d903b2546c0299551014559c60ec864eacdf00342b0557190c24e629eec0af27b916d63c285b4890312044259570aa1f0094043467f8092543a14fc29f0cfe1b32065c081048a032ab36c8db0e1620c2b35c6f71e1155864569560acd307cc92e43f1886a03941f84df7a9f21db2696cd751ae2227c6b044959bee12546968d1d0912347a696c49b091e34b2b33d6672cd23b5c4528f26acd3228c45d8eeeaccf22dc45a889d1db5048608f8121013d599644a8c1aacc7571c61f56618e421a0ab2fc5fb0ae9597687b88c0acb74d94287809eacb347a40c99164acaf20e423056558d4e00ec142565383220c7c043487d8b4621f2093c5c5024e035ab28c59b0b69593e1f083df06460c12abbc0552aed591e1ef83e3038a066c0bd42d587ba0b54b2349858b46261216ac33105aa1a6c141564d856a0acc79f564b86923f3ab24cff306263f72a23c08107c20f8ca234c039816300c2498c3cac8f10742089479050e0cc41745645861e51e4b21c30f26423efa143c3e107ba1a9c14356418e4a570ab1fc3df07c607140ce817aa6634cc41a1963d92c60e627dfcfbf1f820c5c7e74fbf863a0c4c7df563b8d321c5ab1cc03b051158de1f083df16d1411e1f083df1fbe24e48234fe186263f7a7afcfe106860d147af563591222382b19c6990e8158c60b681a49fc33dc41a08fe0aa3b0cb4990c3e107be4c82602c41d08360f841ef830506161cac1bd4bff87be0f745ff8c050926306a131c02f04c5461620d841f07be0f8c0bd91852a392bf638f8afcac5f0cc4b0b547987c20f74a3c562d87c20f7c1939320a1d70f841ee90eaac2f0b4cb0b562b86c6169c38f87870ed52ba61f083e315d1546e30e951aac53351c2498d2cac4f013c98147f18fe25272b12c08100924c0ab11c12914b9555606684712aa958861d18a5cac3f286c1d88a5cac3b19f4365561b8d5e2afc3ba875590e6) (ReplayFast.packedGroup 6 0x2a0628183ad0ab128d628183af0ab1270e22086fb104526464c8831d062648124c8d20b062e48da3dfc7bf1283040466e47bf889201b49e686092e011c5638f8df6858f2134564406d8abe18242af810106d630c426584cd096e112403685430a6217f40ad8607015200cc16382d3284a561c5b28a3500f2205c6af95ff078a380c38c864d0e2a491c66a45cd823618a42e645e38c52057c27b811b0b9b06f44a18941138626442f187bd08c50b1e01982c680db30c4265855f06d601b425b844907ba1efc5409279205a0c4c2e692569503157c01d836a8f7f2a0461884cb17d62f9c2678bed0abe12dc2428bc30c0e1efa541c8ab17c92a062af8101089208ac460815a9463214c827882290f31414281970c8f7f2f9445587bf10f1197697d8a310cb91efe82792fa8b9b2c549f688d70e56140c14b8a4306f5044e5038a0113b6044c34487bf0b99294e8b3818d234d278645588991cd920d65f68beb17de2ecc5f288951069257eaa2955513c121e65f68bdf17d61f94a4e47c980920292364cd3305de345a316d20712bd180638e87190d6a1eba164d6e50ab10b1e163919880db23040364255824e035c2e0860c80db01b4a128c31099e132ca8984cd096e0954117822b042a14cc2a3817f0592561c14ec813103218b47cc903b04eb5c64b8a42558892056c08096fe84872a043394221ae1233b2036cc3109961124036854304420fdc121948502b508861ee84491862133c265950900da1d241e280f3096e0ebc13284cd0f3235743c385430a8a08842108a530022003400980ff1abe57fc15384030f921b242ba860104aa2e94af28bc281e710a4541406d8442108461884cf09961d2422480f3045615643cd80c500da46641b58c31099e132c3a48449084203cc11585590f364ee406240f3844230c426784cb2a121d2426684b7090a112413a8d5d2e3a5014b8f80ff01e60fdc43c95ff00a60a7243cc749084221e4b488b9117b22f2c5eb8bcf17922ec43f488ab09ee057cb6e571f8e92108443c951302b608542a3817f174a41bc8d291ab23220adc5ec8bd711562f3a5d2d7152e325c6c5c88ba50de24b6aa02d71d1862133c265874904ea1124210887902025012b8ec2211862132c23d836b048600cc142571b831a45aab8ccbbb2e2e057c5d188ab17595c5e60888ab18152eee5dd88ab17815c565d58c0f02be2efab89cba311562eaa12ad22b2cb22e445d2825517250a76210842901020a749b2427584ea30c426582212332294e1b585668acb014c04f42c9aa12544c32742759862132c11080132caa0daca5b42219862133c265874907820884038827506d652dc17242219862133c26587492a12108414b8299044211241e0887914a615941b58101058e0b24a02c15b2a121d243a385b10e3e5012529c22b14a508860529365042a01cc1104879845e237c2ac4221878230c4224855902b61e5411045918b225bba41ac8350c5613fc43c446389ee118aa3ec62b09fe51f224cc49929395c462208824ae1f2e7c3f48baaae1b012404e570b8f2a0cf2b84ccf90c563332a3bcbad175e22545d553c39a36345c44f8d109c0f0e045c84d6f8fd21fbc6bb4a4d949a51da6b5c441051e0afa6a7c381278535362209218977322ac44c8d7896d72dac5dc4c379a9e35ba5b5cc370de62daa61bcd6b0df633ba5e1cbe317d61bbc5f34bb99c0e3532316c62d186e2f0c3138bb8986f18a43158c36a99f1124a678021286200cc0ad57078a0a078aaffc2152bfd35ee44f8d7a9acb358c6b288951acd584670588a9112a35d29e2c8ab1ae537d64548df48e2b1c5481b519984860a1277fceff233258429e1c28f2789428e14790a308821fa49e14d5d91b64ec2618d0cd1aba201c61896ff28615be6166871c98635be46ae462d987e30c43168bbaae0b56ec2ba859f0ab53cbe409881511c1382e6b98d77113a35ea696cd2d1bea22bc44b8d669beb35dc45a8d648dc33cbc6fa86e10dc61bec7054aa1950e2a8453655ff8a0a57fab81c64d19aa4a3a6a7cd4f0dc61bec678570184fe15826a7cce90dca353ab7fc0ff0acd509640a85072b0d0ae622082b9284a2082b7ec503102e0a8cac34f2f9bea1b8479786e71c2157fe6af81de9adf354c67a86e71add3cae07d81a89dff0664b084e0d912a3802703cce90de2354a701ceff1c061b6437986ef1c19380e70186e30dce381a701ce030df63caa69bcd2f1a66227c69b4d5fabfe05ea66bd0a30fca335a6aed0cd0892100466ec0ff0ac1335ea12881c99ab335466b8d5d0c5a359a66bc62b0c52357a66accd719aa189c66e523d80a648f2b7dc05306b60272942c84125095be63e387c50f9643341ee8650adef15dc2fb54cf81fe533ab77c2992ddd5a5614b80972d2950ce22993d900e650ca4cfc4ef133d15b62b68904ad0b5a1447a470f88aa1c3a394c7290b255bd600f95a4a3b7476c9c85585a3a65612b79c1b322415bc61ac94c8ad1b09bcb4656ef852a00824cfc383260a267c29356ed8fce1ba440f549b89220384a4d561d90862222ac5c79b2be12d2e2ce89e716960164b0e8ae4a78f176c9e35111852e0dea5b6c03b048a2a3c191958b0e5a2b2432887e110120a22512c08116d907360aa942f05b60b2c88881d3039a54144ef8a24a22350bc0aa80b32af608ec53d853700ee))) (q (ReplayFast.packedGroup 6 0x507213ac215207a0adc20887cd20321e3c418837f0fba0f743558fcb0672370c6e486ef1c5909b67a287851e9d0956b65841d0836104420f8f4d05663cf210ac7810f164062091c3e107be0cfc49c8f6506823f5207fc51f17fd02f63228513025621d43eb85f6813313ec08a8b3880db1a8cb71401b80da006c224822b1282056a038c63f148d01b600d84492da630c410a80ff0f7e01b4224814d279a01c440c85fd28e6151c29985430996133425b84cf090a026405e8275099e132c25b84cd0a8614cc2a39473090a026405e812307ba121412a919102f605fc06a86210d4a49e212ac31304aa312c6148c1117b230bc5e086fb09ee117c22087e929a6208a12ac2552e2e22ac3f2883708ca2f3c61094d3138509566078c2d106e11943f78a1110ad048e5f68a8317d502f60f5927d2e3646ac9f792f502fe496c52383131069026604c9713175901c60368449029a4f3412794731862151c10a81eb01fe1efc26584cd096e133c2428071017a2eb45d58b9917222e845c78b930fca202c22083d70df6046c27b88231a9e27fc5ca8b392dfa0a445d340bd817a302c6078c09176a5c5c314971b23564bd496a40bd817a2ec45df8bc10df62eec22087e5106e28c205ec15f09ee048c2e68c3b187a02f45e74123979a30cc61a80bd8df620dc0af84631326516405e8c3b187a2f3c22087e5104502f627b85cd179a30cc61a844111562092038cc07183e30845db85e3173901a60268078803705540368c3109961334267801b0a8a344c1fb827700d2020404280bd210629b4537838f0702288c5428a71274a1e3c1bb40699862344c1fb806d04ee1efc26686a100d2205c7c48fab2052064c61b406980da344c034826d04fe01c40104099973e2e445d6970f17562e64a4e904f1a9901c6618801b0a6a112426784b7099a132c03687bf01fe151468983f700d21a8413f826d04ee201c1ee807904aa035403887d50cf61a4c091830b013202ac04b836f25ea1eb4b1a409981824d9c1bb407184aa035403c85350fc218840bf809900e20bbc0f340998fc218840bf85450156026414e8a5f109a1cc450187ac853b2384421909882eb05d467a8d530df235c20bac17519d21bd467941758df61bdc6a8407181aa1f84310887b03ce05fa034c4491862344c1fb806d04ee006c29a854501fe1efc26584cd096e133c1ee8017009a01a40248a79284a57fc6af8819102e55ec4fc8c3719aa40dc7f8878906f61b2200dc2b9003602a41e28c310a6212dc689844915020a741fb806d00e21efc266817504da20544fc90831abe0354161812303ce190c68841758572006c05483c5186214c425b8d1308922a0414e83f700da09fc136807101fe1efc26684cf05d6077caff81e702ea0354153812305df179c5e142eb84da0bc44fc82c381aa05fc3108123054f205caee86e12cb1048e40383dd22e60a9a00dc2b900d21124540829d1862344c1fb80ff0f7e01b440384cd096e0f742ac84250a0a0bc400d82c3024618344fc867f0b8a05fc97a85ab0c420bba161c5c10586035a15cc29d1862344c1fb807100da133425b82b90a0a0bac00b82f182f627e2175c27f00f10ae6224887918621334689829d07ee01c425b89f92d42357a14ec4491862344c1fb806d04fe01c407f87bf0996133425b84cf07ba0ae42fe82eb10f201e4b5095ff009a013c0bd94250c9a33541788531053a4382178c5590a064fb4364927d2326499c8a390e92472473c69b93c300560bc457c46c9972a381c5c942eb889230c468982b90bfa01b403880ff0f7e132c26684cf150201a4364908f14da29c453782eb070202f2175c4cd099e2a245368a87049e0dfc29883c514ea561c14682eb1542335a175c2eb211d1b2625b8a8104da0fdc40384cd099e0f7400d85c101ae0b0c2ac83c501521b240bf81e714ea0a9c33c87e11786344632396c897932f246b18df51ac12f2668c8d77115e35c25e1ce550c9129d640b88152bba30dc69690448d93170430e862102ea291c5648cd51a5a40ea161c4250a0a05fc3108ac8857311246188d1307ee093c03880ff0f7e01b440384cb099a12dc26783dd1a2e2a0403493ed0c1a206415c85050a620b0c84781270b8a4bd40bf86210cfe4f5c177d1732ded0b0e53a8a7114de0bac177925a824703fc3df860d00d201b4161867f2dc2423c30685c52be2048a33fc0690182297433f85f70b8a423a15cca8100ba13342ac958706fe0f1405b828d0572358c6ac8ced1a22352c37d90a28573132c26684b7099e0ae46bb8d710d9222bc92842b9899a133c26584b717862f2468c82b919be346c92d4d19916a4f1268bcd1300da09fc03880ff0f7e0f7468b85030c1a20648704d179862344c127807100ba03fc3df84cb099a133c6994879815221e42ac4bc9899a133c68c8ce11792345a68dc2ef1a6a346c6724d33972a2e445d6970f17562e8c5c983811a370a3c68bc8ab0571344e0368449029e4f32364c6c91a110a9e1ee958714f20a9a66ec7312d052f9eb3a830880e301b413b807106d615825efcbdf031206347bb4bdf9eea064c7c740ff889203fc03693cd04fe42425edc89517b52f2e3d8869b0f5d03fe07f90909793133c2668d19051a0a44a128d131a36205c44a95870a6249f25e1cd6f0fca356a5d9ccf7112a33e25d2c8971af1) (q (ReplayFast.packedGroup 6 0x94672783bd184d08be20e80ff0f4a1044173879f0f9a1f7435587a71062048c47e8e03207908567a2879f1e9d0466091901b024603fc3cf84ce81ff0464b128215024603fc806900f20561e5c81f879b08221f3441888fd04a210747a882e9056e15f4701873b1b790856091900f20561e5c47e9577023103fe20d87d90246403c815879b11161e5c1288119083a1044175855901fe16b405582e9042a0f4c1438254842b104420e900f20561e5c08c80ff01560ba420d879b05d615643e68831024623f412883df07ba380c39d87392642138454583751fa20d0c23240ff8822106c807902b0f361e5c3e68831024623f412881190b3610741ef822f001a4d941ba93f526425474171873b0e7a03fcb128214845f0464b12822e87a710443e688311f5e410c178c523270108be128900f20561e5c208841d05d208bc12a841b0f360bac2ac87cd1062048c47e83df07ba158c39d87391b8a37246de84e115161b8c7ff42eba01e498c08c42918b365072117c22f2ab909a69c08a45113622b44598f2684af0094aca42518232589480782510f2e3fda128cf3f04a2048c08c8773083a104447e8ff305d2095c7e0964d2aee3f9c2e6857d0df9095e1438ff684a3046480781230f9a10742088ff70f2e1e6c47e8ff31062589417486851c05046608c8ff70232048c20e841b06f6403c3e684110f2e1e6cb2088fd05223fca117c73b2bb5046620e841b02460dec80787cd0822107c11781190da60bac178825704a2412212bc123201e09a4117811904ae508c17582f10da6107420d837b0f9a10441e9825120150f4e36987cd08221abc6e88e2120561e6c39d88311d0a1bc474542f1883a106c1bd8f5f068a0d04b20904685d7403c117825728460464134841d0836048c1bd8f6305d63d7cb208f6e85d7048c7b886af1ba238841598f5d08be1cec7b74257845e0464369841d0836048c1bd900f0f9a104412b82eb1edd095e11781190da6107420d812306f6403c3b987cd0822107c12b82b7007e0a7482482eb8f365904148c8310a6a119212bc22f02321b4c20e841b02460dec80787cd08223d447a7834504a31e6c4188464845f048c80788fd0f2e3dbc09188fd0dfe2304807812311fa1e5c7a7841b0246403c47e879704d210743b98411083e08bc8244119a01e04643d0879b207908be01f8291053904668078119045e3db208cc41b024610741bd8411083e04647af83452c82412208cc119201e09447a587971e9d094608c8269201e1dcc12b879704a20e64148c2b121d63f2a12bc03f02461dcc81f87ab053a2d8c12a4251807e28544b9422f8f2e3dba08cc269083a106c091837b201e1dcc1f083df2846178c11782eb0f421e5c17882ed061a3dbc2c6841b0fb2222c20e837b099e0d14a11805d07a60f7c1ee83f717ea01f45f88bfb17e62ff45e384392dce121c407829109f2264c4ad946f081e0afc9a0825704a2246c0058119006a15842fe8bf887ef0d141ef83e3016a0fdc890934303563e8c0c181ad1f210fde49088c907360fdc291904a87ef107420d8411083e5832178d00f0f2e3dbc80787972846402c091853508361f6480787a111161e5c20e837b0ee64c7c49088c907360bc42d683391c4e387c453904a85e3508c3ef841f17ee2fec2b58bf9277617da175c41d0836048c1bd903f1eda402491582f12c823f74a27934d12424d0a117c269083a106c091837b201e0f841ef82eb1ebe0c34117903f068a3db2117c41b08221e842ac80b500fa08bc98542eb8bc6403ca118269083a106c091837b08220bac3d087970ab202d403e822f2616570c19c8bdc85d7107420d812306f6403c3b987dd0fb21f3446086ab28f215143cd87390e760bac44583f68bc709a422f80332bb61ceca5f903c8b9b3fe43578fe68a6b3d7c7fc964b1ec1119623285351c3a39fc39d86d71cf514d636c86e31c461cec74344659cfa3884745873b0dde3a12134c5350246403c2328411083a0ba4a1182e30552106c1bd87730a8a17341398c0504d23fe47b08fe71f9e1abc1a48e2084d309cc09183e31ebe2b2c134806b17b9173629a8411083a230417445459fe640fc7b682b9201114d638694bf083a104446082e0899f107420d8411083e4122266c8952215119638388fc88c754ec17442c38586400222fc0332ab90fde7118e27112a38921cbc3df07ba151c271436fa89e258c1cb42b9808e0a761a2918c84ff0f7c1ee8dd50926377213ac3df07ba25fc1ef83dd091a127c6e9426d8786576a10ac25504fd03fe1bf84110836154c82180ff1ffd048e13a836f1eca1dcc10a836f057209b40918341202a0fdc14e900087ef0ae413a836f04da048c20e841b06fe0bb41b983410587013c80c930311821cec5654123842a09d41b782b904da40540918fd5010a0b0cb13900085871dcc14ec047231a0a7480c426d85720dbc13a82150ee609b480a81231eca0adc16142b985720dbe3c2902a85e31f343ee82ef8d562302175d04305663f32161c03f231909d613a82c30f261e147fb42c384ea0ae680c87871fd109d613a8785201d0a9e19f88f0853b0f841ee82a905663f14019941f050109fe5eb8bd30dae2f4213ac37f0b4e58dc10a8773083a104481e90190f1e412cb1282e91e9e0adc13a803b288e402c528890d11920e7c2918fb3015e) (ReplayFast.packedGroup 6 0x197ca7847a18f4a57ca3c7c61d02f9073633181cc8e5b1e944b746d98b9652f22e2c44d0b230a5c170457b852e179c1744163a76606d40648162841f083c9bb43f9860e0c24125846f16310a663d088c10531035606a95a485331b64187831323860c7c949831d236e1e84a5f907506fe47d43c791dd07f21cac14c43f9a72200ecab4943d11ad0a667d98fb500761cb42c4875b048a55a446b828905d22a641fc859105321f842e2857a8f430c4c36c91c3063e4a4c18e91b70eb63ecc7da803b2d611e3e012959514a247ec48289590e564c5c8ed90d28f13174c2b0475b8e5e11bc58a47559eb654b47d2458f8092163a34bc5970c32164a255c7970d2e12ac3a246d986261b648df46fdacb60dd236cc31d0db246ca37ac46d0616092c4af46d9861e0c7c8ea86c9a81e19fa349c6931af2229c6b14693914222e46b3467f8e4a4fd412286a7007649a2324c777056e510a322c34510e61d6a314d65b03c5179e209837a8bcb016436385768bc71e143b6420f841e02322e7d63d289d17362c992ef0c4516ee19f830c8aab1e7c4b740678082531403344ab90ba1f82065c03701950b6625580e705b1151645e921683df07bc92e44f983f2038c456923f081649aa267c451106111962838a4688c7155455b850102fd0496287812488bf143caa944398c3619221fbc4db27f50f4e08b813c8783114ca19807327b2093c21394550da60ba21ddc22703510df628b88e32d2e4a5a138c7fd28d907960b581e484cf087ca1993d904ce09c408e43238ffa112c20142ef8fce208a09dc2fb0905039608b85bb01ca1794854813a85d713248ba42d98fde1ee44c0886b137a285c2e787bd10a50b0eb0e86b30e8909fe369874b11261dd443986b31e1e3cc437186e71e6a271470a425186ae297210ac4d510d1080e4fc8ba880b73fb402d8b0b201e00d405480ff0fba1f3420e80b729fa2304a6385b32b5a16dc36885610b2e195410195f30c0e568410a807d230a0b4c4fc86ab2c5a40cc7c3841b083a0df48c2841f03ce09447b88f6b1eb208bc7aa42518fb2106c448902301fe09447c68fb91f3a06d46c8425183662e3a101c0ff016e16dc16f961480b73d1c8078fed01fe57cc7d48fed201e0944161827f00b6080a161c185031246147ca405b81fe403c7f686550b5e162c128841d083e165402d88cd00720f8c1ef841b04fe079c2c3818320463d9c7c38b751f29080e101813316163e1a101c2c30406252498b814b1ecd0b0e81181b31ecd09fe07f82758b2e579a136d43f0405094607f896e845f21cc0d742158836107c1ef83e30cda2c2c0f381830345048eb4596971de104663e684112a3220c207fc0ff02323fdc08c821501fe3fcc3cb8fe881ff048c08c80ff063a590c7e54123845e048c07f830f07c20f74128870d2c71094611790eb0247046407f830f083a10441748122845f085407f830f0066576c16c903d042a046407f830f2642592210ac0ff061e085408c87f52c85085608c8ff70da6046407f830f083a104418e8fcb1fc230142318122823303fc08c87a50f3e085481e87cd0fba093c35584110f4e20c43c988fd061e0f841ef960f060a0eac701421582321f343d387d90f3e03fc18783e107be0f747e5812307560f041828fdf063209b4949412387c20f7401d8280823303fc08c90192c5a54d208cd01901fe0c3cb0b82d481ff03fc11780a904a2406416a825101fe40643ce901f0f3210443e6883108361f64091888b202a23f413a928d066608bc0548215023210741738fc5056a37146e68dc90ea622846db83af1b75094611780ff02461e9447e82512aee0b0a128c0ff0f4a10443e687a71062048c13a879f252640f447e822f0152085408c87dd0afa1abc72583b7065e094213ac0ff045e02a410a81190ee6107420d8411083e09fc19182c304ea1e943cf87a7207a412c55f857d0d5e26ac48893632c1a1d5455e9039067e544213ac27f04ea03fc11780a905aa406213fc485045e03fc3ec87cd07be0f741de83c501620bbc5454275890a03fc11780a9042a046409187dd083a104419186d105860f4c3d2879f05d640f41738fcb056a1abc13a8dc51c1e0eec13f43d381fe08bc054821502321dcc20e841120323f140ca87990f3a4054173901f056a1d5435790131b8a0e94a884323890a08bc07f87d90f9a0f7c1ee9281075e0e9454582eb05df40643ce886885d71f643e6879f0f4e219a161c0ff20021e7c805426d90ca1382128c6ab1c0508be07f87dd0f9a08bc12887a50f3e09b4b0b82ee84db0944117812301fe1e9447e942308221f343d3883108361f64445879f02320f841ef83a507763dbc825903d20161abc13683491fbe0c341918cdd118109b673a8e8d11423a2a128cf65023209447ea877301fe08bc1a4826d1f8a27cc20d8123083a0df480c8799202a1abc161426dac5e4062128c26d01fd08be08c80ff045e3d947a282511f8a0a1c1368fd4850f2dbc9878b2e84a308bc07f825104db58b480c425181fe04641178f6504a2048c20e841b1faa0df41a48bdd007609b2128c331203108be117803b01fe1e9420887cd0f4e20c420d87d90246222c47e879f0232107420f903d042a3dbc825803f0ac209442be900b0b2a15cc57285f9207216c4a0b80b92c19094660982511172228477e85ad1855)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28249d388b9087a040424293ab1012185a080c5290a564c24277837f027a3a0402e859081f33b4c77e88b9087a2d1c90c8ef3020232c40ff8821104a1f943f386d31e2a3c141298df928e6111c13b80d901f20424a4396ef090a0b9c171805d06fe04dc84e852a84a710f441087e71e0a1f9478a88250da61eec3da880907ba202ca4986e51e1e3c2c40b93e50cf23a0486a84ef070e37c413e852d022e394c4ce8ef5137616f498285510fc10406769843d1dfa22e490c8ef3219a04046fc87c11ca652647828485087a208441294930f6a1f943728f0f1e2a3c2c26193e51d7e267c74041019da610f445c92191de60404a398f050fce2082105cf131dfa3b4c45c93db1e263b4c77e839119620fc43f588b9087a280450593c127ee0fb43dc80d90416355c0fe81ef0a5614a46d484eb09de13b47408ebf1856047c1bf821327b2025c9768df903be0e4c1298f0f1ca60bec1bb875d15d9082e50593f71e260e4465883f1117210f41058a0d25f214ac29389e91d0236a40f584eb1d7e047c46f420b9e2610f43f583f114024f043dc80d907da093c50593f7072232c41f288b9168e0dfc10581eb03ee30ac6d483c1023e37e41c9838712c2094c7878e811e0a394c287809725da1cec06081df0b2e0ce40b682fc841749742948da909d613bc276820b023e3a0475f88df82d6077c04b8c2a87230fc43f588b9087a4f6c0ff8a011412282c9e093a727ee0fb43dc852b24ba14a4984824f01c20dfc6d484ef09da04f46ab8e811d7e017415882ad1bf2394c1728391153e3c3c3868f0487e322e421e8b47090a126c24e849f090e394c6ab8f151d7e5294420935b1d0236a49ed8a0114164f049fb92f906fe0e1c1c58c2b1bf23c3c39e833d049e500c06c826719620fc49c38ef28f834864a4c8ef31e0a09f41b545058946141478a455190823afa282c48909423afc6ab816b0a160baa1c0c4d92d190ab62628a82813309bca0a401b88820dfc1c083871ca630ac76984cb088a44c478286f10fce006c52f855709d6140428281eb04563afc6d48cb107ae045486b8a6c80370e0472983871da6132c22291311e0a0e247878c2b11be3bf41bf88930132154421182ad003632c204cc893293228249d38a0713b627fc1c38ed30fce1bc4615828f0882202c1158219196236a404c92f30f820ac434442ad901610fc28085030a0a3afc7408da907ae0a3c04c892b13fe0ab49794aa19ca62a8478783bd18552a86b3588b71da60ee46154a0d89de149a4b0cea51e262a844b08a0c95431214506cf130de23a9412c8a0c92c35b6c78a82590de21104243849b1d7e394ca528e81057625845059499153b224c45b94611e1d2a56099955b10452a2621e852d28b65bb2543c2bb150b3afca528e8095070bec0f24a798ff251e246fc23111be4eda53ac03f288106f621a898a82bf057c0de4a71a10202924e0c22b138129bea03882293171fac4c5498d822a2632536d4371045297e22284cb0aa5293640b82a30859269e3b382a30ed926968a989a692fb1c7c3c0876690f31e5442d87408f6f29344e8469fa8320a5ca6e42c782aa02d433689df00fa16dc07f82c726d61a7c4be89a48d3f19b4b6242c78d3e055433680b500fa16dc53295a70c2a233c3888a9d11ae183c07f930b14a62bdc4ef87b7006a2304b5485d32dde29e41718a5f058d1a7e33680b502561a7c3e596868d3f1a7c33680b50b6e29b443c882d11b62c2c05a81550cda08f42db80ff13be069c0e389a594f25aa234fc9a5016a05543368a6d0b6e21e446d823d0bf620b4ad3869f025601f4a55819d03d2108417180330ac121e633680b50256055443c4a6d825619b405a85b702aa01f45498879ad12185a087c879021d25f63368a530b6e108420d8425084608ec4be850714ca29b43e585bd1526185a536c5f727ae193a532c60f152a185252fc5010a164fe24efc81913bd294e2c385b0946302bcb28445f852e117a511c1d1046d285678f8f21115a3b52508c6c111b127ce3af88e481b706348d080db032606348bb80d9030a3bfc83780b502aa19b411e85472621270e3678aab054a2a5a4ded0f70abd26ae05c941c932b0c741a088f09327206440b85728cff0cac33f497f8f2e57c24b1c597241d036e0c691a1032645dc06d9263219d036e06c8a53031a468401589632322064c8bb866d12fe264c8d280d91dfe483c2c480db0562460419a869b2669036e0c68963232200fc8d0802b032645dc336897f1326469451991a9268224741e3891b241e162406c8eff00c6036c5b186990016460499a8241065a462a4c9c2b7234e57c48ce82570afa46a42cc871f00cd25fe0c691a112c6464406c897f234a294c5b18785230246a44c0c31d0c9125fe06c879714a5258e0c691a101b2258c3cf8a5292c7064c0c691772be646824afc54710c22d124a4cf271e5222b476d49418f0e48ea471c8610f2a1d22073c0e70f71235e22984550c2921e643c8e41112a38fa43cc8a1113639aa087ce6f1c8622b4736410d821e0432435c861065a4e62433d14f15f9215e2ca967a90a709241b294b8906b108420982e88ffb1f9c9df47f581f650c20dec4f714ca06f44a2899485770a3c1c382ba8557202c1558b39133a27fc29682ad856e2092155c2ab055a14b43f7d45b10491efe0ce930c8f7b) (ReplayFast.packedGroup 6 0xe4c3f796690a4e36a4276935b1d7d024e07c805f1e263b4c21e8d5701ce3c543f288ad02023a940498f0f06fa12fc75f80c3103e28044e6849881871b4c37b86e90dba37e47828f0b088e09dc403829b0cf20b8c19986aa812722b43f2843d104222b43f28d57087a2d1c5008a0b139a4fdc0f78da9021232c410b811f0c0e3bcc983849910663afc25f850b025228fc23e817315220beca678e81141a0dfc00d8c2b1bf216b4039809301850426456843d14164fdc0f78da914124e9c5a381f909f214a42958ef309d613bc276837f101217e47408ebf1dea12fc17d9491271203640b98405080209ec1358415004218ec0498c2a82033c4c02f80f91aae039c78a8ed3115a10f408082d91de5040645687e527b610f450093c10f7203843038cb081cf355c07c805f1e263b4c0808f0f01ce042477940e7826222dc21e87e9103e280450593c127ee039c752838109b237e41c98a0d0722497a098c6e902621ffc78241318da61bdc37486dd1bf23c1478582730e7e2b1a084c8b7087a181c65881f902623a941c08df904a60e4c50593f70a5504066ab80f900be3c4c769843d01f63a940848ef30c0e0404098c6070bf232c477a8117131504267898ed300be03e407d8ea50fd6355c21e80e727822804411873d11aa1b4c61585ad0f8503ee39e84d9252503e602f8ed31e2603ec07c8d56820307e465840f981f23c542458ebf294a3a0424e8ea5070237e41c384ef1082121421e8a9d023a04047878f052dda2a2450381f9275a04dc65840fb9e263b4c02f80f91e2a121421e8a9d01f6492475284871d7e52944208e8102023c144b08df9023a3c3cb7689ff273e30ac3a783bb1e16036414d8108823b2354a30410988a610f4b768a01278230aca018073076a093c17041018e7e29ca07dcf131da6121402f80f91e2a2a7465880fb1d7e121c7528101021236a408a81f302260364083926b1de5042607c8f15196203ec75f84871d4a13b41eb848504220424089c3bb185504261c08df9153a10f440583f5020e3bcca4a89ff140e282c9d693f7185604247408387051e14b459c813105821ff436986f71e0a3c3c39c938c8213104c20a84170746025c1b9837b149e44640f34101870237e440183dd19623c4c21e8b472262521c2008f05049e09ec135810701ea52643788021140e28249d693a705763a0415081011b52143ca828612820310f408440fb890a03e478a8a9d294a21049ad8e811b520404752838101f637e2080c0f91e2a12149ed81f309de10f45048a0b274e4fdc920852d1de60e2c58488d51e1d03e6242843d115a129424f848d1aae3a9475f80f9196203ec6fc8447013209bc08393ab1de61f1ca4a847f141236a49d3810881f7121421e80fb1e0a201c13e9131080a105c20981071de652544ff8a09141625b49d393f702023a041558da9021304540f993f081f7121421e949913fe282c49f896d27ee03ec20b84150826040474082ab05f636a49c484f1022a07cc0ae852d03720dfc0448372820313bc1c3828f0a5a07ac0f98da903ca05ac17681df01120d3207dd49914164fdc50493a7140e4eb43788485087a03ec74084ef070e0aec296824f03e64eac6d487c708fd03ee242843d0556142417d8da908fa04540f987c7021103e61ee8b470446112407d87f522620264127827b04d63c146fc811d29321bc40ad8a0700ba4eb497e8d6b1e163a042848a4c80bf3c4c769843d04163a9407c8a07275a017c22481011ca6044c24291311e0a04dc78a84a5091a355c75f80fb08620ff43fa87c71bf2093c37882bb1d02142417d847c826f112424291311e0a10f49248381290e355c6fc824f09161bc454341138202394c1058ea500be112478980f9026e0e0426c8df9219a44c4a438ef31e0a093c3f486f1022504de0808e531e26082c75280f9140227347698efd11723c5447287e5252e12fc0fe410180be3c4c1058ea501f2282c9fb8a01139a3b4c77e88b9087a040409b88551e2907f6a4e8ebe826f040422483dd2492355c0fe81ef0a5214ac6d484ef09da0e347408ebf1bf230ac22f84c304263e82080c4a309423c549248d5680bf3c4c1058ea501f2282c9fb8ed31dfa22e421e81011bf204dc02f8e53071a141497c8da880bf04dc0808df91dfa3b4c65881ff1e26082c75280f914164fdc50493a7140e4eb445c843d05fa0f0428c801b07263a04787805f022a36a41558ebf091a3c5439e82be855752941568f15094a355a02fce81061e10f409e8139004e0aac02f83d907ae0f6c47a8ebf269a0bec1798fe2878314b493e84ef07233a041d18c2a85fb04dc0808df91dfa3b4c65881ff1e26082c75280f914164fdc50493a7140e4eb445c843d11d2239439e82bf0a5a13bc2768a84857f121421e837f0a32006c7408c2b294a3afc1eb848b1aae0cf4127827d1e0a1bc415f82ab02790afe2068115057e36a402e8097041a02ea09bc1011bf23bf47698cb103fe3c4c1058ea501f2282c9fb88b9087a14a429584ef09da0e347408ebf1ca612fca5288e5252d040677e8ed3196207fc789820b1d4a03e450593f714124e9c1ee88b9087a111c080826f1ca604dc294966909de36a474088590c2904de21e84850946141478a8da910060454084d3f1080104061058ea5088e3bf47698cb103fe3c4c07c8a0b27ee)) (q (ReplayFast.packedGroup 6 0x6140be40f58bc603d446e4471833a11c40bf49a780224ed24b2c723229923d6392832d27fd211e38f832d11e90a7e7ab8b1885171e1c1ac832705165bc41e6829f0a6e153c4b287690b46211c43a499f853e1daa4cec5132d4d265e05981552d51263e1bf805b2389262e86d80a920fd260e82d8b832265012e1bf805b009525ee199932892a71e344a94475864e11d45f3496187d20664076495386c61ca4050485188b62142495c157028e07f21dbc48d076d2136237884c8f7f07143df48f5961e1dc242fc85f0e81237e0d58ad891ab2c64a5b48d3aa42449a45ec8870ed921e62fb8adc90b3459c87a92dc90ab43fc05490b48e9f011c3a74851909e12ca41bc31b252520861ac96f114961da240fc5a521f5202e19a88e28fe31fc493e852124bd201e44d8c488fff0d0ca27896b14fd0c96192846d2665002600482628ffb0d8c39447f58d6a59823f8c51d2d6d1fbe1b683068fd30c9c3a247c38f0e1f0a3e4c4711ca91f0e199885d24751f06237830a8f7706a45d4446788ce0da4184469f8e8e4bbc34f4771865a21ac042871f0b4e28941b694e5299252e4237824b053e1f843b886190a551ed62b18be30e7630923c7c3e91a451d9e30e95fb0f1d09f613e84e88db71ab436d8b2b0ed51d76a0a96128e9f38145ac416188ba03240b04729902e56c2381c51f073d1bde35387488dcb1ad44be46d790b62d52364c6170b8a18522e7c34305620c442e746bb833a11b4a95469f850a0a0c12388090fc118ee0cd94a28c272c24a5b460d8e4a0c322f2c809088e100a2f1c29b0e062aa22e4c0830c4228622e2c80514751646a6a9423118252d4a0985fd2d99050644d88a1189503c631281b3028103b6078800101d9160e2869119111909de22382772a0d15ce06087c90189154645e8aac8a57291cb6488748a4f1fe42ec847a8a331bb455486e08a0b078c53844f98db61bcc9af44ef864a0cb493c44d793e623aa25fc46d033a1296a8a830c8943190c52344998b2a15d4b3b857288ff5b2c93f82b7056a4832230c30d097e0c1a22fc4c309b20c2a1f7c02507de543a1f8c22507e1019e01280668863025c86244018fca1002206c443104904c640c8130880310f440f86bb28fd0fc626881a887db4b5c93c877725b90f7626993b680e701cca1a43db882a111c15d43d983ee49721dbc4ed15a60eda1ebc3d7068a0d0c86e43d7a1ca0d2491a43c1882e109c17443bb86ee14249fa43b9852e53b21dbc83709da123423042d5852e5b941bd42bf85aa0afa0dcc72503710e963918878874702a434f43918666519a1c0c7972c750df6027970486e710d4a4d434d89463a52156c8a5055909ce3778272862b2264a3e42ff8b3e284217ec3350d910be62ca85768277142409d42f38b3251d2177c3a92d290b56b1782d4823b1fdc08e42d98b3e1792164c485130503764a980dc85830c5417c42bf807646ba15dd5dd14b50ab63b996928557205c551418b8052062a0c3c18714410a9618d939c854308c42ac427d89ce14042ac427b8a060dd2139c44305dd09be20a937284d710443e68830843b009410e4253a2621d02111c44d0591085e40484048423002412e420b8b4a020430d872883fb290c53841ef882e263a0f3c6530bf2193a0f2d629090e127c69a41df99f6581467f41b988da0cb498a41978e3e16642f1416f8f3605ba0b9c2d300f905be3388a3080df54a40cb806e82d7269c5548766826f003400885eb0b92161c2ba411d91a6133a089c113023a398444e8e5c8263204c306411fa52e0c7c93e411d914622d473641139cca39a444f8e5a8213219c2b1410385be1c6a080cdd11552373a07dc4dd161103e61dc83b300f903d602782a50d99039e19b87250e81030e229845e81330914194945081270b5c019807d2d3a1124140406fa48654a2035c61d0b4a59c2018c3a70b89006e02f8f131da610f407c809300363a94018806b1e2a137454e858301b2044a035c03100363a9404980f900be3c4c769843d168e213c45695610b063c2412780d914164fdc04c8ebf098a0df4061837f01ce0bec17f8e8109de0e1c2948c2b1bf207ac2d680c500d601bc0d0816f0041039e2628336813322b441b910a80633c4c00d8ea5012600c42628ebf09ba3c5476988ad27b628044e687f080633c4c00d8ea5012603e402f8ed30132047478a88ad0186039c6fc8ed3023a3c5445680c306fe1fac21e8b4701ea3a042778c2b044e16b41dd80c5034a0364018806b019a1ee4974802112f60cdc17f89bb05da39c475f40f59da6047478a88ad01860dfc36987eb052e03d478286d71e162aac3b0959b1d7e13b441b80fb1ce2520c176815d06ee502c0d240fb932e285c42840f58e7609cc08040e79e26258437283871e0a3c2c9f28e8081870c3c21e925f01ce0edc4d08df928b22a8204cc0c31e25006e04980f900be3b4c78984d700360264061cf0f02620df204cc4d7185616b4946401b8126135c07c805f1e263b4c21e8b47018603ec78a87e5115a207c94b8a0b27ee039c1bf801b1bf2111c04c826f01ea040cb7782e30f2a04069788c2a803710f426b80fb1e2a22b4073837f00363a0461585ad0202089c6d496691e5632c2080c211012e0302073d25f141a0e9474040c38126135c07c8f131da610f4787837d116e0e049248df91962) (q (ReplayFast.packedGroup 6 0x282000c56901ba002c1528eff0002059c2d181a70da64a343c3874b2a6e09744878913262e249c17b90f906c602a48be8a4b0596480c89d91bd0316422217bd35323bd059e2d1800b01ba1e1c38f91952a6e0974487931721f24c7c19f86992c66157c4c2917d10762c22000ceff034e15a406e800b054a1e1c3a5800102ce0d8c2d3917d14961b4c946953704ba243c92582cba6260dfc22e82f702ca34c45cc8cfd09f61df41da89f519ca25b41478350854b1e1c1ac832710425bc45258a370e2a0a94af042c1805a00ac896425d810e543c016802b1305059e946800121b2431c86e81912a6e00b4064845d02ce021a000c047251a0644a9b800104ba48848af802d058100063a78a4900022d32152d2850bc60f220c3c523030d0a2e06d8191222509769269189274644ea11fc58708ca1db206ecb0b00161e0438f926d22ba2c745c19633215a213c14590f901ba487c1958a2124964a340cc82f481bb0104187802b05620374925832d251a06641f48087122e243c4aa8999262e0974259931f047e116c2dd40dd85622e14a5780dd12390a2e00587810e3e58cc4278b83215a2c74187915d005649b45b1921f05620a2c925836d065a4a340cc83e9010e245c4aa899904ba2b8c259428b80161e0438f9633144a2d8c90f80810b4e4bbc5c190ad00822c74187915d2022403c1768241066e137443084c710c60a2c30f8a4f0dca1f82145c02b2342036c5a7426388da06a206ec0dd00c506e635e957480cf06740dc400b8e3e15a4005926d201e4acc3c38263215a01042be806722ba009414582cb243e0ad470b8aff120a141498b92b1036a3edc8d085dd23bd0a2e033915d201e002c936856921f20a945924067a566098c856857d001649b43c3871f004e0a2c87c82cb243e0ad470b806715fe241c48285870b4606ac488931713524ac498f935f16ea500419f86ad2342477c3b485d506c25724a87428ba566098c856857d0082002c936962b0d5a2c7c536921e84c713e4005926d0596487c0168263234202a487c80470ad2036c06486db23be02cc145924b062e090447646db835a23da131c26309f32c348ae42cb80162c7c9364263801649b405490f9008e4acc808900f0ad200ac58f8f9b243e4ac42ea869f23be02cc165828b251a492c0cc83e90482021c48b890f12aa26a427c82628d3f00ac0c98b3f1f6d17561908317251a539c9254505964a1c7c2d1937902d6220c2ea90f686c306741c88504859702cc3c3833329ea06744bd8b2105960b6c1b0910729ad177698b8b7126a2161c46f44f989f20972282c88d02fd0a963c385a706c645f438f9379144a58ac040886714e628ec2f18aa9148e109c20a87910a09002e00592b3054a15ce585915c854b15cc92585dd243e0c74016869f251a06640438917122625541e382a514a21a1446090ac8d3f177490f82b32022403c023871f065a21ac95c877b231a0cfc18383f927fe08fc009856723421a1406496848bbb1c7c3538b4305fa4fd419587430e8e21043c18b088ae70c4c5b1921f005a1baa1e0c31d0626480a0cfd2ff0dea555430e85dd033d002e959800b0afa15cc856400ba56643e45b1857300161c7c2b485a70782487c8568a51120e24344828951119226a42b786ad0db61dac340836d249515ce0058569006a23042b085d321f21c7c2d38a252c4a4de40b58845229e441c31143c18b4e1c7c187831d0626480c1b6899f2971091e52b950e80174acc0058b6321f215f407f8569078242b406fc5a701022c2c07f80350b7240448ae91df21c604248d088f32561002e9598573048e43e41bf8a3f0f0603fc2b483c100164a3406f873b164a487c856915d25720fa44bb8702801715a407f83c106fe28fc06f873b065a2c9400540df8ad203fc1e0837f147e0b946de400ba43e492c856915d005a385c1208041120e002c488895101be543a1e0c71f061e0c7418f83131f8e4a341e09202848f43e43c180ff06fe271c3da9011048e0cd494690ad25720adc4848a50848f169c04086a70e3e1d1c9778b430ba600ec58c82470d3d1ed6189924a8ae715cc3b8c5b921f115ce460873b16c60dfc2b980c121b20c745f1457391821a8c5b180ff0ad215cc18f8771251915ce51285a711821ce439d8b0d006a1e0c07f877306fe1ed45438f9b21c615cc5424a8793f2560a3b8c31d06263f1c3b89202950b1064409956720424e4c51a8313021d0936311824d0b8e0082541cb6324550fee26e9596819f0b8c28c40cd819e0334311419f8f960fec3118111819a067c08847a981061ea236dc6d50db51bae1598047170a0d0448d891d12a226b48cf918d0dd65802539c08322111c0e3bd870292131dec28f890894d3428492f47f18fe24a3251fca3f14d242ba3f8c7f123ca472a536cb071c2d1ba65ea8bd10dd22f5a534ca3f21260acc83e4a5f900252ea52dc24d0042171c06b4a4f9f3621d40eb96a7002e05ea51fd6cb24de0ad490448478822107417495da8ae7169c04087630a56144c2b943c18fde004c4234247878220d412386830d862cec1444a3b88422aa4534495992b2495a510c71f066a51c211ed56914865042061c239047a030c1e64a19abea29c250bc8270e392846a088a4a941b064c8b349f3832645a24f4d5b322c91bf637e936488732c644418438939b) (ReplayFast.packedGroup 6 0x350c67983871a290e263be838b0712339a3becce10726343a000cb6300011d3e50a874f1e4a22dc76c474f916222bc4548ed68e2b22ec4518ef0891b225c4578eda83cb079468e8d29091a347a0a0cc4f0282599460c470f97b22f6c5eb44a3892e128c75a46eb9cbe39744568e3a8dd329147068dfc8dcb144c29546db9cbe38bc2498e348dab35945dc8d7b1aed1b1e0eb96a68c532524b368f2511363b5a2fac8192a4517762ee8ea91d8517762ee849f09263ad22eece97091a3a6a2eacc171832227460e45bb848a0cac1444505ab824a3226bc80127bd12ce0f28d271a3e34a43f18d1c88f706648ae4385acce4dfc78f88a11da90d366978d03091234f2156c38515160d34750848f1d75048eb45812326f60ab44548eee870b145c74c8a8a854f57f414042a589ce139422293cc841f00fc1074211909611f20e7c1d3110e193206fc0df1bc90626b6591d0819b144c90b4001a43e000494c96bf0199043652b8086821333dc4598cec81bf37fc44d8e00819b037c10882e5147e033408490ad017e00b495990f924da0c745e2832d24960d044ca94b32c3251a44a74109821a037c10882e5147e033405f928d144e00b4807901121f249b48d096530322243c5c88a49034e4ac401c8108821b037c856871f0b3e037c10882e5147e033405f8a270b26062495981cf061e590c18b831d1fd648d453993ff021a1d1c3b08863049b3d5ca8b41cf81be02fc016859f0e3e2f14196900f202243e4936924b14e600fca57899515b62f420c4c71f0b3e037c10882e5147e033405f8a270b26187c310802d251a07b4959900f202249b4539810d0f064ae438189751222021c0cc94d122b904365e8871f17aa1ba43a086d50fee09345e940cd81be084408680cd2159043618e926c819b015401680df04220b9451f92b308f60a940668773234249b4086833f06da135c1cc410d94ba06ac47c8572819b49b425980cd25721dec6e38bd5065a031492582a70102167c0e740cd944a47fc8d0900f2a5a00b42cf871f10c255c4435874124961a14340894f12aa4d5448b8af5010e0cfc06d8189250229748be915d23be084c4228039070a033408644b3ad9e12cc19f836d09af25d44e7924a839f29748be81cf0a5512ce936900f2a5a020438f96cf10ce0cfc3a0839910c21dec95c42a5a34249b406f871f251a594c0c8891711921c0c95c878310fe0a94925955706da563c0628219041a12ca23dc21124da403c06f8a3f0b3e135c19f836d249611ec3b988f089af01549408b5f018912ce6798ce10716339a152c2ed08ba0cdc9c48db88423037c856859f0e3e1e1c9bc837f00b608441878321062e4a341528b210f86219c87b80150bea2ad2152d571054a492a108c59f0e3e1e1c9bc837f00b607a4108837f00b61e1c95890f908f646845858b7522b911ee2cf871f26f2020c53985930e82158c2af800d100215dc126c6c12a2d08463c3859f06c645f452e8513035658ac363805501020dfc02d871f0966057447c8a2508f614ac8ae8845072200e4108824c89671e1c2cf836322fa2974289962b0d82020438f937906fe016c23d8a250a564684539885f2a2d125661c88a9187511ee2cf878706c629748be864314491196539862116810b6e009856084231c7c3c39379146e0c9cb78952514e6292a0f4c9e7001a005408440dfa43e2c2c23d831d005a037c23281eb05b607a44fc8087122e243c464931320b2125404096250421125606f82db25d64aec24a82b32a7912560f482db2a5a01242d380810e3e404c96088c10b264ef4a5a87830d221714b2f85f925de2114470447b83d202a4936446585b607a42d3871f08c9037e90f81e905b611eca9680490b4e020438f831d15ce3e9c01a94b511820d642c993bd0422176c2e990f705b217cc42280df13ba296a23dc0a915ce472a1b0c629013d084601a847a83d312cc0f4900f06c107a616d94b5009e2ad40f481a50bfa4a3416d859f1326013c55a88c10d2252d401a81e916025b340608211076a0efc8078941092a21042e244b38e3e0b6c2cf84658106013c98184650b2511ee2cf8993021111964608993220d0d8616d92eb0b3e013c0f494b511821a4455a82d9132617143e180c1160227ec562435994e623021a8d127063e44a217bc1ed24160c7c90942cb91922caa152c787064e5bc44468a3680170fa40cc800a83db0c8416541e985b6013c4f382a517060b6ca5a804f156a2304348859f13260b6446c80350e3e17f4b66870f05c6105c2088413088e11342fc8a730b8a07a45858237034e217417b84d703da4ae217bc85d0b3e1c7c546884b14b60cb427042db80024a62165c31d24bd0a960008b31253109de01a878884bb2c9ca99421185b609dc5bc85668317101440486a308f5059e19687c081df5bbc17140dd866a5432050c8a11ae9002e10880ee8003037458f80dd0002002c1998b1c8003002c00080dd06fe016c3c380a116ae1c7cb198699161652dc0d485630022004c90087f50c424e0c58c40a182ce002c06e837f00b61e1c38f80a121f1059e000800b251a03745ab953702ce06642b9416780162e0c0b3950f2159059e005871f01ba1e1cb19837f00b6243c98b9351263e06ac19f87290d3252dc2b1801100261fd44008b1910825692000d1a116160002050c5a726f2)))) (q (q (ReplayFast.packedGroup 6 0x9bc01a85610c0a21fa072ca4104a6224c33981eb16c6000412e928d01ca223c59a961d2ada22247198495108a104c3a082e70986089c259817f0a090396449867325661dd4072887e84a70afc000889304a6123434c926d256e1de45b194b7164a21cc161921f0bb245741bc84050f224a321d9c7210e46235215fc37f00b6094c5ab80011126123434c8b83148221cc15f8887202242b49258b63296e2c94245921f164617642b1847b080a457494682872c6621a400883e921f220fc4208d2b2b8a069a15fc253148221cc0008893091a1a6415f8f1b0a4e0ccc198928d0e7e0ecca448e011d56096490f473f91260e1476d87f728d621a47558841090e3b12293c2530002224c520887313f62d8c5ab953709170dfc02d869912ce0efe40b88130e250afe9f48749066629044398f231e363ca409e88a907663c9c90f8e0128d60964755426f85ca28fc70a411d913e379c08e8e1084a7000444982bf12ee2904439848b24da09bc35982c30002224c35992b312ee1cfc1bc88c1251a42b428f82b704a64dd470a42c39cd21ed418e872528e2487a137d26d000225dc161889300020de4946851f04a609bcab6924b1e6e1c94455874114423cd21bcc32d066a1d62161c89300020b0c3a28e690e4a1ed215fc0011126271c3598a4110e64acc3ba848b1892221c8088527057e42b490f82b51c2a0efc1bc8384938f290443988930002291c245888720224acc12e8527057e4a34856921f2a420c8494c89c7139e0c9c87c82872495291e52087752565290600092b681cb21cc44980e5134215a4a10949e94772304b6894b4946f09dcb2e4a279bce38444568e1281cf039c3a4487f824608c443f45259cce225473240e381c63122261c6a72a0d122e4498f232ada1acc29240e384623bac1138d751126038c24e848b1d623b2440184c281cb12549d8860b0c0a26842ff8eb1198a3c5c78782cf1e32385403080e4934318142af42e7912600041ff8123111e520413d842108260f3c17380a9166216a2292c4950e9d1236b0e86b32c6504f624696d71db1038e77581eb044e08b410d8d75198a36cc21d84f1022a14944d08abb027a04e406c80e101c63ac478b83230bca260c03083d694431a8c267425391261de4775888f166a58741294a15ac42286a4fdc2c31cc125ae54085032abd09eeb0e8889108a164a129c6b30826094c3c1426f86fe0d0c4b594811dd609bc13d4759a496487c1a1875884f70dfc176834304f63a424e7c05510e6224c0009527111e02b462449c7858639a24b5ce912ada39da3acc759289d24a6afc8972900f24a44b0479187d23ac23acc96b0eb1149e059852718911b2659a948104c9149e05988932ada2224359948115ae1f1c3c889c5079d0f5e6f38d8f1c2908a600083d72ada09744bb8b63100e149c43f82290462086411586d5278e2304858869113be441c23886c88a4f149c2674807817e0b9451f8bd487af000412e897716c6271c24a8807017e000424a881312ee4adc13b852716fa20c43a2841508260cb41bd83d713f5271e000879102460ffc05f888f2c3a222401a84210826211417189c70b2525de4bb89cf24dd097619985430e920b0c3a286a302461c9439188312762104c12e49fb9d1e3a4444d8e7693eb1c843684385acce0e144fa88b9114e3cd24fac3852cce3bac44f8ee6939f1de496249c791e216a24dfc19d2bed267e0ce817e898721042618868930b3bdc76588a51df9260e7668f0d11423c3a4bdc17d02fe130c3fa40a19ae202846a149778eea1dec93948bd93de1fbe1dd9110842308444df9388892b223c44484130f8e20c2114c225045212521b8c5a706e222f22f6c5e90fdd034e06991d30bd9257ea96959286a3161cb5c41ed83da0d4211fc58d047d2426a5090608fd71ddcaac45198da614621edc44b07b504d63f58134886b1f5c21a47ef8b4a242238ac8af0e291236458848c89af205426b472f8f2a257a2e2c8190b891006450840081e7107407941678e5e059a1dcc72b0fdd0e9e1d383b88d1719acac544ab8d1612aa415cf2f10550fe6ae183f884ff189413f41e983d22d2a4b6d36d284d04d609a8a94886b1f3c72c4267876a099a072c43501c919163bc864481e7109c079494f903658424a4d64f16d925060408d92921b10fca4646dd984a309c36e8c22921307448cb45ed8bda04b2482d3b10c5123de5f58bed112a2fba3c1c51f0f05017e02f88f72cda50a247bcefd1df6225477c416b947614ac0b548f1809e4f42443d2b9110e4ac2235c85d08d61382476c5f510111d9e0ec87668f873c7c3e18f208f231e4447688b1116e312a476cc191152306a06ec44d01b91df6457877c91bf167c16c88bb9326202245aca45113222ac70c48a39482571cb3188b91899221e32b91de90434ec44e28282892b208424a487f988a312444a8c4690cf3c8c790889b1da9217e60a8c39114a30fa410c821189222646234821916a228c626425d8a860972404cfd3226e10b224ac49518790d2e1a592ee900f305c4038c468feb0044aa747e399be341c1c98cfe8f87225479147c19a1a342444f8d028bab17543e088b7114a313223dc47b25191f0662288a118911e466238c45115a305a3c3d5af252d1e0e75b8e9d09263ba23c0cd491a8e22546a2477d916a22ec77643898712) (q (ReplayFast.packedGroup 6 0x49e418e94428bbf1a8c2ef8ad08a5f23a429788ea92c31d04af78b088db349b44c090ac81d30c844e3891712262554493800992c21b6400480e8939f0acc9ac89c7805a4eba074c02d01d126f6a77879f29f1269e2cc8000932f00a401f82b116cd26265c180bb27f925ce2ca85772d5659ba4b3c50d012124ee21386cb1e050d1e09182ad252d01f6a168347221d013616f80b70f4a4cbc03e85b7009a182c15d49318ef229fa45eca2d2dd1202eaa881828d371a6c4054153917a054a41cc4c10fde0a020afc83902bd23c63ce91ba879325cc4c4953e86ab14e41aa83c88187153c8dd95ab0185239e47383d08a870204019824506ca0264092440f8526103a23acac9134d012e19380350e4a2c3c5c188c1146e012c1aa847488d70ccc2a188c1146e50bc025947308d51f2651b90e310ba1f22473c53d2bbd13860b3846f07f20924a7684e084830acc12042c391821a8c3488a3b296a013c2599681170600d4042832705860d4c3f095bb0bfa23741d483c3084a210439f48c7932e01ea1a9c55b06a62cca402c805134919fe32786190c361eb231dc7010c2d0c460308b8884830904188933082f305e446341278b42021409342e785ce2dca239c6d9000505e604293f5048a00ec0bc867e8337147ca25410b838a18ec5ae819b08e6161c08548e38a3e15e20cfc725065a503c0cf810080b31c9400c805906162e1ca5c48e18b9e44f243cc29714e116ee19593f513de430c2dd88530a122cea1fac0472149067e0cf846d26dd032e01b89ef0b760fd406548498bde194a41fd1b5062e47023d4c0370f5120260d68ffd21d914962928897113a39aa403c5f927791fa63d1959c8f7704cc40347b5966a13823a8ccb119361d4465747b3ab9646ca259c81909651ec65ba91a688732c6421c90f683a721840e945f58e8e54242fa8b7c88cb11b4392830b0032119403385870be91eb601d8ac90ac51e4634e855e8f0720d46f047718e462c8c4de41d38f3a567a0e7c1cf03a504de3518691002604dc0b387e08eb30e4409f86a316f91196392846d00ce0c2c2c3824b08c91cfe39287e88e43264c23e437b90920dea28dd4b7154e157a23ec6a30a35084623e884904211b0603787ba83a7074cb3c459f84960c1a21cc1370f1108ce0ce954083a716744f385ef0cc6264c02c843903a6561440441458a8602b40e282332df6474ca9380170289162e04e80a3002e24ea28dcb7d14e5122e3cc848a83d316744c981e88873167433189e70bde003400a88bf2dbd073e2d1899305b2167c33185ef15ca073c36091d3087252c2287c5a100aa17cc2f78360884b0c9c132437b9096164a160c74710c2038a080d51d065a1c9447a846d0616007c124824b06f653b421284130a1e5694431960b0e8d024630e967c80f7146c04885810f5a2d4c04880e3058216043d688610202151c01a9299009e52d4585807b11821cec348866f222e23c42708a99166a162cadd45b988de28da080c5b924da02442c087ad0ee62d8c87c92b72566487c02381008b830c8c274458b8bf62392160c2c124d9160600092b485830b0428dcb8325690b06946831f256a2d8c4608b0b05821a1423d8087122e2554959921f04de146a293c31f252503a61f4819901d1038e3d980010f61024629392b501222e0c88b80e28a4f49b429387708af30c7c015819928bd149e95a800101222e0c4bb85268a6721743a245279706290494c8345268624844f894e12565038e07192b08a370acc001434186820d1492c43bb93de0eeca2b43978a7e14cc2164091a4da146c95a8091257215e40c2866910c2151c797839711ce21ec51b451ba572146c95a809112ae19a443085471e5e239c43d9117146e40047b2951d05ea3f5228dd2b501222c349468001222e2e0c5b188c10316508495b92b3253209bc3bb8526855f146c15783948af3141455c847a8a4f1abc75643a7865a238a048d2b5257216e40aa80010cde277c04881550cde277c01a856111821a8c348827716c616e4b66804f282615e446c85f30bf616242c593030fc2216c3a288eb11c2151c1d388d1166a57ac19b4091a4da2d8c5c18a4121f2024494d92bb2442011c14ec77702030c74159829c81232904460868516c62e0c00083450122104420d841d20023f1480a837b05c61abc1598100812329041a280010b522c34871929922ba468406d80908a2738c4adb44c3809e2ad2259c8170af112366678d030c5634321e9d3d3282a337a1bec33909d10de626a817a860323a459e8513046d080e0d1820285cf10541bd42c3809e17042de837d00410afe1728bc484df487c1f4915c84bb1f2cb5e42299cb6362c3158e6880d32aa42f1806882ff105c0ab887880f70dac2f2807a82f305e4010412786020becb11859281eb013c2fe81271c55039615b8a7481c7094c44980010ce62d8c0f58a4110e6039435980e312ee09bc02e80351182055434886a30ac23c3c66286050bf23cd478c844307a624c44db85850b0209fc2b480f481c70dfc449825301ca00043598a4110e62d8c33992b30eea038a072c893000203944bb8229251a05fc4478b352c3a55b4209874109861e0c93642298002224c072897704a62d8c339817f111e55b424a841b0842104c11482e30b7228fc513417f8002224c0728977148221cc1298b630ce6) (ReplayFast.packedGroup 6 0xcf2261c3670b02023c33685990b5e1dcc5628a4b14660b1c91692792d22265492b43678b02023c33685990b5e03fc3b98ac514960b1c585803b14aa2a2c2b0927922ce42dc81686a90d2a174c3f080e524ae25e44b595170f624b42072c31301c90d664ef82132af50b66991824b15d50b361838939067a11bc23685be826319b42cc85af01fe2b145258a3326ce04c412e8157028e0d9c102425d8ac2157c30b860f001a09743fc88310e02105c17c85f6840f1cac9c296c32ae508164bc872b0ac2157c009938b04ba0c1c49c95910c45073603d900f039906e6ade807a81eb0dfc02d878d0d3a03d40dc96f881eb0dfc02d878d059a1a7438b408f811e160432f8a4b23d61604047827501fe03d404493bb017652d42ec85d30cbe06bc5858a4b26d24a948d38a8722cd06be2d1861d11fe418a07ac08f158e1602047c2050b022c2c04480f526ce0b64102858126ce023c0d78ace840b1604585808f011203d45679367040a02ec10395d2840b4d9c58588c106b2283207ac5811616023c2cc879313f201bc07a8a0d23d503d61bf805b11de0ccc527408f81ea479c07a80890b02023c9b38b0b223e47340158299010e243c5249177040a0b6605d9073040f291c10342058b0203d49b381af91820d648f540f5835e02242c0808f1616458c10281e10346468c0d69463150e175c07a92a0840b081405d8a4725a108169b388c106b24b420d7c1b3011216040479367161606bc0f081a30bae29ac46080f502d608148b340f5a96a17644608b0b0b32130c46c82d90bf203d450795f0840b05ac9528a87234d06be047858126ce2c2c04481af0176291c10390b6835f020c9b38b0b0b322304a5a83590ba617648b3927925be40b48158a03005608142c9894b0c4224443d6969b010d023e04785810b321e4c2d7837f00b652a4a7e8b0b23ce447c8398b7522ee47ac4fd88ef159647a2047c5811616022430f81e10346187c2cc87930b5e1954a7e8b0b011e468c8b190b302662022047c61f0b321e4c2d7865529fa4d9c58581b319b206bca66826d0266247c8b591671396023c4528632835f418485d906f216e06bc452808e91df1c7c9bc8a728c3f020c2cc87930b5e19541bf805b26ce2c2c4b088ef204a187c96848ef83665334136891b026624447c491672a1e1c7c477496181060dfc02d879329fa16647a490b70c3f1c7c2c98a730c3e18844b0855e959f2c2c4fc45d78112175a103c20722cd298e7a48a629597293c4d083b50dd90d6601a808302d62ba41ac4a6388fa42da3dbc06118010d7607f85ae82a30b1c03d41438286054482a835d159d05ce3db865a829f053c05b8172942f197caf849fb8002291c2cc8a050e3e1e149bc80830b26187c310835113f6174435a83b5142d023e52586550366023c531456da14e292483540658ada019250bca170fc1081e968927923d6081c96f4ac78f2609d2562c79327c5081e09981b3299a3f6c10349838f1609d2102c1b30409097e33396e0821b0c74086825e908f0fac00694b70b2a532c4bf46718f3619c42d7416b800216643c2871f0d3205aa352c8470d49006e00d8983114a22747674abdaa2e0f7c0bd4a6da322117491b49e38f9656e24d3c7e5112a525a477ca73061e293a37ac32d0de9058eac0912302c647ca473d3cb169920e63c980ba8baf02ec5c743938f0a1c7c52784dd0e8104663cf80ba819f00d45c180ce811f1e1498b88ef011e18cc19f8871134d033e00080830b321e145b194ef06b2104420e811915d2033c81343598e3e00042cc878526f20d62177cc5f18b616b463085d707260bbc62845d798aa0e2c630455b86fe29b44f144b3a4ae4a940c982f489570cbc47340398072158c2eb856085cf4fd44f7824510720b9a027c32d2a3a1c94a11804f29aa12cc54c85c30956156c55cd4b9156f5a64a2b4ab5a8ee16b436a4aa3a256456412091389543165c4b2872512da1a5c40c956e953b4a8c802921d200e0904036808524892a6604287252dd12a5639d8bc49523165c99c4a8d96c647d2545cb63297e4b5a3a8c21d067e1d42544d2d7157e4a9245ec0850b2a264ca8b88bc939b42d483f908b005a414c5b78317035606b40d9934d216e41bc859891707d61874043801113992a1e0c9910c8a670ccc2994a858dbe2e9a161c37f00b60b0a540d28d223a4ea253acb8d197616b46614107820e0ab24b5c59722a520662cb869700d9142618f950e85cf1c9419593f513de09146ec850905cd0a0e352828308be544a219c0850e4a454c99c8432894f20643d640d38856034a080d40f0201002e190800a81e3224c078410bac8e042a0efc4a703bd0516b1f8144855f0c6c15747d7875a25aa343c1910d0d17263eb85c882f302140bc4433865610ca536c37f1c6d094e312825286a316341a844358fb210d24dfc61f137d17b630c85ec934f269c8be497d934e25f2079c41501e5296e30f93e0832f065c0004a578aaa0002527d3490001292e17980008b6b16d40004a47a63a00023c2c7850001002e015800a81e31d2c07844ab89564cd22e4c7cf0b91289e97788648513011c01f905e850b0a145a4828888e318842384325a602163419243538e4a57a41938352944341cc14391be93f7174499a48e9856200fc1a2831d231a1dcc2d743edad221d2c1f6922d216e))) (q (ReplayFast.packedGroup 6 0x11920e1c06706fe012c021805d25661b640cecb63243d019e520804b808619b40e381cf03860fb4025837f011e00ac0449031205e4b4c96c8b75056e46a4033833f068227bc0cf929505ee06dc48b891311920f1c3818a3925c21a2c9534067856e023c9a2820f124215f446492a716c657c49178773063a0e62025c3ed039e070c0e3866d011e010c0259345123624440db92d3252a2dd48d4819d0491012e19f83ed0cda483c2c38797039e070c0e3808f00860d04969804b16ea48bc8d4831d00ce4a540cc81b707d2245c4cc82ae86b31f1c3ea84792dea0d621f6c1cf03860fd20e7c3ed093e073c1fac08f25b90fb60e7808f24f50d663e38434839f19b402181cf165e4d1419f835901721e8424f930b28364b5c92b92a5151e548491643598086073c0a581ab268a0cfc59781c70cda49d491b8b752322073493c925f033201744f7920b05ee271c1f48917122625544cc8927055e5a4402242af8e4a1a64907879726465ad4428830c839f24744d6891b1222016c0e3866d0086072405c87a1093e506c54441c9811e022493a8b75232207240cc925f24f23fbc047808916c6067c9058287246d072606c950f24f22d8c4c8810105ed071e02181c7277602e40e181cf035607240a5891b126e2d6c8c841cf838e070c13a80ff039e19b49dd83590172165c0478043007e0abc907951907da186c8a7855f26462c64b3086ad15561b3c1c08421111619342f092650ae226c44918b2f246d0fb602e8b6305ca023c044864b13fa17a41bb87710b2601d493e83452d962aba157d3bb0172071c0e19278838f010c15781c6870309d407f80b3053d0b6e01d96b2855f19b4047902f039e4b7413a8773011e4a9c817903106fe165c02e920f16c64b64917969105ca03942be831d1b7a4964196829e838f023c93d80b92775070e021803f2682246c48881b706fe070c06d950f038e4a4c5b182f6838f00fc9a0891b1222036ca87831d06260dfc0e3808f01b202245b189912302590c7e480850e4a059c5ba855f103248a20e3d02d20565a6c92b803b0f1216fa0e1c043038e0abc0e19257050e0c4c91686491515070e815902d033a0dfc336805d2b5211b44df85bf07da48b4b4d88e90562265c2c38595288604bc0e185f70ef22b7496f42af838e0674021837f0cda023c06c808902020dfc5b189910c92092492a82872455092690787970d320fac2c38589165a1d040089608838f010c01f9341123624440db892111920d141bf866d011e03649498b6324260bdc12488e90562543c32481c9038e1624a21839513d21dcc3bc85170d321d043c3959d0a8a2cf2124c03f26822484464891b12220d141bf921305ee0ac44cb950f072a04bc0c28af2839b11b4abe84be836f0664284404b8e4a0cac58b404380960b1c02141818dba31143718c408087175c025849f0086047e04790b8808b11cc00540438302175c01580d9023e073416d85d7009607ac0158199212a0c7c1a28087122e243c4649317268644840468f431e8242ac022804316c6199483d90a701d20abc0db8ab0839b09240e6429f8e4a021414f41cd823e06042eb802b01b2073416dd09b24be2d8c9a1907912360c744888909010d0a7e2cb8697154201b42ec855e839b42543bc88e2823f012c2eb85950ce22d8c42381810cda57c43b981cd24fa4214860811f252e0d144e741cd839a09261a29094839b012c2eb866d2be21dcc423874b093217bc5b18181039a497c534928f20f20c744948398839b238c84a41818bae012c24f8181296e023c5b18f491e8e42e4b4890b520fe42540dc8345063a1ddc09b83f5231906062eb804b011e2d8c24f8f4901b202240b38181037342e485a907f212a090484541818bae012c336849f0372022404780d916c63d240b3837700560fac34c920f2bda1e5c4bf872f0022161cb5a8b2d10ba1acc18784c709a613740c080db010e243c98b856d26a24c7c0d58535046e145458c86b923a506e604480d9011e2d8c7a4816703720b941f58699241e1e5c00987132cc25ad4417885d05c2107458c41b9870242e4b4890b520fe425484587771329059ea8e832d0e4a174c0598167163243dc7ab824b156d059e19687250bb221740b384e10492179c20141378ac204dc2af4155802615740b3829e81670cb439294b907f20b6a025d0ad00f60dfc02d80b30bae000406c808908d64a340cc8a3b03720734463818b0b5225c40259011146e29ec87192ef034e12040f2404b81660554adf8ae111820dfc02d832700962d844fe87cf13be0eaca98866f287111ae2eb807b06fe016c06c901108d5175e95a82c7216d16fe3ad87ac893f1e7caf9449d893a127c67b445d88ba0c6449745bba592065494e42518b42284c128817713f9168e8f092bf2cae4a6a261d24b0b9e487a1b3c31f26c50b66262951b03450b360408a18850b432cb2a40cb8b96002a01bcb430d4e00ec17e832b048a0a1401b80cb00a216ea102c979040a0b6409842478cae18a2098c72b0599023e2c0808f0cda16642d780ff158a292c51982c716160d9c261872b245a49e48b392d7216e5a6c09881cf15da4a9406d82471c2d04c62c0808f0cda292c1638367098642dc01f8599158a49e4b4d8a332d222c2c8b389790e5616bc3b992d102622dd416c918d234e0cfc9ae8307097e) (q (ReplayFast.packedGroup 6 0x11c032800904ae473205fc065017e011c02e8009297e46cc5108b5723d502fe023805d00ca007c00480890176568c8e68047007e019400f8009068a4d0449089f12776479c49891ee808f0194023807f801241ca034c7a505be01fc1e583d10292056430585030556040a023c8c100ce0194034800923d6023c023800916c61a64046d1ed23d246cc14e91cc80d3007c0478065001202dc06094b5006a0134034808b0f3e16dc30291ef23da47a43ba8180811700248f5406780124764032c01f00ce023403282750f3e022c85b4065811a019400f8067017e012c0868274817f019401f814b003e02342cb8067069202fc87a919d248a18744fe92a4817f0d2419f803f029604cc3a5801f0326002405f81ab04da1954b70810d8f3e03263d292d6817f09d42cb87a70f4a49548d2865f0c3a0c944b3864e811b023403280670326007c00480d9254206cc9528b63017e487494581a920a60fa419092452bd20c9c5bb8cfa817f1d2c3cf8b63091648749519053248a1c94af4873f06a60e44351827f2551023604692d1011a409402380650e96019c1bf805b003e064c00480d90f3e2d8c91480bf24a61c94af48b5728424b3c35790f5216602dc51b8ba70a6606a2046c01f008e01943a580670326002401580d90366505c7db869f123a247c18783c7135a2534046813321ea4134031820115161954154851701921e7c2d7858916064b6c915839106424a42064c30f0e962a2496f95e30f4a20a41aa8b3c811b023485b92df018302dcaeb408d861e1e7c5b1808d035238e405b88c1006a0134aeb86c1173a01a454292da811b023485d95190b120e42046c37f00b602dc46094b5137a575c348885d206a2c62032c06706fe016c00f8065011a011c047903125a63edc34f891d061e0f1c96e879f16c63f5c91792d9062e0c8470b9259252a42e43928533146d01960338065011b023c9534065811e2a1c00f865f011609d43cf87a5217246b400f85970c3a01942be92d880cf023400f80090112019c2cb865f2776002c30e827511fe02ec07f88c1296a438c40284b324f1019e06480c1011a023c08688c1296a00d42e98047003e019c7f68fef24ea1a7ca0b830f24fa49e43cd951921ee216ca7c4067832600ac044934300ce246c5458911010e0c7417b89912d3659140d6410d8192011c060808d011e064c0158089021a4d0c033891b15162444043830f063a0bdc4c8969b180a06b67e4819e821b3fb493a90951f6e4c640e440c9811a030406481930056499495092a52de62d8c48d921d1222529a064c01f001202242cb865f2776187413a88ff017603fc87192a481830234047819324f64a9c02382f524b24b7400f808301b202245b181010e4a0bdc548869f25a50236047808d254e2a1c8d4408d832600ac0469191233a4d0c8d3891b16c62444a539180811b064c00f8a870192052c932803f068a4a948528b7f16c6230413b8b832542165c54e4067868a1ddc033408b816e4eea033d31f0d5e43c2025c133007e00ac9a2821d124224744f883c700c61be43738756803f4ad45b1800923be007c023804b256a023c004808900ce42b494c8a3b05860302033c04b215a007c0238067243e492c94c831715aa445c0d992b0803f487c00491df021a019c04592b50296012c00480d9003e02320a5c1ad0fa23f0a00fd2b5065a5474392804b011e0364044846d02020c2c00f80130496158c5879011215a29ccad287c90586191c2d4408d865a54740d1906d1f26230451b885d08de0a92045d2b50e4a064c004802b01b24a340d48a8106420fa40748917121e266498b8fc32682022c04681ab03e60cfc257845b084a12948c7410d80ce492c05fc349267e2dba033c08f256d012e0478009005600fc025806723be064c09980bf244a49cc158810c817f012c936800923be04cc0338997243d019e5b192b48097012c48d8911123a0f1c1bf805b007e4ad4004802b2022477c0c981332a1e2d8c031830f243e3f5c15a92b28097023c95b8009256a2cbc9a2833f2496052c1bf805b0e4a0c9c5b0801304962c3c8ef90ed035640440e191a0808b162434685611086079a005c5d31f3d0026025804500124a34005848b2569002e02580450016010e0ce82488017012c95a804300ce0a1c127804b00124a34022808f007e036404494b7001602fc9a0831d272902fe7f581672469002e06c80db0202492a004c0450096010c02e80d9011212140db820f122e244c4aa8927068202fc93881cf296e2d8c1f483210b961764004800b080a1eda1a0c0670086012c02281b7041e243c98b8b2f055f4ad45ab924a841f066424289c72a1e073c1078249a97e488a107cb6316ae54da0dbc067008600fc9a09319036d073e9388b632411019e025808f00cd0116025808f008a019e03392c8838f1e244a440458096011495941c386b21e243f0404583860d24025924b038e070c19f804b008a4a3480880b2808b070c19f89ef009601144e3921e808b070c19f89ef068a016c0258043121e26a455f804524123f1c90d842516c207a4009824b2442158458c8b7508f245fa022c913124e245c4aa82b506420fa402241c38386071e02592b48387019c0e1805b0096010c9a2891b123a24444d692b3157e4a640f48b632562487c5ba8287138e4684925928d065a) (ReplayFast.packedGroup 6 0x7401f80470112017a00fc0ed003a00fc023808900be002400e80ed007e011caf68b0b20ca197c2cb8015269641740478289003e2d8c82d408f80122c2c00e80ed007e011c79d95ed03d101362ce88488097197ca0d401d961a012c16380091616447c0478b0b003a02dc9dd80d7006a230442b804d2842030400480e5036645548b2916b0d5e03c44398bbd1c66310a072c035016e230442b942122ae45b48b886af0eea31043cf916e81af00248b44067863e0c6491a40658b2e197c4b28066803b002403280e5058e2c2c46094b50ba6035c02d914700fe3e042cb801d00da452a06bcb0b0012459c07282c71616005446094b5006a023c032800916c62e0c2c880d700de03bc9a1891b122202e489740ef9616455c7c18f85053e2a8a06bcb0b011e002404480ef2842035c55140ef868a174c585808f001202242b49343284224844f880d706ee03bcb2c82f5228103be3bb86af0fd62fec7448aef227e3dfc7be85ab00d9035e2e9808502ce0404215841910263e2c5ef81a301ae03bc61b406580ca039600484f8817300b4a53406581722c2c03240b98c4a2c2c05c831d0012459c5b1912e817300fc5858009011e459c8b48b8316c616448b2912f22aa1ddc15982b880ff2c2c88d40658012451201fcb0b017201fc0048b0b228a005401f8047161601fc02d8b6300ca00247c4912f050e44f4af48b57220e459454c952122a9019658580650012445203fcb0b002a00fc023806500fe03b40818adf1242232448d8911068a1d2c0048b63021a19b40728119063a265c158950f28860e5409781850ee61de428b916522d620a4180411996c6002489740e586fe1d2c004808913021ddc3248f7b1ef203940f6819f224904365b18adf124227c41bf8009011202ec0869165130244ba086c0090f2e52dc34c95a30b6e181438986ad0c8a45aa081c00916164452076cb0b017300248b3407f80122c2c8b14065807e009400a807f00ca4a3c05c8adf2632594a05cc06501720024585914680cb02e403f803f004a00249d9891b1222019494996531616452a032c03f00fe02e49d9891b126e24440da800902ba009407681912ca601940b28a6d2d5e482a076cb0b22a102e6585807f02ba00fc0048089017207848b1815d034200248a893b3123624dc0da80250322239c0b28497091e122466d8cd12876334a05cc07f008e00fc00a80090cda02e43d080ed276606d448d891d122224dc4d6915103220194343816508b6506c0818abf22c9040e89c915b27ea44aa076c00922c501fe58580ed007e011c00a800922c64ecc0da891d123e26b44e5807f0916459a03fc74b22ca2afc8aa84990bc218dc31888730caa01fc8b540ed807e00545858009228a459c7c4874b01122d8c8978287130244f48b28167296d019e4ef87e080cb0c840c8950e809700248ae4047801215ca01fc0091616418200fc009068a0c749cb8777231900560478009161645a2004c08f002a012c08f801f009600240448047007e017e9dd811904e900fe01f808f002a4b4a023c08f002a4b7201fc08f00ca04cc01f81930096011c00f80090112413432a8657283657c405d87a70f3e0054973404b811e019a01ecd7f1bde07dc6f14015803e011c03285950012022400a89af093217bc2f58591007a17642fc85fd0bf616c4af880bb078a1e9c3cf890104f6289c02590b3048e42ea025c01f0f3e1e9c02385950b620f0c1e283bd0762172c4c981930266012c01d894905020f940768925262e2cbca6692528097007c48080470b2a289c02592d7026600ac04582bd00be4b8a045c08b19821bcc643408b8dde1bec640404b99ba0c1c96b804b0692495a01ec047003e005424c85ef0b2217ac2ca899300ca064c00480d90ac2157c006800f00760be447e8b3328261054b6a93cd020609ec0458133007a1dc4351847d21ee164c41881a30b9a20cc4258c5d18ce31646288c5718ca318c24986fb099900f6099803f003e158401d819304ba195401e41038d1619ac31d408b8abe42cc00f80470b2a42ec04580bf8cae08ba045ca6320dd005600f80470b2a264c032800901121b4ca5f808b011a02dc1bf87a500b609d4af8865500fa25cc35b80150bc217ac2fc87910f8e02fc85f893d139a22f483740bf832600fc099803da09a4b4200ac047003e0224004808b011a1e9413a95f112e6165403e865506fe016c05b8a050da6264c03281930ad215d40068015007a15842b1868d04f64bbc3038605282642dc099904d04da1d440d8857f136626e49cd8a0926e232cc65b8c7d134e32d2046c5910175022e2ca94c7283648544b985f90dfe15d4006856280cb0194045407f8f4e57c2032c065001247a400f8847008d01f61f594b7001a532a032c065001246cc5b1808a80cf011c2c8801e80cb011c00f859100fe01941438009021a1b4c00f804701b21264033917716ea01f404685ef02c502362ca89fd0b8617bc3928085239e1e7c2e6873e80fb17bc8e040678da60024032810d00b600fc02e808b003e011c2ca89930932093c004808d144217ac23e95e880cb00248f64047811e002403291ed0012019405f91e9008e019c55f857d1362248c9a2833f00fa54840818065001205248db803b1f56071c8df414996c646ca081c00900ca011c08681032391043614c86488207))))) (q (q (q (ReplayFast.packedGroup 6 0xc843dd9362801300243aa416580123daa0b1c0092201056600490ce82a700240df414f801206ea0a5c0090381052600490e6827f00248644137801243ba097c00921bd04a600490f2824b0024828411f801243fa08cc0092209042e004910281f3002486840eb801243f2060c00921b502de0048f68813300247b3409380123dca047c0091ee101ee0048f5880f31de43ff4069909651ea027c97700024b0c3bd92708073002487c403780064ada019c157047608d429f81a6803f009c07540038012000c00f803321ce49b47f78d6880670024001801f00b602a487c8f69016e0b1c06091010f3e1ef4ad690fd0066262c01c8b0b001202a488290d1219200dc05f90ce8073002400f80a921f202dc88087bd21fa1e7c2db94df29e60304882874b06662cb403494f928422154431827e806f002405490d12192064c88290f9016e43bc0d4875d0a420fa41908d1f19f603e4227846280671e7c05b814f264e0b4c0198331003212ac0498b72803f42dc00490ad000642542aa9050800700dc03c804f0132042c001902d1ad24ad2001c003003e4acc010d24b0482067200fc003021601241bf874b0b3602aca0c965b06ea10a46b440038216020403c874b0e4a000ca8e832d08ce214c00f859b015628aca0c808f0b26128401c93f50042150c25e881311ee40d201cc0ab00920dfc01a932c803f0cb4a8e837f202201ec95991df05fa487c00f833f0b72099200fc2b3073225d458689112c0e02e2001cb63021601e41bf8039000601ec946921f161a230488e818b0566457413781a9003e1cec69240038e4a02042cd8593023e000c7fd8d688007506419f82b3073225d44a894ab056628ac094963111825064055874b0d0a2a9c00181190d5e28f46b44119981a12445d3410b80120dfc3a590f91ed2440487f94b511822d8c86d824121be164487994210d5e2c340a88167219201bc0d48b770f1e43ba063c0090a3e1c0c1cd82b3067e27bc86d4099806e1b4c01c40798eee00e60048035007244041f590fe807300d4b128039170640b499e92b480734acc8148d68806f002482890ad0b3600dc3bc87772176281485a4037a16e013c01c803721160d0c1cd8975268e513c5b1907e806f002485690510b360dfc01b907f00f2031c48b88c907360e7c19f9691140a0262063d0730e4a3d1c7a480b92ba2574c78385df0de902660048079006e41fc82890ad005a166c04c832d11ea52e4132906f1e0e006422d8087014a243c0d596028133002403c9073006e41fc1bf9051215a00b42cd80810e4a164c2ab95d1010e245c464839f2d221e5c6a181a52c6205c406380a480f3002401b907f06fe4144856802d0b3602043928593015e01e4196909f01320cfc0518a970252031e00c860c8133002482890ad015e3d241cd857912ea4184488810b2ca641ba01bc0091e8e3d2401b9050807300248569051009e1d2c04c909f00720cd40639073015e05bc85d811921164fd42868bef10e6229c859866717c9046600490ad0132427c01c8335009e41440639073015e2fa43cb90b502de42ec1bf874b05da0d0c5ee8783023227ac9a38284823300241a190ad20a21fac53f90a527ba42ca063d0ad0132427c19a852321761e6c43086f68073002404c909f215a3d1c7a49051009e0dfc3a5907f018e422c0dc834315ea1e5c9a389eb023242ec0b7907316a2574c01c8f068233002485690510a4629fc83990b3015e52b2063c00920fe026484f90ad20a20dfc196808f00f242ec057852320e5026600490ad20a2147c28e90bb02de41ca03ccbe90f2e5bac15f404f80f204641c6804f018e0e34027831f06260c7404c811f243d02663a580330132492c1d180ab2832522c561925526da5aec922409981021c949fa82fd251a166c51581290b25008604c875b281e02040198049048a00844f793f50e4a54ec2cd80ab1456023c2c981250a1a40d42e386230c72204c451404f80120c3c1bf874b21f20c7c189831d21de437c88090db281e013c1dd94d913de054c01987ef219e43cc87f90c905ce06343578cf080f3002408c8079063e0c4c18e90ef21be440417e90da80f301e4063d2b514565064b4d953b0a4e0c4c92b902d0a8501e618e819d063a012405580c7023e00cc03c411f9f9235a2063d419067e01242cd80ab2cb628aca45831d01020c3c1bf874b05520e8c14b839d0e4a4c844ba8593126e031c17b82e31702023c22a84a12462307445188730c7248a2063c59b01021c942c99419052e28ac0d5803305ae09149fa858f024a116c0bb80c702d23e5a08cc009216e41447a38f4906260c74845803720fd04364f68634820722cc77e4101885610640ad89de81d704cc07540f18c365b22077c7790b9d015e20b842300ae23b2076c595242a174c2ec94c10a2622f2046c66b2b9e57c43d3808c8073555401c40e58f2e165c12f898881af1c4c2e9829b02fe0b82047c79b011d030e3bc9542811f1c9419694648113059c09b405f8f3a153c33788f10186069c09f81d310c251cc3da40478cde20a43d1854f0a5d00fe2a787e8803f0c6c1e9401d945a167c3f040158e161c14991868280132c2c076801d007e011c32f859700be4d2c00f95ed002a002404488e91506095c13a80ff03d22d8c8954089abda016c8a481e916c6234c8a1405f81da) (ReplayFast.packedGroup 6 0x15342a381fd251a019c19b8e5c81b332ec08a889309e2052c4a18945157626d44d18139037e497406c8485042e3a9c243849b1d82566c72e40f7828e0744334957b0b4a041c08d85fd0bf617c44c78033112607cc0f586250cb6274c4da81bf11a203da0dfc6d3082a10840fe8a71149a378438d87950c5a0ce47278c951b92054e030858481ef041c08d8625112607ac32d89d1127e06d42d285fb131e07cc04080f7029613ac27f84f709e239e47778eb906ea18fc082c3030b2503de08385ef023617f43348a230c4a224c0f5865b13b24fdc4e8893f036a051c0e8957b0b4a4fac2fd898f0bda00cc0f98081081604540a98ca9193e05741ec852d012a12141078795037e23ac15d81a71102135c6f080f7020a28a2107c485063e0cf464a41b5828e1b4c0e886692af6041c2f7811b0bfa17ec2f8898f0066224c0f9895703d6189419f84fb2afe014c46881b5081204541078825197632a432d89d927ee0f64296848507160e0c661970b1929083e27d88931412282c4ea93f70cb6329492e852d090a0e2c1c18cb92e1632420dac4fb036a250c4a3894528b2256c4ec89a30cb608741079711051e32ec76b8ef9070e243210ed4592dca2cec170842f104a3a9c76b83d5043a14b478e838b154a3c7a10ec80f081d083e6fe840d18fd06d627d814a828f06b408d81070bde074433485d92af616942f681f301024ad40da806d0ee21f842b1800d002655fc9b68682823717b40d681d10cd255ec2d280810abe01b495a410782360744334864d11021694abd8147020e29c2100c6831631051e0e886692af6169408d864d1102192c30c861b03e606b445f80810c2a1544b6c92b500da1d0208dc1f3035a0744334864d1102169432586190c36263c99280332af6224c4ab81eb0c4a051c8e9814d02ae24ac2b28a71149a120c6f0821f045642c408d8a3f0d3a552208dcce719da33946758ccd0cb613b408d89d1127e052a0d6c6690b4a02bca8881ad14a645e20d6c0af0cd20744abd923d0b4a474c9f5403383a219a4abd85a5006602bc04793eb14a64e3c05781d1247a474a019c1ad00662d8c2de81d10cd255ec2d290190cfe21ec25341ad83a219a4abd85a5168617b480c867f10f61942019c1d10cd255ec2d2864b0c361864019865101fb03fc518900e8067263c040803301fa00ec46640fd83e60744334898f006655fc2d2864b0c32186c45f957b297e2b2458c936126da1ac2019c66903a21694325864d11020144029800d0c32186c45f93252af607cc4ab80332a2202bc07e8201066a1a6c35281ac8403406421691d3020f20b430a40fd83a219a432688810b4a4c9445f801903e655ec325861b0c3200cc07e917b2a2202bc0288053251a403c46891d30402288c19d9387020e069a100c1d10cd21694325864d1102014402986190c364c94abd88d123a6288ca6881a681fb2844186403380a2014c00c800d012a0dd4019830b16260f7c564823c80670cac1948033146203fc46593eb047203f40d340338bb600cc80c842c83cf28fc17281e7259507ce931858083db1fdc43241e981c6013cada8d7283cf224c02780e31b8d078697d81dd940e26dc2bf401f81620a42003c2b10266009c18e81930172245c4898955078e249c031801f000e172ca5e826083a71e7c2994191832222cc4538e1a839f166c04094b70d321764a5d80e6839354b43488699154e24ec36588fd14ba108453981e28387166c04081c120e61e1452b871f144a070c0e4805513362d8c9de8a4b05ca170c2e6923b061e2c2c2ff89f9034605d485e907111e641920e4c1c3038f1c7c3c2859b01024d9c0b587410abe174c2e641c38e3e1e142cd931d0386003402a8053012a0fac3b58aa90ac5070e98e87850b36065c03d88ee832f158c3c2871f0e82293c3638a2514ae0044009803b032e0cdc1b6935d2b1d065e5278393098e54040bd8097032d0706931812482cb0774a9740c38b36020413d409392b248b2047c0ff04ea01ee049808f00b601ec07f93672636030c055809881870dfc05d902707be0f845b4841d08220dfc174826b0fb2106c43a80ff0fba1f343ef83e30a321bb4a238685004600ec12a86ab1f7e28940cb8623067e025c0bd8185010e245c464895507321dec7f28f530d023f32049c07b0b3203fc9d0408f813201ec9b3808f00f628bc02d8a330caa02bc0558fa920661f6420d887507be0f845b487dd0f9a1f7c3e983e30a4640ac8028fd91e8e065c512897d06260cfc04b8623157a1ab40c2950f122e243c48a88c9135225341ca892d0add023e99b807b813201ec2cd835c80f7106c3ec889101fe1044336866b03820594047807b0126016c1bf85230ab2030a0e0c66b0cda106c3ec889101fe10444b785592046016c8198fa901fe148c061902e81af1e5441494b70d32035c38e41bf8f2a5672065d4b712aa249c06541bb8d2210e2044cb63011106e68018feb202e565480e41b78a2214aa0dac5a512c906cea3d84830a1602920d8c70d05c906b61608742834b000c85c418781d6052408c818702b10686585813e833f322c641874d190906466f688991bd506361a18bdc805f1c944d78ab90aed007e01782b1000b04cc002801e80e75b54039418b8cda57c20c0c55714be0ab20bfc581006d05c69388313249d05bea96900282d3)) (q (ReplayFast.packedGroup 6 0x4da001c0030215012e0a5802d0216026407c804b025243d40d0404b82c6012c01c879f142d012e01680390296042c04c80bb0292095c0258128829700e401682752776047c3d280ba828f52dc34c8797241e16cc9d0860501764f3c38983b5102e3f5a09cd44902f504c620c842905c25772092c41729c6235a04cc099216d046e285817703c504561b6808f0b32174c2ec8979022a295434a8206822b25e41b6872b01021664098820500324c8cac786e520ad041e0c1801729f504161a1831307920e6a078cca518be29d465f855709aa225465e40e581624eea06dc37b090503663918940818f076403590670121026609290ad034a295c17980990cbe070a05ad2ef269d026698e81c10175021638f89f480db19ac99540698f0a27741b6886b065a539425083b90032563a019c2b5056e46c2018c08f0e4a0e0414f881926da157c0aa8562805b00c40b1803100721994018802d0072046409785970cce00cc9a580690292039408f877b16c603042e7810b0f0a4e82019c03102c500b601880390062058c4b586670b2e00cc042803126961c9434b8a9102b201a44b1802d023d01a60928003016a16d4085402d829227bc06082b302321dec369831d005a1c9405b809900ba0b940348137065a539400e8dc71b82218c3c287471b96222c3fc89e080d31decb299357018d00ce018833f0066165c333896b013202dc08c80690b1a187430c816326960524036810b00061de402e89630af6047c06c80c108660cac122828281b30adc01280b701320c741cc89751222534404380db027d01b63338a4a80d300c40198597010a164c3928162806700e4018c0310cce5112018c0690b4a020407881f326c201a44c785ed0cc6255c018850d102a00cc0e885a50102222c21094fb0a22003400c80d9061a1a343678105159201b4316833903cd0416100856681b322fc2b1867b0b8a1582034c957215a03640e881f30cc600c44c780690f5e038c3b98b1b0c361634035957b0bda00cc2d280810cfe5344b6f921f21620034158831d017255fc165891680d301a406cc98f24d901a60f992b712ae42b406c806901ef0ac490f40d983a2198c3268b1b0c3617b401984a680d3198c03580d900d2108407b814d216103de0c281d10cc619342f8806b2af600cc51183970a0901a606c810503a2198c32685f1030a03dc0358b1b2af600cc01885a503d6189453881fd149a01a428290b1090a05340cf81070ef24ae2083cd831c2a377c08a815e820b0614331806b02ae288c29f850481ef0744331957b131e00cc4ab85a52dca052c0ab844d144503660e886630c9a17c458d861b0b1a01acabd898f0bda255c01980310b4a07ac31280f701b25b940a58455089a03f61c292b881ef1de43bb922725964b1c2e887410e862d44928832d0c2503666c18dfb19e638540338e1307ee375c06c865b02e6274c6ef945905d613249ed841310d2384441388fa81b3227c4538e111bce1fdc10a40679132196418a40338cc603f2018c033006203fc3348a308067403c018c10700660744334957b112607cc4ab85a503d618942f8898f023617f42fd81470da6019c06c80f7104a281c5008a09141626dc9e089d527ee196c6d28c6f020a1e542c280611b025b940d88dab0062288c6cf814b088e365c54f8d89067a12142628138829721e42164105820e046c2fe81d100ce19a4312889303d6051c36985a512ae07ccabd80330be2263c2fd80d901ee209450489d50cb631bc6d28a0b27ee281c4db81050b0a01846c096e5029600c62a6803114e1052e334889303a207ac5118d9f2b3a23ac43d9387090a132409cc52909da366a082c0670c4a224c0f581470da616940e8895703e619a4abd8033035a041c2f8898f023617f42fd80d901ee209450489d50cb636b46378da5140e27dc2f6872f0efe4a34856831f00c236246c083372dca07f420a854d10565674400863f134903de31285a503a2255c0f986692af600cc08385f1131e046c2fe85fb028e019c06c85ed112602040f58daf18e6196c4e989d909be26d49fb81bf11a2288c6d080f705c2111c6cc81052b3a23ac43d863f100204e483b886c82731214264852909da3672082c89303d61e540d88db1153e363419e83fb067213146da82ed076e367207bcda70da6054c6c240d98da6224c0f5842f01b2196c4e99459136a03dc63981bf087e10ec46882e11bd103de22093db25f62074221843d18e21f946348c6b18da0d3c63a40d998de110c6d74067828e0744334957b0b4a041c08d85fd0bf617c44c781ad0066224c0f981eb0c4a036421784070812052c4a1894728b226d44ec865b01ee14ec2a388d103fa4a345bc81bf066e019c9ed8e2e81ef03dc76b8443194903de21d843d197503660da81470da60744334957b0b4a041c2f7811b0bfa17c44c781ad0066224c0f981eb0c4a036441289ff1412282c49f93a713aa4fdc32d80f7020a327465284f124ba14b4242831f19220cdc19e82fb14861e5465183db090e3282082c5a50102189408a814b029e13ac27f84f709e205747398edb1d6a18fc082917a81ef4fac0f5853b0a9a151c11281fd251a2de403383371c5e324468180e1022a04e206cc1b5028e0744334957b0b4a041c08d85fd0bf617c44c781ad006607cc0f5862501ee3a0c06c8ed70a76) (q (ReplayFast.packedGroup 6 0xa007c00300ae01ec01f88870ce60dfc02d85a700020d8c3c68729008e08fc066876913ba1af406784130a7a1114007886f251a08449db8c02819f000c01f837f00b6299c21685310a02542c231400f807e01ec209853d088a21bc9468211001e1b6a066c003000e169c01f85070a5503060ca929e80af01ec02b87992569015e03d8057256102fe001807b06fe016c2d192bd2aee4ef42f986bf0d32030405f4057800601ec074803f0ce60dfc02d8057145e55dc9de85f30d7e0304447842d105e03f2060c00306fe016c209835f12bd015e03d803f257201ec07480c1007e221c339837f00b6094c06683850e9e1acc4f192171076015c21188010c210336001803f00f619cc12980e906fe016c41380cd111a033c444887500ae075c3ed80d4819f00fc446882f00f603a431080c927ce043403d80ce821b000c421837f00b6169c53e88850d7a0432066c03f00f619cc44380cd130903ce09e8866819b000c01f807b0ce6221c06080cd04a602a404c80612baa217c38483a90ed2033a066ccb9194a229465f40c1800601ec0608363256e000c01f807b0ce603041b19481019a03cc0ca811f000600fc03d867301820d8ca4080cd06be0dfc02d835b277a17cc30180bf070a1a6496540f3800600fc03d92c10b460e1430193bc819b000c03d80c106c60cfc3cc80cd257a01ec3cc803f110e033c00187990ee600fc03d9577277a1ab42f0862f10e64b2a066c003018201ec1b192b6818303043cc80ea8183000c01f807b0ce602a409480cd0c0603049de80f30b45033600188870ce61d3c1c280cd242e1acc41d82790846104c0008865001a056c437880110060442094c07b007e4ae208fc07b007e4a7c079c253019d030600186090152180c52d845700f603a41bf805b0b4e011c0ad88271406015c3b68885028501f61af821080af000c3f08a030d6a29f201fc00306fe01ec02d80c10f4620a401f80e901d603cc2d095770d7e015c35b93bd0a9617ac36b807d11d503ce03d80eb0002030401f810a808f000c20b842303aa29c201fc00306fe016c01680ad038a00fc4a98047166a162a064c00303aa551a060c0f30192030408cc07b0b0104360018a6714e10326001837f00b602b40e2854f0cde5becad5823b23a60d7c06483cd079e00ec4ae40c180f64ad403d80f301d20dfc02d80c1021603e600185a1277a17ac2fc847d0abd0306003800300f603cc07480f906fe016c08585a1277a55dc2f985eb0ee211f43a185930abe28543108b1903ae1b14060410b80064adc0ca929881f3000c1bf805b005a169430e800b0cc223fc07589fd0eb2031a079c79d01d701ec95a40e9800605bc0ca87fd203903660b781952039033e2dd80028193000c054835f0a72365205fc3bf212d02ee5ce8311172102060ff8b9a80f701ec04080c9017501ee00180b100f6020499580030da602c405480990caa197c33592d125be02fc96e87752c3621cc9529577277a286c35685e1035604349ea40c1885a152c4168b3c817f000c2cd80b101e61e4ca158363014618f436687d50e4e53a205dc96f000502de99d8002811b33e46b682591a550226001862101b100260048fbc810712f41bc400980123eb47dd949f1f6102062aa800280f7000c058859b06be075c0514079882a2bc203ac6a70d320b92031c3390c5a337a02cc85923d500ce0198188809732fc65e889b194900e600185a502ca076c01681a30352076430e951b2bb20b6448c84c1001a0064153402f80061694016951b13ae098cb39400fa51a0c6492740078102000e5858039000e000c025802d0cbe0162001c00700720174001865f0105001e075807b001e00bc09f8129000e00e49b381190b2a03e405b813f0326018ca5a942329aa0bfc2ec85fb163217e42e4834b0b5e068c3af8ab480c7058c07c8099026600e405b8b630e3e291c06080bb01d204dc0e983330376293a003c0390252165407c80b70006042c2c8808d0266046405f815902c62d8c0a380c1093203a400385eb026e052423e8771066653da017c00f007201ec05b81290b2a062c33682c7135650740a480630216058c5b1868b0f2e030408c811f05ca5a44120887300ea04bc13d8089005e38040a59461032225a467c40638072062c3c28162801f01ec01c800f00f204fc031866d0107292c0b140638ba6176405b8a0300724d9c08c85990ad203e432b81530292018c04c808302aa0302041c31d11e60564067816280c704640a48523016e01040138133030e020c2c9862105b603041588063121625340c9820882a703e42e985d9016e280c01c93670b32172ca7e87932952026402c89350c0a0564041859306a2545c31086b50d860b6c08f851926fa0ea4295876c80f3003c03d80390bb215a40a982c70132042c05b81550182548408f87a102920ac40b186990f2e0eccb19933501ae4c8c359811900f221cc3bc812f1c2a0cb416a8869108218320aacb6302c5054e0b181530ac61a9c34c800302160304a90811e82a7172c01a803b0132042c060813f016e03e4a9081690326047c09b81630916059c0a48b51025d003ea5a800f0132042c2b0803b0182548408f94b702c501ee03d8038801f00e49b3855f0ac2003c2b4816b02c5016601c85990b6220e42d7402f80b200ba0a7c12307fe14aa0a5c13f0332) (ReplayFast.packedGroup 6 0x88cb728707029e4b7a01ac5d9049a530200fc0030016157c52a88c1013234e400f8d450c12181462d968f00c2339c38882e4803f34e469f855f14aa2c2c46080990dde01ec00f80571a3e00d40ee928880f7002c172969119cd015e001800b0fce34e43778b0b24c6026400f8d1f2512281c4ed89b70afe15a402b8c5b2daa17f43038d3b265628cc2b580731a82339c368825900ef19d434440578016000c69c86ef251228049e084370b3628143f38133026a1ee412d848519fe0cf43cb81ce803f007c69c40359a72157c52a8b0b1182026401a8d1f003f015c2f2801e806b000c003859b24c615a401a8a051036230404c8d390afa34fc2af85d914aa01ec62d807717361c4c2d687971a7a289c6a388ab0cb901ee001800b000e166c50285d924c6181c995920f1a7a01cc5138ce71a8e096445591b880ef000c003800b1a7252fc04c859b00c2339c38396e51a86281413a852b1a9222748f7405786d61124b5693cd0abd00d60018057006a589403b91e31f624cf203bc00300ae012469c807705521bec46e8d450c1252d203bc0571a72339c02f91d7296a23042f18d410ad61b8c69d85fb1a89017e0018035009202aca5a932b0c0e01da02bc00b1a72026402b857d23920adc67382e516c6477202bc00b0132474402b805f19ce2a34172405f9a725b2c030803b2122316a02bc00b0006478c8e8968f0ee60a64a87891711920e7c54696ca803f316c0308ce68017000c005801f00ad002e00180a30006001c02b80ad00be168402a952d06fe016c03d9281005a002c95a93bd09160ccc2f595770ee2146c55385cd0bb217d203dc00300ae02b402f8a1b03564a0419f8b2900164a34585828b00f602a418c816100164682054c00300ae017c594924a80f7002c889828b08ba44ea02fd2b72532000c054809900f6017ca9092b280bf4ad495b921f000601ec02b802d01520264958929900be4accb0d92b880bf000c1988057015a00b41bf805b00161e74337854f2b56017c478814d058a0b449f9407b8006015c03d92b505ba487a03dc2af0016468495a8b0b09164a340c7915c80af01ec05f8001256e1d2c05880bf0006001cabb800b277a143c2f593610b4201ec02b837f00b61dc42c981c90b9a1d041de9512817f01ec95a40b180f61d2c085407b800e000c00580a90132166c058807b017e1cb405b932b00da2c2ca54827b0f3e270c4fc81a3173a2e9c5d780c10ea62e541d580bb0242181cb3783608183000c0548099255e15f49724081974602045c440bf81ca000a051ca57256901f64a78e0b174a35c203dc0030a1e4ef201fc00300aa279c46f8039882e4232007c003250255dc026851a801700fc03d92b90006002c0e28ab32d8200b403d800f0152026495b92b32562586c94c400b800601ec07580010182000c003807d03ae00fc03d837f00b600e4075800100ae002c33980a3251a54e405f85a116164ef410881a916c617ac39087710abe164c10b85d90c4221a4690407d800600fc03d837f00b600e4075800100ae002c33980a3251a54e406480bf00fa297450d8a1516160eb40d4834c8193000c03d80eb00020306128810a80fb000c01c80bf0b4201f452e40bf80f603ac000810a8017001c00185a50c3a002c3b885928147000c32a888700d607644b3409da6c2000a01cc1190071013640380028073000c1bf807b00b6028c04e802d0b4a076430e805700720b444e48017001a01440c18469059900e6001861d03b20cbc01f80390a1a03240c180170fea207ca7d83f306b641a4b524039800601ec05f802d00ae24cc30e81d90b4a00fc1bf805b00d6013432980cf048603042ff80d502fa1d9c01c958d02460ec453840d580060cbc0ec80cf01b2005c3fa881f281a12dc06a40d9800601ac30e81d9007e546c97a8183002e1fd440f928301ab0ec409140bf800601ec01680570c3a07642d2832f007e0dfc02d80bf0ca617c406795fd12f6132426d87f50305033e001835f0a6211a428a40bf800618740ec850d020e2ab204ec0a3065e01ec007803f013a19cc44380cf017e4ae495992b725624ad4439825310c61ce461f88211e360f0c79386f11c0102fe03d92b100060354067807b007e0274443867301460cbc00792b9256a094cb0f80bf120a540a06ac07b013a042a067c003007e01ec04e94811c522974085409d8006003c01f807b015202640a2809d2049028e001800700f600fc1bf805b2572404495b921f028a042c95a85a10666547c925831701f24d84958888704f653fa04ec00302de408480b961b2039003e001807b001e02748088144813b000c04e807b001e0dfc02d81c5015a5bec80891d306be549c0518017001a161c0c184770d19027603d803f2572000c03d837f00b6003c0e280ad007e404404e823b256a1e64a5b8fd7076658cc30285d92792175204ec00300f6003c808837f00b6071405696fb0a9214dc21688c300a203442c38589013a060c1ab83af07421dbc3a292b48183000c01f807b01824b32066c007016902fe00183af078a4a02022c74f0efa011445988ab1dcd01163be8ee911723cca007c00f017e000c0ec836304f200341bf805b0c3a169448c80470f1a002c022876d06e2220c07a40bf800601ec00793610215003e01f807b0ce6003c0758799017e094c95c405781b2)))) (q (q (ReplayFast.packedGroup 6 0x2994abb8f57017a2c640529153052e04941704015800e000c005855f2646158c008800d00da230458592630b5a040403b80ad002a166c2ec8a05144e008c0d1808f2982174c51680a914aa026400e85fd017a02941b48071156a49f406a862512d6036409d969b0161019e67c8ced18a233dc66681f500cd0366005927d24620ac467c8ced18a2339466681f502e5035696a80c9044102f600180970256190408d830c803b001c001800b015a157c99185630022003403688c11616498c2d6810100ee005438c859b0bb2281451386d30046068c04794c10ba628b40548a5501324ef430a96d50da21f548ff8625017a029400e830d0356190c187833d09722ad400f927d01aa0ac48c188f92269035667c8cf5080233da05ec003012e12b200ac0070006023c2ec85d3145a166c2fd8609105e005458c837b0862261a056c00b000e000c931855f1616008c0d188c100da16b4080859b011e01dca6080a90ba617642b1800d2646295404c82e50f5602b446d85fb0c120c8cb2f88c5119e007c05e837b130e079427180972e0502f63f086231eae18944b686cf09d20a3406080bd19f10306b6584ee817b13cc4068ceb18a233dc6718117087651fc1ea8a1e815b002c0018a5511820b94931855f1616008c0d1806d0b5a04042cd808f00ee530405485d30bb2158c006932316d602b44f3896b0fc23d5c55586cf014a5b543208614815b001c00181a30c460dec4228987012e4b3c00582e52d220882011c0030016157c4608b0b24c601b42d681010b36023c03b94c10bb2174c51680a90ac6008c00680112646295404c80352cfe188405682a306d2030444885fd0bf602f417287ab0d9e22ec067854103520cf490880b0819f239422c845f15f502f600180070016023c516967f0c42166c05683691122030419f85ad0ee6498c50280ed0e0e289c2fb81ef017e49f496a80bd061e287458880a28183000c005800706d2025c19f85ad0ee6498c047859b277a2a945558a050e0a185493089c1144e02fc96a8cd5017a0c3c58840bf8c5202fc455889f11723bc205fc0bf114e22cc79c40bf9dda226477740bd817a032406a8628817b002c134927d28ba0e62056c00326ba029203bc00b000602a44608b0b24c601b42d681010abe174c2b1801114aa023c2cd862d067201dc17287ab112602b466f8dbd1b82370c0d481a30182033c06c80bd0176372405f81e081b3002c001806d0b5a466c52a88c105ca37042af8b0b01b2236c3048323118a233c6dd950318ee37346e581ff00ce35f206cc00b00064ef452a88c105ca02ec05f92aa819f000c6e18dbd0bfa17ec63b80bb1b9209cc5038a09136e27542bf85690bee18943b3865b03fe36ea060c00b2ac6011a05fc0030ad236f493186151b7e5b542b586cf1b8902f646d85fb0646231446795031b0d02b600588c114aa01dcb484033801600ca03bc0070016000c52a83390c5a02a403685ad0ee6157c2ec8563001a00445859263118202642cd86d3140a289c05680bd0e0a02fc0d18cdf1a0a340c6858d0901621fb4220882311565b542fe8a0724fa4ef44ed82b100ee1b4205fc0070006002c4608b0b24c60404036855f0ba617642b1800d14aa023c04c859b018209ec05f80c9021e145c3eb80a503ae270406789e11ca2018464b40d58cae47aa067c00b1c8e018407840c9801649f41589230817f372466f8dc11b86372c3f381a91156207424289ff137602fa060c0030016003400881d9103e1874151880a817f001c0ae827b25aa373431592871afa02246dc40bd8006001c38c95770bf6182419180b10346466c13d80bf017a37046e28dcd1b9636fc2b5862711324ab205ec061017902fe7248e2d1ca639447228e470c4e48ca05ecc91192632646468c97191e189cb4f40b199be34040308c52815b002c001859b140a16b42e98b0b24c601ccb7285e50e0e1c446f0822314ca55dc052812b017a17dc08781d90c82068c16484e9252d02a6001800700162304585926300da16b4080855f0bb22954047859b030a27e403780a905ca17943838a05006a289c111837c8153000c005855f1616498c03789f9030a230403685ad0202174c2ec8563001a00449918a55011e166c05487ab2cb202b403d80a50112261c31683390162233cb4880bb9b9236f43778dc2816313942738541080502b60058e03006a236c19188cf06f902a600180070016157c585926300de27e40c2806d0ba617642b1800d00224c8c52a808f0b36281451380a30e3200d4191882f067209f2051c003001601ec05281d70112027c4c38338813f002c27294eb09cd0226003837b02ee57343f0407b8006002c04b82a3027101b603680030016157c995804d0c0e18142cd85b30ac6003404f8a970ba617649918a551616498c04788c101321e5c1728aab1c065984b2c80bb034605b404489fd0fc210a437e406d8006001c005859b0b6601b49dd932b0186157c30285d914aa2c2c93188c10f56289c03d8a0d25be050455a822300ae1c6203dc00300da498c8f7800300da4eec0618003001601b493191cd001602640a082230e1e0ac48db40578006002c40b855f0c0a158c0068b0b24c6023c2cd81a300ae1c742d6878b152e027cb2d82a306ea05b4a604057800e002c00192630abe166c2ec8a05144e197c3028a551182) (q (ReplayFast.packedGroup 6 0x5600380030016230404c859b011e498c5858a550ac6157c991800d0bb2174c00a874b26ce006c513801d13ce09d432f8983035e552c105810105ca068c4fc8a0316321a0c555875f003e0cf419c848508c2030467b8ced19c633e46708cef11321fcc27e8876803f000c003800b05ca02641dc862d01b6018c058809f14d20dac0c0401d8006001c005855f0b36176400a93670036289c2e98563001a29545859263118204543168339003a1e2c172801f134216b454b8761036e380c47b92da803f001c005800314aa230400a92631616157c2b1800d0bb2174c9b3801b022a18b419c801d0f160b942cd8a272646023c04c81011406250400f81a313f2188c68180b11a16337c422860913c2032200fc003000e002c50182e50d8e545c0f8868315560294044816d013e085c037818114d2337a00ec003000e002c2cd8a27011e16bc302801d003e0b9401a401f8016000c09887130d6a280ca8b8940803b068c4fc8d071a12342c45492de8037000c00a855f0ac600345238785149609d40268197038d005600380030ac600342af8b0b24c6023c460859b00da0054a8c801b0b5a04045918941003a55e413d401d800e000c005808f0abe00544608b0b24c601b400d85ad02022c8c4a087970b3654642e985d90ac60034991801d003e279c30d80310fc21f5cb3080a500f21b3a00fc0030016498c00a859b2a32023c2af88c1161601b400d85ad02022c8c00e801f03de17643cb84cf0aae145c4a08a550ee6158c0069323013200e439e832d0fae0294b8395172cc21ab4032803d00462ad2032c00b00060054931801d0b3654642b1800d00da155c01c832d0fae0294578844f00361cf4047855f11822c2c2d681011646007c2ec8797099e29541728065156a01c43748a4503f62264645407180165a4201cc003000e002c93180150b365464047855f11822c2c036801b0b5a0404591801d003e17643cb84cf0aae145c52a82e50ee6174c2b18011264602643a392ef0b9a12f43f080830616598457886ad089e01c401c8065a5b645ac0c98b6a8073002c172809900ca00e45b580b124560c7493f4071806600f402b87c10176596201ec00b24fa47f408291c6803f002c2ab945309aa1d1a00ec0030016023c2af801511822c2c931806d003616b40808b23128229543cb82e50b3654642ec8563001a4c8c04c801d034659fc0b69517014a598455593bd2cbe17f400f927d25b65b2c8f7803d011604cc8b5401f8016068c0b6879705ca026405f873d1622007c03896cb05e101c600582e5013201c423f927f228e00f4099808a80e302fc39e80658cae002c17296911322370200fc033003e5b1c02bc00b1321007e8f8883f017500760018007011e157c00a88c11616498c036801b0b5a040459189410f2e1dcc2cd95190ba617642b1800d00224c8c52a801d00ae007c34985fb0c120c8cb2f8831082e105420986cf2cc22c64a8b806506f64bbc0f181e509c65c0a02bc0030016250404c89f900de545cb30807b11ea008cae5819313e623848a240398326458a011c00b0f6647348f685cf237d007600180151616498c2cd9519003a45ac0c991ee803b002c001801500361e5c52a88c10132166ca8c927d2d96023c2af8b0b24c601b42d68101164625041728563001a007c0118097003a0c8c5b592da8047000c676859b2a32498c66681f723dd007600580070006338c93e80a519c20e0c66f873d093a4a5c05984e306f605dc0d9401b8006001c005859b002a5464036855f0ba617642b1801114aa2c2c931808f118202642d782750caa181430380c3003a0b942f282230da604c438981cf16462dec14d84852c66173426e84c705c205740bd807b085e006c93e91ef22d604cc0c982ee8037000c2af859b0b5e17e430386050caa498c00d8023007201c402b8f19198a3cd4758811703f206f202bc8a11d5e29d479680571d8d01c66538edd1d3a3b9c75b8273280e0dca01cc039113a229476f8ca91d3e3ae402bc373291e4a1a01cc0391d7a3bbc7718cad1d460dcc3f38a6e8073002c45b8cc91d263acc0fc838b01c201fa011c0030abe166c2d78605003e028445288b71af1007600180070b360054a8c82750b5e030c2af860500da174c2ec8a551616498c047871d0dda008cb2c922b003a4bbc584803920522dec07d84d91582007c452808c8073002c1ee84d515362dec5608ff50ef2410200ec00b0e92039c03e84d102450056001855f0b3600542d78605003a1c7401ac6ed25ad007600380030016158c006859b003a02942af85d9002a16bc3358a2704ea030c302806d0ba600449918a551616498c04788c105ca179411181310e26015c14d82e10072028c044833d068d007600180070016157c2cd85d9002a16bc3358a2704ea030c302806d14aa498c460801d0c5a0ce43eb810f00465b946f040238e3a1bb496d401d800e000c005855f0b36176400a85af0cd6289c13a80c3009a18140368b0b24c6023c1b48365003a146438e965926da4b6c0a7807d0542068c20c8034803b000c003800b0abe166c2ec85af0cd6289c3028a551616498c46082e50bca088c389812300ae49f4b519297067a28740ef40158006002c036855f0ba617642b1800d264629545859263011e23042cd85ad020201dc51694c1015a281400a80730e0e) (ReplayFast.packedGroup 6 0x2c2c8ef96070002008c18f831d06264a3490f924b13de503c0d182031736041c06e8a34825b4ad400092b7015a008c449802d256221cc096831f063a0c4c946921f05fa492a096c001256e008c5f786c92902063492540cd97c203345c540ad815a05fc0118893256a000495b8779024e4a34041851f173604b401680a2825b4adc44992b110e655b45d7412780024adc0118335065a130a056c17f161602b4958830f030a543c48b88c913e24ad40118001256e1de4439954d24960cb4195928d0336487a08ed4b7009d046604c8672815b00b40564105820a03cc45988a71e6d045670a8dfb114e0472082c0f31dd6226477440e991323b2a06fc6b701cd035e14b807e81a71c94a5c830d065a049a066c119089e017205ec005027902e6384829b08aa01fa05bc34305620dba048c005016501b6036809080bb01740ad40b380ba02f203fc05d00fd01ee02e807a80ef017403b40998276026203cc079013101ce03980988093012404c40678442019a057c13b01ad02b609c81a880c7018c06940a781d20502001c02d000502460168090813b1f3c1ac4097961609ba049c0311609005600a8022808f107c023408f80ca0732043c065133d020e585847a80eb0f040114071961642c2034c04b135d017e52c802280b70144096401f8176007a02cc06508e1015e05495ea8083029ca64403f8112539201dcb0b22bd00ce585916080630adc01140298e4a0cb43a14023800a02ca00ac8372445002e95b8257256500260c880de800b017c04c800500160adc00a80090d4e02da005c009002a1a9c01192d68013017c002802300e1001600280b71616001402d800900be0264012802303d6005401c800b012e02b401481930afa2c1467480af03461e1447740298062020a003c025063a02e2002c005000e00a4018c0ed01ce03a400a86a300be002c00481eb0072023c585809d0bd62df423e813f13f2068c3c28031149500a600a80050d4e002402f809900461a14915814300462c2c8b240079616005400286a70012017c04c8685000e00a48aa8143243900a60128041147215f4aca8907122225441b380290326050c1f7922f2426015c0348104805344bc8b49151063a1a0408280692279001e00a80050d4e002402f809900461a14915814322c9001601192d700122c2c506805f013200940f580150d0a001c014824f007615842e580051226021c952830f0626024c02c4005804a0f1c4938a51000a456a014d167028648b2003cb0b0012017c04c80070266459a003c0091616283402f8099002a1a14014922d002a039c33c808f01d200e407685eb019a008c00481eb00be00ec35482db0ac2001c2fd804d0bfa04049f280e3006631446448c7b18fe321c63c81a9034613d445587e5090a0574b6e4033a82604542e4803e8047017c04c8009004601d400a868502862c2c34c916680530c741588029006628340434143863a0ac40148193026602e601980b880eb005434c94bf2459002e0058074805f002c0174007800e0dea0a0c00b0371031e00581e88007031c001406980d2000a049c093000504fe0e4800281af002c06b413d801605c209dc00b02a104e616c8002826f002c5784127824e000a09ac7bf000504c6003827a809f002c027412f933a000a095c00b0fe104a64958002824b001c29541218d76000a08fc00b054101ae0358002823707f40014119801607ba08bc00b2b3504560058834822329c4001410d800e099a085c00b0c01041e0058bca820b28940014101ad1e000a07ec87d000503ee090800281f358fc00140f583b6000a078d589000503b69de800281d7002ca6d800281d354b400140e7aaee000a072ca2f0005038e52e800281b753ec00140d9a89a000a06ad409000503265218002818b2cdc00140c393ba000a060c00b12d102f600580c4814b02940014095812a000a029c0530005014602880028177169c00140b7801649e205ac00b01c502ce005926c815f002c93d40ad80164512055c00b0f5d02a61b28002814f0db400140a38016155a04fc00b0ab1026e0058552812f002c93b408d80160cda045c00b067102261b480028107002c932407f80160ba203dc00b05c101e6055800280930124001407780160b92039c0a7000501be057800280db07640014065838a000a031c1cb000501562d2800280971684001403d8136000a01cc59b000500d602a80028067245ca6189128047002c00a869924f1002602f80990006002493191ea8013000c005802324c6017400a8b6300ea1a640198035053200e413a80088073002c001801500ea2c2c931808f0b3616b439d8731020229cc0d189f919bd002600180070b36546400a803902d609ec34c94211616498c04780090b5e00f423e8a730ba6296c39b87350bfe3734370852523f100f60d189f919d233c467c8cf30e9a1b7c8fb4039800e000c00a86a30d221a642cd95191616498c047952d2aee4ef42f581bb0e422df405a81a313f225040e48cf7108a1e145258cf919e617fc44b817523f100d6005800324c64732018c5ff02e9008e001800b24c6473400180b724c60054018801500462d8c34c96ca8063002c14c805d23d601d454a40238006498c15b82b1236e52fc8fa401faaca000a00ec04b003a332c4598cac803b22644538caa8037002c20a84210ab1))) (q (ReplayFast.packedGroup 6 0xe001803b003a01bc95a400396c600ec00e8003045608c4039802d00121134449807700f6109c14d80e7001a1c44acc8a64801b0024001844d00760074039807b052e086402980a50b1258cc03b4003800a019c016800d0ee6000a006c015000a016c0008893002e52dcb0e81230c0a03ca001c01f001200543868711005a001402d80011616000c01d8893296e2d8c2b181310bca003405f822701aa138c2748297022d007e01d8073002a001402d80030012162400b870d024e542200bc0152c66016a00ac00500b6002401d806700e62d8c03b4003800a000c00482a900464a3428f857323424ad4015831f2ca6000400a4003800a007c00180090552224c011928d0232147c04192b5063e0004a878015a56e245c3bc918680070054035889300da160c0014015802a019c00a8017001200ec449803900f200f4022812502621084209878b00fd00f601e8711020100f622a89c500fe1f1c2108874802f002401d8893017e03cc409845515261c443e587fb016a00e403c80b901ae01dc03f80e7008e014c14a85f70f524f643074015801200ec449802d00de019400a888d017e03cc38880b4802b00ec0378083251a008c00a831f007601cc011851f00de2c2c00482a91126543c48b88c913321c0c1ca839f009e1de43be88af0e120b3c5308ebb1b46351c7728ee1096a0434407829310221fcc33b83e7195626344f240158076008c037928d0a3e020c58580091a7a3b642ee84a307fa09c437540098076007403780091126023400a80ff016a00f4041807100b2005c118822b0c2e277c2e98b190d3a1c64085867d0e8d005e449801d005a00f40c2803b00de01c4032808300b2005c04680090466043c05e8b6300e900f601d801d00de224c00a80b5005a002402180ab0176039401e8225043e089c05f86170c2a1d8c2e985f700a2031201ec08d007600740118009007a018c36a806104620e34087403d802a00ec00e806f1126010c05580b5011a2c2c0398023005a0024446875f00821c6405e86a11a12342c05882a5115a08ac2ad4015811a00ec00e802300de00b40048893007a010c0478095044e08c4843807d07121f8c38d80150eca37ca01ec08d00760074039802300de00b40048893030a020c038806500b2005c0918231045603ec089838f007a1f0a046c03b003a01bc04692b4802f2234444887502f6005c0974095807600740378893016a002404782270462031a047c01d001200ec02282251791023601d801d004601bc0008043010601c404680f90ee6013c3bc811d2c664074591404380760074039802300de023c03180310562010c01d801d00de00b40048893016a013c95d887f04a5023e01d801d00de0004016800911265204ab68e29111e222407184210faa1b4404780b5018e089c022408f8d321c62046c03b00de01cc093808280c7007401d800901f6089c5d98cf480c30074004803b0f0208c436a403d807a01840318ccb11563322031c899113e331a01fc03b00f2019a01ec03d113222ac789403d9e22227c78a40098076224c004803d0432040a01ec03b0012001400e80730426086c106806500e200f401f80610212339a01fcc6518b622cc62f403d9aaa34e44598d4a8013001458588930012007c00e805b0002223cb0e849511125204ab6841b00c600f404e803f034d018e00096330ee6006202dc00525690026004801f805a00760028066803305fc011924b256e173c0ce4009800a224c004801d016a1c2c00c80ab01fe1dcc0bf881307662d8c3a3812701190076002800900320074051817f102600ec05982252562094c05e805f022208a40418071099612e404580f900b226fc23a817a803b00140798605003a02b405e8b4300e900760bf8a770116023408e8126803300142c04009800a224c00480c3003e1c1405a4009800a00ec0bf801900ce00f410f8227001203a400e403d800a023c0118b0b007a4a34138851f1a3e351c2548cff012e0cac95a403d800a023c0118b0b1126403c01e8389015627bc19685c0807b2c2c409803b112600f4044809501525a8c094832308964ec411b875b01b20ca42ff806300b61a3c5b2408f96160614041807101e2023c19196a280cf04140bf4019800a028c01d80190b0e162401e809f00ce026c08884d109760c22051c03b112608c4339409b8b120cb43a28a792a11019e0028587013e1144011803b1126028c04d80c1046208ac280806702224fd407b409f81060414090807080331144409803b1126006404f809b044a041c03880f908da046c068817a820f204c2288893013e026c08380a900760254112811f201e046c03181110e4a0cb43a280b514f21c144138f572a2621343f041119126017c0558d611ae622646ba4107a01e044200ccb0b102600ec4498423083610840448501014a005c00c830d0c1a0c142c6805f01560fc40c18105072e01c494682711e010416059803a8207114409b40e980c203a206cc24506520362079c1050ee61c5407940e982063b440748ed28207040c77d88a71e29040e44d8102813f114404f40ad815a38f472188b11cdd03ee45a86e881bb03ec229805c819b1f143e78864815b21c471e8897114a390201dc005015900ce0198873007502b658592b5000202b401188930ae600dc95b8779025a477c2918133019a) (q (ReplayFast.packedGroup 5 0xdc95b8777016e0672004c007256615cc0118b0b256a000401b92b7004e1ddc0499299006a012c0bc921f063a512c4ba8911138e543c94680712c0e04d48ef4007801207ac002817f0166005400380550021001e00a800500b6004c000800900461474946817f0ae64adc099800b0d36487c158800716a21a141d3924a801700140bf9011002a2c2c02d80010046145c0059299001e003200ac003000a4ae2009c0051616581c004401180060024002817f0046147458581eb0a2e03d4330801100e2068c040805d01ba11244168b91172e2eac018956a802303f40174009800a0022006c00d01d500260048011000600b495c9011201e4ad434c94b700260e9406f8b1880272d8c05740118b02000c95c80090132009401180a7005a4ad458585170cde4adc959800b25320084006c725006a012c076817900d2039c2f9807701a623f428d92f7019202242fd85fd0faa22440674009800a477a001c8930012000c0068005025500360048003007601bc011851f2519000e002806700460024946831f0106000c427803b00e6543c48b88c9133212c422d800d2896000c449800910de000490f93f50031003600480230006224c4378001002d002601d801d00de4ad45b180050b0200ec004807902fd00260048011001a001400992bd112602ac02f8023002a03dc70a401590e64b22009c005001a004400480670026008c01d8893016a013cb6580151c2a08c4116822700660f5c6428cf3276203846eb4013800a003400186990ac6004c00d87330e7a4ac490f801f10e64ada00fc00500460044004800305623734704807504b6117c6ed401b800a52dc34c8023001a0024014871d0c0a094c95f922101de493200ac1150005004644980030d66003601d802d01210026001889300121acc55680db0842104c03d80488013000c01d8893003a01cc03b800d10ba002407f8acd0e661c1c01d80730022000c42e8077002a1a0c009868c802b00ec03980110006217446a807680231064214807a8013007401d807300de0034001885d002a01dc0118009070a1a64a5b82270436158c389804d00220a6c0428743098e05ec03880a1002f1de495b401580ee224c4098455059e1c2403d841d052a52dcb308b18801b00ec00e806f00e601dc01680090006224c4f1805f015600340f684550e1220f4420807b01ce015c2138075011617dc73192991c9a15ac72b400d912600ec0378003019a278c1c28227014201c402c80f912061e42004c893089a002400d807b007d002600184bd09a6113426a803b005a01cc0378219046201ec0298295052e0294182858700ea4ac404380710919) (ReplayFast.packedGroup 2 0x280010b024adc003924b256a000c95c8b0b0012020cb03872f23bd00260118b510339001e0008581006e15cc01192b516c6487c1588007251a271c48b80cb1225001e00192b90ae62d8c90f879500462184196872f0e92477c342814280034acc00492b5000e008c92583130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39680 : (runProg 6 (evenMask 217) (s39680,get4 s39680 0) p39680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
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
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h98 h100 h108 h110
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u38 (R u37 (R u6 Z1909 6) 37) 38)
  have u46 := (R u38 (R u37 (R u6 Z1914 6) 37) 38)
  have u54 := (R u38 (R u37 (R u6 Z1915 6) 37) 38)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39680 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2978 121),(R Z6570 u40 40),(R u1 Z5 1)⟩,⟨(R Z798 u8 8),Z3859,Z7490,(R Z798 u8 8)⟩,⟨Z1356,(R (R Z4828 u8 8) u100 100),Z1356,Z1356⟩,⟨(R u108 Z2256 108),Z5402,(R u108 Z2256 108),(R u108 Z2256 108)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3247,Z6802,(R u101 (R u65 Z233 65) 101)⟩,⟨Z930,Z4166,(R Z7682 u54 54),Z930⟩,⟨Z1498,Z4946,Z1498,Z1498⟩,⟨(R u121 Z2532 121),(R Z5550 u100 100),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z501,Z3339,(R (R (R Z7160 u46 46) u54 54) u110 110),Z501⟩,⟨Z1077,Z4438,Z1077,Z1077⟩,⟨(R u91 Z1580 91),(R Z5092 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2675,(R Z5775 u100 100),Z2675,Z2675⟩⟩,⟨⟨Z669,Z3569,(R (R Z7314 u46 46) u110 110),Z669⟩,⟨Z1202,Z4718,Z1202,Z1202⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),Z5201,(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨Z2886,Z6188,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z3075 u44 44),(R Z6628 u40 40),(R (R u65 Z34 65) u97 97)⟩,⟨Z815,(R Z3974 u8 8),(R Z7541 u40 40),Z815⟩,⟨(R u91 Z1387 91),(R (R Z4861 u8 8) u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z5426,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z349,Z3271,Z6835,Z349⟩,⟨(R u91 Z979 91),Z4230,(R (R Z7782 u46 46) u110 110),(R u91 Z979 91)⟩,⟨Z1514,Z4984,Z1514,Z1514⟩,⟨(R u98 Z2583 98),Z5606,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨(R u91 Z546 91),Z3388,Z7197,(R u91 Z546 91)⟩,⟨(R u6 Z1112 6),Z4506,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1622,Z5120,Z1622,Z1622⟩,⟨(R u101 Z2732 101),Z5848,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z718 u70 70),Z3616,(R (R (R Z7371 u40 40) u46 46) u110 110),(R Z718 u70 70)⟩,⟨Z1229,(R Z4760 u8 8),Z1229,Z1229⟩,⟨(R u101 Z1997 101),Z5265,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2902,Z6308,Z2902,Z2902⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u121 Z3138 121),Z6696,(R u1 Z92 1)⟩,⟨(R u1 Z836 1),(R Z4038 u8 8),Z7577,(R u1 Z836 1)⟩,⟨(R u27 Z1403 27),(R Z4894 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2421,Z5462,Z2421,Z2421⟩⟩,⟨⟨(R Z403 u70 70),Z3293,Z6880,(R Z403 u70 70)⟩,⟨Z1014,Z4294,(R Z7811 u40 40),Z1014⟩,⟨Z1532,Z5044,Z1532,Z1532⟩,⟨Z2632,Z5690,Z2632,Z2632⟩⟩,⟨⟨Z592,Z3462,Z7223,Z592⟩,⟨Z1151,(R Z4574 u100 100),Z1151,Z1151⟩,⟨Z1645,Z5143,Z1645,Z1645⟩,⟨(R Z2800 u102 102),Z5993,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z749,Z3718,Z7418,Z749⟩,⟨Z1245,(R Z4782 u8 8),Z1245,Z1245⟩,⟨(R u121 Z2100 121),Z5320,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2927 57),Z6354,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨Z161,Z3199,(R (R Z6758 u46 46) u110 110),Z161⟩,⟨Z906,Z4102,Z7638,Z906⟩,⟨Z1469,Z4917,Z1469,Z1469⟩,⟨(R u108 Z2467 108),Z5493,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z471,Z3311,Z7106,Z471⟩,⟨Z1036,Z4366,(R (R Z7842 u46 46) u110 110),Z1036⟩,⟨Z1548,Z5074,Z1548,Z1548⟩,⟨Z2654,Z5741,Z2654,Z2654⟩⟩,⟨⟨(R Z639 u5 5),Z3515,(R Z7270 u40 40),(R Z639 u5 5)⟩,⟨Z1183,Z4654,Z1183,Z1183⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z5174,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2839,Z6122,Z2839,Z2839⟩⟩,⟨⟨Z772,Z3786,(R Z7463 u40 40),Z772⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4802 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z5361,Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z6442,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2982 121),Z6586,(R u1 Z15 1)⟩,⟨(R Z803 u8 8),Z3863,(R Z7504 u40 40),(R Z803 u8 8)⟩,⟨(R u27 Z1365 27),(R Z4841 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2265 108),Z5407,(R u108 Z2265 108),(R u108 Z2265 108)⟩⟩,⟨⟨Z300,Z3258,(R Z6810 u40 40),Z300⟩,⟨Z934,Z4182,Z7687,Z934⟩,⟨Z1502,Z4950,Z1502,Z1502⟩,⟨(R Z2565 u34 34),Z5577,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨Z505,Z3353,Z7172,Z505⟩,⟨Z1092,Z4454,Z1092,Z1092⟩,⟨(R u91 Z1590 91),Z5099,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2682,(R Z5780 u100 100),Z2682,Z2682⟩⟩,⟨⟨(R u6 Z673 6),Z3575,(R Z7324 u40 40),(R u6 Z673 6)⟩,⟨Z1208,(R Z4733 u8 8),Z1208,Z1208⟩,⟨(R u101 Z1896 101),Z5215,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2890,(R (R Z6212 u46 46) u110 110),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u108 Z3095 108),(R (R Z6660 u46 46) u110 110),(R u1 Z38 1)⟩,⟨Z819,(R Z3990 u8 8),(R (R Z7552 u46 46) u110 110),Z819⟩,⟨(R u91 Z1391 91),(R (R Z4866 u8 8) u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,Z5431,Z2389,Z2389⟩⟩,⟨⟨Z385,Z3275,Z6852,Z385⟩,⟨Z989,Z4246,(R (R Z7786 u46 46) u110 110),Z989⟩,⟨Z1518,Z5009,Z1518,Z1518⟩,⟨(R u98 Z2587 98),Z5636,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u91 Z555 91),Z3417,Z7204,(R u91 Z555 91)⟩,⟨Z1126,Z4522,Z1126,Z1126⟩,⟨Z1629,Z5125,Z1629,Z1629⟩,⟨(R u101 Z2740 101),Z5852,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z3642,(R (R Z7386 u46 46) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1233,(R Z4764 u8 8),Z1233,Z1233⟩,⟨Z2009,(R Z5276 u100 100),Z2009,Z2009⟩,⟨Z2906,(R (R Z6326 u46 46) u110 110),Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u121 Z3149 121),(R Z6704 u54 54),(R u65 Z115 65)⟩,⟨(R u65 Z868 65),Z4054,Z7604,(R u65 Z868 65)⟩,⟨(R u91 Z1423 91),(R Z4900 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R Z5467 u100 100),Z2429,Z2429⟩⟩,⟨⟨(R u1 Z411 1),Z3298,(R (R Z7047 u46 46) u110 110),(R u1 Z411 1)⟩,⟨Z1019,Z4310,(R (R Z7815 u40 40) u54 54),Z1019⟩,⟨Z1536,Z5055,Z1536,Z1536⟩,⟨Z2641,Z5704,Z2641,Z2641⟩⟩,⟨⟨(R u108 Z600 108),Z3469,Z7234,(R u108 Z600 108)⟩,⟨Z1164,Z4594,Z1164,Z1164⟩,⟨Z1649,Z5147,Z1649,Z1649⟩,⟨(R Z2805 u102 102),(R (R Z6008 u46 46) u110 110),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z754,Z3752,Z7425,Z754⟩,⟨Z1249,(R Z4787 u8 8),Z1249,Z1249⟩,⟨(R Z2112 u97 97),Z5324,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2932 121),(R (R Z6380 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z172,(R Z3207 u110 110),Z6766,Z172⟩,⟨Z913,Z4118,Z7656,Z913⟩,⟨Z1476,Z4921,Z1476,Z1476⟩,⟨Z2471,Z5505,Z2471,Z2471⟩⟩,⟨⟨Z480,Z3315,Z7113,Z480⟩,⟨Z1040,(R Z4382 u100 100),Z1040,Z1040⟩,⟨Z1552,(R Z5078 u100 100),Z1552,Z1552⟩,⟨Z2658,Z5748,Z2658,Z2658⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3524,(R (R Z7281 u46 46) u110 110),(R (R Z644 u5 5) u45 45)⟩,⟨Z1188,Z4670,Z1188,Z1188⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨Z2854,(R (R Z6148 u46 46) u110 110),Z2854,Z2854⟩⟩,⟨⟨Z776,Z3818,(R (R Z7475 u46 46) u110 110),Z776⟩,⟨Z1324,(R Z4809 u8 8),Z1324,Z1324⟩,⟨(R u108 Z2197 108),Z5370,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2949 57),(R Z6462 u40 40),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u27 Z3015 27) 57),(R (R (R Z6608 u40 40) u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z807,Z3873,(R Z7509 u54 54),Z807⟩,⟨(R u91 Z1378 91),(R Z4847 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),Z5412,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3263,Z6816,(R (R Z326 u5 5) u39 39)⟩,⟨(R u27 Z945 27),Z4198,(R (R Z7719 u46 46) u110 110),(R u27 Z945 27)⟩,⟨Z1506,Z4959,Z1506,Z1506⟩,⟨(R u98 Z2573 98),Z5583,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z510,Z3373,Z7177,Z510⟩,⟨Z1096,Z4470,Z1096,Z1096⟩,⟨(R u91 Z1597 91),Z5108,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2691,(R Z5786 u100 100),Z2691,Z2691⟩⟩,⟨⟨(R u6 Z679 6),Z3591,(R (R Z7337 u46 46) u110 110),(R u6 Z679 6)⟩,⟨Z1216,(R Z4752 u8 8),Z1216,Z1216⟩,⟨(R u101 Z1903 101),Z5230,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2894,Z6258,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3100,(R (R Z6668 u46 46) u110 110),(R u65 Z63 65)⟩,⟨Z823,(R Z4006 u8 8),(R (R Z7556 u46 46) u110 110),Z823⟩,⟨(R u27 Z1395 27),(R Z4876 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5441,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩⟩,⟨⟨Z389,Z3279,(R Z6861 u40 40),Z389⟩,⟨Z1001,Z4262,(R (R (R Z7803 u40 40) u46 46) u110 110),Z1001⟩,⟨Z1524,(R Z5020 u100 100),Z1524,Z1524⟩,⟨Z2616,Z5649,Z2616,Z2616⟩⟩,⟨⟨Z570,Z3436,Z7211,Z570⟩,⟨Z1134,Z4538,Z1134,Z1134⟩,⟨Z1634,Z5134,Z1634,Z1634⟩,⟨Z2780,Z5865,Z2780,Z2780⟩⟩,⟨⟨Z729,Z3651,Z7399,Z729⟩,⟨Z1237,(R Z4768 u8 8),Z1237,Z1237⟩,⟨(R (R Z2059 u100 100) u102 102),Z5300,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨Z2910,Z6336,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3180 u54 54),(R (R Z6742 u46 46) u110 110),(R u65 Z125 65)⟩,⟨Z885,Z4070,(R Z7611 u40 40),Z885⟩,⟨(R u91 Z1427 91),Z4905,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z5471 u100 100),Z2433,Z2433⟩⟩,⟨⟨(R u65 Z443 65),Z3302,(R (R Z7076 u46 46) u110 110),(R u65 Z443 65)⟩,⟨Z1026,Z4326,(R (R (R Z7834 u46 46) u54 54) u110 110),Z1026⟩,⟨Z1540,Z5060,Z1540,Z1540⟩,⟨Z2646,(R Z5715 u100 100),Z2646,Z2646⟩⟩,⟨⟨(R u108 Z607 108),Z3489,(R (R Z7242 u46 46) u110 110),(R u108 Z607 108)⟩,⟨Z1173,Z4618,Z1173,Z1173⟩,⟨Z1653,(R Z5153 u100 100),Z1653,Z1653⟩,⟨Z2815,Z6022,Z2815,Z2815⟩⟩,⟨⟨Z759,Z3758,Z7430,Z759⟩,⟨Z1253,(R Z4793 u8 8),Z1253,Z1253⟩,⟨(R (R Z2141 u34 34) u44 44),Z5335,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R u121 Z2936 121),Z6406,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨Z181,Z3211,Z6775,Z181⟩,⟨Z921,Z4134,(R (R Z7664 u40 40) u54 54),Z921⟩,⟨Z1483,Z4931,Z1483,Z1483⟩,⟨Z2481,Z5529,Z2481,Z2481⟩⟩,⟨⟨Z485,Z3320,Z7127,Z485⟩,⟨Z1053,Z4406,Z1053,Z1053⟩,⟨(R u27 Z1559 27),Z5083,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2662,Z5752,Z2662,Z2662⟩⟩,⟨⟨Z654,Z3539,Z7286,Z654⟩,⟨Z1194,Z4686,Z1194,Z1194⟩,⟨(R (R Z1791 u33 33) u39 39),Z5187,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2858,Z6162,Z2858,Z2858⟩⟩,⟨⟨Z781,Z3824,Z7479,Z781⟩,⟨Z1331,(R Z4813 u8 8),Z1331,Z1331⟩,⟨(R u108 Z2203 108),(R Z5376 u100 100),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2953 57),Z6476,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 (R u91 Z3041 91) 121),(R (R Z6618 u40 40) u54 54),(R u65 Z26 65)⟩,⟨Z811,Z3880,(R Z7519 u54 54),Z811⟩,⟨(R u91 Z1382 91),(R Z4856 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z5416,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z335,Z3267,Z6828,Z335⟩,⟨(R u91 Z970 91),(R Z4214 u100 100),(R (R (R Z7770 u40 40) u46 46) u110 110),(R u91 Z970 91)⟩,⟨Z1510,Z4965,Z1510,Z1510⟩,⟨(R u98 Z2579 98),Z5596,(R u98 Z2579 98),(R u98 Z2579 98)⟩⟩,⟨⟨(R u27 Z528 27),Z3382,Z7186,(R u27 Z528 27)⟩,⟨(R u6 Z1103 6),Z4490,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z1608,Z5113,Z1608,Z1608⟩,⟨(R Z2697 u100 100),Z5834,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u6 Z688 6),Z3603,(R (R Z7347 u46 46) u110 110),(R u6 Z688 6)⟩,⟨(R Z1224 u8 8),(R Z4756 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1987 101),Z5244,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2898,Z6276,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u57 Z3118 57),(R Z6678 u54 54),(R u98 (R u65 Z70 65) 98)⟩,⟨Z827,(R Z4022 u8 8),Z7573,Z827⟩,⟨(R u27 Z1399 27),(R Z4885 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2412,(R Z5454 u100 100),Z2412,Z2412⟩⟩,⟨⟨Z399,Z3283,(R (R Z6872 u46 46) u110 110),Z399⟩,⟨Z1010,Z4278,(R (R (R Z7807 u40 40) u46 46) u110 110),Z1010⟩,⟨Z1528,Z5038,Z1528,Z1528⟩,⟨Z2624,Z5660,Z2624,Z2624⟩⟩,⟨⟨(R Z588 u44 44),Z3446,Z7218,(R Z588 u44 44)⟩,⟨(R Z1144 u70 70),(R Z4558 u100 100),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1641,(R Z5138 u100 100),Z1641,Z1641⟩,⟨Z2790,Z5872,Z2790,Z2790⟩⟩,⟨⟨Z745,Z3658,Z7410,Z745⟩,⟨Z1241,(R Z4776 u8 8),Z1241,Z1241⟩,⟨Z2064,Z5315,Z2064,Z2064⟩,⟨(R u57 Z2917 57),Z6342,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3184 u46 46) u54 54),Z6749,(R u65 Z130 65)⟩,⟨Z898,Z4086,(R (R Z7621 u46 46) u110 110),Z898⟩,⟨Z1446,Z4909,Z1446,Z1446⟩,⟨(R (R Z2458 u44 44) u46 46),Z5487,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩⟩,⟨⟨Z459,Z3306,(R Z7087 u40 40),Z459⟩,⟨Z1031,Z4350,(R (R Z7838 u46 46) u110 110),Z1031⟩,⟨Z1544,Z5069,Z1544,Z1544⟩,⟨Z2650,Z5736,Z2650,Z2650⟩⟩,⟨⟨(R u108 Z611 108),Z3509,Z7261,(R u108 Z611 108)⟩,⟨Z1178,Z4638,Z1178,Z1178⟩,⟨Z1657,Z5158,Z1657,Z1657⟩,⟨(R (R Z2830 u39 39) u53 53),Z6110,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z765,Z3764,(R (R Z7455 u46 46) u110 110),Z765⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4797 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z5350,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u121 Z2941 121),(R (R Z6426 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3234,Z6795,(R Z190 u100 100)⟩,⟨Z925,(R Z4150 u100 100),(R (R (R Z7675 u46 46) u54 54) u110 110),Z925⟩,⟨Z1493,Z4938,Z1493,Z1493⟩,⟨(R u121 Z2516 121),Z5539,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z495,Z3331,(R (R (R Z7146 u40 40) u46 46) u110 110),Z495⟩,⟨(R (R Z1067 u5 5) u53 53),Z4422,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u27 Z1566 27),Z5087,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2666,(R Z5771 u100 100),Z2666,Z2666⟩⟩,⟨⟨Z663,Z3550,Z7303,Z663⟩,⟨Z1198,Z4702,Z1198,Z1198⟩,⟨(R (R Z1815 u97 97) u100 100),Z5191,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2868,Z6178,Z2868,Z2868⟩⟩,⟨⟨Z789,Z3830,Z7485,Z789⟩,⟨Z1351,(R Z4818 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2250 108),(R Z5381 u100 100),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),Z6486,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2979 121),(R Z6572 u40 40),(R u1 Z6 1)⟩,⟨(R Z799 u8 8),Z3860,(R Z7493 u40 40),(R Z799 u8 8)⟩,⟨Z1357,(R Z4831 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2259 108),Z5403,(R u108 Z2259 108),(R u108 Z2259 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3251,Z6804,(R u101 (R u65 Z238 65) 101)⟩,⟨Z931,Z4170,Z7683,Z931⟩,⟨Z1499,Z4947,Z1499,Z1499⟩,⟨(R Z2537 u97 97),Z5569,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z502,Z3341,(R (R Z7161 u46 46) u110 110),Z502⟩,⟨Z1083,Z4442,Z1083,Z1083⟩,⟨(R u91 Z1584 91),Z5095,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2677,(R Z5776 u100 100),Z2677,Z2677⟩⟩,⟨⟨Z670,Z3570,Z7319,Z670⟩,⟨Z1203,Z4722,Z1203,Z1203⟩,⟨(R (R Z1843 u40 40) u44 44),Z5204,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2887,Z6198,Z2887,Z2887⟩⟩⟩,⟨⟨⟨Z35,(R Z3076 u44 44),(R (R Z6654 u46 46) u110 110),Z35⟩,⟨Z816,(R Z3978 u8 8),(R (R Z7543 u40 40) u54 54),Z816⟩,⟨(R u91 Z1388 91),(R (R Z4863 u8 8) u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2325 u110 110),Z5428,(R Z2325 u110 110),(R Z2325 u110 110)⟩⟩,⟨⟨Z350,Z3272,(R Z6848 u40 40),Z350⟩,⟨(R u91 Z980 91),Z4234,(R (R Z7783 u46 46) u110 110),(R u91 Z980 91)⟩,⟨Z1515,Z4995,Z1515,Z1515⟩,⟨(R u98 Z2584 98),Z5607,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u91 Z548 91),Z3390,(R Z7199 u54 54),(R u91 Z548 91)⟩,⟨Z1122,Z4510,Z1122,Z1122⟩,⟨Z1626,Z5122,Z1626,Z1626⟩,⟨(R u101 Z2734 101),Z5849,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z3618,(R (R Z7383 u46 46) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1230,(R Z4761 u8 8),Z1230,Z1230⟩,⟨(R u101 Z1998 101),Z5266,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2903,Z6314,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u121 Z3142 121),Z6698,(R u1 Z99 1)⟩,⟨(R u65 Z859 65),(R Z4042 u8 8),(R Z7585 u54 54),(R u65 Z859 65)⟩,⟨(R u27 Z1404 27),(R Z4897 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,Z5463,Z2424,Z2424⟩⟩,⟨⟨Z404,Z3294,(R Z6881 u54 54),Z404⟩,⟨Z1015,Z4298,(R (R Z7812 u40 40) u54 54),Z1015⟩,⟨Z1533,Z5051,Z1533,Z1533⟩,⟨Z2633,Z5691,Z2633,Z2633⟩⟩,⟨⟨(R u108 Z595 108),Z3463,Z7229,(R u108 Z595 108)⟩,⟨Z1152,(R Z4578 u100 100),Z1152,Z1152⟩,⟨Z1646,Z5144,Z1646,Z1646⟩,⟨(R Z2802 u102 102),Z5995,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z751,Z3719,(R Z7420 u54 54),Z751⟩,⟨Z1246,(R Z4783 u8 8),Z1246,Z1246⟩,⟨(R u121 Z2102 121),Z5321,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z6366,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3202,Z6759,(R Z162 u8 8)⟩,⟨Z908,Z4106,(R Z7640 u54 54),Z908⟩,⟨Z1470,Z4918,Z1470,Z1470⟩,⟨(R u108 Z2468 108),Z5499,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z472,Z3312,Z7107,Z472⟩,⟨Z1037,Z4370,(R Z7847 u54 54),Z1037⟩,⟨Z1549,Z5075,Z1549,Z1549⟩,⟨Z2655,Z5742,Z2655,Z2655⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3517,(R (R Z7278 u46 46) u110 110),(R (R Z640 u5 5) u45 45)⟩,⟨Z1184,Z4658,Z1184,Z1184⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z5175,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2841,Z6134,Z2841,Z2841⟩⟩,⟨⟨Z773,Z3787,(R Z7464 u40 40),Z773⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4803 u8 8) u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),(R Z5363 u100 100),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2946,Z6445,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u57 (R u27 Z3003 27) 57),(R Z6590 u54 54),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z804,Z3864,(R (R Z7506 u46 46) u110 110),Z804⟩,⟨(R u27 Z1372 27),(R Z4842 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z5408,(R u108 Z2268 108),(R u108 Z2268 108)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3259,(R (R Z6812 u46 46) u110 110),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z935,Z4186,(R (R Z7699 u46 46) u110 110),Z935⟩,⟨Z1503,Z4951,Z1503,Z1503⟩,⟨Z2568,Z5578,Z2568,Z2568⟩⟩,⟨⟨Z506,Z3355,Z7173,Z506⟩,⟨Z1093,Z4458,Z1093,Z1093⟩,⟨(R u91 Z1591 91),Z5100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2684,(R Z5782 u100 100),Z2684,Z2684⟩⟩,⟨⟨Z674,Z3578,(R (R Z7326 u46 46) u110 110),Z674⟩,⟨Z1210,(R Z4736 u8 8),Z1210,Z1210⟩,⟨(R u101 Z1897 101),Z5218,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2891,Z6220,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3096,(R (R (R Z6662 u46 46) u54 54) u110 110),(R u6 (R u1 Z40 1) 6)⟩,⟨Z820,(R Z3994 u8 8),(R (R Z7553 u46 46) u110 110),Z820⟩,⟨(R u91 Z1392 91),(R (R Z4867 u8 8) u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,Z5432,Z2392,Z2392⟩⟩,⟨⟨Z386,Z3276,Z6855,Z386⟩,⟨Z995,Z4250,Z7787,Z995⟩,⟨Z1519,Z5010,Z1519,Z1519⟩,⟨Z2589,Z5637,Z2589,Z2589⟩⟩,⟨⟨(R u91 Z557 91),Z3432,Z7206,(R u91 Z557 91)⟩,⟨Z1128,Z4526,Z1128,Z1128⟩,⟨Z1630,Z5126,Z1630,Z1630⟩,⟨(R u101 Z2742 101),Z5854,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z724,Z3644,(R (R Z7387 u46 46) u110 110),Z724⟩,⟨Z1234,(R Z4765 u8 8),Z1234,Z1234⟩,⟨Z2047,Z5292,Z2047,Z2047⟩,⟨Z2907,(R (R Z6328 u46 46) u110 110),Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u121 Z3150 121),(R Z6706 u54 54),(R u65 Z116 65)⟩,⟨(R u65 Z875 65),Z4058,(R (R (R Z7606 u40 40) u46 46) u110 110),(R u65 Z875 65)⟩,⟨(R u91 Z1424 91),(R Z4901 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,(R Z5468 u100 100),Z2430,Z2430⟩⟩,⟨⟨(R u65 Z434 65),Z3299,Z7049,(R u65 Z434 65)⟩,⟨Z1021,Z4314,(R (R Z7816 u40 40) u54 54),Z1021⟩,⟨Z1537,Z5056,Z1537,Z1537⟩,⟨Z2642,(R Z5710 u100 100),Z2642,Z2642⟩⟩,⟨⟨Z603,Z3470,(R Z7235 u54 54),Z603⟩,⟨Z1167,Z4606,Z1167,Z1167⟩,⟨Z1650,(R Z5150 u100 100),Z1650,Z1650⟩,⟨Z2806,Z6014,Z2806,Z2806⟩⟩,⟨⟨Z755,Z3754,(R Z7426 u40 40),Z755⟩,⟨Z1250,(R Z4790 u8 8),Z1250,Z1250⟩,⟨Z2117,Z5325,Z2117,Z2117⟩,⟨(R u121 Z2933 121),(R Z6390 u54 54),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨Z173,(R Z3208 u110 110),Z6770,Z173⟩,⟨Z914,Z4122,Z7659,Z914⟩,⟨Z1477,Z4924,Z1477,Z1477⟩,⟨(R u108 Z2478 108),Z5506,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z481,Z3316,Z7114,Z481⟩,⟨Z1041,Z4390,Z1041,Z1041⟩,⟨Z1553,Z5080,Z1553,Z1553⟩,⟨Z2659,Z5749,Z2659,Z2659⟩⟩,⟨⟨Z647,Z3525,(R (R Z7282 u46 46) u110 110),Z647⟩,⟨Z1189,Z4674,Z1189,Z1189⟩,⟨Z1773,Z5180,Z1773,Z1773⟩,⟨Z2855,Z6150,Z2855,Z2855⟩⟩,⟨⟨Z777,Z3820,(R (R (R Z7476 u46 46) u54 54) u110 110),Z777⟩,⟨Z1328,(R Z4810 u8 8),Z1328,Z1328⟩,⟨(R u108 Z2198 108),Z5371,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2950 57),(R Z6464 u40 40),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u91 Z3029 91) 121),(R Z6610 u40 40),(R u65 Z22 65)⟩,⟨Z808,Z3874,(R (R Z7516 u46 46) u110 110),Z808⟩,⟨(R u91 Z1379 91),(R (R Z4849 u8 8) u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5413,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩⟩,⟨⟨Z331,Z3264,(R Z6821 u40 40),Z331⟩,⟨(R u27 Z954 27),Z4202,(R (R (R Z7720 u46 46) u54 54) u110 110),(R u27 Z954 27)⟩,⟨Z1507,Z4960,Z1507,Z1507⟩,⟨Z2574,Z5585,Z2574,Z2574⟩⟩,⟨⟨Z512,Z3375,(R Z7180 u40 40),Z512⟩,⟨(R u6 Z1098 6),(R Z4474 u100 100),(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨(R u91 Z1598 91),Z5110,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2694 u100 100),(R Z5787 u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u6 Z682 6),Z3593,Z7338,(R u6 Z682 6)⟩,⟨Z1219,(R Z4753 u8 8),Z1219,Z1219⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5231,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2895,(R Z6264 u40 40),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3105,(R (R Z6670 u46 46) u110 110),(R u65 Z64 65)⟩,⟨Z824,(R (R Z4010 u8 8) u100 100),Z7560,Z824⟩,⟨(R u27 Z1396 27),(R Z4880 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5443,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩⟩,⟨⟨Z396,Z3280,(R (R Z6869 u46 46) u110 110),Z396⟩,⟨Z1002,Z4266,(R (R (R Z7804 u40 40) u46 46) u110 110),Z1002⟩,⟨Z1525,Z5033,Z1525,Z1525⟩,⟨Z2619,Z5651,Z2619,Z2619⟩⟩,⟨⟨Z576,Z3437,(R Z7212 u54 54),Z576⟩,⟨Z1136,Z4542,Z1136,Z1136⟩,⟨Z1635,Z5135,Z1635,Z1635⟩,⟨Z2781,Z5869,Z2781,Z2781⟩⟩,⟨⟨Z733,Z3652,(R (R Z7405 u46 46) u110 110),Z733⟩,⟨Z1238,(R Z4769 u8 8),Z1238,Z1238⟩,⟨(R (R Z2060 u100 100) u102 102),Z5309,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨Z2911,(R Z6338 u54 54),Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3181 u46 46),Z6744,(R u65 Z126 65)⟩,⟨Z894,Z4074,(R (R Z7618 u46 46) u110 110),Z894⟩,⟨(R u91 Z1428 91),Z4906,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R Z5472 u100 100),Z2434,Z2434⟩⟩,⟨⟨(R u65 Z447 65),Z3303,(R Z7079 u54 54),(R u65 Z447 65)⟩,⟨Z1027,Z4334,(R (R Z7835 u46 46) u110 110),Z1027⟩,⟨Z1541,Z5062,Z1541,Z1541⟩,⟨Z2647,(R Z5716 u100 100),Z2647,Z2647⟩⟩,⟨⟨Z608,Z3491,Z7243,Z608⟩,⟨Z1175,Z4622,Z1175,Z1175⟩,⟨Z1654,(R Z5154 u100 100),Z1654,Z1654⟩,⟨Z2824,Z6026,Z2824,Z2824⟩⟩,⟨⟨Z760,Z3760,Z7433,Z760⟩,⟨Z1254,(R Z4794 u8 8),Z1254,Z1254⟩,⟨(R u108 (R u98 Z2145 98) 108),Z5340,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨(R u121 Z2938 121),Z6414,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z184,Z3219,(R (R Z6787 u46 46) u110 110),Z184⟩,⟨Z922,Z4138,(R Z7665 u40 40),Z922⟩,⟨Z1487,Z4934,Z1487,Z1487⟩,⟨(R Z2485 u110 110),Z5535,(R Z2485 u110 110),(R Z2485 u110 110)⟩⟩,⟨⟨Z488,Z3321,(R (R Z7139 u46 46) u110 110),Z488⟩,⟨(R Z1063 u5 5),Z4410,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u27 Z1560 27),Z5084,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2663,(R Z5760 u100 100),Z2663,Z2663⟩⟩,⟨⟨Z656,Z3545,Z7293,Z656⟩,⟨Z1195,Z4690,Z1195,Z1195⟩,⟨(R (R Z1812 u97 97) u100 100),Z5188,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2859,Z6166,Z2859,Z2859⟩⟩,⟨⟨Z783,Z3825,(R Z7480 u54 54),Z783⟩,⟨Z1344,(R Z4814 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2205 108),(R Z5377 u100 100),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2955 57),Z6478,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3052,(R Z6622 u40 40),(R u65 Z28 65)⟩,⟨Z812,Z3881,(R Z7531 u40 40),Z812⟩,⟨(R u91 Z1383 91),(R Z4857 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z5417,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨Z336,Z3268,Z6830,Z336⟩,⟨(R u91 Z971 91),Z4218,(R Z7771 u40 40),(R u91 Z971 91)⟩,⟨Z1511,(R Z4969 u100 100),Z1511,Z1511⟩,⟨Z2580,Z5601,Z2580,Z2580⟩⟩,⟨⟨(R u27 Z531 27),Z3384,Z7190,(R u27 Z531 27)⟩,⟨Z1106,Z4494,Z1106,Z1106⟩,⟨Z1617,Z5114,Z1617,Z1617⟩,⟨(R Z2698 u100 100),Z5842,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z698,Z3613,Z7348,Z698⟩,⟨(R Z1225 u8 8),(R Z4757 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1988 101),Z5251,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2899,Z6297,Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u121 Z3132 121),Z6688,(R u98 (R u65 Z71 65) 98)⟩,⟨Z828,(R Z4026 u8 8),Z7574,Z828⟩,⟨(R u27 Z1400 27),(R Z4886 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,Z5457,Z2414,Z2414⟩⟩,⟨⟨(R Z400 u70 70),Z3284,(R (R Z6873 u46 46) u110 110),(R Z400 u70 70)⟩,⟨Z1011,Z4282,(R Z7808 u40 40),Z1011⟩,⟨Z1529,Z5039,Z1529,Z1529⟩,⟨Z2626,Z5661,Z2626,Z2626⟩⟩,⟨⟨(R Z589 u44 44),Z3447,(R Z7219 u40 40),(R Z589 u44 44)⟩,⟨(R Z1145 u70 70),(R Z4562 u100 100),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1642,Z5140,Z1642,Z1642⟩,⟨Z2792,Z5962,Z2792,Z2792⟩⟩,⟨⟨Z746,Z3708,Z7411,Z746⟩,⟨Z1242,(R Z4777 u8 8),Z1242,Z1242⟩,⟨(R u57 Z2067 57),Z5316,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2918 57),Z6344,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨Z139,Z3186,Z6750,Z139⟩,⟨Z901,Z4090,(R (R Z7622 u46 46) u110 110),Z901⟩,⟨Z1447,Z4910,Z1447,Z1447⟩,⟨(R (R Z2460 u40 40) u44 44),Z5490,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩⟩,⟨⟨Z460,Z3308,(R (R Z7089 u46 46) u110 110),Z460⟩,⟨Z1032,Z4354,(R (R Z7839 u46 46) u110 110),Z1032⟩,⟨Z1545,Z5071,Z1545,Z1545⟩,⟨Z2651,Z5737,Z2651,Z2651⟩⟩,⟨⟨Z612,Z3510,(R Z7262 u54 54),Z612⟩,⟨Z1180,Z4642,Z1180,Z1180⟩,⟨Z1658,Z5163,Z1658,Z1658⟩,⟨(R Z2831 u39 39),Z6112,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z768,Z3776,Z7457,Z768⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4798 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u98 Z2158 98) 108),Z5351,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨(R u121 Z2942 121),Z6432,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3240,Z6797,(R Z191 u100 100)⟩,⟨Z926,Z4154,(R (R Z7676 u46 46) u110 110),Z926⟩,⟨Z1494,Z4940,Z1494,Z1494⟩,⟨(R u121 Z2519 121),(R Z5545 u100 100),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z497,Z3333,(R Z7151 u40 40),Z497⟩,⟨Z1070,Z4426,Z1070,Z1070⟩,⟨(R u27 Z1570 27),Z5089,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2667,(R Z5772 u100 100),Z2667,Z2667⟩⟩,⟨⟨Z665,Z3563,Z7308,Z665⟩,⟨Z1199,Z4706,Z1199,Z1199⟩,⟨(R Z1817 u97 97),Z5192,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2877,Z6180,Z2877,Z2877⟩⟩,⟨⟨Z790,Z3835,(R Z7486 u54 54),Z790⟩,⟨Z1352,(R Z4821 u8 8),Z1352,Z1352⟩,⟨(R u108 Z2252 108),Z5399,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2975 121),(R (R Z6512 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2980 121),(R (R Z6578 u46 46) u110 110),(R u1 Z9 1)⟩,⟨(R Z801 u8 8),Z3861,(R (R Z7495 u46 46) u110 110),(R Z801 u8 8)⟩,⟨Z1358,(R Z4838 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2261 108),Z5404,(R u108 Z2261 108),(R u108 Z2261 108)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3252,Z6805,(R u101 (R u65 Z239 65) 101)⟩,⟨Z932,Z4174,Z7684,Z932⟩,⟨Z1500,Z4948,Z1500,Z1500⟩,⟨Z2541,Z5572,Z2541,Z2541⟩⟩,⟨⟨Z503,Z3351,(R (R Z7162 u46 46) u110 110),Z503⟩,⟨Z1089,Z4446,Z1089,Z1089⟩,⟨(R u91 Z1585 91),Z5096,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2678,(R Z5778 u100 100),Z2678,Z2678⟩⟩,⟨⟨Z671,Z3572,Z7320,Z671⟩,⟨Z1205,Z4726,Z1205,Z1205⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),Z5205,(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨Z2888,Z6200,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3077 u44 44),(R (R Z6656 u46 46) u110 110),(R u6 (R u1 Z36 1) 6)⟩,⟨Z817,(R Z3982 u8 8),(R Z7544 u40 40),Z817⟩,⟨(R u91 Z1389 91),(R (R Z4864 u8 8) u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,Z5429,Z2382,Z2382⟩⟩,⟨⟨Z352,Z3273,(R (R Z6850 u46 46) u110 110),Z352⟩,⟨(R u91 Z982 91),Z4238,(R (R (R Z7784 u46 46) u54 54) u110 110),(R u91 Z982 91)⟩,⟨Z1516,Z5005,Z1516,Z1516⟩,⟨Z2585,(R Z5616 u100 100),Z2585,Z2585⟩⟩,⟨⟨(R u91 Z550 91),Z3412,Z7202,(R u91 Z550 91)⟩,⟨Z1123,(R Z4514 u100 100),Z1123,Z1123⟩,⟨Z1627,Z5123,Z1627,Z1627⟩,⟨(R u101 Z2736 101),Z5850,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z3619,(R (R Z7384 u46 46) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1231,(R Z4762 u8 8),Z1231,Z1231⟩,⟨(R u101 Z1999 101),(R Z5270 u100 100),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2904,Z6316,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u121 Z3143 121),Z6700,(R u1 Z100 1)⟩,⟨(R u65 Z862 65),(R Z4046 u8 8),(R (R Z7599 u46 46) u110 110),(R u65 Z862 65)⟩,⟨(R u91 Z1421 91),(R Z4898 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,(R Z5465 u100 100),Z2427,Z2427⟩⟩,⟨⟨(R Z405 u70 70),Z3295,Z7038,(R Z405 u70 70)⟩,⟨Z1016,Z4302,(R Z7813 u40 40),Z1016⟩,⟨Z1534,Z5053,Z1534,Z1534⟩,⟨Z2636,Z5692,Z2636,Z2636⟩⟩,⟨⟨Z596,Z3465,(R (R Z7232 u46 46) u110 110),Z596⟩,⟨Z1158,(R Z4582 u100 100),Z1158,Z1158⟩,⟨Z1647,Z5145,Z1647,Z1647⟩,⟨(R Z2803 u102 102),(R Z5998 u40 40),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z752,Z3722,Z7421,Z752⟩,⟨Z1247,(R Z4784 u8 8),Z1247,Z1247⟩,⟨(R u121 Z2106 121),Z5322,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R Z6370 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3205 u110 110),Z6760,(R Z163 u8 8)⟩,⟨Z909,Z4110,(R (R Z7654 u46 46) u110 110),Z909⟩,⟨Z1472,Z4919,Z1472,Z1472⟩,⟨Z2469,Z5503,Z2469,Z2469⟩⟩,⟨⟨Z475,Z3313,(R Z7110 u40 40),Z475⟩,⟨Z1038,Z4374,(R Z7849 u54 54),Z1038⟩,⟨Z1550,Z5076,Z1550,Z1550⟩,⟨Z2656,Z5745,Z2656,Z2656⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3519,(R (R Z7279 u46 46) u110 110),(R (R Z642 u5 5) u45 45)⟩,⟨Z1186,Z4662,Z1186,Z1186⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5176,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2850,(R Z6138 u40 40),Z2850,Z2850⟩⟩,⟨⟨Z774,Z3792,(R Z7467 u40 40),Z774⟩,⟨Z1307,(R Z4806 u8 8),Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z5366,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2947 57),Z6446,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 (R u27 Z3012 27) 57),Z6594,(R u65 Z19 65)⟩,⟨Z805,Z3866,Z7507,Z805⟩,⟨(R u27 Z1374 27),(R Z4844 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5409,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3260,Z6813,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z936,Z4190,(R (R (R Z7706 u40 40) u46 46) u110 110),Z936⟩,⟨Z1504,Z4953,Z1504,Z1504⟩,⟨(R u98 Z2570 98),Z5580,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨Z507,Z3357,Z7174,Z507⟩,⟨Z1094,Z4462,Z1094,Z1094⟩,⟨(R u91 Z1592 91),Z5101,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2686,(R Z5783 u100 100),Z2686,Z2686⟩⟩,⟨⟨(R u6 Z676 6),Z3579,Z7332,(R u6 Z676 6)⟩,⟨Z1212,(R Z4748 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1901 101),Z5219,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2892,Z6234,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u108 Z3097 108),(R (R (R Z6664 u46 46) u54 54) u110 110),(R u6 (R u1 Z41 1) 6)⟩,⟨Z821,(R Z3998 u8 8),(R (R (R Z7554 u46 46) u54 54) u110 110),Z821⟩,⟨(R u91 Z1393 91),(R Z4873 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,(R Z5433 u100 100),Z2401,Z2401⟩⟩,⟨⟨Z387,Z3277,(R (R (R Z6857 u40 40) u46 46) u110 110),Z387⟩,⟨Z999,Z4254,Z7790,Z999⟩,⟨Z1520,Z5011,Z1520,Z1520⟩,⟨Z2594,Z5643,Z2594,Z2594⟩⟩,⟨⟨Z560,Z3433,(R Z7207 u40 40),Z560⟩,⟨Z1130,Z4530,Z1130,Z1130⟩,⟨Z1631,Z5127,Z1631,Z1631⟩,⟨(R u101 Z2745 101),Z5857,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z726,Z3645,(R Z7395 u54 54),Z726⟩,⟨Z1235,(R Z4766 u8 8),Z1235,Z1235⟩,⟨Z2057,Z5294,Z2057,Z2057⟩,⟨Z2908,Z6332,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3155,Z6731,(R u65 Z117 65)⟩,⟨Z878,Z4062,(R Z7607 u40 40),Z878⟩,⟨(R u91 Z1425 91),(R Z4902 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,(R Z5469 u100 100),Z2431,Z2431⟩⟩,⟨⟨(R u65 Z437 65),Z3300,Z7056,(R u65 Z437 65)⟩,⟨Z1022,Z4318,(R Z7817 u40 40),Z1022⟩,⟨Z1538,Z5057,Z1538,Z1538⟩,⟨Z2644,(R Z5713 u100 100),Z2644,Z2644⟩⟩,⟨⟨(R u108 Z604 108),Z3472,Z7239,(R u108 Z604 108)⟩,⟨Z1169,Z4610,Z1169,Z1169⟩,⟨Z1651,(R Z5151 u100 100),Z1651,Z1651⟩,⟨Z2811,Z6016,Z2811,Z2811⟩⟩,⟨⟨Z757,Z3756,(R (R Z7428 u46 46) u110 110),Z757⟩,⟨Z1251,(R Z4791 u8 8),Z1251,Z1251⟩,⟨(R (R (R Z2138 u34 34) u44 44) u46 46),Z5326,(R (R (R Z2138 u34 34) u44 44) u46 46),(R (R (R Z2138 u34 34) u44 44) u46 46)⟩,⟨(R u121 Z2934 121),Z6398,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨Z178,(R Z3209 u110 110),(R Z6771 u40 40),Z178⟩,⟨Z918,Z4126,(R (R (R Z7661 u40 40) u46 46) u110 110),Z918⟩,⟨Z1481,Z4926,Z1481,Z1481⟩,⟨(R u108 Z2479 108),Z5507,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z482,Z3317,Z7117,Z482⟩,⟨Z1042,Z4394,Z1042,Z1042⟩,⟨(R u27 Z1554 27),Z5081,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2660,Z5750,Z2660,Z2660⟩⟩,⟨⟨Z648,Z3536,Z7283,Z648⟩,⟨Z1190,Z4678,Z1190,Z1190⟩,⟨(R (R Z1787 u33 33) u39 39),Z5182,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2856,Z6154,Z2856,Z2856⟩⟩,⟨⟨Z778,Z3822,(R (R Z7477 u46 46) u110 110),Z778⟩,⟨Z1329,(R Z4811 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2200 108),Z5372,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2951 57),(R (R Z6470 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u91 Z3038 91) 121),(R Z6614 u40 40),(R u65 Z24 65)⟩,⟨Z809,Z3875,Z7517,Z809⟩,⟨(R u91 Z1380 91),(R Z4852 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5414,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩⟩,⟨⟨Z332,Z3265,(R (R Z6823 u46 46) u110 110),Z332⟩,⟨(R u91 Z964 91),Z4206,(R (R Z7721 u46 46) u110 110),(R u91 Z964 91)⟩,⟨Z1508,Z4963,Z1508,Z1508⟩,⟨(R u98 Z2577 98),Z5587,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u27 Z518 27),Z3376,(R (R Z7182 u46 46) u110 110),(R u27 Z518 27)⟩,⟨Z1100,Z4482,Z1100,Z1100⟩,⟨Z1603,Z5111,Z1603,Z1603⟩,⟨Z2695,(R Z5788 u100 100),Z2695,Z2695⟩⟩,⟨⟨Z683,Z3595,Z7339,Z683⟩,⟨(R Z1222 u8 8),(R Z4754 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1985 101),Z5234,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2896,(R (R Z6270 u46 46) u110 110),Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u57 Z3106 57),(R (R Z6672 u46 46) u110 110),(R u98 (R u65 Z65 65) 98)⟩,⟨Z825,(R Z4014 u8 8),(R Z7570 u40 40),Z825⟩,⟨(R u27 Z1397 27),(R Z4881 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2407 u39 39),Z5447,(R Z2407 u39 39),(R Z2407 u39 39)⟩⟩,⟨⟨Z397,Z3281,(R (R Z6870 u46 46) u110 110),Z397⟩,⟨Z1005,Z4270,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u110 110),Z1005⟩,⟨Z1526,Z5034,Z1526,Z1526⟩,⟨Z2621,Z5656,Z2621,Z2621⟩⟩,⟨⟨Z582,Z3441,Z7214,Z582⟩,⟨Z1139,Z4546,Z1139,Z1139⟩,⟨Z1636,Z5136,Z1636,Z1636⟩,⟨Z2784,Z5870,Z2784,Z2784⟩⟩,⟨⟨Z739,Z3654,Z7406,Z739⟩,⟨Z1239,(R Z4772 u8 8),Z1239,Z1239⟩,⟨(R Z2061 u102 102),Z5310,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u57 Z2915 57),(R Z6340 u54 54),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3182 u46 46) u54 54),Z6747,(R u65 Z127 65)⟩,⟨Z896,Z4078,(R (R Z7619 u46 46) u110 110),Z896⟩,⟨(R u91 Z1429 91),Z4907,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z5481,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z450 65),Z3304,Z7081,(R u65 Z450 65)⟩,⟨Z1028,Z4342,(R (R Z7836 u46 46) u110 110),Z1028⟩,⟨Z1542,Z5065,Z1542,Z1542⟩,⟨Z2648,Z5734,Z2648,Z2648⟩⟩,⟨⟨(R u108 Z609 108),Z3495,(R (R Z7259 u46 46) u110 110),(R u108 Z609 108)⟩,⟨Z1176,Z4630,Z1176,Z1176⟩,⟨Z1655,(R Z5155 u100 100),Z1655,Z1655⟩,⟨(R (R Z2827 u39 39) u53 53),Z6106,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z761,Z3762,(R (R Z7438 u46 46) u110 110),Z761⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4795 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2147 108),Z5341,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2939 121),(R Z6418 u40 40),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z188,Z3221,(R Z6790 u54 54),Z188⟩,⟨Z923,Z4142,(R (R Z7673 u46 46) u110 110),Z923⟩,⟨Z1488,Z4935,Z1488,Z1488⟩,⟨Z2488,Z5537,Z2488,Z2488⟩⟩,⟨⟨Z491,Z3325,Z7141,Z491⟩,⟨(R (R Z1065 u5 5) u53 53),Z4414,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u27 Z1564 27),Z5085,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2664,(R Z5767 u100 100),Z2664,Z2664⟩⟩,⟨⟨Z657,Z3546,Z7294,Z657⟩,⟨Z1196,Z4694,Z1196,Z1196⟩,⟨(R (R Z1813 u97 97) u100 100),Z5189,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2864,Z6172,Z2864,Z2864⟩⟩,⟨⟨Z784,Z3826,(R Z7483 u54 54),Z784⟩,⟨Z1347,(R Z4815 u8 8),Z1347,Z1347⟩,⟨Z2207,(R Z5378 u100 100),Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z6480,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3073 u44 44),(R Z6624 u40 40),(R u65 Z29 65)⟩,⟨Z813,Z3882,(R (R Z7533 u46 46) u110 110),Z813⟩,⟨(R u91 Z1384 91),(R Z4858 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),(R Z5421 u100 100),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z347,Z3269,(R Z6831 u40 40),Z347⟩,⟨(R u91 Z973 91),Z4222,(R (R Z7773 u40 40) u54 54),(R u91 Z973 91)⟩,⟨Z1512,Z4972,Z1512,Z1512⟩,⟨(R u98 Z2581 98),Z5604,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨(R u91 Z541 91),Z3385,(R Z7194 u40 40),(R u91 Z541 91)⟩,⟨(R u6 Z1107 6),Z4498,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1620,Z5115,Z1620,Z1620⟩,⟨(R Z2699 u100 100),Z5844,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z700,Z3614,(R (R Z7364 u46 46) u110 110),Z700⟩,⟨(R Z1226 u8 8),(R (R Z4758 u8 8) u100 100),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1995 101),Z5255,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2900,Z6298,Z2900,Z2900⟩⟩⟩,⟨⟨⟨Z88,(R u121 Z3136 121),(R Z6690 u54 54),Z88⟩,⟨Z829,(R Z4030 u8 8),(R Z7575 u54 54),Z829⟩,⟨(R u27 Z1401 27),(R Z4887 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,Z5460,Z2418,Z2418⟩⟩,⟨⟨(R Z401 u70 70),Z3291,Z6874,(R Z401 u70 70)⟩,⟨Z1012,Z4286,(R (R Z7809 u40 40) u54 54),Z1012⟩,⟨Z1530,Z5040,Z1530,Z1530⟩,⟨Z2627,Z5662,Z2627,Z2627⟩⟩,⟨⟨(R Z590 u44 44),Z3449,(R (R Z7221 u46 46) u110 110),(R Z590 u44 44)⟩,⟨(R Z1147 u70 70),(R Z4566 u100 100),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1643,Z5141,Z1643,Z1643⟩,⟨Z2794,Z5974,Z2794,Z2794⟩⟩,⟨⟨Z747,Z3713,(R Z7415 u40 40),Z747⟩,⟨Z1243,(R Z4779 u8 8),Z1243,Z1243⟩,⟨(R u121 Z2093 121),(R Z5317 u100 100),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),Z6348,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨Z141,Z3193,Z6752,Z141⟩,⟨Z904,Z4094,Z7632,Z904⟩,⟨Z1455,(R Z4911 u100 100),Z1455,Z1455⟩,⟨(R (R (R Z2461 u40 40) u44 44) u46 46),Z5491,(R (R (R Z2461 u40 40) u44 44) u46 46),(R (R (R Z2461 u40 40) u44 44) u46 46)⟩⟩,⟨⟨Z462,Z3309,(R Z7099 u40 40),Z462⟩,⟨Z1033,Z4358,(R (R (R Z7840 u46 46) u54 54) u110 110),Z1033⟩,⟨Z1546,Z5072,Z1546,Z1546⟩,⟨Z2652,Z5739,Z2652,Z2652⟩⟩,⟨⟨Z618,Z3512,(R (R (R Z7266 u40 40) u46 46) u110 110),Z618⟩,⟨Z1181,Z4646,Z1181,Z1181⟩,⟨(R u98 Z1758 98),Z5165,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2836,Z6114,Z2836,Z2836⟩⟩,⟨⟨Z770,Z3780,(R Z7458 u54 54),Z770⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4799 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2159 108),Z5352,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2943 121),Z6434,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3245,(R Z6798 u40 40),(R Z192 u100 100)⟩,⟨Z927,Z4158,(R (R Z7677 u46 46) u110 110),Z927⟩,⟨Z1495,Z4944,Z1495,Z1495⟩,⟨(R u121 Z2525 121),(R Z5546 u100 100),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z498,Z3335,(R (R Z7158 u46 46) u110 110),Z498⟩,⟨Z1072,(R Z4430 u100 100),Z1072,Z1072⟩,⟨(R u27 Z1571 27),Z5090,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2670,(R Z5773 u100 100),Z2670,Z2670⟩⟩,⟨⟨Z666,Z3564,Z7309,Z666⟩,⟨Z1200,Z4710,Z1200,Z1200⟩,⟨Z1828,Z5193,Z1828,Z1828⟩,⟨(R (R Z2882 u40 40) u54 54),Z6182,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨Z793,Z3854,Z7488,Z793⟩,⟨Z1354,(R Z4825 u8 8),Z1354,Z1354⟩,⟨(R u108 Z2253 108),Z5400,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2976 121),Z6516,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2981 121),(R (R Z6580 u46 46) u110 110),(R u1 Z10 1)⟩,⟨(R Z802 u8 8),Z3862,(R Z7498 u54 54),(R Z802 u8 8)⟩,⟨(R u27 Z1363 27),(R (R Z4839 u8 8) u100 100),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),Z5405,(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩,⟨⟨(R (R u6 (R Z268 u5 5) 6) u8 8),Z3257,Z6806,(R (R u6 (R Z268 u5 5) 6) u8 8)⟩,⟨Z933,Z4178,(R Z7685 u54 54),Z933⟩,⟨Z1501,Z4949,Z1501,Z1501⟩,⟨(R Z2563 u54 54),Z5574,(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨Z504,Z3352,Z7169,Z504⟩,⟨Z1091,Z4450,Z1091,Z1091⟩,⟨(R u91 Z1586 91),Z5098,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2680,(R Z5779 u100 100),Z2680,Z2680⟩⟩,⟨⟨Z672,Z3574,Z7321,Z672⟩,⟨Z1206,Z4730,Z1206,Z1206⟩,⟨(R u101 Z1895 101),Z5214,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2889,(R (R Z6210 u46 46) u110 110),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u108 Z3092 108),(R (R Z6658 u46 46) u110 110),(R u1 Z37 1)⟩,⟨Z818,(R Z3986 u8 8),(R Z7545 u40 40),Z818⟩,⟨(R u91 Z1390 91),(R (R Z4865 u8 8) u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,Z5430,Z2388,Z2388⟩⟩,⟨⟨Z384,Z3274,Z6851,Z384⟩,⟨Z985,Z4242,(R (R Z7785 u46 46) u110 110),Z985⟩,⟨Z1517,Z5008,Z1517,Z1517⟩,⟨(R u98 Z2586 98),Z5635,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u91 Z554 91),Z3415,Z7203,(R u91 Z554 91)⟩,⟨Z1125,Z4518,Z1125,Z1125⟩,⟨Z1628,Z5124,Z1628,Z1628⟩,⟨(R u101 Z2738 101),Z5851,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z3620,(R (R (R Z7385 u46 46) u54 54) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1232,(R Z4763 u8 8),Z1232,Z1232⟩,⟨(R u101 Z2000 101),(R Z5274 u100 100),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2905,(R Z6318 u40 40),Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u121 Z3144 121),(R Z6702 u54 54),(R u1 Z101 1)⟩,⟨(R u65 Z866 65),Z4050,Z7601,(R u65 Z866 65)⟩,⟨(R u91 Z1422 91),(R Z4899 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2428,(R Z5466 u100 100),Z2428,Z2428⟩⟩,⟨⟨Z406,Z3297,(R Z7045 u40 40),Z406⟩,⟨Z1018,Z4306,(R Z7814 u40 40),Z1018⟩,⟨Z1535,Z5054,Z1535,Z1535⟩,⟨Z2639,Z5702,Z2639,Z2639⟩⟩,⟨⟨(R u108 Z598 108),Z3467,Z7233,(R u108 Z598 108)⟩,⟨Z1160,(R Z4586 u100 100),Z1160,Z1160⟩,⟨Z1648,Z5146,Z1648,Z1648⟩,⟨(R Z2804 u102 102),(R (R Z6006 u46 46) u110 110),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z753,Z3750,Z7422,Z753⟩,⟨Z1248,(R Z4785 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2109 121),Z5323,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),(R Z6372 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3206,Z6764,(R Z164 u8 8)⟩,⟨Z910,Z4114,Z7655,Z910⟩,⟨Z1475,Z4920,Z1475,Z1475⟩,⟨Z2470,Z5504,Z2470,Z2470⟩⟩,⟨⟨Z478,Z3314,(R (R Z7112 u46 46) u110 110),Z478⟩,⟨Z1039,Z4378,(R Z7852 u54 54),Z1039⟩,⟨Z1551,Z5077,Z1551,Z1551⟩,⟨Z2657,Z5747,Z2657,Z2657⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3521,(R (R (R Z7280 u46 46) u54 54) u110 110),(R (R Z643 u5 5) u45 45)⟩,⟨Z1187,Z4666,Z1187,Z1187⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5177,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2853,(R (R Z6146 u46 46) u110 110),Z2853,Z2853⟩⟩,⟨⟨Z775,Z3799,(R (R Z7474 u46 46) u110 110),Z775⟩,⟨Z1318,(R Z4807 u8 8),Z1318,Z1318⟩,⟨(R Z2195 u44 44),Z5369,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2948 57),Z6458,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u27 Z3014 27) 57),(R (R (R Z6606 u40 40) u46 46) u110 110),(R u65 Z20 65)⟩,⟨Z806,Z3868,Z7508,Z806⟩,⟨(R u27 Z1377 27),(R Z4846 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5410,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3262,(R Z6815 u54 54),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z941 27),Z4194,(R (R Z7718 u46 46) u110 110),(R u27 Z941 27)⟩,⟨Z1505,Z4958,Z1505,Z1505⟩,⟨Z2571,Z5582,Z2571,Z2571⟩⟩,⟨⟨Z509,Z3372,Z7175,Z509⟩,⟨Z1095,Z4466,Z1095,Z1095⟩,⟨(R u91 Z1596 91),Z5104,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2688,(R Z5785 u100 100),Z2688,Z2688⟩⟩,⟨⟨Z677,Z3589,(R Z7335 u40 40),Z677⟩,⟨Z1214,(R Z4751 u8 8),Z1214,Z1214⟩,⟨(R u101 Z1902 101),Z5221,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2893,Z6236,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u108 Z3098 108),(R (R Z6666 u46 46) u110 110),(R u1 Z43 1)⟩,⟨Z822,(R Z4002 u8 8),(R (R Z7555 u46 46) u110 110),Z822⟩,⟨Z1394,(R Z4874 u8 8),Z1394,Z1394⟩,⟨(R (R Z2403 u39 39) u45 45),Z5436,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩⟩,⟨⟨Z388,Z3278,(R Z6859 u40 40),Z388⟩,⟨Z1000,Z4258,(R Z7794 u54 54),Z1000⟩,⟨Z1521,(R Z5017 u100 100),Z1521,Z1521⟩,⟨Z2600,Z5647,Z2600,Z2600⟩⟩,⟨⟨Z565,Z3434,(R (R Z7209 u46 46) u110 110),Z565⟩,⟨Z1132,Z4534,Z1132,Z1132⟩,⟨Z1632,Z5131,Z1632,Z1632⟩,⟨(R u101 Z2746 101),Z5863,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z728,Z3649,Z7398,Z728⟩,⟨Z1236,(R Z4767 u8 8),Z1236,Z1236⟩,⟨(R (R Z2058 u100 100) u102 102),Z5295,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨Z2909,Z6334,Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3158,(R Z6740 u40 40),(R u65 Z118 65)⟩,⟨Z883,Z4066,(R (R Z7609 u40 40) u54 54),Z883⟩,⟨(R u91 Z1426 91),(R Z4903 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,(R Z5470 u100 100),Z2432,Z2432⟩⟩,⟨⟨(R u65 Z441 65),Z3301,(R (R Z7062 u46 46) u110 110),(R u65 Z441 65)⟩,⟨Z1025,Z4322,(R (R Z7833 u46 46) u110 110),Z1025⟩,⟨Z1539,Z5058,Z1539,Z1539⟩,⟨Z2645,(R Z5714 u100 100),Z2645,Z2645⟩⟩,⟨⟨(R u108 Z606 108),Z3488,(R Z7240 u40 40),(R u108 Z606 108)⟩,⟨Z1170,Z4614,Z1170,Z1170⟩,⟨Z1652,(R Z5152 u100 100),Z1652,Z1652⟩,⟨Z2813,(R Z6018 u54 54),Z2813,Z2813⟩⟩,⟨⟨Z758,Z3757,Z7429,Z758⟩,⟨Z1252,(R Z4792 u8 8),Z1252,Z1252⟩,⟨(R (R Z2140 u44 44) u46 46),Z5334,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2935 121),Z6402,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨Z179,(R Z3210 u110 110),(R (R Z6773 u46 46) u110 110),Z179⟩,⟨Z920,Z4130,(R Z7663 u40 40),Z920⟩,⟨Z1482,Z4930,Z1482,Z1482⟩,⟨(R u108 Z2480 108),Z5508,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z484,Z3319,(R (R Z7122 u46 46) u110 110),Z484⟩,⟨Z1044,Z4402,Z1044,Z1044⟩,⟨(R u27 Z1558 27),Z5082,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2661,Z5751,Z2661,Z2661⟩⟩,⟨⟨Z650,Z3538,(R Z7284 u54 54),Z650⟩,⟨Z1193,Z4682,Z1193,Z1193⟩,⟨(R (R Z1788 u33 33) u39 39),Z5184,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2857,(R Z6158 u54 54),Z2857,Z2857⟩⟩,⟨⟨Z780,Z3823,(R (R Z7478 u46 46) u110 110),Z780⟩,⟨Z1330,(R Z4812 u8 8),Z1330,Z1330⟩,⟨(R u108 Z2201 108),(R Z5375 u100 100),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2952 57),(R (R Z6472 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 (R u91 Z3040 91) 121),(R Z6616 u40 40),(R u65 Z25 65)⟩,⟨Z810,Z3879,Z7518,Z810⟩,⟨(R u91 Z1381 91),(R Z4855 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5415,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩⟩,⟨⟨Z334,Z3266,Z6825,Z334⟩,⟨(R u91 Z967 91),Z4210,(R (R Z7722 u46 46) u110 110),(R u91 Z967 91)⟩,⟨Z1509,Z4964,Z1509,Z1509⟩,⟨Z2578,Z5591,Z2578,Z2578⟩⟩,⟨⟨(R u27 Z522 27),Z3378,Z7183,(R u27 Z522 27)⟩,⟨(R u6 Z1101 6),Z4486,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1606,Z5112,Z1606,Z1606⟩,⟨(R Z2696 u100 100),Z5813,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u6 Z685 6),Z3596,Z7342,(R u6 Z685 6)⟩,⟨Z1223,(R Z4755 u8 8),Z1223,Z1223⟩,⟨(R u101 Z1986 101),Z5240,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2897,(R (R Z6272 u46 46) u110 110),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z3112 57),Z6676,(R u65 Z69 65)⟩,⟨Z826,(R Z4018 u8 8),(R (R Z7572 u46 46) u110 110),Z826⟩,⟨(R u27 Z1398 27),(R Z4882 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2408 u39 39) u45 45),Z5452,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩⟩,⟨⟨Z398,Z3282,(R (R (R Z6871 u46 46) u54 54) u110 110),Z398⟩,⟨Z1008,(R Z4274 u100 100),(R (R (R Z7806 u40 40) u46 46) u110 110),Z1008⟩,⟨Z1527,Z5035,Z1527,Z1527⟩,⟨Z2623,Z5659,Z2623,Z2623⟩⟩,⟨⟨(R Z587 u44 44),Z3443,Z7215,(R Z587 u44 44)⟩,⟨(R Z1142 u70 70),Z4550,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1640,Z5137,Z1640,Z1640⟩,⟨Z2786,Z5871,Z2786,Z2786⟩⟩,⟨⟨Z744,Z3656,(R Z7408 u54 54),Z744⟩,⟨Z1240,(R (R Z4774 u8 8) u100 100),Z1240,Z1240⟩,⟨(R (R Z2063 u100 100) u102 102),Z5313,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R u57 Z2916 57),Z6341,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3183 u46 46) u54 54),Z6748,(R u65 Z129 65)⟩,⟨Z897,(R Z4082 u100 100),(R (R (R Z7620 u46 46) u54 54) u110 110),Z897⟩,⟨(R u91 Z1430 91),Z4908,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,Z5484,Z2445,Z2445⟩⟩,⟨⟨Z455,Z3305,Z7083,Z455⟩,⟨Z1029,Z4346,(R (R (R Z7837 u46 46) u54 54) u110 110),Z1029⟩,⟨Z1543,Z5066,Z1543,Z1543⟩,⟨Z2649,Z5735,Z2649,Z2649⟩⟩,⟨⟨(R u108 Z610 108),Z3508,Z7260,(R u108 Z610 108)⟩,⟨Z1177,Z4634,Z1177,Z1177⟩,⟨Z1656,(R Z5156 u100 100),Z1656,Z1656⟩,⟨(R (R Z2829 u39 39) u53 53),Z6109,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z764,Z3763,(R Z7453 u40 40),Z764⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4796 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u98 Z2152 98),Z5348,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2940 121),(R Z6420 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3233,Z6794,(R Z189 u100 100)⟩,⟨Z924,Z4146,(R (R Z7674 u46 46) u110 110),Z924⟩,⟨Z1489,Z4937,Z1489,Z1489⟩,⟨(R u57 Z2490 57),Z5538,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z492,Z3326,Z7144,Z492⟩,⟨(R (R Z1066 u5 5) u53 53),Z4418,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u27 Z1565 27),Z5086,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2665,(R Z5770 u100 100),Z2665,Z2665⟩⟩,⟨⟨Z660,Z3547,(R (R Z7301 u46 46) u110 110),Z660⟩,⟨Z1197,Z4698,Z1197,Z1197⟩,⟨(R (R Z1814 u97 97) u100 100),Z5190,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2866,Z6176,Z2866,Z2866⟩⟩,⟨⟨Z787,Z3829,Z7484,Z787⟩,⟨Z1350,(R (R Z4816 u8 8) u100 100),Z1350,Z1350⟩,⟨Z2222,(R Z5379 u100 100),Z2222,Z2222⟩,⟨(R u121 Z2973 121),(R Z6482 u54 54),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3074,(R Z6626 u40 40),(R u65 Z31 65)⟩,⟨Z814,Z3883,(R (R (R Z7540 u40 40) u46 46) u110 110),Z814⟩,⟨(R u91 Z1385 91),(R (R Z4860 u8 8) u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z5424,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z348,Z3270,(R (R Z6833 u46 46) u110 110),Z348⟩,⟨(R u91 Z977 91),Z4226,(R Z7775 u40 40),(R u91 Z977 91)⟩,⟨Z1513,Z4976,Z1513,Z1513⟩,⟨Z2582,Z5605,Z2582,Z2582⟩⟩,⟨⟨(R u91 Z544 91),Z3386,(R (R Z7196 u46 46) u110 110),(R u91 Z544 91)⟩,⟨(R u6 Z1109 6),Z4502,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1621,Z5116,Z1621,Z1621⟩,⟨(R u101 Z2729 101),Z5847,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z703,Z3615,Z7366,Z703⟩,⟨(R Z1227 u8 8),(R Z4759 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1996 101),Z5261,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2901,Z6301,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u121 Z3137 121),Z6694,(R u1 Z89 1)⟩,⟨Z830,(R Z4034 u8 8),Z7576,Z830⟩,⟨(R u27 Z1402 27),(R Z4888 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,Z5461,Z2420,Z2420⟩⟩,⟨⟨(R Z402 u70 70),Z3292,(R Z6875 u54 54),(R Z402 u70 70)⟩,⟨Z1013,Z4290,(R Z7810 u40 40),Z1013⟩,⟨Z1531,Z5041,Z1531,Z1531⟩,⟨Z2630,(R Z5671 u100 100),Z2630,Z2630⟩⟩,⟨⟨(R Z591 u44 44),Z3460,Z7222,(R Z591 u44 44)⟩,⟨Z1148,(R Z4570 u100 100),Z1148,Z1148⟩,⟨Z1644,Z5142,Z1644,Z1644⟩,⟨Z2797,Z5982,Z2797,Z2797⟩⟩,⟨⟨Z748,Z3716,(R (R Z7417 u46 46) u110 110),Z748⟩,⟨Z1244,(R Z4781 u8 8),Z1244,Z1244⟩,⟨(R u121 Z2096 121),Z5319,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2926 57),Z6350,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨Z149,Z3195,Z6755,Z149⟩,⟨Z905,Z4098,(R (R Z7637 u46 46) u110 110),Z905⟩,⟨Z1468,Z4914,Z1468,Z1468⟩,⟨(R u108 Z2466 108),Z5492,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z465,Z3310,(R (R Z7101 u46 46) u110 110),Z465⟩,⟨Z1034,Z4362,(R (R (R Z7841 u46 46) u54 54) u110 110),Z1034⟩,⟨Z1547,Z5073,Z1547,Z1547⟩,⟨Z2653,Z5740,Z2653,Z2653⟩⟩,⟨⟨Z621,Z3514,(R Z7267 u40 40),Z621⟩,⟨Z1182,Z4650,Z1182,Z1182⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z5171,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2837,Z6118,Z2837,Z2837⟩⟩,⟨⟨Z771,Z3784,(R (R (R Z7462 u40 40) u46 46) u110 110),Z771⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4801 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u98 Z2163 98),Z5359,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2944 121),(R Z6438 u54 54),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3246,(R (R Z6800 u46 46) u110 110),(R Z193 u100 100)⟩,⟨Z929,Z4162,Z7678,Z929⟩,⟨Z1496,Z4945,Z1496,Z1496⟩,⟨(R u121 Z2529 121),(R Z5548 u100 100),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z499,Z3337,(R (R Z7159 u46 46) u110 110),Z499⟩,⟨Z1073,Z4434,Z1073,Z1073⟩,⟨(R u27 Z1572 27),Z5091,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2674,(R Z5774 u100 100),Z2674,Z2674⟩⟩,⟨⟨Z668,Z3566,(R Z7312 u40 40),Z668⟩,⟨Z1201,Z4714,Z1201,Z1201⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),(R Z5198 u100 100),(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,⟨(R (R Z2885 u40 40) u54 54),Z6184,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z796,Z3858,Z7489,Z796⟩,⟨Z1355,(R Z4827 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2255 108),Z5401,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),Z6518,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39680 ok39680)
