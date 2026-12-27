import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s10320 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 14899962010) (lf 1144001175226843166) (lf 855771896305139744)) (node (lf 10403094675) (lf 1728691) (lf 6711410740) (lf 10403094675)) (node (lf 92370051022980) (lf 3506491) (lf 119852807913536) (lf 92370051022980)) (node (lf 11585104749883086422042) (lf 8926003244) (lf 6493929531958414721038) (lf 11585104749883086422042))) (node (node (lf 1220741) (lf 17114587343) (lf 86868935475230) (lf 1044931877553274928)) (node (lf 1677910037) (lf 2023609) (lf 139646433263668) (lf 1677910037)) (node (lf 7046832169) (lf 3473755) (lf 5772050508) (lf 7046832169)) (node (lf 4362543153) (lf 8926183488) (lf 738668410388643854) (lf 4362543153))) (node (node (lf 92368641507460) (lf 135255433986214) (lf 119852807749676) (lf 92368641507460)) (node (lf 87971266199692) (lf 3383707) (lf 126450682822714) (lf 87971266199692)) (node (lf 12752126118) (lf 3441003) (lf 7517012052) (lf 12752126118)) (node (lf 42336231399437) (lf 113258623959118) (lf 5903651740395191353366) (lf 42336231399437))) (node (node (lf 2214731791) (lf 62129856913489) (lf 1144034160575987756) (lf 2214731791)) (node (lf 8191210140627843072142) (lf 3440941) (lf 119854284357690) (lf 8191210140627843072142)) (node (lf 65425170161703) (lf 3408255) (lf 7231844329804901122060) (lf 65425170161703)) (node (lf 5839167571) (lf 1144034161046044762) (lf 8560226081394077073430) (lf 5839167571)))) (node (node (node (lf 1138823) (lf 52232909938767) (lf 86868935262238) (lf 8560226086891635212320)) (node (lf 12013723795) (lf 7852433461) (lf 7516815412) (lf 12013723795)) (node (lf 11342766243) (lf 3490125) (lf 6711590976) (lf 11342766243)) (node (lf 35738356244511) (lf 8926003252) (lf 675618015605342222) (lf 35738356244511))) (node (node (lf 319495) (lf 1826977) (lf 4295393324) (lf 8560226103384309628990)) (node (lf 3825410069) (lf 1007707) (lf 100060658925622) (lf 3825410069)) (node (lf 11879653541) (lf 3375461) (lf 7516897356) (lf 11879653541)) (node (lf 115462010077379) (lf 6711410695) (lf 7674701296663068655630) (lf 115462010077379))) (node (node (lf 1812062219) (lf 15638257833) (lf 7516815404) (lf 1812062219)) (node (lf 18144022421519) (lf 3162383) (lf 126450682921018) (lf 18144022421519)) (node (lf 62126769446957) (lf 3441009) (lf 139646433263702) (lf 62126769446957)) (node (lf 51132458639373) (lf 1144027563976278094) (lf 7674539171474529533974) (lf 51132458639373))) (node (node (lf 5435957261) (lf 62129454063665) (lf 139646433361964) (lf 5435957261)) (node (lf 1297071879269629968) (lf 3424565) (lf 139646433263674) (lf 1297071879269629968)) (node (lf 135802505339063) (lf 86870344548382) (lf 7231862344203410636812) (lf 135802505339063)) (node (lf 119860928987282) (lf 139646903238768) (lf 7674566195271317061658) (lf 119860928987282)))) (node (node (node (lf 1597579) (lf 69825364451359) (lf 86867190480926) (lf 882795693092667428)) (node (lf 46732801122323) (lf 7986798679) (lf 119852807913524) (lf 46732801122323)) (node (lf 127005875298467) (lf 3424597) (lf 119854284357696) (lf 127005875298467)) (node (lf 69823216705591) (lf 100064484130870) (lf 7231817309306648477710) (lf 69823216705591))) (node (node (lf 1630343) (lf 811075) (lf 1144014369366392876) (lf 1630343)) (node (lf 50031738707987) (lf 17114775742) (lf 1144014369366638646) (lf 50031738707987)) (node (lf 15637815465) (lf 3506533) (lf 139646433263692) (lf 15637815465)) (node (lf 1630279) (lf 8926396492) (lf 675621314140225556) (lf 1630279))) (node (node (lf 9887652990688889487364) (lf 811051) (lf 119852807913516) (lf 9887652990688889487364)) (node (lf 34636696870935) (lf 3244321) (lf 119852807913530) (lf 34636696870935)) (node (lf 3959873587) (lf 3473779) (lf 1144040757645852772) (lf 3959873587)) (node (lf 100949364644899552838074382) (lf 139646903238740) (lf 7010483406417541988374) (lf 100949364644899552838074382))) (node (node (lf 9731956877) (lf 958547) (lf 126450682773556) (lf 9731956877)) (node (lf 87650737709102135901454371) (lf 3408183) (lf 5637767232) (lf 87650737709102135901454371)) (node (lf 9076653869361651826838) (lf 86870344777758) (lf 792710506405560332) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 86868129841182) (lf 6493992592248802672672) (lf 12618104422856248672278)))) (node (node (node (lf 106501) (lf 69825364353055) (lf 86867056361502) (lf 7674728336952530599984)) (node (lf 1237015) (lf 2023607) (lf 139646433148980) (lf 1237015)) (node (lf 3288670245) (lf 3490135) (lf 126451354222656) (lf 3288670245)) (node (lf 17114325151) (lf 139646903238714) (lf 7010483402019495477262) (lf 17114325151))) (node (node (lf 1384583) (lf 13134604253569890156580) (lf 139646432919596) (lf 1384583)) (node (lf 14698111115) (lf 3162371) (lf 113254932676666) (lf 14698111115)) (node (lf 1351104630041640972) (lf 3457383) (lf 7516897364) (lf 1351104630041640972)) (node (lf 5302231115) (lf 113258623828046) (lf 7674638249566820237332) (lf 5302231115))) (node (node (lf 9961593089371192508422) (lf 8523751535) (lf 7516897324) (lf 9961593089371192508422)) (node (lf 105014032031887) (lf 3227941) (lf 126450683002938) (lf 105014032031887)) (node (lf 11363716797751741530148) (lf 3187075) (lf 114355853819984) (lf 11363716797751741530148)) (node (lf 62127843434573) (lf 8926396502) (lf 7231979443291280621590) (lf 62127843434573))) (node (node (lf 14026940557) (lf 679987) (lf 113254932676660) (lf 14026940557)) (node (lf 97867676287139) (lf 3359035) (lf 7516815424) (lf 97867676287139)) (node (lf 12416630952) (lf 1035914784640122910) (lf 8560172032700990390284) (lf 12416630952)) (node (lf 104576584816600607743361050) (lf 86865713987614) (lf 8560081971703559094304) (lf 104576584816600607743361050))))) (node (node (node (node (lf 1204357) (lf 14698561690) (lf 86865714036766) (lf 7674728328156437577760)) (node (lf 12013707411) (lf 16510501042) (lf 7516717108) (lf 12013707411)) (node (lf 11074289796) (lf 3522875) (lf 6711574592) (lf 11074289796)) (node (lf 94905178124557991190806554) (lf 8926183468) (lf 7010438366023221690382) (lf 94905178124557991190806554))) (node (node (lf 1351813) (lf 14966972575) (lf 9371927861033094037534) (lf 7674728341350577111096)) (node (lf 2214797335) (lf 1908921) (lf 1144040757645852724) (lf 2214797335)) (node (lf 11342766245) (lf 3490139) (lf 119852807913548) (lf 11342766245)) (node (lf 4362543137) (lf 9060401216) (lf 7674638246268285353998) (lf 4362543137))) (node (node (lf 1006739467) (lf 1908841) (lf 6711410732) (lf 1006739467)) (node (lf 18144022454295) (lf 3178761) (lf 7516717114) (lf 18144022454295)) (node (lf 11812520078) (lf 3457387) (lf 139646433263700) (lf 11812520078)) (node (lf 51132727140421) (lf 1035941172919189582) (lf 6493947550754970746902) (lf 51132727140421))) (node (node (lf 5435957263) (lf 62129856913457) (lf 7517012012) (lf 5435957263)) (node (lf 8191210140077751713934) (lf 3457325) (lf 1144034160575987770) (lf 8191210140077751713934)) (node (lf 93696104730989123407855638) (lf 3473791) (lf 7674566187574735667212) (lf 93696104730989123407855638)) (node (lf 6107603027) (lf 8926396516) (lf 6493974574551758274586) (lf 6107603027)))) (node (node (node (lf 1204359) (lf 69825364451415) (lf 1144001175226892318) (lf 6789149506826970382372)) (node (lf 14161207443) (lf 2023543) (lf 139646433067060) (lf 14161207443)) (node (lf 15503532199) (lf 3408207) (lf 7516897344) (lf 15503532199)) (node (lf 69823350956091) (lf 8926183476) (lf 5903651735997144842254) (lf 69823350956091))) (node (node (lf 1171591) (lf 14899871904) (lf 7516618796) (lf 8560181070686570725444)) (node (lf 3825475609) (lf 1007675) (lf 100062269538358) (lf 3825475609)) (node (lf 12416524453) (lf 3391845) (lf 139646433149004) (lf 12416524453)) (node (lf 55531042021443) (lf 139646903238720) (lf 855762000700489742) (lf 55531042021443))) (node (node (lf 9597722763) (lf 15638249640) (lf 139646433067052) (lf 9597722763)) (node (lf 34636831121431) (lf 3195157) (lf 7516815418) (lf 34636831121431)) (node (lf 11879645328) (lf 3482023) (lf 119854284439642) (lf 11879645328)) (node (lf 12249052440094493458500) (lf 1144027564110495822) (lf 693636812161368086) (lf 12249052440094493458500))) (node (node (lf 3288604689) (lf 7583965233) (lf 100063074762804) (lf 3288604689)) (node (lf 1297071879269580816) (lf 3473717) (lf 126451354222650) (lf 1297071879269580816)) (node (lf 105015642841255) (lf 86870344695838) (lf 738667310877016076) (lf 105015642841255)) (node (lf 51132995510293) (lf 86865713922078) (lf 720660608948895770) (lf 51132995510293)))) (node (node (node (lf 1597587) (lf 69825364418639) (lf 981871586225684510) (lf 8191237164420267802660)) (node (lf 46732801155093) (lf 7986667575) (lf 7516880948) (lf 46732801155093)) (node (lf 15503646887) (lf 3473749) (lf 1144034160575987776) (lf 15503646887)) (node (lf 69823216705567) (lf 8926003258) (lf 7674539167076483022862) (lf 69823216705567))) (node (node (lf 204817) (lf 811043) (lf 6711361580) (lf 204817)) (node (lf 50031738707979) (lf 17114579134) (lf 100063075139638) (lf 50031738707979)) (node (lf 3959791659) (lf 3539301) (lf 139646433361996) (lf 3959791659)) (node (lf 56630687948871) (lf 139646433067013) (lf 6493974571253223391252) (lf 56630687948871))) (node (node (lf 9887797105876965343236) (lf 1007659) (lf 7516880940) (lf 9887797105876965343236)) (node (lf 34636696870927) (lf 3277089) (lf 126450682986554) (lf 34636696870927)) (node (lf 12282388643) (lf 3539315) (lf 139646433362020) (lf 12282388643)) (node (lf 999913480378695822) (lf 119855693643862) (lf 7231844335302459260950) (lf 999913480378695822))) (node (node (lf 11879456911) (lf 974947) (lf 7516667956) (lf 11879456911)) (node (lf 11208532131) (lf 3424567) (lf 5771984960) (lf 11208532131)) (node (lf 1515577) (lf 86870478995486) (lf 7231952416195958210572) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 86868935147550) (lf 6789194540624220913696) (lf 103367511432038389123694614)))) (node (node (node (lf 172037) (lf 14967070927) (lf 86867190579230) (lf 882802290162434096)) (node (lf 47832447049751) (lf 17114783927) (lf 119854284357684) (lf 47832447049751)) (node (lf 3825541157) (lf 3359067) (lf 1144040757645852736) (lf 3825541157)) (node (lf 139650796011678) (lf 8926101568) (lf 7231844330904412749838) (lf 139650796011678))) (node (node (lf 1187973) (lf 65427989127207) (lf 5100797996) (lf 1187973)) (node (lf 981871590588432522) (lf 3227907) (lf 5637668922) (lf 981871590588432522)) (node (lf 1351106279510409228) (lf 3506535) (lf 119853479051348) (lf 1351106279510409228)) (node (lf 6107537483) (lf 113258623844430) (lf 792714904452071444) (lf 6107537483))) (node (node (lf 13892837519) (lf 7584211023) (lf 139646433148972) (lf 13892837519)) (node (lf 122606218076303) (lf 3162407) (lf 7516897338) (lf 122606218076303)) (node (lf 11363716796102272647188) (lf 3219847) (lf 5903597691702104670220) (lf 11363716796102272647188)) (node (lf 14027448465) (lf 9060614230) (lf 7674701301061115166742) (lf 14027448465))) (node (node (lf 14027202705) (lf 111830139851395718072385586) (lf 5637668916) (lf 14027202705)) (node (lf 1351717) (lf 3391803) (lf 139646433067072) (lf 1351717)) (node (lf 11585104751532957909034) (lf 86870344990750) (lf 666610816350584846) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 86866519293982) (lf 7674674284960909033504) (lf 104576584825607806998102042))))) (node (node (node (node (lf 1335429) (lf 51133398294605) (lf 981871586225635358) (lf 882793494069411872)) (node (lf 14161191059) (lf 7852564565) (lf 139646432968756) (lf 14161191059)) (node (lf 11275640964) (lf 3547567) (lf 7516880960) (lf 11275640964)) (node (lf 1564735) (lf 8926396460) (lf 7231799294908138962958) (lf 1564735))) (node (node (lf 1613957) (lf 17114587295) (lf 86868935606302) (lf 882806688208945208)) (node (lf 3825410071) (lf 16510681272) (lf 139646433361972) (lf 3825410071)) (node (lf 12416524455) (lf 3539291) (lf 7516880972) (lf 12416524455)) (node (lf 4362477601) (lf 6711410693) (lf 792711605917188110) (lf 4362477601))) (node (node (lf 1812045835) (lf 62129454243941) (lf 7516717100) (lf 1812045835)) (node (lf 18144022454287) (lf 3227913) (lf 139646432968762) (lf 18144022454287)) (node (lf 12752126094) (lf 3506539) (lf 139646433362004) (lf 12752126094)) (node (lf 44535388872717) (lf 113258624057422) (lf 7010456384819777716246) (lf 44535388872717))) (node (node (lf 2214731789) (lf 7584161873) (lf 139646433263660) (lf 2214731789)) (node (lf 1297054836638023696) (lf 3522861) (lf 126450683117626) (lf 1297054836638023696)) (node (lf 105015777091763) (lf 3539327) (lf 720652912367501324) (lf 105015777091763)) (node (lf 6107619411) (lf 139646903238756) (lf 7010483408616565243930) (lf 6107619411)))) (node (node (node (lf 1204363) (lf 52232909938719) (lf 86866519392286) (lf 7674593222366639472676)) (node (lf 12013756563) (lf 8523800663) (lf 113257214492724) (lf 12013756563)) (node (lf 127005875314855) (lf 3457359) (lf 139646433148992) (lf 127005875314855)) (node (lf 35738356211743) (lf 8926396468) (lf 6493947546356924235790) (lf 35738356211743))) (node (node (lf 1237127) (lf 827491) (lf 139646432870444) (lf 8560226106682844512324)) (node (lf 1269787) (lf 115457101795695841518534718) (lf 1144014369366474806) (lf 1269787)) (node (lf 15637749925) (lf 3424613) (lf 119854284357708) (lf 15637749925)) (node (lf 55531042086981) (lf 113258623778892) (lf 5903633724897170210836) (lf 55531042086981))) (node (node (lf 10403045515) (lf 909387) (lf 113256409186348) (lf 10403045515)) (node (lf 34636831121423) (lf 3178785) (lf 139646433067066) (lf 34636831121423)) (node (lf 3691421747) (lf 3359091) (lf 1144034160576069722) (lf 3691421747)) (node (lf 12249052438445024641036) (lf 8926183508) (lf 6493974572352735019030) (lf 12249052438445024641036))) (node (node (lf 5436088337) (lf 13577312605488242360368) (lf 1144014369366392884) (lf 5436088337)) (node (lf 1319071) (lf 3522869) (lf 1144040757645852730) (lf 1319071)) (node (lf 7010591510958326464662) (lf 927828393717252126) (lf 7231916387398939181068) (lf 7010591510958326464662)) (node (lf 12544308438262509879364) (lf 86866519228446) (lf 7674638252865355120666) (lf 12544308438262509879364)))) (node (node (node (lf 1597603) (lf 52232641437727) (lf 86868130005022) (lf 936838888621211684)) (node (lf 10182981044251920580612) (lf 2089207) (lf 139646433132596) (lf 10182981044251920580612)) (node (lf 3288670247) (lf 3490133) (lf 7517012032) (lf 3288670247)) (node (lf 12819292319) (lf 8926183482) (lf 693632414114856974) (lf 12819292319))) (node (node (lf 79791760605869320014184452) (lf 13134604255219359170628) (lf 126450682773548) (lf 79791760605869320014184452)) (node (lf 14698143899) (lf 140204243140798) (lf 1144014369366769718) (lf 14698143899)) (node (lf 24741897609229) (lf 3359079) (lf 981897974504915022) (lf 24741897609229)) (node (lf 113263053914246) (lf 139646903238732) (lf 6789122476433113088020) (lf 113263053914246))) (node (node (lf 79174300680324) (lf 614443) (lf 139646433132588) (lf 79174300680324)) (node (lf 34636696838159) (lf 3359011) (lf 7516880954) (lf 34636696838159)) (node (lf 100067571941522) (lf 3252619) (lf 87967574753312) (lf 100067571941522)) (node (lf 122059683840142) (lf 8926298198) (lf 7674566193072293806102) (lf 122059683840142))) (node (node (lf 14026940559) (lf 974899) (lf 139646432919604) (lf 14026940559)) (node (lf 12013838499) (lf 3522871) (lf 119852807848000) (lf 12013838499)) (node (lf 35737953558581) (lf 981871589111578654) (lf 7674674273965792755724) (lf 35737953558581)) (node (lf 1794139) (lf 1144001175226777630) (lf 7674638256163890004000) (lf 1794139)))) (node (node (node (lf 303109) (lf 17114587355) (lf 1144001175227039774) (lf 8560172052492199690288)) (node (lf 86871553228934) (lf 16577781943) (lf 1144034160575987764) (lf 86871553228934)) (node (lf 7046766629) (lf 3391835) (lf 139646433361984) (lf 7046766629)) (node (lf 35738356228145) (lf 8926167104) (lf 7674566188674247294990) (lf 35738356228145))) (node (node (lf 1384581) (lf 108203214782563847118798918) (lf 5637668908) (lf 1384581)) (node (lf 1319067) (lf 3260675) (lf 119852807749690) (lf 1319067)) (node (lf 12819243175) (lf 3359083) (lf 119854284357716) (lf 12819243175)) (node (lf 6107553867) (lf 113258758062158) (lf 8560081965106489327636) (lf 6107553867))) (node (node (lf 7600770206283894702214) (lf 7449927759) (lf 119853479051308) (lf 7600770206283894702214)) (node (lf 122608365592731) (lf 3227943) (lf 139646433148986) (lf 122608365592731)) (node (lf 1499191) (lf 3416479) (lf 7674485122781442850828) (lf 1499191)) (node (lf 14027440272) (lf 139646903238742) (lf 855766398747000854) (lf 14027440272))) (node (node (lf 7674638256168252850316) (lf 2023635) (lf 5771886644) (lf 7674638256168252850316)) (node (lf 55528894341157) (lf 3440955) (lf 981897974504865856) (lf 55528894341157)) (node (lf 11585104751532957909018) (lf 1144001175697211422) (lf 5682272792713718054926) (lf 11585104751532957909018)) (node (lf 122610245066907) (lf 981871586225586206) (lf 7231979448788838760480) (lf 122610245066907))))) (node (node (node (node (lf 1597573) (lf 1826911) (lf 1035914782559387678) (lf 936836689597956128)) (node (lf 10403111059) (lf 7852564533) (lf 5771984948) (lf 10403111059)) (node (lf 10847144912192706764806) (lf 3457357) (lf 139646433132608) (lf 10847144912192706764806)) (node (lf 35738356244535) (lf 139646903238700) (lf 7674521152677973508110) (lf 35738356244535))) (node (node (lf 122887) (lf 1827025) (lf 1144001175227236382) (lf 936849883737489464)) (node (lf 2214797333) (lf 1040507) (lf 1144014369366425654) (lf 2214797333)) (node (lf 15637749927) (lf 3514795) (lf 119852807929932) (lf 15637749927)) (node (lf 14161600707) (lf 8926298176) (lf 7231979438893234110478) (lf 14161600707))) (node (node (lf 2885787659) (lf 62129454227529) (lf 139646432968748) (lf 2885787659)) (node (lf 34636831121435) (lf 3244301) (lf 5771984954) (lf 34636831121435)) (node (lf 12752044174) (lf 3285391) (lf 7517012054) (lf 12752044174)) (node (lf 51132727140365) (lf 113258758275150) (lf 7231817313704694988822) (lf 51132727140365))) (node (node (lf 3288473613) (lf 7584161841) (lf 1144040757645852716) (lf 3288473613)) (node (lf 1297071879269629976) (lf 3375413) (lf 7517012026) (lf 1297071879269629976)) (node (lf 101717107957927) (lf 86870344499230) (lf 6125057699778824273932) (lf 101717107957927)) (node (lf 14698569923) (lf 1144040758115811430) (lf 7231844337501482516506) (lf 14698569923)))) (node (node (node (lf 1335435) (lf 52232909873183) (lf 86867056263198) (lf 7674728330355460833316)) (node (lf 14161240211) (lf 8523800631) (lf 1144027563506122804) (lf 14161240211)) (node (lf 12282290339) (lf 3490127) (lf 119853479051328) (lf 12282290339)) (node (lf 69823350956063) (lf 139646903238708) (lf 7010456380421731205134) (lf 69823350956063))) (node (node (lf 1368199) (lf 843875) (lf 100062269456428) (lf 1044949469739319376)) (node (lf 50031738740763) (lf 17114775774) (lf 100063075008566) (lf 50031738740763)) (node (lf 12416589993) (lf 3457381) (lf 7517012044) (lf 12416589993)) (node (lf 1613956) (lf 8926183500) (lf 6789077440436839301140) (lf 1613956))) (node (node (lf 1155085) (lf 909355) (lf 1144027563506122796) (lf 1155085)) (node (lf 17044242358287) (lf 3211553) (lf 1144027563506122810) (lf 17044242358287)) (node (lf 3959857203) (lf 3424627) (lf 1144034160576168026) (lf 3959857203)) (node (lf 100949364644900102929465414) (lf 8926396500) (lf 6789122477532624715798) (lf 100949364644900102929465414))) (node (node (lf 5436219409) (lf 974965) (lf 4295442484) (lf 5436219409)) (node (lf 2885984291) (lf 3359031) (lf 139646433361978) (lf 2885984291)) (node (lf 9076626847213796245654) (lf 86870344761374) (lf 7674638245168773726220) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 981871586225520670) (lf 792718202986954778) (lf 52232641372183)))) (node (node (node (lf 7158066364012550996100) (lf 69825364418591) (lf 1144001175226941470) (lf 7231952435987167510576)) (node (lf 10000416900) (lf 2023655) (lf 7516897332) (lf 10000416900)) (node (lf 3825541159) (lf 3424599) (lf 139646433263680) (lf 3825541159)) (node (lf 17114325175) (lf 8926396474) (lf 6493974567954688507918) (lf 17114325175))) (node (node (lf 1187975) (lf 13134604255219359170596) (lf 7516667948) (lf 1187975)) (node (lf 14698111123) (lf 8523751489) (lf 5100798010) (lf 14698111123)) (node (lf 1351106279510458404) (lf 3408231) (lf 1144027563506303054) (lf 1351106279510458404)) (node (lf 126457193447558) (lf 139646433067015) (lf 6789194534027151147028) (lf 126457193447558))) (node (node (lf 9961376916589078724614) (lf 13355992208999971373098) (lf 6711590956) (lf 9961376916589078724614)) (node (lf 122606218076311) (lf 3424547) (lf 139646433132602) (lf 122606218076311)) (node (lf 31339638464533) (lf 3449251) (lf 96763667775536) (lf 31339638464533)) (node (lf 1712209) (lf 126452763508822) (lf 720658409925640214) (lf 1712209))) (node (node (lf 11879456909) (lf 811059) (lf 5100798004) (lf 11879456909)) (node (lf 12013854883) (lf 3227961) (lf 6711509056) (lf 12013854883)) (node (lf 11511056563710617518104) (lf 86870344892446) (lf 828739303424589836) (lf 11511056563710617518104)) (node (lf 104576584825608357357961290) (lf 86865311334430) (lf 792721501521838112) (lf 104576584825608357357961290)))) (node (node (node (lf 1155205) (lf 14967070879) (lf 927828390294700062) (lf 936845485690978352)) (node (lf 100066162565254) (lf 2023657) (lf 7517012020) (lf 100066162565254)) (node (lf 3825606697) (lf 3440987) (lf 113255469662284) (lf 3825606697)) (node (lf 4362592313) (lf 9060384832) (lf 720654011879129102) (lf 4362592313))) (node (node (lf 1384593) (lf 135255501365414) (lf 5771886636) (lf 1384593)) (node (lf 1269901) (lf 3514795) (lf 6711410746) (lf 1269901)) (node (lf 12819161231) (lf 3391851) (lf 1144034160575987796) (lf 12819161231)) (node (lf 6107521035) (lf 981897977524863054) (lf 936830092528189460) (lf 6107521035))) (node (node (lf 1140973581) (lf 8523735119) (lf 119854284357676) (lf 1140973581)) (node (lf 8191210140627843104910) (lf 3375405) (lf 1035947767908483130) (lf 8191210140627843104910)) (node (lf 65425170178103) (lf 3383707) (lf 6493974566855176880140) (lf 65425170178103)) (node (lf 1728595) (lf 139647037456470) (lf 8560172038198548529174) (lf 1728595))) (node (node (lf 1812111379) (lf 2023603) (lf 119852807749684) (lf 1812111379)) (node (lf 88253503491431971867082756) (lf 3473723) (lf 113257214492736) (lf 88253503491431971867082756)) (node (lf 11585104751532957843482) (lf 1144001175831429150) (lf 5903633721598635327502) (lf 11585104751532957843482)) (node (lf 14899962066) (lf 86868935213086) (lf 7674701306558673305632) (lf 14899962066))))))
set_option maxRecDepth 524288 in
private def p10320 : Prog := (q (q (ReplayFast.packedGroup 6 0x8240fb4153850a0bd2088c15302210b4e11b80fd0c9d09be10e826f049b09f40ff421f816a087c100423387fa08141fd4199844a0662118c05b03a903a615581330679039e19c836506020afc0f2820b055a09340fd4033843608aa000c2310466155400082d301ce00cc07446438c9a17aa080c14f026603f40c0810102b518fe0c982b286b718dc194425185f609441ad45e78c6e0aca181c18906050d3e0c4817a83e7078c0f9427783c20d3a128c25104ee05ea2ccc24302e1039632180e48aeb02bc32b434f845e0d3a1a9c1530b310c2e10d8200860702bc2f3830302f9061e1558151030e0a4c31d4261835a0a1411681bb040a1924183833d061609840e5427184e20a76102835282df0a74089816e8ae715d40e1857286830d042f3434f85220d3a040c081012d060e155831f064a0d3c19c82510305179e102863e83a306cc0e880fe856b179c05d4197832e0ad2009c013017515de31381c50aed195e0f1820f037a07ea31fc1e3037607e231ec2d5065118ce14b823e8bcf00440f44599821e03e21bfc6310c7e080a1afc35f002e0802088c11101f10d7e0f381fe86bb0d5c16082b286b30a54158435781fa04cc1764355836a18c2159c14f0565006e053801a83a3083c0e841a78062069a0f9c28503e503c611980f0857b08cc15e40ff84ba03fa021c05f00850d2e02d8146868718dc0bd434186060602097c12f0081036e06d8344804f0314013433782620d0a0b4c23f036d01660478058824705a40b2828281e70dfc1be80408017000c005804081af022404e408783b60102042c12301e5012606b808680370394042801a804f01240134327864e0cda198c18b03260fe218bc2ff03010c2623d8481035a11da080c63705cd02e60d68340802f02e405b801681ef03dc0aa40f381e60402071c02d0056038a095c12b020903fe11780fe829b053414982d485db052409b42d7867a0b5a16cc175029a0bb2165c6490641014602881cb04e30c24198426f843a0aba096c12d020907c61378271062e07c2159c13302f50a7e122805081170a7c141408981160224141427f8696092a0ccc199056505c614e8113047d05b60b8827f02d901c616582d680bb01c41aa4059811a0a0a00cc2d9058e0062021c04300b1012e025807100b905d60a6817502b10d560258054831b033c2cc4163831a058a0bec14f02f90d4e0dd81cc82c7026c1498162810f021c04e416382ea05340b1423781fa0a1c11b427584ea0ab21a8c29b032e0ac21a6c0fd02b10bd60d6823884f70bd413d434b852e090219dc1e503c614e2176c2ed04f50c660998056862306b4187c1ed03960c1c18941f3835a0c420bcc12f02f107460de81e5066e0cec31e830f063207ec0e880cf03e50d1e07e8234862308141888094868b013402e434180a20cd60f68315066104a6094810483ef06f40fb431183da0c4418f432b850a0c2e0d68050847b0a5415740958376025211ac2870cad05fe0dc830a820f00242f340ff852208f204ac2a90c65015e155817e80a308b411a401d803a03fa00cc01900a1014e00c8052804f009c02b40298052041a00dc01b01290c9e1ae832a85ab0d7c16a42bd86be0af2182c35f06690bbe1af82ee80030d1c00042bb86aa0aea16ec35505b90bd618282f485db0c1417642e5860a0b9218cc32706310c56193831486130c9c184433d86960cf2078c35701e10ba61ab82e886230d5c188432d86ae0cb215cc35905710b6e1ac82da84f70d4c13d42d786a209ea16ac34d04f5095e1a2825685870d0412b40f185ae03c215ec2d501e100d6161803480030af400042bb8576000218ec365055909e61088193015e05f413c82a702fe095413a824f055a0d841ae831d03f505ee155817a83070aac0c1417d855605f20c0c2ab03010ab615382ac83f70aa40fd41f7855207da0fcc2a903f108de1168236847308b411c463f806218fa0dbc031036d06d601881b4813b00b404e409f805a027a02ec02b00b9015600f8054812f008404b410180460402082c0230209040e0118102835f00940d742b985720002323c29504420aba0d3c1b7034e0a0a2f5c0fd026d179e00886468ba705e4152459b8b36174c06785e685f317ac2eb80cf0b3d0b0616082f88caf08b419482e7046e0564121865582e60a92329c2eb05c70d2c171430d86960c32328c1550505193e0ac832f865e0d2c17541878266061a326c32d06ae0b8231dc63b04f5192e14c82a48c930d2c1974059804e0162162c355058a00d2323c1b703a90bce1ab82f28c8b0a1c1a7c357069e09ea321c2cd05930d6416442d986aa0b62320c075008118fe0d381b48c0302f4300430386060c14192431786ae0c5a185c25b03b2095c18581ce861f0c9c187434380f6010219cc30506050b2e1a5833883230aac0c882ca830f0aac0c382ca847b06cc11e433f85a20bde1aa82f686170cfc1ae830a85830b0416f433d8686095a18dc35f06350c8e160833d04ad0afe15f83228c7b0d7418e430786960c1a319c1e3040a07da1adc63304ad0b3e12b832106960d0a165c15102f50216165835b059d020e0428083050518c614e86308c13099c13586088c770d3c1ab82fc8c73086c0ff463786be0be231ac22d050e18d217dc35d05f518d607e82388c670d7419f46318226090215ac29b0569) (q (ReplayFast.packedGroup 6 0x16d2030c06b00c1004e030806f00ce158a008c0110025018e2f080cb0c51001603180048153164406485c68147161c0b785da800b0014063858b01aa1702050c0a7014501b607a8282801b003405d404d809a036405d40658152029c05085ce80c7031c06880cd019615f2030c06100ca01b42b740618abe01a42fa405f80c2018c02f40ab81561672031c06900c6156a02fc56300be1672030c06500da01842ae40ab82de17fa051c0ab014616ba0e8c5f504ca17e20e7c5bd04ca16e20e2c59301bb03242e440d3855e037405d804d028503462e285e50192163a063c1c501a6031c068857e838b001406280c30b05060e14a8229055d05b616082ec800700ac00141558b1a178c06485c282a303f42f5864d02a502561058094801f053c16a8346801b003c006409981320be406180c90b29049e30181c90ac500360068154808300bc093804081eb03d40814023829e008a05ac28505121282010c021065e18d203fc49508aa01fc26b409b82da02d419f402d888600b423282b708c500b611e8457013608f40cc82210059026e10e845c805b11341f881e5037a083c1ac8351030a10cc21780af02a2026c14981fb005a060a018c14f006106de1228236836706b419a8152834f086c0c84007829e001a0bfc22f036605fa03cc07903b9065e0418096832b056c32981388007000c320419180060d7a043c003010d005e00180168083000c020401f8322007c30f81c50c35007e0e4801e832315c42b781c30ad9044e0ec8112831b09740e84101850e04020bac2a904c105ce0628588801300dc004805482df033406a85d4825f159430381c50c09006e030801a804f018401341138372096c0e7407f8a86053c03f80310a0d01fe2a180fd0486141c03f82eb05c60d5c2a2407f8a0e053c2a1828702b205d40b9864b096100c6143813300620b4c0ce839e80f704cc1a7403d800601040978131054900ee001807b066e04bc152402582ae17c2011c2b301fa08d2010c2870699007e0e3861880170a3c0b74003831a0e040c6839b031a0e9c089803b003e008c012803d035a000c1c8800b00fe0e2407e80210ad101fe089818d074e06b4011802500fe0e22001c18d072604cc08983a7050a08b4001828f032207841d0418d80060adc1c2811300060adc1d883e3035a0e3431a83970652053c099818b068505be099819082270f3c001803b007a0adc18d40f3851e0642072c1ad00ff03f4308405183160aca010c023004a07240e38613044e183a003c22d0c8900162f2818d0ba1000e010826f06a20a540018005000e07a4328402d83e20c7a010c38707320f941c783e9075601fc0cf835c80170084005802d00a20102070c22d06460b7c2f54051832a001c103805080430384010802d00820ee410983cc81c300840168041040e065c1e840b9850a02e205ac17102260a8c0b6407f87ca0fa41ce83aa804300b4020800b00420ebc0ca8007040e065c1da8213075a014611881b702260d2a018c643046d0086103802d0082002c0188007036e08c401083d5035a0f5c1ea83bb004a077412583d903b20bd2010c207032e00b4020800b0062008400f8025042607841e183c1035a0a141e281dd049609143168579038e02e2010c007036e008400f83dd07ce0f9402883e101da02d40604051850a06b41038205037608241e4805b03a6075c02883e880630654003811306960d52005c02d0082081c0cb800b006203cc153836f013a0dc414681e106d60ddc0d680e100fe0d9a070c37706e2001c01281b706f20dec12581ee80ff08b403f817104860cac19482d5029e0da2018c1d50062002c016804101c202740728207032e0f7401281ff050209f41f4816f034e0f9c12583e5035a07be122862b03de177a0b7c171054605ba0eac02d0082081c0cb83b5042e0eba072c217072a064c1c183d5035a0e2c1ad863481c706b431a40e1840e065c016804107a2085c1e6407f85120d9a018c02d0082081c0cb803100fe0dd410b83d280ff00b40208207032e084403f403186fa0f8410683dc805b081c0cb802b0062038c01681d5079500b6103819701c600ac01680e501e6065407680e081c7081c10a8219032a038c19e83bd041602d41df433d84260e8c15b833c843308641b9821306d9086610b821907790856018802b040e0752072c21507bd01fe079837504160dc2028c24500a1006e03f80c5003501ce03980da804f03140728026846b18dc11a43658aa60d94252439f846e0d6e1ad82b2873b0e641c3838f02920d8a1b2c0fd08d10d8e0a78287026603f42f5865302b10cfe093824a867b0f6c10983c686370e741cf804081cf0a3407342ad851a085c1564257867e03aa12ac22d055604cc12b41378272019c09b413584aa04d202bc0ad0266064c02b4275854e097c0dc833d05fe0d8c13a817a83230a9c0a8863b03210c3e12280fe83a30a440e842f5848a18b2165c07b03b9073626084eb09ca0bd426982b709da09bc26f84c9055202540dd8205035a0b2c1908435060e098409ac13503990b2e04a82cb02a50bd617a8407061e13b410b84d8861f0bd4203826f09be083426c42f589a6087c26f84c9037610d427284d903ca081414281ad01da11c407e8153061e0ca410382f4861f08ac0eb830e85eb0c6c04a4271865606b413841f783ca) (ReplayFast.packedGroup 6 0x15440518111035e005c015803700a614dc10381b10225016e298848b09f6112c299841d01320d74266401d843e016c27185130a9a118424e854f06ba052400e405b818a0354062821f01da12f40a780c70a1e110427e81330446144427a80b905fe05ec02d8180818f097c062821f054e143c22081330a2213d40dc80ca818b031410f800f0316031c15b854b093603be010835d0a59031610f80c481d30adc02340e18316063c1fb40df8a960adc004854c81a3063c06840dd861e0c9c0db40cb845a03841618267065a08da064c18906b9030e016801908c102e61718649045a04cc31a82370bd6032c13181c101d1028e25980a3001212d2051c2b7095502862d880c90af5011e206840f082a0fac050841704de104c10281e3008e0fe2050c40d081e10540d683eb0822078414683f9010a100a04dc54f0032154a049c18d0a31024600c8530810f065c06040778bb2169c06485fc80d306d41204059856e114a029c1e70351001603b8004808b0aa405040358032109a018c19300b100a6151809a803b067c1b14019803a0064143822d055201fc0f18031076e0ecc22584cd01fa053c0998069010e17ac09b8139024200d4022805301260b1c0ad810105ba0bac17380b10c9218dc16a8239056606ac15d82bd02c200a2043c14f01fa078c121828705c20ba400381590516195201ac133029e03f40f18287058a00d416382db010e0244051813905c20b7c19682e9000e18dc0ac8181056602cc0af8029047203c40d582b8805308ec01440a3808a014a043c133029e03f41438101032a02cc0294069848e14ca022c045037e021a018c07f03c600641028031008f03f404440318872006403f8287088e0c0c1fa80ed0146081c0f9401d803a006426680310895007600e807e806300c427d401d840a078c05c40198916125410281e30172122c24a81e3016a08140d68019062607b200cc495040a06b40dd8649060e054c0e5829d023a01a40618047026a006400e40c3892a05d4252401d81de04d400e40a3840a08ac0eb80a2804304cc0a781ad01c605440108329033a179a043c1e30266053c080818105fe0c0432482bf0c6a07ac0fc403b86a6043c0948142801f14f400780c30a7d003e28084d10a46191c29a81b90a7614f4228825b001e1242015c02b034d00e6015803a806f00ac0c8402f8056021a00bc017005700dc017802b0072052c0a140ab851209da051c1e303760c4204cc09909f6062426640678156019c05140d58332087c242848304b211ec23f81e3085211dc184848103760814237828504aa0c540f640a585260352007c2ab02660524070400b814a037400784f10952078427b843b001612da007c0a501ba13c425b8299051a0a9c0f084f7087611dc1168285001d029606f80a5056e1222052c0f501ba0adc05282fd05661122052c28d0a4a029429740f58316037e15b84ca81bb14a406e852b056e13ca06ec4c7090e066420d84f3031209bc29380af02fa0c0415f86470a3e15d42904071845e0a4403880fe81b30adc25040d584f6058a02dc05b015a061406f40d389720764261407580ea0d12068c18b080902760c9818f097502161438084811b04f404e400d811a0032044c2850365009e04480250386009a067c27d0405033608c811f022a182a065c0fd0271031e15b845e818b0adc27040c3856e140204fc2970492027a05dc10b049218ca054c28d0522146a052c1e1000d02860de82cf03ed01c60f08070801708b4142800a813f043411f408f84fa0a92027c08f009d02660c9818f096d00560968014810b08b4155814f0c7a18d203ec2b70a71001e155800680ef01dc04f860080ef01dc06580c90b5501de2ee80cd0b1101be2828515035a13e202cc25f02660acc13a833904e60c7201ec03d025d01562b981c70392188a01ec03d024d005604280150205013602e810700a90026004823c8083095c0bb403d838e070c2b04009801202fc1128009043a0104151829506b200f40268059009e048a026c5d302f204940a14041844a002410e835900220a5402c82a5044206d4020813d026209fa020c009043a089c1148359009a0a5403e804101a5013e0fe82b4807b016402640278132009c06280dc804f164c061858680130a540cb8008803703440674009852a089410e82210452089c037801b00120302012c59b015203140618584801301dc004803c80370304025801b014a035405d401b852a06bc15880c10096013c0c280d9004a009c0d2861f0b4616e42f6861903d6006a013c0a10bea0a8c0d085fa804b03d40aa8027018e0094119415584d205241f883ef04e20fb2063c2650346031c0f581cf054616da063c61d0546185a012c0a1054604b41358024817702ec06381c4804f16ec2d285f70bde029c01340f5883e076420c40d184d6034206cc3f9082a0fac011840281ab09ac05240d184ca1882067c61f04ce18ba030c61500c216fa063c0c5018609ac2c340bb84d60262052c155014a03140618580814b165c06785cc813317542ce80cf0bd10226044809902e60be2050c60903a1027e2eb80d50b3d005600a8168813b010409f807c811302642e5406f813a027c14d808880cb0284032406b845a08bc2a8406182ae189a012c5b3004a17ca009c0610025019e06580c90b51019603285ad014a))) (q (q (ReplayFast.packedGroup 5 0xcc001830b019e0304005804b000a06bc00d80d7004d006e005802b008e03a4009c42107e610940108408800b0c2c01980790181000e00e80150006002c0028227035e02fc01e4005803a005401580330006086c0fe80310016012405b8039006e06bc02380bf0026006c094807300be0014050819b014e048c075801700c20b340ab81d9059215ac02185a08037007c00d826b025a0a8c0304013808e00ec03980db0026007c01f826704d60414020814100c6022c01480f68083066c09f815d02460334032804100a900ee023805f0076066c0ae829902460a0c036806500aa05ac07582d105ee05dc08b811b0ace071c306403b80ce034c0e1819300ed00e600e8227000500c600582070062089c01bc1af017e00dc01e4031808e1114261803109fd00de0d281a3003e01cc00b82a102f2048c1418167028d005e02a85770c49000e1158037007201d400186390502005c07c4039806e00ec0cd822b049a00e40a240038212000a019c081012e033c0414025808e01bc012402b8056011c23b8429090211bc198848308de04cc116825908fa085c156827506c211e417d8057061500ae01580d9093d00ae01582b708e500ae116800b0066038409982b709260ffc24b8285042e0784079827508d612340158639002e0d4a019c2b70855005e095812d011d005600e807f016a016c00a830b002e121426284470a2e143407182ab045a06b40f08329010a0534054837f0959005e00a8201040e0c2c02d807f016a080c0ef8033045a005c029842d07ea10e4227845b029e0aac052843100e20dfc2334071848a01c2029c22d061605240298475099e1374071815101ba0ca412981cd029a0dfc2534053845a0aac0108133091e12640bf818709460dfc236403389d2109c250802d0aa614dc2a482ab026606240dc825b02fe09442a882f106fe058c051401788d213bc01084a4802b005c056805b00fe00cc00a83f5081600842004033890a1314223851d029e04cc05c8316802b016c00b80bd00fe014c21c84ef08ea1374071814901fa0ca4199832d02a20c1417782e50692093c0b1813b094e06bc00a81cd061e0914267826d03ae00ca00ac29901c60cb41a4863102e2005412180e5038e09b2029c017015a016c03f818900f60084099831900a605b4252407b83120aac11680ad00b601fc05a842d08b6053c0be81e105fe0bf40528649015610c4195859908cd014e1b2805b00fe06b411680ad016a03f418c849905fe0784324818706560a7c236824302e2128a00bc05b00fe145c2748427094200b4155814f026601ec17f82fd05c60c34179855305da03ec2a480ab02c6) (ReplayFast.packedGroup 4 0x140c25d843d0a0a04cc12c80ca8003000c002800703760aa40f18205001e0e941d48481051200b428a84bf026609640a78341015e02cc058804701da1424146800105ad003e0018005000e000c007804701aa07cc1058003040a078c04480fd087d003e10881f2800f006428b40058006001c00780050032128418184e8800b0014007c003000e01fc04e800f015e09e4073807c801f005403f40078006003c102807f00fa0a340f28015056e124c2a08453000e0bf4028400f801e000c0f181f500360014061809b003202d4250814901da13a42a4814f02660d04056801d044608ac01781db003e061c051809f05320134043401f817601aa00ec53704b6076402285590596155a002c2b70006001424b849f041607ca002c00503c60a3404a8321063e0c943248339003a038c0038436803b00b402884e68037000c01a82b70027004c1ff4015856e1352007c07f001e0a6415b80590926150426a818b0045003e001807f05520adc02c8493067612bc2a080fd051e08b414382d88007000c00e801501be003c211849d08c2138c064854e801f0074001801501a2005400182b708be126c2a584e101de003a00ac003003a144c287847f008e12f422085110c7e0bfc05c84f48007000c05e8229040100162a384db00421162001c01d002a)) (q (ReplayFast.packedGroup 2 0x60c1378005000e02fc008804f00060a0c15281650019000e12182a30006011c27f85110a16024c0468068800f000414a82b1030a00140cb82af044e06bc11280d70306030402e802700260092002c489099614bc0118448800700f40d180168003000c000800b0121000600182a903760014003800108f6) (ReplayFast.packedGroup 0 0x800900020a541578227035e089415881850c8e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10320 : (runProg 5 (evenMask 217) (s10320,get4 s10320 0) p10320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h62 h64 h78 h87 h108 h112 h124 h126
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u112 (R u108 Z2274 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2280 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2285 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2287 108) 112) 124)
  have u110 := (R u126 (R u112 (R u78 Z2390 78) 112) 126)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u124 (R u121 Z2973 121) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u64 Z3264 64)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u126 (R u118 (R u117 Z2781 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2784 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2787 117) 118) 126)
  have good : Claims4 f s10320 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z2345 u101 101) u110 110) u125 125),(R Z4951 u90 90),(R Z7457 u110 110)⟩,⟨(R u65 Z418 65),(R u121 Z2944 121),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u65 Z418 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z3595,(R (R Z5609 u96 96) u106 106),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1472 u30 30),(R (R Z4138 u86 86) u96 96),Z6905,(R Z1472 u30 30)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u112 Z2435 112),(R (R Z5017 u106 106) u120 120),(R Z7683 u110 110)⟩,⟨(R u4 Z548 4),(R u124 (R u108 Z3088 108) 124),(R (R Z5407 u90 90) u114 114),(R u4 Z548 4)⟩,⟨(R u4 Z989 4),Z3738,(R (R (R Z5663 u102 102) u106 106) u107 107),(R u4 Z989 4)⟩,⟨(R u64 Z1624 64),(R (R Z4434 u96 96) u107 107),(R Z6955 u110 110),(R u64 Z1624 64)⟩⟩,⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R (R Z2665 u113 113) u119 119),(R (R Z5119 u86 86) u96 96),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R (R u78 Z700 78) u110 110),Z3341,(R (R Z5516 u93 93) u96 96),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R u87 (R Z1177 u85 85) 87) u119 119),Z3805,(R (R (R Z5775 u106 106) u114 114) u120 120),(R (R u87 (R Z1177 u85 85) 87) u119 119)⟩,⟨Z1931,(R Z4530 u114 114),Z7173,Z1931⟩⟩,⟨⟨(R u4 Z339 4),Z2865,(R Z5171 u86 86),(R u4 Z339 4)⟩,⟨Z756,Z3530,(R (R Z5562 u93 93) u120 120),Z756⟩,⟨Z1359,Z3882,Z6785,Z1359⟩,⟨(R u57 Z2086 57),Z4646,Z7281,(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2412,(R (R Z4975 u93 93) u120 120),Z7477⟩,⟨(R u65 Z427 65),(R u57 Z2956 57),(R (R (R Z5359 u90 90) u102 102) u120 120),(R u65 Z427 65)⟩,⟨(R u87 Z944 87),Z3677,(R (R (R Z5619 u96 96) u107 107) u114 114),(R u87 Z944 87)⟩,⟨Z1556,(R (R Z4262 u90 90) u96 96),(R Z6913 u110 110),Z1556⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u112 (R u108 Z2487 108) 112),(R (R (R Z5075 u86 86) u90 90) u96 96),Z7785⟩,⟨(R u4 Z560 4),(R u57 (R u53 Z3122 53) 57),(R (R Z5431 u96 96) u102 102),(R u4 Z560 4)⟩,⟨(R u68 Z1008 68),Z3775,(R (R (R Z5676 u102 102) u107 107) u120 120),(R u68 Z1008 68)⟩,⟨(R (R Z1706 u101 101) u113 113),(R (R Z4447 u96 96) u114 114),Z7003,(R (R Z1706 u101 101) u113 113)⟩⟩,⟨⟨(R u1 Z186 1),(R u124 Z2701 124),(R (R (R Z5134 u86 86) u102 102) u120 120),(R u1 Z186 1)⟩,⟨Z710,Z3382,(R (R Z5527 u93 93) u102 102),Z710⟩,⟨Z1197,Z3828,(R (R Z5806 u107 107) u114 114),Z1197⟩,⟨Z1942,Z4550,Z7182,Z1942⟩⟩,⟨⟨(R u4 Z347 4),Z2878,(R (R Z5189 u86 86) u120 120),(R u4 Z347 4)⟩,⟨(R (R Z782 u14 14) u48 48),Z3566,(R (R Z5576 u93 93) u114 114),(R (R Z782 u14 14) u48 48)⟩,⟨Z1374,(R Z4066 u93 93),Z6798,Z1374⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z4718 u120 120),Z7301,(R (R Z2131 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2417,(R (R Z4982 u96 96) u107 107),(R Z7542 u110 110)⟩,⟨Z450,(R u57 Z3013 57),(R (R Z5374 u90 90) u106 106),Z450⟩,⟨Z958,Z3710,(R (R Z5628 u96 96) u120 120),Z958⟩,⟨Z1566,(R Z4318 u96 96),Z6924,Z1566⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u57 (R u53 Z2524 53) 57),(R Z5101 u86 86),(R u68 (R u65 Z118 65) 68)⟩,⟨Z618,(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z5472 u106 106),Z618⟩,⟨(R u68 Z1015 68),Z3782,(R (R Z5697 u102 102) u114 114),(R u68 Z1015 68)⟩,⟨Z1765,(R (R Z4498 u102 102) u120 120),(R Z7049 u110 110),Z1765⟩⟩,⟨⟨(R Z249 u14 14),(R u53 Z2732 53),(R (R Z5149 u86 86) u106 106),(R Z249 u14 14)⟩,⟨Z717,Z3471,(R (R Z5543 u93 93) u106 106),Z717⟩,⟨(R u57 Z1248 57),Z3839,(R Z5856 u114 114),(R u57 Z1248 57)⟩,⟨Z2003,(R Z4586 u106 106),Z7193,Z2003⟩⟩,⟨⟨(R u68 Z361 68),(R u57 Z2917 57),(R (R Z5335 u90 90) u93 93),(R u68 Z361 68)⟩,⟨Z833,Z3574,(R (R (R Z5588 u96 96) u102 102) u106 106),Z833⟩,⟨Z1392,(R Z4086 u107 107),(R Z6825 u110 110),Z1392⟩,⟨(R Z2212 u44 44),(R (R Z4915 u86 86) u114 114),Z7399,(R Z2212 u44 44)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z2421,(R (R Z4992 u102 102) u106 106),Z7661⟩,⟨Z493,(R u124 (R u121 Z3029 121) 124),(R (R Z5389 u90 90) u107 107),Z493⟩,⟨(R u4 Z982 4),Z3722,(R (R Z5643 u96 96) u120 120),(R u4 Z982 4)⟩,⟨(R u87 Z1599 87),(R Z4418 u93 93),Z6937,(R u87 Z1599 87)⟩⟩,⟨⟨(R u68 Z162 68),(R Z2585 u54 54),(R (R Z5114 u86 86) u93 93),(R u68 Z162 68)⟩,⟨(R u78 Z634 78),Z3317,(R (R Z5510 u93 93) u96 96),(R u78 Z634 78)⟩,⟨(R (R Z1101 u30 30) u54 54),Z3789,(R (R (R Z5757 u106 106) u107 107) u120 120),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u53 Z1874 53),(R Z4514 u106 106),Z7112,(R u53 Z1874 53)⟩⟩,⟨⟨(R Z304 u23 23),(R u53 Z2808 53),(R (R (R Z5161 u86 86) u107 107) u120 120),(R Z304 u23 23)⟩,⟨Z745,Z3491,(R (R Z5554 u93 93) u107 107),Z745⟩,⟨(R Z1310 u30 30),Z3866,(R Z6657 u110 110),(R Z1310 u30 30)⟩,⟨Z2033,(R (R Z4606 u107 107) u120 120),Z7257,Z2033⟩⟩,⟨⟨(R u68 Z373 68),(R u57 Z2928 57),(R (R Z5341 u90 90) u96 96),(R u68 Z373 68)⟩,⟨(R (R Z859 u85 85) u113 113),Z3589,(R (R (R Z5594 u96 96) u102 102) u120 120),(R (R Z859 u85 85) u113 113)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z4102,Z6861,(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2320,(R (R Z4939 u90 90) u96 96),Z7432,Z2320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2346 u101 101) u110 110) u125 125),(R (R Z4966 u93 93) u96 96),Z7462⟩,⟨(R u65 Z421 65),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R (R (R Z5348 u90 90) u96 96) u120 120),(R u65 Z421 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z3596,(R (R (R Z5611 u96 96) u106 106) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1473,(R (R Z4154 u86 86) u107 107),Z6908,Z1473⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u112 Z2436 112),Z5035,Z7706⟩,⟨(R u4 Z551 4),(R u124 (R u108 Z3098 108) 124),(R Z5411 u90 90),(R u4 Z551 4)⟩,⟨(R u68 Z999 68),Z3739,(R (R Z5664 u102 102) u106 106),(R u68 Z999 68)⟩,⟨(R u64 Z1625 64),(R (R Z4436 u96 96) u107 107),Z6976,(R u64 Z1625 64)⟩⟩,⟨⟨(R u1 Z176 1),Z2666,(R (R (R Z5121 u86 86) u96 96) u114 114),(R u1 Z176 1)⟩,⟨Z706,Z3351,(R (R (R Z5517 u93 93) u96 96) u120 120),Z706⟩,⟨(R (R u87 (R Z1178 u85 85) 87) u119 119),Z3806,(R (R Z5778 u106 106) u114 114),(R (R u87 (R Z1178 u85 85) 87) u119 119)⟩,⟨Z1935,Z4534,Z7176,Z1935⟩⟩,⟨⟨(R u4 Z341 4),Z2866,(R (R (R Z5179 u86 86) u114 114) u120 120),(R u4 Z341 4)⟩,⟨Z757,Z3531,(R Z5565 u93 93),Z757⟩,⟨Z1364,Z3884,Z6787,Z1364⟩,⟨(R u57 Z2089 57),(R (R Z4678 u114 114) u120 120),Z7295,(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2413,(R Z4978 u93 93),Z7490⟩,⟨(R u65 Z428 65),Z2999,(R (R Z5362 u90 90) u102 102),(R u65 Z428 65)⟩,⟨(R u87 Z950 87),Z3682,(R (R (R Z5621 u96 96) u107 107) u120 120),(R u87 Z950 87)⟩,⟨Z1557,(R (R Z4278 u90 90) u107 107),Z6917,Z1557⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R (R Z5084 u86 86) u90 90) u120 120),Z7801⟩,⟨(R u4 Z563 4),(R u57 (R u53 Z3123 53) 57),(R (R Z5437 u96 96) u114 114),(R u4 Z563 4)⟩,⟨(R u68 Z1010 68),Z3776,(R (R Z5679 u102 102) u107 107),(R u68 Z1010 68)⟩,⟨Z1720,(R Z4466 u96 96),(R Z7005 u110 110),Z1720⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z2715 u100 100) u114 114) u120 120),(R (R Z5137 u86 86) u102 102),(R u65 Z202 65)⟩,⟨Z711,Z3413,(R (R (R Z5528 u93 93) u102 102) u120 120),Z711⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z3830,(R (R Z5824 u114 114) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z1945 u54 54),Z4552,(R Z7184 u110 110),(R Z1945 u54 54)⟩⟩,⟨⟨(R u4 Z351 4),(R u64 Z2879 64),(R (R Z5323 u90 90) u120 120),(R u4 Z351 4)⟩,⟨(R (R Z784 u14 14) u48 48),Z3568,(R (R Z5577 u93 93) u120 120),(R (R Z784 u14 14) u48 48)⟩,⟨Z1378,(R Z4074 u102 102),(R Z6802 u110 110),Z1378⟩,⟨Z2154,(R (R Z4908 u86 86) u96 96),(R Z7303 u110 110),Z2154⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2418,(R Z4983 u96 96),Z7543⟩,⟨Z456,(R u57 Z3015 57),(R (R (R Z5378 u90 90) u106 106) u120 120),Z456⟩,⟨(R u87 Z961 87),Z3712,(R Z5631 u96 96),(R u87 Z961 87)⟩,⟨Z1569,(R (R Z4370 u93 93) u96 96),Z6926,Z1569⟩⟩,⟨⟨(R u4 Z152 4),(R u57 (R u53 Z2525 53) 57),(R (R (R Z5109 u86 86) u93 93) u114 114),(R u4 Z152 4)⟩,⟨Z619,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R Z5495 u114 114) u120 120),Z619⟩,⟨(R u53 Z1032 53),Z3783,(R (R Z5704 u102 102) u120 120),(R u53 Z1032 53)⟩,⟨Z1782,(R Z4509 u102 102),Z7070,Z1782⟩⟩,⟨⟨(R Z250 u14 14),(R u53 Z2734 53),(R (R (R Z5153 u86 86) u106 106) u120 120),(R Z250 u14 14)⟩,⟨Z719,Z3472,(R (R Z5546 u93 93) u106 106),Z719⟩,⟨(R u121 Z1276 121),Z3841,(R (R Z5859 u114 114) u120 120),(R u121 Z1276 121)⟩,⟨(R Z2028 u119 119),(R Z4590 u107 107),Z7194,(R Z2028 u119 119)⟩⟩,⟨⟨(R u68 Z366 68),(R u57 Z2920 57),(R (R (R Z5336 u90 90) u93 93) u120 120),(R u68 Z366 68)⟩,⟨(R u65 Z840 65),Z3575,(R (R (R Z5589 u96 96) u102 102) u107 107),(R u65 Z840 65)⟩,⟨Z1394,(R Z4088 u107 107),Z6831,Z1394⟩,⟨Z2215,(R (R Z4917 u86 86) u120 120),Z7423,Z2215⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u112 Z2429 112),(R (R Z4993 u102 102) u107 107),(R Z7663 u110 110)⟩,⟨Z512,(R u121 Z3038 121),(R (R Z5393 u90 90) u120 120),Z512⟩,⟨(R u4 Z984 4),Z3733,(R Z5646 u96 96),(R u4 Z984 4)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z4422 u96 96) u102 102),Z6938,(R (R Z1602 u93 93) u96 96)⟩⟩,⟨⟨(R u68 Z164 68),Z2622,(R (R (R Z5115 u86 86) u96 96) u102 102),(R u68 Z164 68)⟩,⟨(R Z651 u93 93),Z3321,(R (R (R Z5511 u93 93) u96 96) u106 106),(R Z651 u93 93)⟩,⟨(R (R Z1102 u30 30) u54 54),Z3791,(R (R Z5762 u106 106) u114 114),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u53 Z1879 53),(R Z4518 u107 107),(R Z7114 u110 110),(R u53 Z1879 53)⟩⟩,⟨⟨(R u87 Z327 87),(R u53 Z2809 53),(R (R Z5164 u86 86) u107 107),(R u87 Z327 87)⟩,⟨Z746,Z3498,(R (R (R Z5555 u93 93) u107 107) u120 120),Z746⟩,⟨(R Z1313 u30 30),Z3868,Z6716,(R Z1313 u30 30)⟩,⟨(R u112 Z2065 112),(R (R Z4608 u107 107) u120 120),Z7259,(R u112 Z2065 112)⟩⟩,⟨⟨(R u68 Z379 68),(R u57 Z2929 57),(R (R (R Z5342 u90 90) u96 96) u106 106),(R u68 Z379 68)⟩,⟨Z864,Z3591,(R (R Z5597 u96 96) u102 102),Z864⟩,⟨(R Z1469 u30 30),(R Z4106 u120 120),(R Z6897 u110 110),(R Z1469 u30 30)⟩,⟨Z2321,(R (R Z4940 u90 90) u102 102),Z7438,Z2321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2353,(R Z4971 u93 93),(R Z7464 u110 110)⟩,⟨(R u65 Z422 65),(R u57 Z2954 57),(R (R Z5351 u90 90) u96 96),(R u65 Z422 65)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z3620,(R (R (R Z5613 u96 96) u106 106) u120 120),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1553,(R (R Z4174 u86 86) u120 120),Z6909,Z1553⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u112 Z2437 112),(R (R Z5043 u114 114) u120 120),(R Z7708 u110 110)⟩,⟨(R u4 Z554 4),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R Z5414 u90 90) u120 120),(R u4 Z554 4)⟩,⟨(R u68 Z1004 68),Z3741,(R (R (R Z5668 u102 102) u106 106) u120 120),(R u68 Z1004 68)⟩,⟨(R u64 Z1626 64),(R (R Z4445 u96 96) u114 114),(R Z6978 u110 110),(R u64 Z1626 64)⟩⟩,⟨⟨(R u1 Z180 1),Z2667,(R (R (R Z5123 u86 86) u96 96) u120 120),(R u1 Z180 1)⟩,⟨Z707,Z3353,(R (R Z5520 u93 93) u96 96),Z707⟩,⟨(R (R u87 (R Z1179 u85 85) 87) u119 119),Z3808,(R (R Z5785 u106 106) u120 120),(R (R u87 (R Z1179 u85 85) 87) u119 119)⟩,⟨Z1937,(R Z4538 u120 120),Z7179,Z1937⟩⟩,⟨⟨(R u4 Z345 4),(R u64 Z2876 64),(R (R Z5182 u86 86) u114 114),(R u4 Z345 4)⟩,⟨(R (R Z780 u14 14) u48 48),Z3534,(R (R Z5572 u93 93) u114 114),(R (R Z780 u14 14) u48 48)⟩,⟨Z1368,Z3886,(R Z6789 u110 110),Z1368⟩,⟨(R u57 Z2095 57),(R Z4690 u114 114),Z7298,(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2414,(R (R Z4979 u96 96) u102 102),Z7495⟩,⟨(R u65 Z430 65),(R u57 Z3011 57),(R (R Z5369 u90 90) u120 120),(R u65 Z430 65)⟩,⟨Z952,Z3684,(R (R Z5624 u96 96) u107 107),Z952⟩,⟨Z1559,(R (R Z4298 u90 90) u120 120),Z6920,Z1559⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u57 (R u53 Z2512 53) 57),(R (R Z5087 u86 86) u90 90),Z7806⟩,⟨Z599,Z3237,(R Z5442 u96 96),Z599⟩,⟨(R u68 Z1012 68),Z3778,(R (R Z5683 u102 102) u120 120),(R u68 Z1012 68)⟩,⟨Z1729,(R Z4470 u102 102),Z7038,Z1729⟩⟩,⟨⟨(R u65 Z212 65),(R u53 Z2728 53),(R (R Z5142 u86 86) u114 114),(R u65 Z212 65)⟩,⟨Z713,Z3469,(R (R Z5531 u93 93) u102 102),Z713⟩,⟨(R u57 Z1239 57),Z3833,(R Z5827 u114 114),(R u57 Z1239 57)⟩,⟨(R Z1949 u54 54),(R (R Z4554 u106 106) u107 107),Z7190,(R Z1949 u54 54)⟩⟩,⟨⟨(R u4 Z352 4),(R Z2882 u54 54),(R Z5326 u90 90),(R u4 Z352 4)⟩,⟨(R u112 (R u78 Z788 78) 112),Z3570,(R Z5580 u93 93),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1388,Z4080,Z6821,Z1388⟩,⟨(R Z2157 u44 44),(R (R Z4909 u86 86) u102 102),Z7337,(R Z2157 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2419,(R (R Z4985 u96 96) u114 114),(R Z7553 u110 110)⟩,⟨(R Z462 u14 14),(R u124 (R u121 Z3026 121) 124),(R (R Z5381 u90 90) u106 106),(R Z462 u14 14)⟩,⟨(R u4 Z976 4),Z3713,(R (R (R Z5639 u96 96) u114 114) u120 120),(R u4 Z976 4)⟩,⟨(R u87 Z1596 87),(R (R Z4386 u93 93) u107 107),(R Z6928 u110 110),(R u87 Z1596 87)⟩⟩,⟨⟨(R u4 Z158 4),(R Z2581 u54 54),(R (R Z5110 u86 86) u93 93),(R u4 Z158 4)⟩,⟨(R u78 Z629 78),(R (R Z3263 u119 119) u125 125),(R Z5498 u114 114),(R u78 Z629 78)⟩,⟨Z1082,Z3784,(R Z5709 u106 106),Z1082⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z4510 u102 102),Z7071,(R (R Z1813 u100 100) u107 107)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R u53 Z2735 53),(R (R Z5156 u86 86) u106 106),(R (R Z277 u86 86) u102 102)⟩,⟨Z722,Z3477,(R (R (R Z5547 u93 93) u106 106) u120 120),Z722⟩,⟨(R (R Z1282 u90 90) u93 93),Z3854,(R Z6333 u110 110),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z4598 u107 107) u114 114),Z7196,(R (R Z2029 u101 101) u119 119)⟩⟩,⟨⟨(R u68 Z367 68),(R u57 Z2922 57),(R (R Z5339 u90 90) u93 93),(R u68 Z367 68)⟩,⟨(R u65 Z845 65),Z3579,(R (R Z5590 u96 96) u102 102),(R u65 Z845 65)⟩,⟨Z1395,Z4090,Z6833,Z1395⟩,⟨Z2295,(R Z4920 u86 86),Z7428,Z2295⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u112 Z2430 112),(R Z5001 u102 102),Z7665⟩,⟨(R (R Z541 u76 76) u107 107),(R u121 Z3040 121),(R Z5396 u90 90),(R (R Z541 u76 76) u107 107)⟩,⟨(R u4 Z986 4),Z3735,(R (R Z5649 u96 96) u120 120),(R u4 Z986 4)⟩,⟨Z1611,(R (R Z4430 u96 96) u106 106),Z6940,Z1611⟩⟩,⟨⟨(R u68 Z166 68),Z2634,(R (R (R Z5117 u86 86) u96 96) u106 106),(R u68 Z166 68)⟩,⟨(R u94 (R u78 Z681 78) 94),Z3323,(R (R Z5513 u93 93) u96 96),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u87 Z1160 87),Z3801,(R (R Z5764 u106 106) u120 120),(R u87 Z1160 87)⟩,⟨(R u53 Z1885 53),(R Z4520 u107 107),Z7116,(R u53 Z1885 53)⟩⟩,⟨⟨Z329,(R u53 Z2818 53),(R (R Z5166 u86 86) u114 114),Z329⟩,⟨Z747,Z3501,(R (R Z5558 u93 93) u107 107),Z747⟩,⟨Z1341,Z3875,Z6725,Z1341⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z4618 u107 107),(R Z7261 u110 110),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩⟩,⟨⟨Z384,(R u121 Z2937 121),(R (R (R Z5343 u90 90) u96 96) u107 107),Z384⟩,⟨Z882,Z3593,(R Z5600 u96 96),Z882⟩,⟨(R Z1470 u30 30),Z4118,Z6901,(R Z1470 u30 30)⟩,⟨Z2334,(R Z4944 u90 90),Z7453,Z2334⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2401,(R Z4974 u93 93),(R Z7475 u110 110)⟩,⟨(R u65 Z424 65),(R u57 Z2955 57),(R (R (R Z5354 u90 90) u102 102) u107 107),(R u65 Z424 65)⟩,⟨(R Z942 u23 23),Z3675,(R (R Z5616 u96 96) u106 106),(R Z942 u23 23)⟩,⟨Z1554,(R Z4186 u86 86),Z6911,Z1554⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u112 (R u108 Z2485 108) 112),(R Z5046 u114 114),(R Z7719 u110 110)⟩,⟨(R u4 Z557 4),(R u57 (R u53 Z3116 53) 57),(R Z5430 u93 93),(R u4 Z557 4)⟩,⟨(R u68 Z1006 68),Z3763,(R (R Z5672 u102 102) u107 107),(R u68 Z1006 68)⟩,⟨(R u65 Z1700 65),(R (R Z4446 u96 96) u114 114),Z7001,(R u65 Z1700 65)⟩⟩,⟨⟨(R u1 Z181 1),Z2678,(R (R Z5126 u86 86) u96 96),(R u1 Z181 1)⟩,⟨Z708,Z3375,(R (R (R Z5523 u93 93) u102 102) u107 107),Z708⟩,⟨(R (R u87 (R Z1181 u85 85) 87) u119 119),Z3823,(R (R (R Z5803 u107 107) u114 114) u120 120),(R (R u87 (R Z1181 u85 85) 87) u119 119)⟩,⟨Z1939,(R Z4540 u120 120),Z7180,Z1939⟩⟩,⟨⟨(R u4 Z346 4),(R u64 Z2877 64),(R Z5186 u86 86),(R u4 Z346 4)⟩,⟨(R (R Z781 u14 14) u48 48),Z3563,(R (R (R Z5573 u93 93) u114 114) u120 120),(R (R Z781 u14 14) u48 48)⟩,⟨Z1369,(R Z4058 u90 90),Z6793,Z1369⟩,⟨(R u121 Z2126 121),Z4706,Z7299,(R u121 Z2126 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2416,(R (R Z4981 u96 96) u106 106),Z7540⟩,⟨(R u65 Z431 65),(R u57 Z3012 57),(R Z5372 u90 90),(R u65 Z431 65)⟩,⟨(R u87 Z954 87),Z3686,(R (R Z5626 u96 96) u114 114),(R u87 Z954 87)⟩,⟨Z1563,(R Z4310 u90 90),Z6923,Z1563⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u57 (R u53 Z2518 53) 57),(R (R Z5096 u86 86) u114 114),(R Z7838 u110 110)⟩,⟨Z615,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z5469 u106 106) u120 120),Z615⟩,⟨(R u68 Z1013 68),Z3780,(R (R (R Z5694 u102 102) u114 114) u120 120),(R u68 Z1013 68)⟩,⟨(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R Z4478 u102 102) u107 107),Z7042,(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114)⟩⟩,⟨⟨Z228,(R u53 Z2729 53),(R Z5147 u86 86),Z228⟩,⟨Z716,Z3470,(R Z5541 u93 93),Z716⟩,⟨(R u57 Z1242 57),Z3837,(R Z5834 u120 120),(R u57 Z1242 57)⟩,⟨Z1998,(R (R Z4574 u106 106) u120 120),Z7191,Z1998⟩⟩,⟨⟨(R u4 Z353 4),(R u57 Z2914 57),(R (R (R Z5327 u90 90) u93 93) u96 96),(R u4 Z353 4)⟩,⟨(R u1 Z817 1),Z3572,(R (R Z5583 u93 93) u120 120),(R u1 Z817 1)⟩,⟨Z1391,(R Z4082 u106 106),Z6823,Z1391⟩,⟨Z2207,(R Z4913 u86 86),(R Z7339 u110 110),Z2207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2420,(R Z4990 u96 96),Z7635⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R u124 (R u121 Z3027 121) 124),(R (R (R Z5386 u90 90) u107 107) u120 120),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u4 Z978 4),Z3719,(R (R Z5642 u96 96) u114 114),(R u4 Z978 4)⟩,⟨(R u87 Z1597 87),(R (R Z4406 u93 93) u120 120),Z6934,(R u87 Z1597 87)⟩⟩,⟨⟨(R u68 Z160 68),(R Z2582 u54 54),(R (R (R Z5111 u86 86) u93 93) u120 120),(R u68 Z160 68)⟩,⟨(R u78 Z632 78),(R u64 Z3273 64),(R (R (R Z5509 u93 93) u96 96) u102 102),(R u78 Z632 78)⟩,⟨(R (R Z1098 u30 30) u54 54),Z3786,(R Z5742 u114 114),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z4511 u102 102),Z7107,(R (R Z1815 u100 100) u107 107)⟩⟩,⟨⟨(R Z302 u23 23),(R (R u53 Z2736 53) u54 54),(R (R (R Z5159 u86 86) u107 107) u114 114),(R Z302 u23 23)⟩,⟨Z744,Z3481,(R (R Z5550 u93 93) u106 106),Z744⟩,⟨Z1302,Z3861,(R Z6477 u110 110),Z1302⟩,⟨Z2030,(R Z4602 u107 107),(R Z7198 u110 110),Z2030⟩⟩,⟨⟨(R u68 Z372 68),(R u57 Z2927 57),(R (R (R Z5340 u90 90) u96 96) u102 102),(R u68 Z372 68)⟩,⟨(R u65 Z851 65),Z3583,(R (R (R Z5592 u96 96) u102 102) u114 114),(R u65 Z851 65)⟩,⟨(R Z1419 u60 60),(R Z4098 u114 114),(R Z6835 u110 110),(R Z1419 u60 60)⟩,⟨Z2316,(R (R Z4938 u90 90) u93 93),(R Z7430 u110 110),Z2316⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u112 Z2431 112),(R Z5002 u106 106),(R Z7674 u110 110)⟩,⟨(R (R Z544 u76 76) u107 107),(R u124 (R u108 Z3086 108) 124),(R (R (R Z5404 u90 90) u114 114) u120 120),(R (R Z544 u76 76) u107 107)⟩,⟨(R u4 Z987 4),Z3737,(R (R Z5654 u102 102) u107 107),(R u4 Z987 4)⟩,⟨(R u64 Z1613 64),(R (R Z4432 u96 96) u106 106),(R Z6942 u110 110),(R u64 Z1613 64)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z2661 u113 113) u119 119),(R (R (R Z5118 u86 86) u96 96) u107 107),(R u68 Z169 68)⟩,⟨(R u94 (R u78 Z686 78) 94),Z3337,(R (R (R Z5515 u93 93) u96 96) u114 114),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u87 Z1172 87),Z3803,(R Z5767 u106 106),(R u87 Z1172 87)⟩,⟨(R u53 Z1891 53),Z4524,(R Z7159 u110 110),(R u53 Z1891 53)⟩⟩,⟨⟨(R u4 Z335 4),(R u53 Z2820 53),(R (R Z5168 u86 86) u120 120),(R u4 Z335 4)⟩,⟨Z755,Z3527,(R Z5561 u93 93),Z755⟩,⟨Z1348,Z3881,Z6781,Z1348⟩,⟨Z2083,(R Z4620 u107 107),Z7270,Z2083⟩⟩,⟨⟨(R u1 Z392 1),(R u121 Z2938 121),(R (R Z5344 u90 90) u96 96),(R u1 Z392 1)⟩,⟨Z885,Z3594,(R (R Z5604 u96 96) u120 120),Z885⟩,⟨(R Z1471 u30 30),Z4120,Z6902,(R Z1471 u30 30)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R Z4948 u90 90) u120 120),Z7455,(R (R (R Z2342 u101 101) u110 110) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10320 ok10320)
