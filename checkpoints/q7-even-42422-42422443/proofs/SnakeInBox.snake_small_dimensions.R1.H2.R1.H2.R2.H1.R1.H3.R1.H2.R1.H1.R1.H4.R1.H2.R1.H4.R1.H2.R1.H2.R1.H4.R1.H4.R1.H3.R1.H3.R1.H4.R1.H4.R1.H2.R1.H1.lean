import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s40069 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8389566565) (lf 6493947545257412608012) (lf 286725)) (node (lf 88521357615255) (lf 86870478979102) (lf 6936804530807277813808) (lf 88521357615255)) (node (lf 9076653869361651925158) (lf 864785692495446060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948553) (lf 8322236500) (lf 16174948553) (lf 16174948553))) (node (node (lf 1253509) (lf 3244301) (lf 7674638246268285353998) (lf 1253509)) (node (lf 8412526037914533249156) (lf 927847081589604359) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685107381) (lf 117659824472116) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418639) (lf 1022408384273760268) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 11879456909) (lf 3326265) (lf 6789122477532624715798) (lf 11879456909)) (node (lf 97318390292621) (lf 131950321729626) (lf 97318390292621) (lf 97318390292621)) (node (lf 106115691421857) (lf 927843783054819386) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394310) (lf 1022413882771505178) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14563877013) (lf 3514795) (lf 6494001599448057430048) (lf 14563877013)) (node (lf 3959873587) (lf 9371810767442782191646) (lf 3959873587) (lf 3959873587)) (node (lf 13490512069) (lf 1026926276479057984) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1022439173015715888) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597573) (lf 17114783975) (lf 8191201122429109239820) (lf 1597573)) (node (lf 8191075032088930599054) (lf 1144001175697211422) (lf 7010609525898806263864) (lf 8191075032088930599054)) (node (lf 106115288719541) (lf 11543461932) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 117656066408534) (lf 1761367) (lf 1761367))) (node (node (lf 10403029131) (lf 3211543) (lf 8560226076996030562318) (lf 10403029131)) (node (lf 15503646887) (lf 117656670355532) (lf 15503646887) (lf 15503646887)) (node (lf 69823216705567) (lf 7084387493895012302902) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827033) (lf 1022407284896333838) (lf 1827033) (lf 1827033))) (node (node (lf 14161207443) (lf 3260741) (lf 8191147084731138834454) (lf 14161207443)) (node (lf 11879669927) (lf 126452159528965) (lf 11879669927) (lf 11879669927)) (node (lf 14161584323) (lf 9371909862027747311674) (lf 14161584323) (lf 14161584323)) (node (lf 132506789388489) (lf 1022418281220735008) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 102815008776339) (lf 3342697) (lf 7969822190140798730272) (lf 102815008776339)) (node (lf 33538930286613) (lf 963857187447930910) (lf 33538930286613) (lf 33538930286613)) (node (lf 13893198019) (lf 131948912214092) (lf 13893198019) (lf 13893198019)) (node (lf 1958095) (lf 891816086956720188) (lf 1958095) (lf 1958095)))) (node (node (node (lf 565253) (lf 8523735103) (lf 6493929531958414721038) (lf 565253)) (node (lf 10805829777) (lf 864790088797028359) (lf 8560289152679581302844) (lf 10805829777)) (node (lf 33539064487979) (lf 7084387492795500675124) (lf 33539064487979) (lf 33539064487979)) (node (lf 118211661586583) (lf 1144039658134208602) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 11611021453) (lf 3359011) (lf 6493992585651732906004) (lf 11611021453)) (node (lf 15637749927) (lf 13825531982) (lf 15637749927) (lf 15637749927)) (node (lf 12819325087) (lf 7896134305132256542774) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 1022408384810631188) (lf 1892579) (lf 1892579))) (node (node (lf 84023517546404981246148614) (lf 3457359) (lf 6789122479731647971354) (lf 84023517546404981246148614)) (node (lf 1071953479747289230) (lf 17046683655) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1630279) (lf 927847081589702720) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 1022413883442593828) (lf 811083) (lf 811083))) (node (node (lf 12684894349) (lf 3449251) (lf 8560289137286418513952) (lf 12684894349)) (node (lf 134702591025317) (lf 125354929586206) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465358) (lf 139646433460300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8892402629997261095088) (lf 1130525565012131902) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 204807) (lf 3195139) (lf 7969687072256372719630) (lf 204807)) (node (lf 1351717) (lf 1144014369366392839) (lf 8560262142076933308496) (lf 1351717)) (node (lf 9224227823600260169882) (lf 9371810779537410097204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384921) (lf 1080990362728530022) (lf 14564384921) (lf 14564384921))) (node (node (lf 1187857) (lf 3211569) (lf 7674692292762348781588) (lf 1187857)) (node (lf 1400995) (lf 1026938371845161046) (lf 1400995) (lf 1400995)) (node (lf 35738356162593) (lf 126456051843126) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229092) (lf 1130500273559961622) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1677910037) (lf 3539287) (lf 8191183115727181119514) (lf 1677910037)) (node (lf 16174686377) (lf 9371756724247253647390) (lf 16174686377) (lf 16174686377)) (node (lf 7896134315035445444742) (lf 12885590080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 1022425978204897318) (lf 1663147) (lf 1663147))) (node (node (lf 34636831121423) (lf 3539327) (lf 6936768496512700645414) (lf 34636831121423)) (node (lf 93696104730989123407855638) (lf 98967589650476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781587041621250719886) (lf 8486529207877977800782) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056437) (lf 1044959922616074328) (lf 2056437) (lf 2056437))))) (node (node (node (node (lf 286727) (lf 7852564533) (lf 6789122472035066576908) (lf 286727)) (node (lf 122606352326807) (lf 86870344810526) (lf 8560118009296671146032) (lf 122606352326807)) (node (lf 9076653868811560468630) (lf 94564040409132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167571) (lf 125352647884884) (lf 5839167571) (lf 5839167571))) (node (node (lf 1384593) (lf 3211535) (lf 7010591488410552565774) (lf 1384593)) (node (lf 30239321546787) (lf 105559156588551) (lf 30239321546787) (lf 30239321546787)) (node (lf 12953559213) (lf 1144013269855060020) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357382309134366) (lf 1022420478901846028) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 14027202705) (lf 3473723) (lf 7674566193072293806102) (lf 14027202705)) (node (lf 103915728511117) (lf 8926494810) (lf 103915728511117) (lf 103915728511117)) (node (lf 106115288670369) (lf 102262903504954) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 1022421579353014298) (lf 1908841) (lf 1908841))) (node (node (lf 7969822190145161576596) (lf 3506533) (lf 6789194540624220913696) (lf 7969822190145161576596)) (node (lf 12148170899) (lf 1026907583170576414) (lf 12148170899) (lf 12148170899)) (node (lf 14027399365) (lf 9371981922920320254016) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 1022420481854636088) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1597575) (lf 16577781943) (lf 8191327223218675843084) (lf 1597575)) (node (lf 8191210140077751713934) (lf 927836090298646572) (lf 7305766438277950718008) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 126455380754476) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106488855) (lf 1026938371106963542) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 13624270987) (lf 3326231) (lf 6493929535256949604372) (lf 13624270987)) (node (lf 3288670247) (lf 126450682920965) (lf 3288670247) (lf 3288670247)) (node (lf 12953575611) (lf 837769592289312822) (lf 12953575611) (lf 12953575611)) (node (lf 14967054497) (lf 846754801915494414) (lf 14967054497) (lf 14967054497))) (node (node (lf 46732801155093) (lf 3211591) (lf 8191183113528157863958) (lf 46732801155093)) (node (lf 11879637135) (lf 16107044869) (lf 11879637135) (lf 11879637135)) (node (lf 8338874188302428700867) (lf 1144016568389943354) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8855486620552901755048) (lf 1022421579755667488) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805797005) (lf 3457387) (lf 8191201133424225517600) (lf 10805797005)) (node (lf 93091568025198314593337364) (lf 86869740781598) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12249124497688531386436) (lf 1080981565829988428) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584161841) (lf 972880880249536572) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1613957) (lf 140204310257855) (lf 7305586271203111387150) (lf 1613957)) (node (lf 12953329809) (lf 12080701492) (lf 8191291221909447508030) (lf 12953329809)) (node (lf 94905178124558541550665770) (lf 7896044232040197341236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571270) (lf 16107044954) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 9961376916589078724614) (lf 3227941) (lf 8191102047635353419796) (lf 9961376916589078724614)) (node (lf 12416589993) (lf 117656670355540) (lf 12416589993) (lf 12416589993)) (node (lf 17114325175) (lf 100061598613558) (lf 17114325175) (lf 17114325175)) (node (lf 59930430971941) (lf 1022420479438716948) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 118208171548823) (lf 3244369) (lf 7674566195271317061658) (lf 118208171548823)) (node (lf 1450033) (lf 139647037456508) (lf 1450033) (lf 1450033)) (node (lf 98530627489893313900199942) (lf 12885524544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 1022421580024102948) (lf 1958125) (lf 1958125))) (node (node (lf 1220749) (lf 3391869) (lf 8191147092427720228900) (lf 1220749)) (node (lf 9002857885867424759972) (lf 131951999451166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609573945543) (lf 113258019848270) (lf 122609573945543) (lf 122609573945543)) (node (lf 958563) (lf 1022435875822960708) (lf 958563) (lf 958563)))) (node (node (node (lf 204817) (lf 3416479) (lf 6789122473134578204686) (lf 204817)) (node (lf 55528894341157) (lf 963872580610506759) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311931) (lf 12080218164) (lf 68723839311931) (lf 68723839311931)) (node (lf 12765696389844703002698) (lf 16107143280) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 5435957263) (lf 3424565) (lf 8560226080294565445652) (lf 5435957263)) (node (lf 12550758539) (lf 1080981567373705302) (lf 12550758539) (lf 12550758539)) (node (lf 35738222010401) (lf 139650191573046) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892455) (lf 1022421579084578838) (lf 1892455) (lf 1892455))) (node (node (lf 2214797333) (lf 3277145) (lf 7305766421785276301338) (lf 2214797333)) (node (lf 106114751766697) (lf 100066161770526) (lf 106114751766697) (lf 106114751766697)) (node (lf 8486466157489704943750) (lf 8855401031261475225664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 1022439172344627238) (lf 8389533805) (lf 8389533805))) (node (node (lf 34636696870935) (lf 774706000279355399) (lf 8191183122324250886182) (lf 34636696870935)) (node (lf 101717107957911) (lf 9371765739143089799212) (lf 101717107957911) (lf 101717107957911)) (node (lf 1712209) (lf 1080977168588996686) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 5903597691702104670220) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 548875) (lf 2023543) (lf 8191093036038052151308) (lf 548875)) (node (lf 122606218076311) (lf 1080950780913909790) (lf 8191237171017337569328) (lf 122606218076311)) (node (lf 31339772813337) (lf 113261241024556) (lf 31339772813337) (lf 31339772813337)) (node (lf 6107586579) (lf 16107044948) (lf 6107586579) (lf 6107586579))) (node (node (lf 1646761) (lf 3326223) (lf 7010609502809062080526) (lf 1646761)) (node (lf 10847144912192706764806) (lf 12885991488) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 35738356244535) (lf 126455917625396) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587343) (lf 1022431474018287628) (lf 17114587343) (lf 17114587343))) (node (node (lf 1812111379) (lf 3350935) (lf 7305658333195195957270) (lf 1812111379)) (node (lf 130303739076749) (lf 139646433181703) (lf 130303739076749) (lf 130303739076749)) (node (lf 869299194305052832) (lf 113262180548666) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 62129454227529) (lf 1022431474957811738) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 50031738707979) (lf 3424615) (lf 7674638256163890004000) (lf 50031738707979)) (node (lf 12550824099) (lf 927828390294700062) (lf 12550824099) (lf 12550824099)) (node (lf 15638077641) (lf 139650862661696) (lf 15638077641) (lf 15638077641)) (node (lf 17114734831) (lf 1022435875017654328) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1335443) (lf 1007707) (lf 6124985643284297842702) (lf 1335443)) (node (lf 1297054836638023696) (lf 11543814188) (lf 7674737348549831868472) (lf 1297054836638023696)) (node (lf 864792845495992488) (lf 11543740460) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 103367511432038389123694614) (lf 131955757547606) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1155085) (lf 3473695) (lf 8191048004439824875540) (lf 1155085)) (node (lf 3825541157) (lf 113258623828046) (lf 3825541157) (lf 3825541157)) (node (lf 106115691372703) (lf 864791189650931766) (lf 106115691372703) (lf 106115691372703)) (node (lf 1712289) (lf 1022425976594284558) (lf 1712289) (lf 1712289))) (node (node (lf 10182981059645284720644) (lf 3342663) (lf 7674701301061115166742) (lf 10182981059645284720644)) (node (lf 16040468623) (lf 1144046255204073479) (lf 16040468623) (lf 16040468623)) (node (lf 55531042086981) (lf 9371972912422530613306) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 936836690067718176) (lf 909421) (lf 909421))) (node (node (lf 12684845205) (lf 3482023) (lf 7305793446681575456800) (lf 12684845205)) (node (lf 101716973740181) (lf 117658348077086) (lf 101716973740181) (lf 101716973740181)) (node (lf 1695823) (lf 139646433181772) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 1130525564877914172) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 319495) (lf 1148555359906676926) (lf 5903651735997144842254) (lf 319495)) (node (lf 1335331) (lf 864791188308672519) (lf 7674737355146901635140) (lf 1335331)) (node (lf 94905178124557991190806554) (lf 837768495059386420) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061472918) (lf 139646433460314) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 10671497359) (lf 3211559) (lf 7674638249566820237332) (lf 10671497359)) (node (lf 1400875) (lf 126450682986501) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 117659958689846) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 1022431474555158548) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 118209782145171) (lf 3424597) (lf 6936768489915630878746) (lf 118209782145171)) (node (lf 11216124835161333661712) (lf 94568603549726) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 98531217821735768159698950) (lf 927847082395025472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941675) (lf 1022435873675477028) (lf 1941675) (lf 1941675))) (node (node (lf 1302559) (lf 3506557) (lf 7010609514903689986084) (lf 1302559)) (node (lf 9002857885867424645268) (lf 139648580960286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609573945487) (lf 8486466157483194499150) (lf 122609573945487) (lf 122609573945487)) (node (lf 974947) (lf 1022439174492110918) (lf 974947) (lf 974947)))) (node (node (node (lf 598041) (lf 3178761) (lf 8191075022739054264334) (lf 598041)) (node (lf 99517413499043) (lf 1080966172666970119) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977645) (lf 927840487606960180) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825607806998102042) (lf 138001326563388) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 3288604689) (lf 3408183) (lf 6789095455934860443670) (lf 3288604689)) (node (lf 33538124898317) (lf 117656670666838) (lf 33538124898317) (lf 33538124898317)) (node (lf 4362575905) (lf 864793388674187322) (lf 4362575905) (lf 4362575905)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5972959257) (lf 3391835) (lf 8191291202118238208026) (lf 5972959257)) (node (lf 132503030833297) (lf 102265185058846) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973286983) (lf 1026926274868363328) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 846773493613166640) (lf 7315693645) (lf 7315693645))) (node (node (lf 52231030431771) (lf 819742002660163614) (lf 7305766428382346068006) (lf 52231030431771)) (node (lf 101717107859607) (lf 7896044227642150830124) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396576851988690042896) (lf 117653784674388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 5903624713299868942348) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7986798679) (lf 8191147079233580695564) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 10604306462) (lf 8560181059691454447664) (lf 122606218043535)) (node (lf 11511056563710617616408) (lf 1144008871808499756) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 48933972254741) (lf 17046683732) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1812045835) (lf 3277077) (lf 7305766415188206534670) (lf 1812045835)) (node (lf 127005875314855) (lf 1144019867394883648) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956087) (lf 9372026952319524274228) (lf 69823350956087) (lf 69823350956087)) (node (lf 122609976598687) (lf 1022398488803180558) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 10403094675) (lf 3490115) (lf 7231916392896497319958) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 15301640199) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4765294659) (lf 102262903570490) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960214593576) (lf 1044959918455324698) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10671579275) (lf 3211625) (lf 6936804522011184791584) (lf 10671579275)) (node (lf 31339638579221) (lf 8855364983772758523934) (lf 31339638579221) (lf 31339638579221)) (node (lf 5302231115) (lf 113258019799116) (lf 5302231115) (lf 5302231115)) (node (lf 16040911055) (lf 855787289937690684) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1089541) (lf 8389566525) (lf 8191020979543525720078) (lf 1089541)) (node (lf 1297071879269580816) (lf 1144008871808172037) (lf 8191210156016643063868) (lf 1297071879269580816)) (node (lf 864792845361676440) (lf 819754093328646196) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804250415303) (lf 1144031961553010774) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 81000834017446539126980612) (lf 3244321) (lf 6936696429023057936404) (lf 81000834017446539126980612)) (node (lf 7046897705) (lf 113258758094926) (lf 7046897705) (lf 7046897705)) (node (lf 140200686117023) (lf 9371810780636921724982) (lf 140200686117023) (lf 140200686117023)) (node (lf 843875) (lf 1044959917650018318) (lf 843875) (lf 843875))) (node (node (lf 1237015) (lf 3490125) (lf 8191291199919214952470) (lf 1237015)) (node (lf 16040386703) (lf 1015815) (lf 16040386703) (lf 16040386703)) (node (lf 109964384813188) (lf 9372026955618059157562) (lf 109964384813188) (lf 109964384813188)) (node (lf 909411) (lf 1022439171941974048) (lf 909411) (lf 909411))) (node (node (lf 1548443) (lf 3473779) (lf 8191246169420499304480) (lf 1548443)) (node (lf 103916265447589) (lf 10603937822) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232238784527) (lf 16107044940) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057660081) (lf 1022425979815510078) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1368199) (lf 8523751489) (lf 6789095451536813932558) (lf 1368199)) (node (lf 11476967587) (lf 1080963973643681799) (lf 8191291226307494019142) (lf 11476967587)) (node (lf 9224227824150620029098) (lf 864790090541957172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691760790363645214744) (lf 15301836900) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 113810124955787) (lf 3326247) (lf 7674674278363839266836) (lf 113810124955787)) (node (lf 3959775243) (lf 139646433132551) (lf 3959775243) (lf 3959775243)) (node (lf 4362592317) (lf 100063880364086) (lf 4362592317) (lf 4362592317)) (node (lf 134705812644005) (lf 1022401787874983958) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7896026202252887867526) (lf 3408215) (lf 7969786158045244817434) (lf 7896026202252887867526)) (node (lf 12953460909) (lf 7084360459103108497438) (lf 12953460909) (lf 12953460909)) (node (lf 118211393151171) (lf 963875879145603136) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 846767996055027750) (lf 1958059) (lf 1958059))) (node (node (lf 52229017165851) (lf 3408255) (lf 8191237164420267802660) (lf 52229017165851)) (node (lf 65425170178103) (lf 810742496027377708) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609439662223) (lf 1035941170838716494) (lf 122609439662223) (lf 122609439662223)) (node (lf 811059) (lf 1022439175163199568) (lf 811059) (lf 811059)))) (node (node (node (lf 1253511) (lf 3293449) (lf 7010510423617259749390) (lf 1253511)) (node (lf 125906229469349) (lf 102262903357447) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187765) (lf 1080962874132299828) (lf 106115557187765) (lf 106115557187765)) (node (lf 52232909938719) (lf 1022399588180606988) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 10805715087) (lf 3211577) (lf 7674539171474529533974) (lf 10805715087)) (node (lf 33538124849165) (lf 125353251864666) (lf 33538124849165) (lf 33538124849165)) (node (lf 4362477601) (lf 8855301948771138011194) (lf 4362477601) (lf 4362477601)) (node (lf 108203214782563297027211302) (lf 1022405086678351898) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12416393367) (lf 3539291) (lf 6493992592248802672672) (lf 12416393367)) (node (lf 1466419) (lf 7896071241543333707806) (lf 1466419) (lf 1466419)) (node (lf 7047028805) (lf 1144019866924826688) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 1022425978875985968) (lf 7315497005) (lf 7315497005))) (node (node (lf 52231030431759) (lf 864777994168942599) (lf 8191246172719034187814) (lf 52231030431759)) (node (lf 105015642742935) (lf 9371783753541599313964) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178595529) (lf 117656066375764) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 6493929530858903093260) (lf 1859763) (lf 1859763)))))) (node (node (node (node (node (lf 548869) (lf 8389566549) (lf 7010456379322219577356) (lf 548869)) (node (lf 88521357615247) (lf 963857190602063902) (lf 7010591507102250238000) (lf 88521357615247)) (node (lf 9076653869361651925142) (lf 105564659515436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16174948497) (lf 139646433181780) (lf 16174948497) (lf 16174948497))) (node (node (lf 1384581) (lf 3260685) (lf 8191147080333092323342) (lf 1384581)) (node (lf 8412526040113556504708) (lf 105558753935367) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685107373) (lf 963869284625989684) (lf 12685107373) (lf 12685107373)) (node (lf 52232641437727) (lf 1022413881831981068) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 14026940557) (lf 3359035) (lf 6936696430122569564182) (lf 14026940557)) (node (lf 103915728511141) (lf 131950455947354) (lf 103915728511141) (lf 103915728511141)) (node (lf 106115691389105) (lf 102260621803578) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394278) (lf 1022418280818081818) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12416458905) (lf 3375461) (lf 6789149504627947126816) (lf 12416458905)) (node (lf 12282405043) (lf 927828389892030494) (lf 12282405043) (lf 12282405043)) (node (lf 14027399367) (lf 9371972915721065496640) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 1130525564072607792) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1138823) (lf 17114783959) (lf 8191210129628363997196) (lf 1138823)) (node (lf 8191210140627843104918) (lf 1144001175226662919) (lf 7231970454783723536440) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 94566322225196) (lf 101717107974313) (lf 101717107974313)) (node (lf 52232775721031) (lf 1144031961552732246) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 11476770955) (lf 3227927) (lf 8191327224318187470862) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 117656804573260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 837769591349788726) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827025) (lf 1022408384407977998) (lf 1827025) (lf 1827025))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 8560081966206000955414) (lf 7748434236364146507923)) (node (lf 12819243179) (lf 1144040758115811430) (lf 12819243179) (lf 12819243179)) (node (lf 13624729795) (lf 1026922976333479994) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388457) (lf 846764697520144416) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 102815008776331) (lf 3359083) (lf 8191183119025716002848) (lf 102815008776331)) (node (lf 31339638464533) (lf 86867459080222) (lf 31339638464533) (lf 31339638464533)) (node (lf 13893197963) (lf 688204) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 1022425979681292348) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1155205) (lf 8523604031) (lf 6789077437138304417806) (lf 1155205)) (node (lf 12953329823) (lf 98961684070407) (lf 8191237178713918963774) (lf 12953329823)) (node (lf 33539064422427) (lf 837768491838160948) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 15435874394) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 774698310208405636) (lf 3457315) (lf 7010501419716539875348) (lf 774698310208405636)) (node (lf 11879653541) (lf 113258624155726) (lf 11879653541) (lf 11879653541)) (node (lf 17114325179) (lf 113261912113206) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 1022413882368851988) (lf 1859779) (lf 1859779))) (node (node (lf 84023517546408279848181766) (lf 3490127) (lf 6936696432321592819738) (lf 84023517546408279848181766)) (node (lf 1071961176731369614) (lf 17046757502) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 47834058006599) (lf 105558754033728) (lf 47834058006599) (lf 47834058006599)) (node (lf 811051) (lf 1022418281489170468) (lf 811051) (lf 811051))) (node (node (lf 1319053) (lf 3187075) (lf 8191102056431446442020) (lf 1319053)) (node (lf 134702591025301) (lf 9371972897029367824414) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644899552838074382) (lf 963883575726997582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919390896) (lf 1044959920871243838) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 335879) (lf 3227907) (lf 8191048001141289992206) (lf 335879)) (node (lf 55528894275619) (lf 864793387331960839) (lf 8560289163674697580624) (lf 55528894275619)) (node (lf 1548349) (lf 98961684267060) (lf 1548349) (lf 1548349)) (node (lf 119311374549144) (lf 15436054630) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 1140973581) (lf 3244337) (lf 8191201126827155750932) (lf 1140973581)) (node (lf 1532075) (lf 1035945570965700694) (lf 1532075) (lf 1532075)) (node (lf 4362592305) (lf 131953610063926) (lf 4362592305) (lf 4362592305)) (node (lf 8707908163813707907236) (lf 1022418280549646358) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 2214797335) (lf 3178841) (lf 7010609509406131847194) (lf 2214797335)) (node (lf 12953460881) (lf 6863008537417445982238) (lf 12953460881) (lf 12953460881)) (node (lf 8486430125394151096454) (lf 105561438453824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023323630321834) (lf 1022431475763118118) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 52229017165839) (lf 3309953) (lf 7674638259462424887334) (lf 52229017165839)) (node (lf 93696104730989123407757334) (lf 810742499248603180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8781650092566125297806) (lf 125358150811726) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007267) (lf 1044959923018727518) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 548871) (lf 7852433461) (lf 7010483400919983849484) (lf 548871)) (node (lf 105014166282383) (lf 86867458637831) (lf 7010609521500759752752) (lf 105014166282383)) (node (lf 1515577) (lf 11543347244) (lf 1515577) (lf 1515577)) (node (lf 6107603027) (lf 15435874388) (lf 6107603027) (lf 6107603027))) (node (node (lf 1646737) (lf 3244303) (lf 7305739393590442262542) (lf 1646737)) (node (lf 10846928731713944436742) (lf 105562176700480) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12685058221) (lf 125356405981236) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 1022421578413490188) (lf 14967038159) (lf 14967038159))) (node (node (lf 7674638256168252850316) (lf 3506491) (lf 8191075027137100775446) (lf 7674638256168252850316)) (node (lf 130304812916909) (lf 8322236423) (lf 130304812916909) (lf 130304812916909)) (node (lf 7121298999747529801888) (lf 1144016568389828666) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129454243941) (lf 1130507970409906202) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269787) (lf 3539301) (lf 6936768493214165762080) (lf 1269787)) (node (lf 12550856883) (lf 10603823134) (lf 12550856883) (lf 12550856883)) (node (lf 14564270277) (lf 131954281152576) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 1022421581366280248) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1204363) (lf 16577650871) (lf 5534689832924518449166) (lf 1204363)) (node (lf 1318945) (lf 963864887317676076) (lf 7674701319752812838968) (lf 1318945)) (node (lf 106115288703145) (lf 9371981911925203976236) (lf 106115288703145) (lf 106115288703145)) (node (lf 65427317907527) (lf 9371972927815693402198) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 11476885643) (lf 3162395) (lf 6789077440436839301140) (lf 11476885643)) (node (lf 3825541159) (lf 1089612) (lf 3825541159) (lf 3825541159)) (node (lf 106115691405471) (lf 102266795671606) (lf 106115691405471) (lf 106115691405471)) (node (lf 14966988961) (lf 1022420479036063758) (lf 14966988961) (lf 14966988961))) (node (node (lf 10182836929063844724740) (lf 3227975) (lf 8191201127926667378710) (lf 10182836929063844724740)) (node (lf 16040468647) (lf 16107044871) (lf 16040468647) (lf 16040468647)) (node (lf 1613893) (lf 8486529196882861523002) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 1130507970812559392) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12684894363) (lf 3506539) (lf 7231979448788838760480) (lf 12684894363)) (node (lf 93091568025196665124454420) (lf 1144001175227105310) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12249124497688531386380) (lf 14362001484) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454063665) (lf 1022435875286089788) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1105927) (lf 1148555360443678942) (lf 7674521152677973508110) (lf 1105927)) (node (lf 1319057) (lf 1144013270325116980) (lf 8560226103384309628990) (lf 1319057)) (node (lf 94905178124558541550665754) (lf 837768492777685044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191327264458147414166) (lf 131949717749850) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 81605370651179753903570950) (lf 3260709) (lf 6789194534027151147028) (lf 81605370651179753903570950)) (node (lf 15637815465) (lf 117653516222471) (lf 15637815465) (lf 15637815465)) (node (lf 140200551833759) (lf 12214501430) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139018789) (lf 1022421578950361108) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 118209782161559) (lf 3260753) (lf 8191075029336124031002) (lf 118209782161559)) (node (lf 62126769446957) (lf 6641602572536254922782) (lf 62126769446957) (lf 62126769446957)) (node (lf 98531217785703672605851654) (lf 105561438388288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1022424878559035428) (lf 1941731) (lf 1941731))) (node (node (lf 1548437) (lf 3416479) (lf 7010591500505180471332) (lf 1548437)) (node (lf 9002857885867424759956) (lf 1080950780309930014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131405666967751) (lf 1144027563506171982) (lf 131405666967751) (lf 131405666967751)) (node (lf 958547) (lf 1022439174357893188) (lf 958547) (lf 958547)))) (node (node (node (lf 335889) (lf 3514795) (lf 6936696425724523053070) (lf 335889)) (node (lf 88253503491431971867082756) (lf 963872583899070522) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504365) (lf 98964368621620) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696389844703002650) (lf 139654083887216) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 2214731789) (lf 3473717) (lf 8191327227616722354196) (lf 2214731789)) (node (lf 1417261) (lf 14362001413) (lf 1417261) (lf 1417261)) (node (lf 4362575929) (lf 1144014369366966326) (lf 4362575929) (lf 4362575929)) (node (lf 65428391796839) (lf 1022424877619511318) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 3825410069) (lf 3293529) (lf 7674701303260138422298) (lf 3825410069)) (node (lf 132503030833321) (lf 9371765731446508404766) (lf 132503030833321) (lf 132503030833321)) (node (lf 1646665) (lf 117660629778496) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 1130525563401519142) (lf 7584194637) (lf 7584194637))) (node (node (lf 52228882915351) (lf 774706006386376734) (lf 8560118003799113007142) (lf 52228882915351)) (node (lf 105015777091751) (lf 7084387488397454164012) (lf 105015777091751) (lf 105015777091751)) (node (lf 44535523156041) (lf 13825441870) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023651) (lf 6936615359831718608908) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 286739) (lf 8523800679) (lf 8191102043237306908684) (lf 286739)) (node (lf 105014032031887) (lf 1080950779503951879) (lf 8560172052492199690288) (lf 105014032031887)) (node (lf 35737953558553) (lf 963864884029325356) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134467) (lf 131949717749844) (lf 14430134467) (lf 14430134467))) (node (node (lf 7379454317793767374980) (lf 3178773) (lf 7969840194643703595022) (lf 7379454317793767374980)) (node (lf 10847144912192639614982) (lf 12885426183) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356244511) (lf 9371981916323250487348) (lf 35738356244511) (lf 35738356244511)) (node (lf 14966972575) (lf 1022435872064864268) (lf 14966972575) (lf 14966972575))) (node (node (lf 5570207763) (lf 3522881) (lf 8191102048734865047574) (lf 5570207763)) (node (lf 130304812884109) (lf 1035953267547095140) (lf 130304812884109) (lf 130304812884109)) (node (lf 869299194036617376) (lf 963872580610719802) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108807456308923179341512744) (lf 1022435873004388378) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10404224882845061103626) (lf 3457383) (lf 7969786161343779700768) (lf 10404224882845061103626)) (node (lf 12550824083) (lf 7896134291938117009438) (lf 12550824083) (lf 12550824083)) (node (lf 15638143177) (lf 1144019866925105216) (lf 15638143177) (lf 15638143177)) (node (lf 16175194319) (lf 1022439173552586808) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1597587) (lf 1007675) (lf 6936642382528994508814) (lf 1597587)) (node (lf 1297071879269629976) (lf 11543085063) (lf 8191246182614638837816) (lf 1297071879269629976)) (node (lf 864792845495992472) (lf 139649520484396) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441748167) (lf 1080981566635507798) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 42334217707533) (lf 3522847) (lf 6051252713483388846100) (lf 42334217707533)) (node (lf 7046766629) (lf 963883578881130574) (lf 7046766629) (lf 7046766629)) (node (lf 140200686117047) (lf 8412580088802280210486) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564335777) (lf 1022431474152505358) (lf 14564335777) (lf 14564335777))) (node (node (lf 12147925139) (lf 3375437) (lf 8191210135125922136086) (lf 12147925139)) (node (lf 11476983951) (lf 1144046255808168048) (lf 11476983951) (lf 11476983951)) (node (lf 97926090784102505085681668) (lf 126456320278586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893027) (lf 1022431475360464928) (lf 893027) (lf 893027))) (node (node (lf 1269909) (lf 3359091) (lf 7674728328156437577760) (lf 1269909)) (node (lf 103915996995749) (lf 963857189998084126) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232238784583) (lf 15301640268) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507191877809) (lf 1044938474623098940) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 581639) (lf 9408965512754617893054) (lf 6051225688587089690638) (lf 581639)) (node (lf 2617548835) (lf 927841587856785462) (lf 8191246189211708604484) (lf 2617548835)) (node (lf 105016045559987) (lf 9371783757939645825076) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798001593970114710) (lf 126459138850916) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 113810124972175) (lf 3227943) (lf 8191147083631627206676) (lf 113810124972175)) (node (lf 3020251171) (lf 1089620) (lf 3020251171) (lf 3020251171)) (node (lf 35738356260921) (lf 963870384137617462) (lf 35738356260921) (lf 35738356260921)) (node (lf 130307766132933) (lf 1022435872601735188) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 118209782210711) (lf 3473749) (lf 7231916395095520575514) (lf 118209782210711)) (node (lf 11216124835161333628944) (lf 774706005648179230) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 118211393167559) (lf 113262583201856) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958115) (lf 1022439172210409508) (lf 1958115) (lf 1958115))) (node (node (lf 18144022454295) (lf 3539325) (lf 7674692301558441803812) (lf 18144022454295)) (node (lf 1499191) (lf 1144001175227432990) (lf 1499191) (lf 1499191)) (node (lf 131405666967695) (lf 117661569302606) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 1130525565549002822) (lf 974931) (lf 974931)))) (node (node (node (lf 598057) (lf 3211529) (lf 8560009904213916385294) (lf 598057)) (node (lf 125906229436579) (lf 1080966174210916410) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311925) (lf 963869282075836468) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 138001460781118) (lf 1826911) (lf 1826911))) (node (node (lf 5436088337) (lf 3424567) (lf 6936669408524805292054) (lf 5436088337)) (node (lf 33538393350181) (lf 117656804884566) (lf 33538393350181) (lf 33538393350181)) (node (lf 35737953509409) (lf 7896071256936496496698) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214782563847118798918) (lf 1022439171270885398) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5973155865) (lf 3440987) (lf 8560226083593100328986) (lf 5973155865)) (node (lf 132504104607913) (lf 837756400431480862) (lf 132504104607913) (lf 132504104607913)) (node (lf 7047028807) (lf 1035933474257322048) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 1022420481317765168) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636696838159) (lf 837756396002066439) (lf 7674701309857208188966) (lf 34636696838159)) (node (lf 135802102669463) (lf 837764094731173932) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396716465226540187664) (lf 1026938369496236116) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056403) (lf 7231790286609372577804) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 1138821) (lf 7986798647) (lf 8560081960708442816524) (lf 1138821)) (node (lf 122608365592727) (lf 86870345089054) (lf 8191291214212866113584) (lf 122608365592727)) (node (lf 11511025036863824265240) (lf 117659287601196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12544308436063486623812) (lf 139646433460308) (lf 12544308436063486623812) (lf 12544308436063486623812))) (node (node (lf 2885787659) (lf 3293461) (lf 8191210130727875624974) (lf 2885787659)) (node (lf 12282290339) (lf 1144019866924613639) (lf 12282290339) (lf 12282290339)) (node (lf 69823350956063) (lf 12080611380) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699579551) (lf 1022399588314824718) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14161191059) (lf 3178821) (lf 7305703369191469744150) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 15301927012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 97322144410151951708749891) (lf 1144016568389894202) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 132506789404901) (lf 1022407286104293408) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12550660251) (lf 3228009) (lf 7010591498306157215776) (lf 12550660251)) (node (lf 33538661834773) (lf 113260301500446) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107537483) (lf 1144027563506122828) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 1022421581634715708) (lf 1958119) (lf 1958119)))) (node (node (node (lf 106501) (lf 14020088513050675347516) (lf 8559955861018387841038) (lf 106501)) (node (lf 12953329823) (lf 1144008872278605868) (lf 8191237177614407335996) (lf 12953329823)) (node (lf 1531963) (lf 819754094268170292) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1035953265466703962) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 9887797121270329483268) (lf 3277089) (lf 7010483405318030360596) (lf 9887797121270329483268)) (node (lf 11342766245) (lf 1080977169192976462) (lf 11342766245) (lf 11342766245)) (node (lf 12819325111) (lf 100061195894838) (lf 12819325111) (lf 12819325111)) (node (lf 811075) (lf 1022401787740766228) (lf 811075) (lf 811075))) (node (node (lf 47832447049751) (lf 3359055) (lf 8560226081394077073430) (lf 47832447049751)) (node (lf 16040583311) (lf 1106044) (lf 16040583311) (lf 16040583311)) (node (lf 1026930679425286276) (lf 12483264570) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007727) (lf 1130525562998865952) (lf 1007727) (lf 1007727))) (node (node (lf 10805747853) (lf 3506547) (lf 8191291205416773091360) (lf 10805747853)) (node (lf 103916265447573) (lf 86869740830750) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232104501263) (lf 1144046255204073548) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789224625) (lf 1022431477373730878) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1630343) (lf 8389533761) (lf 6936669404126758780942) (lf 1630343)) (node (lf 12013838499) (lf 1080963975187660854) (lf 8560226107782356140102) (lf 12013838499)) (node (lf 9224227824150620029082) (lf 8412580087702768582708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1549287205854838808) (lf 139653278580836) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 13892706443) (lf 3440941) (lf 7969822183543728963604) (lf 13892706443)) (node (lf 1417387) (lf 139647037456468) (lf 1417387) (lf 1417387)) (node (lf 35738356228145) (lf 1144014369366687798) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108474179749) (lf 1022405086409916438) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7896026205551489900678) (lf 3424599) (lf 8191147086930162090010) (lf 7896026205551489900678)) (node (lf 11879686289) (lf 810734799982854174) (lf 11879686289) (lf 11879686289)) (node (lf 127007486173379) (lf 105559156752448) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 1022420480646676518) (lf 1859787) (lf 1859787))) (node (node (lf 18144022421519) (lf 3441023) (lf 8191246171619522560036) (lf 18144022421519)) (node (lf 31339772698647) (lf 810742496564248620) (lf 31339772698647) (lf 31339772698647)) (node (lf 131405532684431) (lf 13825163342) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 1044959922079203408) (lf 679987) (lf 679987)))) (node (node (node (lf 1384583) (lf 3326217) (lf 7305658328797149446158) (lf 1384583)) (node (lf 125906229502117) (lf 1144016568389681157) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187757) (lf 12080283700) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364451407) (lf 1022401787203895308) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11879456911) (lf 3227961) (lf 8191048005539336503318) (lf 11879456911)) (node (lf 90673421238059478307651620) (lf 126450683035653) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 96716463925156082222497824) (lf 105565599039546) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 135805324288167) (lf 1130491477735243802) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14563877015) (lf 3162463) (lf 6789140497428692369440) (lf 14563877015)) (node (lf 3691421747) (lf 864777995914051614) (lf 3691421747) (lf 3691421747)) (node (lf 5973352521) (lf 8486529200181396406336) (lf 5973352521) (lf 5973352521)) (node (lf 16175177957) (lf 1022431476434206768) (lf 16175177957) (lf 16175177957))) (node (node (lf 86441664369572614550798358) (lf 86870478913566) (lf 8191291208715307974694) (lf 86441664369572614550798358)) (node (lf 135802505322647) (lf 864785691555921964) (lf 135802505322647) (lf 135802505322647)) (node (lf 16174948559) (lf 1144031961552699476) (lf 16174948559) (lf 16174948559)) (node (lf 1728691) (lf 7010438364923710062604) (lf 1728691) (lf 1728691)))))) (node (node (node (node (node (lf 90119) (lf 8389566517) (lf 8191048000041778364428) (lf 90119)) (node (lf 88521357582479) (lf 963857187447488519) (lf 7674674293757002055728) (lf 88521357582479)) (node (lf 9076626847213796245654) (lf 864785694777147436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080978823360086160) (lf 1080989262411497556) (lf 1080978823360086160) (lf 1080978823360086160))) (node (node (lf 1646725) (lf 3326221) (lf 8560081961807954444302) (lf 1646725)) (node (lf 8412526040113757855876) (lf 963875879145439239) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557138605) (lf 12080332852) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364418591) (lf 1022418279878557708) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 11879587985) (lf 3391803) (lf 7010483406417541988374) (lf 11879587985)) (node (lf 97318390243469) (lf 1089626) (lf 97318390243469) (lf 97318390243469)) (node (lf 106115557171377) (lf 1080966172667117626) (lf 106115557171377) (lf 106115557171377)) (node (lf 8781695141208057757862) (lf 846761398985261082) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14563942553) (lf 3424613) (lf 8191102054232423186464) (lf 14563942553)) (node (lf 12550840499) (lf 86867056361502) (lf 12550840499) (lf 12550840499)) (node (lf 14564270279) (lf 126456722931776) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1044959919931719728) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1204359) (lf 17114783927) (lf 8191246158425383026700) (lf 1204359)) (node (lf 8191210140627843104910) (lf 1144001175831429150) (lf 7674692312553558081592) (lf 8191210140627843104910)) (node (lf 101717107974297) (lf 1144008871808548908) (lf 101717107974297) (lf 101717107974297)) (node (lf 65427317923927) (lf 8486529212276024311894) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 13624254603) (lf 3277079) (lf 8560289127390813863950) (lf 13624254603)) (node (lf 1384489) (lf 8926216268) (lf 1384489) (lf 1384489)) (node (lf 11732417495893935570974) (lf 7600896327959819272246) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1826977) (lf 1022413881966198798) (lf 1826977) (lf 1826977))) (node (node (lf 1220629) (lf 3342661) (lf 6936804516513626652694) (lf 1220629)) (node (lf 11879669903) (lf 1144040757645852679) (lf 11879669903) (lf 11879669903)) (node (lf 14161600707) (lf 12482986042) (lf 14161600707) (lf 14161600707)) (node (lf 1080992019110461640) (lf 1022420480244023328) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 837756402512576650) (lf 3391851) (lf 8560118000500578123808) (lf 837756402512576650)) (node (lf 33538661720085) (lf 1080950779504394270) (lf 33538661720085) (lf 33538661720085)) (node (lf 113263322349706) (lf 139646433132620) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856913489) (lf 936852083230507068) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1220741) (lf 69826975227999) (lf 6936651389728249266190) (lf 1220741)) (node (lf 12953329817) (lf 98962086723591) (lf 8560172060188781084734) (lf 12953329817)) (node (lf 34638576115739) (lf 7600896326860307644468) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068439) (lf 126452159529050) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 1171471) (lf 3178789) (lf 7231862348601457147924) (lf 1171471)) (node (lf 12416524453) (lf 1144027563976278094) (lf 12416524453) (lf 12416524453)) (node (lf 140200551866527) (lf 9371873831031705026614) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859747) (lf 1022418280415428628) (lf 1859747) (lf 1859747))) (node (node (lf 118207768879251) (lf 3178833) (lf 7010483408616565243930) (lf 118207768879251)) (node (lf 1071961176731336846) (lf 139646903238780) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 56630687899719) (lf 105559156686912) (lf 56630687899719) (lf 56630687899719)) (node (lf 614443) (lf 846766896543399972) (lf 614443) (lf 614443))) (node (node (lf 1548449) (lf 3219847) (lf 6789194542823244169252) (lf 1548449)) (node (lf 103915996881045) (lf 126454441230366) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858300615) (lf 1080977167783460942) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367650955440) (lf 1022425980218163268) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 598023) (lf 3260675) (lf 8559982882616152113166) (lf 598023)) (node (lf 29140078370853) (lf 102263641702458) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026805) (lf 963869282075770932) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232909905947) (lf 139653412798566) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 2214731791) (lf 3260721) (lf 8191210134026410508308) (lf 2214731791)) (node (lf 1400971) (lf 1035945571099918422) (lf 1400971) (lf 1400971)) (node (lf 4362592289) (lf 9372026953419035902006) (lf 4362592289) (lf 4362592289)) (node (lf 9003056068993060733092) (lf 846759199962005526) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3825410071) (lf 3211609) (lf 8191201130125690634266) (lf 3825410071)) (node (lf 16174817457) (lf 7084369466302363254814) (lf 16174817457) (lf 16174817457)) (node (lf 8486466154191170060422) (lf 1144019866924777536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1022435873809694758) (lf 1941613) (lf 1941613))) (node (node (lf 52231030448159) (lf 125353251864583) (lf 8191147093527231856678) (lf 52231030448159)) (node (lf 93696104730988573316399126) (lf 9371756731943835041836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8781650092566125265038) (lf 1026933973060452430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007251) (lf 5460875833932270125068) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 155659) (lf 16443547829) (lf 7674566187574735667212) (lf 155659)) (node (lf 87421577519247) (lf 86870479028254) (lf 8191201142220318539824) (lf 87421577519247)) (node (lf 35737953558581) (lf 94566322110508) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107619411) (lf 126452159529044) (lf 6107619411) (lf 6107619411))) (node (node (lf 1384601) (lf 3260687) (lf 7674674275065304383502) (lf 1384601)) (node (lf 10847144904496058220550) (lf 1035933474257108999) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 864795044787683500) (lf 1026919679409291316) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 17114587351) (lf 1022424876948422668) (lf 17114587351) (lf 17114587351))) (node (node (lf 1204243) (lf 3522875) (lf 8560009908611962896406) (lf 1204243)) (node (lf 130304007577741) (lf 9060712538) (lf 130304007577741) (lf 130304007577741)) (node (lf 869299194305118384) (lf 7896134307331279798330) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731273498697) (lf 1022424877887946778) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 50031738740763) (lf 3359079) (lf 7010555469509138186272) (lf 50031738740763)) (node (lf 12282388643) (lf 86869740716062) (lf 12282388643) (lf 12282388643)) (node (lf 15638012101) (lf 1080969472007602240) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1022424879901212728) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1335435) (lf 1024123) (lf 5682263785514463297550) (lf 1335435)) (node (lf 35736342749201) (lf 94564040146951) (lf 8191210153817619808312) (lf 35736342749201)) (node (lf 106115288703129) (lf 131952938975276) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232641372183) (lf 126458199326806) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 13624369291) (lf 3277083) (lf 7010438369321756573716) (lf 13624369291)) (node (lf 7046766631) (lf 1105996) (lf 7046766631) (lf 7046766631)) (node (lf 140200686117051) (lf 837769594571014198) (lf 140200686117051) (lf 140200686117051)) (node (lf 1777873) (lf 1022421578547707918) (lf 1777873) (lf 1777873))) (node (node (lf 10182981044251920580612) (lf 3260743) (lf 7231979443291280621590) (lf 10182981044251920580612)) (node (lf 12819243151) (lf 131950456045680) (lf 12819243151) (lf 12819243151)) (node (lf 55530505150531) (lf 125356808634426) (lf 55530505150531) (lf 55530505150531)) (node (lf 1080992019110232232) (lf 1022424878290599968) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1319067) (lf 3539307) (lf 7674701306558673305632) (lf 1319067)) (node (lf 103916265447603) (lf 963857187716382750) (lf 103916265447603) (lf 103916265447603)) (node (lf 12249124496039062568972) (lf 737356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7583965233) (lf 999902478013808700) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 122887) (lf 1148555360443678910) (lf 8191029986742780477454) (lf 122887)) (node (lf 1581217) (lf 1144013269854748679) (lf 8191327250706466537534) (lf 1581217)) (node (lf 94905178124558541550600218) (lf 8412553066105004310580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061571222) (lf 1015898) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9961593089371192508422) (lf 3309861) (lf 6936768486617095995412) (lf 9961593089371192508422)) (node (lf 15637881001) (lf 117656804573268) (lf 15637881001) (lf 15637881001)) (node (lf 17114325151) (lf 100063880314934) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280644) (lf 1022424877485293588) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 100615985488019) (lf 3342673) (lf 8191093043734633545754) (lf 100615985488019)) (node (lf 11215908654132547092496) (lf 6862963501421172195358) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 98531217821732469624815622) (lf 1144019866924712000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 1022425978070679588) (lf 2056429) (lf 2056429))) (node (node (lf 1548429) (lf 3441021) (lf 7674674287159932289060) (lf 1548429)) (node (lf 9002839869819446395028) (lf 9372026940224896368670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912858267791) (lf 963883575995449422) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 1044959921273897028) (lf 958515) (lf 958515)))) (node (node (node (lf 598033) (lf 3547567) (lf 7010483402019495477262) (lf 598033)) (node (lf 88255274378863047984037892) (lf 102260621656071) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 1144013269854945332) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696389844702937114) (lf 1144046255204171888) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 3288473613) (lf 3522869) (lf 5903651740395191353366) (lf 3288473613)) (node (lf 26941055131661) (lf 14362386518) (lf 26941055131661) (lf 26941055131661)) (node (lf 35738221944865) (lf 864793388137316410) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029942616103) (lf 1022425977131155478) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5972893717) (lf 3342681) (lf 8191210137324945391642) (lf 5972893717)) (node (lf 106114751766673) (lf 7084387480700872769566) (lf 106114751766673) (lf 106114751766673)) (node (lf 4899528773) (lf 963875881695756352) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 1044959919260631078) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636696870927) (lf 810734797835190279) (lf 8191201136722760400934) (lf 34636696870927)) (node (lf 105015777091735) (lf 837764093791649836) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843434573) (lf 139651802185806) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 7674485122781442850828) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 548883) (lf 8523800663) (lf 7305703363693911605260) (lf 548883)) (node (lf 122606218076303) (lf 1080950781048127518) (lf 7674737344151785357360) (lf 122606218076303)) (node (lf 35737953542185) (lf 11543412780) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430134419) (lf 1144046255204073556) (lf 14430134419) (lf 14430134419))) (node (node (lf 1138699) (lf 3195157) (lf 8191201123528620867598) (lf 1138699)) (node (lf 12282306727) (lf 12886007872) (lf 12282306727) (lf 12282306727)) (node (lf 69823350956091) (lf 131953475846196) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587295) (lf 1022439170599796748) (lf 17114587295) (lf 17114587295))) (node (node (lf 1812127763) (lf 3547567) (lf 6789194535126662774806) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 1035953267681312868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 869298094524989600) (lf 1080966172667183162) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13282128667113555558440) (lf 1022439171539320858) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10404368998033136959498) (lf 3506535) (lf 8191147090228696973344) (lf 10404368998033136959498)) (node (lf 1482805) (lf 927828390697353246) (lf 1482805) (lf 1482805)) (node (lf 8560262142083443769540) (lf 1080977167783411788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974511) (lf 1130525564609478712) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1597603) (lf 2089211) (lf 7010429358823966933006) (lf 1597603)) (node (lf 1297071879269629968) (lf 11543830572) (lf 8191291218610912624696) (lf 1297071879269629968)) (node (lf 833265998702641304) (lf 1144008871808827436) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441748119) (lf 14362312790) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 9887652990688889487364) (lf 3178785) (lf 6493974571253223391252) (lf 9887652990688889487364)) (node (lf 3825606697) (lf 963883579015348302) (lf 3825606697) (lf 3825606697)) (node (lf 12953575583) (lf 105565330604086) (lf 12953575583) (lf 12953575583)) (node (lf 122060287901856) (lf 1022435872199081998) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 12147957909) (lf 3440973) (lf 8191237156723686408214) (lf 12147957909)) (node (lf 12819193999) (lf 1015813) (lf 12819193999) (lf 12819193999)) (node (lf 97926681079912863791333380) (lf 131953878499386) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 972865487086747680) (lf 893003) (lf 893003))) (node (node (lf 12684845197) (lf 3391859) (lf 8191237162221244547104) (lf 12684845197)) (node (lf 103915996995733) (lf 9371909846634584522782) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523106831) (lf 15435874380) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856721) (lf 1044959920737026108) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1171591) (lf 8523849841) (lf 6125012664882062114830) (lf 1171591)) (node (lf 87650737709102135901454371) (lf 963870384875814966) (lf 8560181070686570725444) (lf 87650737709102135901454371)) (node (lf 105016045559963) (lf 864790089602433076) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 9371981942711529554020) (lf 1777753) (lf 1777753))) (node (node (lf 13892722831) (lf 3260711) (lf 8560081965106489327636) (lf 13892722831)) (node (lf 3959791659) (lf 139646433132549) (lf 3959791659) (lf 3959791659)) (node (lf 35738356260913) (lf 9371909859828724056118) (lf 35738356260913) (lf 35738356260913)) (node (lf 130307766132901) (lf 1022439171136667668) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 6715326495144419672198) (lf 3490133) (lf 7305703371390492999706) (lf 6715326495144419672198)) (node (lf 91882494649641645356941328) (lf 9371720695450234617886) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 127007486189767) (lf 927847084676726848) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056431) (lf 1044959919126413348) (lf 2056431) (lf 2056431))) (node (node (lf 18144022454287) (lf 3359103) (lf 8191201135623248773156) (lf 18144022454287)) (node (lf 34638441930791) (lf 6862999537914772619308) (lf 34638441930791) (lf 34638441930791)) (node (lf 113813078204559) (lf 963883578277150798) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 1044959921408114758) (lf 974899) (lf 974899)))) (node (node (node (lf 79791760605869320014184452) (lf 3227913) (lf 8191093037137563779086) (lf 79791760605869320014184452)) (node (lf 99517413531813) (lf 12483338298) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311917) (lf 98962086985780) (lf 68723839311917) (lf 68723839311917)) (node (lf 52232909938767) (lf 1022395190134030348) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5436219409) (lf 3522871) (lf 7010456384819777716246) (lf 5436219409)) (node (lf 26941055082509) (lf 1144031962022789206) (lf 26941055082509) (lf 26941055082509)) (node (lf 4362543153) (lf 864793389076840506) (lf 4362543153) (lf 4362543153)) (node (lf 108203214782563847118798886) (lf 1130525562327777302) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10268893333) (lf 3473755) (lf 8191327230915257237530) (lf 10268893333)) (node (lf 132504104607889) (lf 9371783745845017919518) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436416069) (lf 12885639232) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 1022421580829409328) (lf 8389501005) (lf 8389501005))) (node (node (lf 52228882882575) (lf 837756401169678366) (lf 8191210143922015158310) (lf 52228882882575)) (node (lf 105015642841239) (lf 102266124582956) (lf 105015642841239) (lf 105015642841239)) (node (lf 12396716465226405969936) (lf 1080981565829988436) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056371) (lf 5682272791614206427148) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1204357) (lf 7986667575) (lf 6936804511016068513804) (lf 1204357)) (node (lf 122608365592719) (lf 86869740339207) (lf 8191327243009885143088) (lf 122608365592719)) (node (lf 11511056563710617518104) (lf 963864886579478572) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12544308436063486623764) (lf 1026938369496268886) (lf 12544308436063486623764) (lf 12544308436063486623764))) (node (node (lf 1812062219) (lf 3326229) (lf 8560145012202737745934) (lf 1812062219)) (node (lf 15503515811) (lf 1144019867529101376) (lf 15503515811) (lf 15503515811)) (node (lf 34638576148511) (lf 139650057355316) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699514015) (lf 1022401787338113038) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10403111059) (lf 3195205) (lf 7674638250666331865110) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 1144039658604183652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13356277955) (lf 117660227125306) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404873) (lf 1022408385615937568) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12550627475) (lf 3260777) (lf 7231952427191074488352) (lf 12550627475)) (node (lf 29140480991253) (lf 927828392979054622) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107553867) (lf 117653516222540) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 882808887701962812) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 172037) (lf 2089087) (lf 5682272792713718054926) (lf 172037)) (node (lf 1319071) (lf 1144008871808172039) (lf 8191246184813662093372) (lf 1319071)) (node (lf 34638710399019) (lf 100067638165556) (lf 34638710399019) (lf 34638710399019)) (node (lf 135804250415255) (lf 15301640282) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 9731940491) (lf 3293473) (lf 7969714097152671875092) (lf 9731940491)) (node (lf 11879653543) (lf 1080977167783411719) (lf 11879653543) (lf 11879653543)) (node (lf 105015911309471) (lf 12214435894) (lf 105015911309471) (lf 105015911309471)) (node (lf 811043) (lf 1022405086275698708) (lf 811043) (lf 811043))) (node (node (lf 84022336846697872777953286) (lf 3408207) (lf 8560289131788860375062) (lf 84022336846697872777953286)) (node (lf 855780697633505422) (lf 17046683653) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 125357547602052) (lf 139650460008506) (lf 125357547602052) (lf 125357547602052)) (node (lf 909387) (lf 1044959918857977888) (lf 909387) (lf 909387))) (node (node (lf 12684894357) (lf 3252619) (lf 8560226086891635212320) (lf 12684894357)) (node (lf 134702859493557) (lf 1144001175227154462) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644900102929465414) (lf 1015884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085498367919587536) (lf 1022435875420307518) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 57349) (lf 211114689265728) (lf 7010456380421731205134) (lf 57349)) (node (lf 12013854883) (lf 12214902838) (lf 8191327255104513048646) (lf 12013854883)) (node (lf 9224227824150619963546) (lf 105565196386356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1549287205720621080) (lf 1144039658134405220) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 13892837519) (lf 3457325) (lf 8191183112428646236180) (lf 13892837519)) (node (lf 12550774955) (lf 117656670388310) (lf 12550774955) (lf 12550774955)) (node (lf 35738356228129) (lf 8486529194683838267446) (lf 35738356228129) (lf 35738356228129)) (node (lf 134705543946405) (lf 1022408384944848918) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7896026205551422750854) (lf 3473751) (lf 8560081968405024210970) (lf 7896026205551422750854)) (node (lf 16174686381) (lf 98966650126366) (lf 16174686381) (lf 16174686381)) (node (lf 127008023044291) (lf 1026926274868314176) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 1022421580158320678) (lf 1859755) (lf 1859755))) (node (node (lf 34636831121431) (lf 3473791) (lf 8191327236412815376420) (lf 34636831121431)) (node (lf 34638307581975) (lf 7896017206044386557996) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125297862) (lf 113258019897422) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 1022439175700070488) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1646727) (lf 3178765) (lf 8191102044336818536462) (lf 1646727)) (node (lf 6641602578041397330052) (lf 1144016568860000314) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559227) (lf 98964368687156) (lf 12953559227) (lf 12953559227)) (node (lf 52232909873183) (lf 1022405085738827788) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 14026940559) (lf 3277113) (lf 8559982887014198624278) (lf 14026940559)) (node (lf 90673421238057828838834188) (lf 126452763508826) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 106115691421881) (lf 864793391358541882) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608413863) (lf 1022407285701640218) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805780629) (lf 3244383) (lf 6936714450018637217824) (lf 10805780629)) (node (lf 3959857203) (lf 105563719991326) (lf 3959857203) (lf 3959857203)) (node (lf 7047094345) (lf 8855464081656258527296) (lf 7047094345) (lf 7047094345)) (node (lf 16175177901) (lf 1022435874480783408) (lf 16175177901) (lf 16175177901))) (node (node (lf 86441664369572614550765582) (lf 927828393583034398) (lf 8191327237512327004198) (lf 86441664369572614550765582)) (node (lf 135801968320663) (lf 7600923344060025405484) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027448465) (lf 125351037190228) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056518695862450) (lf 8191029985643268849676) (lf 9224480056518695862450) (lf 9224480056518695862450)))))) (node (node (node (node (node (lf 155655) (lf 7852564565) (lf 6493974566855176880140) (lf 155655)) (node (lf 105014166282391) (lf 963857190736281630) (lf 8191183127821809025072) (lf 105014166282391)) (node (lf 9076653869361651826838) (lf 9371810775139363586092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 15301640276) (lf 1728595) (lf 1728595))) (node (node (lf 1253521) (lf 3162383) (lf 6936804512115580141582) (lf 1253521)) (node (lf 1368103) (lf 963875882433953856) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 98964368736308) (lf 12953559221) (lf 12953559221)) (node (lf 69825364353055) (lf 846753702403866636) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 14027071633) (lf 3440955) (lf 7231844335302459260950) (lf 14027071633)) (node (lf 130304007577765) (lf 1106010) (lf 130304007577765) (lf 130304007577765)) (node (lf 106115557171361) (lf 12482871354) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 1022420479841370138) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14564139161) (lf 3457381) (lf 8560036935707285307424) (lf 14564139161)) (node (lf 12148170915) (lf 963857187447865374) (lf 12148170915) (lf 12148170915)) (node (lf 15638012103) (lf 1035933475733815360) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 846777891659677752) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1335431) (lf 16577781975) (lf 8560226075896518934540) (lf 1335431)) (node (lf 8191210140627843072142) (lf 837764097616855084) (lf 8191201146618365050936) (lf 8191210140627843072142)) (node (lf 106115288719529) (lf 125355869110316) (lf 106115288719529) (lf 106115288719529)) (node (lf 52232775720983) (lf 125358687682646) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 10403045515) (lf 3293463) (lf 5903633724897170210836) (lf 10403045515)) (node (lf 2751782949) (lf 125351037075463) (lf 2751782949) (lf 2751782949)) (node (lf 106115691405495) (lf 7896044233139708969014) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967054545) (lf 1022418280012775438) (lf 14967054545) (lf 14967054545))) (node (node (lf 46732801122323) (lf 3162439) (lf 7010591492808599076886) (lf 46732801122323)) (node (lf 12819243175) (lf 1144040758250029158) (lf 12819243175) (lf 12819243175)) (node (lf 14161633475) (lf 102262903619642) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110461608) (lf 1130506871300915232) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10805797013) (lf 3441003) (lf 7010609512704666730528) (lf 10805797013)) (node (lf 93091568025198314593337380) (lf 10603888670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535388872717) (lf 1035945568885194828) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 1022431477239513148) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1351813) (lf 115457101795695841518534718) (lf 7010438366023221690382) (lf 1351813)) (node (lf 1319065) (lf 12080685108) (lf 8191246185913173721150) (lf 1319065)) (node (lf 32439015923739) (lf 837768492375031860) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 1144040757645852762) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 43432789811215) (lf 3195173) (lf 7674584206371291693076) (lf 43432789811215)) (node (lf 15637749925) (lf 1144027563506122759) (lf 15637749925) (lf 15637749925)) (node (lf 12819292319) (lf 963870381587464246) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 846758100450377748) (lf 1876069) (lf 1876069))) (node (node (lf 100615985504407) (lf 3211601) (lf 7231844337501482516506) (lf 100615985504407)) (node (lf 1071961176328683662) (lf 139646433460231) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 56630687948871) (lf 1080969471202000960) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 1022420480512458788) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12684796045) (lf 3375485) (lf 6936768495413189017636) (lf 12684796045)) (node (lf 6936804533563976614036) (lf 9371981904228622581790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912858300559) (lf 13825114190) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085497268139327664) (lf 1022431477776384068) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 204805) (lf 3326211) (lf 6493974567954688507918) (lf 204805)) (node (lf 55528894308389) (lf 927843786880041018) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026797) (lf 1080962874132234292) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232909840411) (lf 1144040757646032998) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 3288473615) (lf 3309873) (lf 8191246162823429537812) (lf 3288473615)) (node (lf 12550758563) (lf 1080981567239487574) (lf 12550758563) (lf 12550758563)) (node (lf 35738222010417) (lf 12214829110) (lf 35738222010417) (lf 35738222010417)) (node (lf 9003074083391570215076) (lf 1022420479572934678) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5972893719) (lf 3227993) (lf 7231979445490303877146) (lf 5972893719)) (node (lf 16174686353) (lf 8412535039611866890270) (lf 16174686353) (lf 16174686353)) (node (lf 8486466157489772093574) (lf 963875879414054976) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194661) (lf 999890383385903142) (lf 7584194661) (lf 7584194661))) (node (node (lf 17044242358287) (lf 131950321729543) (lf 8560081975002093977638) (lf 17044242358287)) (node (lf 105015777091763) (lf 100067101294636) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781650092016033906830) (lf 131955220676686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007219) (lf 5682236762817187397644) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 286731) (lf 16443539636) (lf 8191075021639542636556) (lf 286731)) (node (lf 105014032031895) (lf 1035914782559158279) (lf 8191210149419573297200) (lf 105014032031895)) (node (lf 31339772813353) (lf 1144008871808434220) (lf 31339772813353) (lf 31339772813353)) (node (lf 6107586627) (lf 1144040757645852756) (lf 6107586627) (lf 6107586627))) (node (node (lf 1646745) (lf 3293455) (lf 8191183109130111352846) (lf 1646745)) (node (lf 88859811120682653817520134) (lf 12885426181) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1022425976460066828) (lf 14967038111) (lf 14967038111))) (node (node (lf 1543675923) (lf 3309887) (lf 8191093041535610290198) (lf 1543675923)) (node (lf 103915460010125) (lf 139646903238746) (lf 103915460010125) (lf 103915460010125)) (node (lf 869299194305118368) (lf 8855364999165921312826) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129454243913) (lf 1022425977399590938) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 50031738707987) (lf 3408231) (lf 7231916398394055458848) (lf 50031738707987)) (node (lf 12282388627) (lf 1144001175227039774) (lf 12282388627) (lf 12282388627)) (node (lf 14564335817) (lf 12885917760) (lf 14564335817) (lf 14564335817)) (node (lf 16175194343) (lf 1022431476971077688) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1597579) (lf 1040507) (lf 5903624714399380570126) (lf 1597579)) (node (lf 10625612834976808763408) (lf 1026915279751708679) (lf 8191237175415384080440) (lf 10625612834976808763408)) (node (lf 7084382990303170461848) (lf 9372026947921477763116) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 103367511432038939215151126) (lf 1035945570361720918) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 8191029990041315360788) (lf 7453250302387237781643)) (node (lf 3288670245) (lf 139646903238732) (lf 3288670245) (lf 3288670245)) (node (lf 12953575607) (lf 9371783759039157452854) (lf 12953575607) (lf 12953575607)) (node (lf 1777825) (lf 1022424877082640398) (lf 1777825) (lf 1777825))) (node (node (lf 83418980840614172431630340) (lf 3293511) (lf 7305766419586253045782) (lf 83418980840614172431630340)) (node (lf 16040583345) (lf 1144046255673950320) (lf 16040583345) (lf 16040583345)) (node (lf 46734412161093) (lf 1026922977944174650) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992018976014504) (lf 1022425977802244128) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10403094669) (lf 3285391) (lf 8191210140623480274976) (lf 10403094669)) (node (lf 101716973740197) (lf 8412679154799943008286) (lf 101716973740197) (lf 101716973740197)) (node (lf 12249124497688531337228) (lf 8322236492) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074449) (lf 1022439173821022268) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 188423) (lf 1148555360443547838) (lf 8559964868217642598414) (lf 188423)) (node (lf 12953329817) (lf 1144013270459334708) (lf 8560289153779092930622) (lf 12953329817)) (node (lf 94905178115550791936065562) (lf 102266661453876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076770979996205891734) (lf 17046683738) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9961593097067841052678) (lf 3162407) (lf 7305703368091958116372) (lf 9961593097067841052678)) (node (lf 8560118009301034123428) (lf 8926216276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9371810785588751548574) (lf 1144014369366638646) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 107598678076773038304280612) (lf 1022425976996937748) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 118208171532435) (lf 3375445) (lf 8191102050933888303130) (lf 118208171532435)) (node (lf 11216124826914660876304) (lf 7084324430306089467934) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 98531217821735768226848774) (lf 7896134310629814681664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 1022431475628900388) (lf 1941707) (lf 1941707))) (node (node (lf 846764701211852940) (lf 3473789) (lf 8191183121224739258404) (lf 846764701211852940)) (node (lf 9002857884217955877012) (lf 10604216350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131406606508239) (lf 8412679181188222074958) (lf 131406606508239) (lf 131406606508239)) (node (lf 1007735) (lf 1022435875957178438) (lf 1007735) (lf 1007735)))) (node (node (node (lf 335897) (lf 3383707) (lf 7674566188674247294990) (lf 335897)) (node (lf 88255274414891845003001860) (lf 1026922978682372154) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570860077) (lf 113261777895476) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696388194831515674) (lf 17046683772) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 5435957261) (lf 3359031) (lf 6493947550754970746902) (lf 5435957261)) (node (lf 24741897609229) (lf 14362402902) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362575921) (lf 7600923351756606799930) (lf 4362575921) (lf 4362575921)) (node (lf 65427989127239) (lf 1022431474689376278) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 3825475609) (lf 3359067) (lf 8191246166121964421146) (lf 3825475609)) (node (lf 132504104607917) (lf 8855274911780210950174) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436416071) (lf 9371909865326282195008) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 1022418282294476848) (lf 8389501029) (lf 8389501029))) (node (node (lf 52228882915343) (lf 819741997224148999) (lf 8560136018197622521894) (lf 52228882915343)) (node (lf 135802505339063) (lf 837764094328520748) (lf 135802505339063) (lf 135802505339063)) (node (lf 44535523155985) (lf 1144027563506499662) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023603) (lf 8190993956846249820172) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 548899) (lf 8523800631) (lf 7674638245168773726220) (lf 548899)) (node (lf 105014031999119) (lf 10604290078) (lf 8191246178216592326704) (lf 105014031999119)) (node (lf 94298575369917379513745432) (lf 94566322176044) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 117661905731730) (lf 1015892) (lf 117661905731730) (lf 117661905731730))) (node (node (lf 1006739467) (lf 3227925) (lf 8560136005003482988558) (lf 1006739467)) (node (lf 15503532199) (lf 105561438289927) (lf 15503532199) (lf 15503532199)) (node (lf 35738356211743) (lf 1080962874937835572) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699579599) (lf 1044959917515800588) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10134659219) (lf 3359043) (lf 6936768487716607623190) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 15301910628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1597507) (lf 12482936890) (lf 1597507) (lf 1597507)) (node (lf 13282160193960348811304) (lf 1130525562596212762) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10671579283) (lf 3178857) (lf 8560081971703559094304) (lf 10671579283)) (node (lf 33538930286643) (lf 8486430102297896402974) (lf 33538930286643) (lf 33538930286643)) (node (lf 1663051) (lf 13825065036) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1044959920468590648) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 7158066364012550996100) (lf 2056379) (lf 7969660050658608447502) (lf 7158066364012550996100)) (node (lf 10625612834976808763408) (lf 94566321848327) (lf 8191327247407931654200) (lf 10625612834976808763408)) (node (lf 864792845495894168) (lf 6863008549512073887796) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 122610110881943) (lf 139652339056726) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 9887797105876965343236) (lf 3211553) (lf 6789122476433113088020) (lf 9887797105876965343236)) (node (lf 7046832169) (lf 113258623877198) (lf 7046832169) (lf 7046832169)) (node (lf 17114341567) (lf 864791192335286326) (lf 17114341567) (lf 17114341567)) (node (lf 827491) (lf 1022439170734014478) (lf 827491) (lf 827491))) (node (node (lf 810731505810817156) (lf 3457357) (lf 8191246163922941165590) (lf 810731505810817156)) (node (lf 12819161231) (lf 1089660) (lf 12819161231) (lf 12819161231)) (node (lf 97926681115941660810297348) (lf 1080966173472718906) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 1022435873407041568) (lf 892971) (lf 892971))) (node (node (lf 1269901) (lf 3424627) (lf 7674737335355692335136) (lf 1269901)) (node (lf 99517816152213) (lf 1026907583170691102) (lf 99517816152213) (lf 99517816152213)) (node (lf 61029271347279) (lf 1144040757645852748) (lf 61029271347279) (lf 61029271347279)) (node (lf 132507057856689) (lf 1022424880303865918) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1237127) (lf 8523849793) (lf 6493947546356924235790) (lf 1237127)) (node (lf 11208532131) (lf 1035927978913873974) (lf 8560226106682844512324) (lf 11208532131)) (node (lf 103916399648939) (lf 864790090139303988) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106603593) (lf 131956697071716) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 10671480971) (lf 3309863) (lf 7010591491709087449108) (lf 10671480971)) (node (lf 3959775267) (lf 139646903238740) (lf 3959775267) (lf 3959775267)) (node (lf 35738356260897) (lf 12214550582) (lf 35738356260897) (lf 35738356260897)) (node (lf 134705812644037) (lf 1044959918052671508) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7895918115861830975622) (lf 3539285) (lf 7674638252865355120666) (lf 7895918115861830975622)) (node (lf 11879686313) (lf 6862999530218191224862) (lf 11879686313) (lf 11879686313)) (node (lf 127008023060679) (lf 9371873836529263165504) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 1022418281623388198) (lf 1958091) (lf 1958091))) (node (node (lf 34636831121435) (lf 3383707) (lf 8191210142822503530532) (lf 34636831121435)) (node (lf 34638441930775) (lf 7084360466799689891884) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609439694991) (lf 9371909873022863589454) (lf 122609439694991) (lf 122609439694991)) (node (lf 811091) (lf 1022435876628267088) (lf 811091) (lf 811091)))) (node (node (node (lf 1187975) (lf 3260681) (lf 6936723447322287325198) (lf 1187975)) (node (lf 125905692598437) (lf 12483354682) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810925) (lf 1026919677798547508) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451415) (lf 1022398488668962828) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9731956877) (lf 3178809) (lf 7231817313704694988822) (lf 9731956877)) (node (lf 33538393350157) (lf 1144031961552699399) (lf 33538393350157) (lf 33538393350157)) (node (lf 4362543137) (lf 8412580091001303466042) (lf 4362543137) (lf 4362543137)) (node (lf 108202919607636519910162470) (lf 1044959918186889238) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 10805780631) (lf 3490139) (lf 8560289133987883630618) (lf 10805780631)) (node (lf 8855301943827363070096) (lf 7600923336363444011038) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5973286981) (lf 105561438502976) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 1022424879364341808) (lf 8389500973) (lf 8389500973))) (node (node (lf 52231030431767) (lf 864777998799732766) (lf 8191237165519779430438) (lf 52231030431767)) (node (lf 100617327796375) (lf 837764097012875308) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027448521) (lf 14362001492) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 5903633720499123699724) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1335429) (lf 13798732086115580952630) (lf 8191183108030599725068) (lf 1335429)) (node (lf 7010483411371519295630) (lf 86870479306782) (lf 8560289146082511536176) (lf 7010483411371519295630)) (node (lf 11511056563710483300376) (lf 9371909854331165917228) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12544308434414017740820) (lf 14362034262) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 9597722763) (lf 3162391) (lf 8191291195521168441358) (lf 9597722763)) (node (lf 127005875298467) (lf 113258623778892) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216705591) (lf 1144013269855338548) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144036915261587614) (lf 1022405085873045518) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 12013723795) (lf 3227973) (lf 7969786155846221561878) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 1080990361923141639) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624713411) (lf 963872583160873018) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404841) (lf 1022413883174158368) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12550627467) (lf 3309929) (lf 7674674284960909033504) (lf 12550627467)) (node (lf 33538930286629) (lf 9371873817837565493278) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107521035) (lf 125351037141068) (lf 6107521035) (lf 6107521035)) (node (lf 2089199) (lf 1022424880169648188) (lf 2089199) (lf 2089199)))) (node (node (node (lf 303109) (lf 8523735135) (lf 5903633721598635327502) (lf 303109)) (node (lf 10805829785) (lf 819754091852234759) (lf 8191327249606954909756) (lf 10805829785)) (node (lf 34638710399003) (lf 9371765743541136310324) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976631447) (lf 125352647884890) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 11610988683) (lf 3326241) (lf 8191075026037589147668) (lf 11610988683)) (node (lf 12416524455) (lf 13825515598) (lf 12416524455) (lf 12416524455)) (node (lf 140200551866551) (lf 1144014369366573110) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 1022407285298987028) (lf 1876195) (lf 1876195))) (node (node (lf 84023517438318590189256710) (lf 3440975) (lf 6493974574551758274586) (lf 84023517438318590189256710)) (node (lf 1071961176731369638) (lf 17046741118) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 125357748953220) (lf 1144016568390221882) (lf 125357748953220) (lf 125357748953220)) (node (lf 909355) (lf 1022408385884373028) (lf 909355) (lf 909355))) (node (node (lf 1319061) (lf 3309943) (lf 8191327234213792120864) (lf 1319061)) (node (lf 101716973625493) (lf 8486529181489698734110) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364581849158054887438) (lf 17046683724) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1085498367919587504) (lf 1022439173955239998) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 139271) (lf 3162371) (lf 7674539167076483022862) (lf 139271)) (node (lf 8338730055520019054755) (lf 12214919222) (lf 8560289158177139441734) (lf 8338730055520019054755)) (node (lf 9224218816401005428890) (lf 864790092823658548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384969) (lf 131956831289446) (lf 14564384969) (lf 14564384969))) (node (node (lf 7600770206283894702214) (lf 3178801) (lf 7010609506107596963860) (lf 7600770206283894702214)) (node (lf 11611234443) (lf 1026938371710943318) (lf 11611234443) (lf 11611234443)) (node (lf 4362592313) (lf 125356540198966) (lf 4362592313) (lf 4362592313)) (node (lf 9003074085041039229124) (lf 1022413882503069718) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1253401) (lf 3490135) (lf 6936804518712649908250) (lf 1253401)) (node (lf 12953460905) (lf 810734802667208734) (lf 12953460905) (lf 12953460905)) (node (lf 127008023109831) (lf 1080969471202066496) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056395) (lf 1022424878693253158) (lf 2056395) (lf 2056395))) (node (node (lf 52229017165847) (lf 3506559) (lf 6789194543922755797030) (lf 52229017165847)) (node (lf 93694038668630720082395158) (lf 810742496966901804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191291231262545068174) (lf 1144027563506221134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023669) (lf 1130525566756962392) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1187973) (lf 3195149) (lf 7305703364793423233038) (lf 1187973)) (node (lf 8412490009117514285188) (lf 1144016568389681159) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665325) (lf 1144013269855010868) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451359) (lf 1022407284762116108) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 10805715085) (lf 3309881) (lf 6493974572352735019030) (lf 10805715085)) (node (lf 97318390292645) (lf 126452897726554) (lf 97318390292645) (lf 97318390292645)) (node (lf 106115691421873) (lf 9371810782835944980538) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805189808295) (lf 1022408385213284378) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12416393365) (lf 3318163) (lf 8191093047033168429088) (lf 12416393365)) (node (lf 3557187619) (lf 864777998195752990) (lf 3557187619) (lf 3557187619)) (node (lf 7047159881) (lf 125357211287616) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 999895880944042032) (lf 15906676909) (lf 15906676909))) (node (node (lf 86441664369572064459407374) (lf 927828393717252126) (lf 8560289140584953397286) (lf 86441664369572064459407374)) (node (lf 7010591510958326464662) (lf 864785692092792876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178595473) (lf 737364) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 5903651734897633214476) (lf 2007157) (lf 2007157)))))))
set_option maxRecDepth 524288 in
private def p40069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x327462e92730d221a345ae8c8518de32040c6859b0f0e1834336896f12ea25cc4eb89b11382271c4d489b710761d1c22087dd10224a72938c84117c21df464a927125d14bb61ac833ea4e31d343a4885124e211a425b8c5c932726c44c9527190822f843a687491096209461e8381263232044088851091e1dfc645880110664a543068c84908320cc237884113ae271c9768c9d1346325416a876524e22d7442d8c5d269619cc348868d190a31bc640818d0c1a16743c3867112ea25dc4d889811352242c3a387d9089d4d2e3a68749096e21424d1c765134549c63b2874924e249ce42d8c5d0d2a49ca976c84113ae271c23788330eca2154938cc9513471dec6458801107521064208c84920720cc1c0849d0891210648182d508de20cc3a6874910822d740c6926d26c649c42478c9d187a2094426484192060b5423788330e9a1d244208c9d0d2a21449ae848f25da30f2420c2d510664d944d1876510aa210464a877b18d2322c2cd934aa6cb268c4b7890305aa11bc419876508921f6c3ec8c690b361d1c41f8668a6c7128493653618d6e260c49986d105f216ba9afd28f138d4d763a68749099649929adc83309224bb294dc833092606349ac844b0e8a4a6a9acc49324d924ee4eb893aa5e31ae4978535785420d029aac0fb01bd4d4e09d83e4a6a3151c379534f859210e29a6c58d01254d2e35b8746a69322d4455c9c311554d1e45d934590ee01d247dc9bd11f54cce23e932c934b26944e5893c91ff25fc47f530d8c1a18ba975cc9b25d64c3462e8c9b26664d0e41b84c310a14d0637e872aa67f051c049530d88fa326c99f8c952656327442b930ca67f326c41b885b18ba12a442a8c9d10a2213c3ac933d8fde116299dc7950f854ce64d48746a66f1e4442553358f2a0cfa999c857193927264018c7a90d321a44e4530f906e0b8c987533185c61d8a997c0dd0bc54cb60cd92f6a64f4c9c4ad532b906e0b8c261879f08b21fbc429532993ae25ba991c55f24d14c863c88850a63f04740ae52f7906e0e2c25e845a8ca30b8c98f92f71902194464e8673106e321433c8b5d098a214298fd2f71902194464e879d18de19d464252f7a5ee321298ec83710954bde97b8b5d0ca232744118673106e19f4637879d10954bf623a8be0a5ef194464e88230ce620dc262884e8fdb20ac0a984088ca34c8441b931f25ee4bf2325c6510fda192a97bca49148e0e441c9931d264a4bda98ed2f72642066c9918c8107260e4498f86731492291c98e8b5d265200dc2ac92c301ba089435985dea65320dc339931f08ba4c745ae80d9015e070411253279382276a992c5a30b4200da97bd2f718dd4c8e33b8c84a6434c745ae46f98d721be298fd31d09822d7298ec67f19094c6e36087990abe209c38353199046212a98bc4c310994c5616082bb0dc14c4e12784290a1d21be43789a30e8d4c06980847d26134c2462e531188fa3172986d30d18b94c069848c5d26024c3464a530f89521172986c24d09524c2e1b28510a4d725dc9359298a613215c64d486b90d625da983c9cb12e14a369468970a60b1c2c37a53038d861b1401b4937936224da980c85519354bfe41b92fd8336118297dc2e306854be6415815308054bde33d8c84a5eb1fec32952f393822642219c4330e8d4bc62a386f8a5df1d1c4ba89b113514bb61c08448a5d71e5464a88550f3e3272974c85519394b9e33485ab25cb25bc4eb8932a43f1eb43d3921ea5c725bc4eb89c6a5c31e6c15152df822e04da96ec4db082d4b6e20e807511fa21de4d78876a5b30e3c3fe812108054b5e28e8562a5ab011c15d825705010f461f6842e878f0f1c3f383d0a5a705a4088812b04664b4644a92cf938a22da966c0eb045d4b2e002800703254b261c28458a58f05544158156a58b0e0c2015269905249a22e5c5830b961812961c7ef0ff61922960c04502fe024a958c6fd0b0e4ac295fc25704fe09f440683caa36f095c13f51b3857a0aec18b51b1a36215bc2b691b2a36346dc2ba91b0a57b20dc16e8762a577061c2c992b8a563016495852b980b20afc04952b78f3e133a95ac2b509ce105a959c9c511c14ac615180350ac94abe02d8587012546f63d487ad23794ab6282830906ed4aae360883510421ff2954c1a703560f3a953c1bb03820f3a463c9c5118d4a8e02c92a2a54b0aec02c825705454a8e151801f0125249e4e18926a54320b43e5866d089625bc3e6886f253f271c41d47cb905a240c485886f10d6271c4bb866b0cda1f2c39a883aa53b1e7c25b884ca5371f6c3375299905e205c2518846a52f16440495295a52a20ec4e3886f120626cc22487430fb94a5639987370fba1124949c9b71382241a944c4ab25114a463d085e6a51f275c481528d90d22762945c15304514a2641b82dd08f6117293bc6b710121dcc93b528782a61932942c385079d4a0e4b7860b0a6221bc4a7861aa503088c19682208dbf1afc36f527f914626f4445491390561ff2436c86d122549f60c68450a4f704ec0fd527993b224164e58904a4ef09a4368527585ba1172219c9cb134910c6219808d086149ce41a84b910a149c61c0844ea4df20c43058668a4db20c40c6844c93ab275c4ea526b90d6277a934c6c10f360a8438352678a4615a2932c82510a51c9e043808d06ed1c9639280910e4d) (ReplayFast.packedGroup 6 0x239e4bf88e691af25fc46b48cd92fe23324d3c97f13c521864e28860923b271448e485f9386217a4bdc9c312f5233e4e188ce903f26fc40f47dd93761f7248cc9b90fb9245e4d987dc8e8f26b43a348c393561d1a460c9a70e8d146e48c851a90f7245c28d42559186095243cc8c104a901d643d807490e721e403a487190e601d2433c87100e90066433801890cb219400c486390c60062430c861003150462988771100e16b4058831d04c21b42982c9e1108d272e3c186b9260925c633f84a1031a112c3ed882f089a1d143ea873f108e27644e589710ce11126419844888a320cc228444b9066112a227c833089d20ee416883a908f20bc423466d906219b2338c8310ce119a641886688cd720c4335466f906219ba367c6b70d9d1b4635b86d0a7ef016c9fb53f980b64fe29fac05527e94e1e02b9386a76b20d49da535580aa4d529d9c6c1276549d641b9274a5d720dc975531785b64c5a990c83526414cde41a9336a6871e7c9a15319906a4c62963c057258d4b8602c92e0a62b1afc98a52df808a4b7a96bc05b25ad4c7e02b931ea59320dc96451b7857646da958c2c125614a7641a929c85470164151456580b615922b4c05b0ad1158e02d85628ac3016c2b0456780b6159a933c05b24cd213e41a884e909b20d44264851906a2142425c8351095214e41a8852a4cb20d4932427f808e09fa230c83708c1097e362825e8a531b0c29447078d821c1a0abc05702ad056602b815882bb015c0ae415b80ae056a06fc05501bd030e02180c2826f011409b415580ae0552370c6bf0dc11b9635f86e48e0b1b0438247038d821c0a380c6c10e0109f6023827c850b011c1424281808e0a02141c047050514e602485388a7b012429e453b809214ea29fc0490a7d116641b845888b720dc22d445d906e117222fc83708bd1b8e35f86e28dcf1afc37353fb80aa4fea9f9c82d27e54fbe41693eea7cf011c9f353c38efa4f0aa07c46f281b06343e5926ca81720d4a05485f90be0062a05c691109550260548762a80f159436185250ff950163fe812323c1500e3ae82e905ce1ff4a00c6130c2a00da8f0c75d23c14e5e0b69396a3c31d6c0579302a22f478490083db222d4ffe9ff919909ea462a9ffc4f709f248029fec5270b4a00ac30b46f58f121bd29fdc0fd0b8e4fd29fcc5c527ef148c2b153f58152037a190c323064210029f9c8311066349a9f8c77304d20bea9f7c831105e39429f6c05b0c954fae27a84f9234538be40988151c5d4a1e3479286a7d345fc85f83a323454f9e03d802705014f9684d92490b6a491a9f1c05700b210229f0c7930bfe1f0a9efc2430a254f761b7831ea53f20043b7882d253d289e23a8469144d23ae47588dd936223729edc8f313994f662ce926ea7af01140238ec91e8e0e8c7c453d58f2617ec2f253d39156064a9e8c7930bf61f0a9e7c4bf27694f3615c92da928326c44a053cb8c661ff29e4c2690ee61adc404847106f6103436793c7874e261e4c389b111d54f1616a846726b54f0e021804706ba0b6c18c48db930a270446d53c18eb21f0a949d2930fb94efe1348f46a77b0cb47db53bb854e3db29c7d38f00e94ee6192832d08c14ede03a938f01754ed63c8884ca7671e3c38153b18d364cda9d7c7930bf61ef24c8c79506ca1efa49fc991138224fa9d6c38b08014eae4d88986a7531a4c35a53a789463282066c04d019921d64de887500e94e964a68231122222fa4a4c5f3129201d29d1c48707954db603a936d04d54e864c289c113994e7e0bc8092a73b18ec35a537392c6227e4e1889e97d7060c9b949b5939626d43ee4bd798822fac2368bd6988311bc23b8c40a73708c49bdd37b11454e660788238a72f010430c865d025a4ace4b28895938a225243fc87f25660d529cacbe5272711b45fc465d8aee19729c8c075016a4e3e9bb8872a71b22e411c538b80aa01641a05389821e04fa9c3c17b02a94e161a9841d270723ec47152cfa59e21fa9c0cceb0922364a9bfc813103633aa479c9c111e526de4e089b70fb9259e4de8966a6fb22d4443c9c3110d4dee4de88b8a6a74dec9a98e20a6f719dc3408ddca6f34de467e849f196d4de624a84991959251e4a39377938a21fa9bac18526e704140495371820e024a9b7c0c10635313623984691899373e33b867b1b9d22f6473823912fe22f29b6c8c710e521de03a887712d1252643a89bd12914dae1b88092919326f4464536981fa024a9b3c60301254d960c38092a6c708ec9aec3650a2525de40a86770c1a19ac4bb89811216277c226873f108d4d4e33d8dd4a6970dd41b98092a67b0b54237844ca62f0d74988c79506854c06226890d0ce14bf62048401023a05e40ab52eb833649d62419274a5d320d43cf9316a4e720c41c0818d24fa19ac486c90d122a25e24d1c83510421e5c4264651903a4d4a220cc9b0882313c9808c9d0ea21d343a489a324e212b462e885b192a1df497e8650a4e34cf442649a38882313c2318651192a216c988496f92e618c44adc9c112b519466428441189e4c0464e92eb0d1a3204306869118de167441886511346271c4eb896f0cd126963c385ed0e8e26942de49439302250a220c441193526a6084809290832454486444190661d943a6874910822f843bf877d1916325463486b7100249c4339885510b6)) (q (ReplayFast.packedGroup 6 0x34dc24e8381031a30bc7368e130cda1d1439e89bd24f24a62709c381093a52ba64bcba51c9620c45e583e519c650947368e1328b6527c64b4ba5974a3922a61d3250ec550ee406943aa9530d6428a4ba5974a2f2264cc38129192e965d28ce32952205c416949d193152e6a01845e974b338ca54882d08fa527c5d2860b1c2152a66178e6aa8eb1e64a3a4e61901a1b7a6f4c7410cd1368640287772951326669a8e110c16525263cc75918cf11840dc8458985f0f94a124bcd813e00da5b7c81b1cbd0f967348e4907ca2dbc9f78ce31cd62f246fa8817297211f4a4f8ba5974a19a42cd8da128b6319a5d2cbcd06f62e925e6cc79100612a4a55837928812e9640294aa96df2dbc7244b9986b214425b7c68b07ca338c5b78bcb1cda37a471989d9260e4f647094b6f8d160f949f78ce3185e32645e68b9916de205c3c6849f108e276498393d9174932666ca8c991cc2343c6e283811006182ca55926e9cc338cc4ec930727b219b40c68d14993334e470a88030c163984a4a4c2f97921a2c1f286a519c611f46f3949d298638546dd949f27b21dd464c886b13a220ec23b8c2f298b0d642548510a98738cc4ec930727b23842a4fc4a9293d53060798238a97b1dd46dd4e61902e39aa719c78d25310f96671868d0d2252f45e58e4b1c6637a409d881d0c1a1674334897311e6256c31885410a8e398441089a30f2e1c1c24784ad050e34dc1c083e4a97b52f472454bf8eea20eaa5ecbc91bea20b467194bb296e52e6a4e94b8a97711f425689c0a973525469a54b7903a38c2a5ac775286d52ce09d85470c6152c60ba8154a95f25e4435884113be26f439f9298a4d706344f1866b0e7e49aaa2dc60b102e0dec40594ab28b619a2a56c27b0dc1516e39e874128b64a62a55c81712e621ac4db89df0e724a62a54c4771075529e35c881b136d52961c2845aa9471d943b154a18cda19ac2cd860d1b5136562ce859b1b29527e171947292070b542378902a92b06341c09494a93b200c708549b922e271a9a3d347045d526643a888aa92f0e04328530d82764c32a4ac9e30cd61d0ca2c54938ec20c6a6fac60d0c1637d2a48c13b103a4c32a47c381089552363e5844aa91705ec0ad49c18f3e0b8c4e05489830610daa43d38306a952161c283caa897120ca25548382ee0552a40c89510e151fe13d877f0dcd51f6304861aa8f70b7422c547985c6117aa3bc2dd259151d62af85dca8e711e496454718a4214e2a37c8210f2e212aa36c4a928814c9e40589b68c5f4c9c317546b88fa4c3aa34c25b04f9519e28e8560a8cb14c430d85a928c724dc4a95461849a1ad2a2fc533122201d2a2ec86912b1516e4da89d8a8b321ac3ee54578a6250f2a2ac64d28a70474a28c17902a9513e2fe86b4a89b0b34394544b85ba117aa24c2cd0e592656240845e92bf0b2421749438b3a18344c78995260e250c4af86710b86079c318544790e6235c1455445a60e49baa21c95b12e551061718458a87f50dc33653398ee24ce2a1ed3b1252950ee13d83c8a87327649839294a86f4b8c41d54358eee20eaa19c2e3286311f422c542f90c22222a16c0a726a950ae05380dea8530d8c1af8092a84f1e7c98c5425896e508e3cf8850a8431b34a0fc61b283b25544c4540f8b3a503c937541b928225d2a0cc79d2631505e1658092a82b1834a09c59b0cd1502e3ce940aa81f25d44a085c0a7bb0b0c14253cf85961ca29dcc59d0cd14ede1b6836901254ec630d938992a225ca9b0c03302a94d4643988e706a94cf632586490c2a055299cc5310d994c063b7883aa5fb0b2c39652e78f3a212a2efc7570bbd4b7628e8564a57f1a8442552ad90be219a94ac59b24dd4a1e01d93b6a4fb20cc98052738ee64d824d2c599134949c641892e6988320b494a4beb85aa503a4f1c49d24e5275e9f192fc92ef20cc4bb49c5808e4afa4e1c81926a1270641a9270937f0ad496e49bd906649f237ac6b90de926ee4159286937311d462049b3906a4f3a4d8c837277126be0279388935b20d49d849ab8efa4f724d0c2c917d52676419933c87a305e41e8499b82024ab237bc6b90ded1136419844c8d9b1adc366412b807a04aa379c6b90de509b601f826c84df00fc137426b807e09aa29ac0410a6914ce02085328a6f010429b40b9807602e205ac03b016902de01d80b6817700ec05d4141809e050209fc04f027d050e0278142827b013c09e412f807a04ba064c04d0191032e02680ca819f0134067428d80a20a32147c051051d0a2e028828a852701441494131807a04c2148c051052104b601e812c8a97014c2a5454d80a615322a4c0530a91154602985508a9f014c2a7491793ae245a43dc9d710f521e64eb8878931b275c4c648ef93ae23ba432c9af10c924864d7892091ab26bc46a48cb935e232a441c9af110526064d7899c91cb26bc472488d935e22324a5c9af129524b64d7892c90c726f4431492b937a266a48fc9bd123d234e4de88d2914726f44514897937a225a48ac9bd125523d648a88f491db245447648b3922a22ca28dc9810a35257e4c0895e92ab26044aa4939930224e24c2c9b1267109564d8825491d32704474495193822542492c9c113092446488892492ff24444d0496d922225b24a6c911129924c64888930903f25fc40f499f92fe267a487c97f121d) (q (ReplayFast.packedGroup 6 0x2034a5653418b0e4d02b00c87311fe26faaffc92d12d157f63bf86deabf705ec31d8158abf305ec31d85850cc54d06160934096331b2c58c55f78a3a14eaafac92112d157ce32086470ff957c645b8895025557be15f82a2abdb05d496f55eb84ae09f2af4c39105ce1162af3c6e7058e1b7a810d02123aa0bd490655e58f721ecc3b155e380ae015411455e18a6256eaaefc0310501535e3e2826129ad52d6a5a94148f8f4d2c3e2c7c70e921f124e1c6b9138557760bb8156abb74b8c33755d98f4e16f2aebc37b103a245aaeac17902b5574e2af88270c914e3643a938caba31dfc18d55cf901a09ecae6c4850791572e34c81530c955726076834d016a4ddc47055c7904e1c02ae2c38b08b1570e38d878f0f7908fe11f95c18cc21ad298cc7912631513e4c2891884830904a2755bfa8e214e428e8648ab7b4eac4ba55bb8d9a16a4adcc939131156de1638284ab6b163429f54dd831a5372ad9c3830ff956c616a8448ab5f128c93d55ad84f61dfc18b42df871204cc1e54271863e0c6c13882df006d52b63bf94acab570e8c13555a982b2569e090811f0ff956962a4889192622242ad1c2e1053a56863cd833eab3f00c4102817705360552acec17b0c76055a9d2c0f3274a17c2acdc39105ce117aaccc12b082e565e47f889aab2b1bc4146559382f20afc1f88434ab231bc4146854f12622362ac7c8cf0515563601d80ef10cd54eea9d8870ab171ed43d78762ab1313c411c5587877e04daac2c5930e56560c37355578b1a555aac1c72d2b031dec395557f8d5a1f0aabec80d0dcd55ee49888a88bcb04941d18619079a31da2efc5df0bc955e6029804f226d55de3cb8852869f21cc473834eaaeb555446255738a6655c64888884aadf02440478436aadb04f4009828aaad71e7c1968850aacb559409655698b0e159aab3c79f099a2142ab2c9111139558e2b98874aac3209442752f59056054c97a87ecaabf20a43cd82a10e0555763a78761062d101e02c8175022e024c14a815487ff101c3f783feaab705b4087862902812ac6558867b159d55664c98918aaaf1b4c29d5555919e0a32a90c0f72a41554e36d853aaaa3043c096554f8db20a02aa6c5cd0acd552e095800d016955261f983e90ff9551e27a841eaa8b220405a5543822204b2aa0c5c90c861582a9fc9af2a7b2284a9dc895025954e61379537851e54d646788c4aa67233444d553187b6094c14754f3825653cc09f40cd812e0332a97c09f01ee037aa96c7f90fd61012a95c2c3050154a6162827eaa4f0dec20683a6a69b01249a655258db614fa628c83713723144a91cc5f180a11ac67e4c51906e548c5f1cc5108ce2f8aa91c83717ef11c42328bf6aa43027c061551f81ba133aa8ec807101231eaa82cc0308de33eaa81d5032a09546e30686091c015466679847517e1545e08a813caa2b05fc1dd8438aa27027406550c5807a010401f90c4aa230aa4148550f82fe0f3aa86c3d3086d542e7e78f650de23f8238cc873133e1c62a84c3ed02f210daa83d503186254162348bf4aa0711d42338d3aaa0332744058e18a9ff500432654fd8fde1fec32654fb824600da96ec58125b953e6129826a97af0c1413f4bd59dae0e947aa49b997ae26e4234847317a9536e1c594daa9ef05dc0ad54f5825653ce44a88a087cb0f9472454f183ce41b2a77c8e907514d6624b9358a9db0deca534c978986325aa75c2e31c9553a640194bea9cf130c17192e90fde1182a72c38b094e116aa71c4ad08fa538aa1ac8032869538e22d845d0fde1d6442654e18ee2516aa6fc883113153761be84650895536e25d82e308c153562cd85aca6b304ec40e94a09383130c4e04c67871612ec6334c2f854210221f2c3e51cd11f7641092e887cb0f943ee8c2f12f221ac42089d129aa215c69c93590f9a52760c6949ca6b311a4a699358a9ab1f741f294d52999536607785f5128e02e2a6acc991a691f761f287dd10ae39aaa5ec11d02ad1f7625f83e503a2215c3ee54a1881a0dec1f04c6785c6319a64cc497031a3262a4ec46909265232a4ac75908c132662348c9887cb0f946c54df58716129c22c4d0f8f32209c2af8700974b09a440486ce87cb0f945d28c2e9a0b1d142284c2f9a1e1a2c6fa866b0cd206342cd8d04974b07445d284a7071630bc345847d08b6062ca504c2f88fa116c0c58c2ea8f71f544235433894e108423c850e87cb07445d283e50d4a50cc734886b13a225e4420949d1a6a51ec41d8971297951ee69a846308da12bc2878421192950ce0e88ba51b1b0e2c25394329ad311eca3d43e5a99a0f946c694cd07ca535467c88310d1a35a46af8df5103a200ca4a54d78e121b3aa6ad4cd07ca0f4c41e81d10fba36321f2c3d303a20f92a69c7371075534616d831aa99f0b6c1a154cd99c6532e41284c929931e7c42654c781d602ea68ac18d089d343e617818d1a2a4f646874c7984d20e9a25fc4bf0716209463c884ca95f182c335531d8f3e4c723eec7dd1cd5516e29886d09b5309ec1e74d9589020e14a3c47dd974a338c34686911bea3654334886b1b161f7426182e31c9632523eec9d1105a0dec239880510761ccc3ba8da90fb9392e24092c89b8b1204a524da9903a36a264bc2e325d227043f781b908c130be335866d0c1616746e24ba599c62e945e58e4b192e) (ReplayFast.packedGroup 6 0x14d2a04c2e506725022bb3c6fd0ac55d9607e85d1042a50aabb1c74f0bc55d862c69524aebf1b6c140575d8efa1f02299c041123e21d40058532aeb71d643b085e6a59f4b3c11c575989f208e2babc1d52d2d5d5611c88bb11ca0d32ba9c7490eb20c5aba8c8e511755d3e08180c2a52f0b2c94b40ad815a02ac3b1557584a655d4b52574d870e00daba5c2cb0e5d5b96b7282308a3b1474b4c57498eea166c2d4537182ee4dc2afad5f50a655d1e41193b48de71d1439f8941132616f43d386f2ae8b1e7c266884cae870e1c1c49324ae83512c95e95cd833e06749814ddf8b3216a26ebc3832b992ed636186c10fee1fac3248b9f8b06158a3e7c7cf176a2e7c33a8bbc8f9f1f3c6eb867d1c451f3e34186791bbd0d16072888b019d0cf61a2875906791d1e3e887cf0e8d5cfe35c878310dd14361ac850cae7b278494c4d698716129c6b4573b87165102b9cc0f928555cde1b29310aa7b043ca9e57358aea14642d983eeaaa30584aa857338c86055ab98c17907da0552b97d34512d2196ab96c5392df6147c2ee572ba6ee5bda370c77b0dc1564606f85b12b215ca62b096d90ac95c9e04b80e3016d5bd62d996f4ae4b094c1455723808215d49a25721804a00740c0858f012558feb1f80b6ae3f1614049571d83da5b3ab12c2192c495c6e2c185cd0ac15c664988074ae2f4d14b8ac8bb04615b06a9793fb2d815c4e0e88230ae230264b7c538f813203bc9c796f8ae1f22d4118570d8b221dfc3da872e863f0b6c18b4315862a1d4418f570baaf61532b84c8290e55248630c85192ab6248429b57078db61caa37dc6fb054557d6afa8658ae0b061c21a57038dfa0a8aaf8d5f104614dee9bd8236ae03061cb7fc5930cc55bf609592d1045d5bee28e85810a715be607785a7016d5bde04c80b68d2f208c34b96beadeb15bc2a456f382c6074c9cd813eacef0b34049553d82c254f4b3b56f1857e10bab77c20129795bb604b80e301955baead3815687f7061c21b43f587ea0fec3fe56e98b0a15821f7c62d0a910f9e1f783e70ff95b9e16392aeadcb591445a4a25944a288404956e38f3a2142ab1c0532ac55b5600e802501250f0600d802301250ebe1e083af0ff9565e10896d4aa974ddcaa552b582d60e8495a959702615b8628f853aadbf26d44c786f8adbb0ebc14056db859a1caa1e1c13707620f0c3fe56d98f321c0aaa1c1692a855b5e05180a50ec55b5631b96c4ada700f411c88b71172225443a800702595b462dc81e30195554e2c69552abd70aecaf556cf8b6a032ab66c1e701915b2e0448091018600bc29c56c983ce544aa9dc03d2a755b1e28c86f10a9502e604b85a70171588e3be9622ad8b05eca5e56c38b8e5b062e98762ad7f1e7442956bd8f421772a0cc69728315aee290853cad731dec9d756b78baa176c3b14331864a0cc43b156b58c5204fab59c103014a030ab58c111074604aab3ac2ab2ce95abe2c386fd27ed5ab636c92d4ad57058c08a81d3273604f2959c12d25661962b54c63f0242055ab53c11d270d5a96153825304dd5a8e16682c50dc15a862ec942aaa7f058408781eb2a7d000e496934500061522b4fc23125a204b2b4ec5810bb2519a94bc109252d5a6e020857726895a662c48538ad2f027406452db89d24b6ab4ad68f09ba3e6ab49c6291ded5a46b488f7309e63e2220cc16f08315a4627484ed1edd5a3e27484d71f155a360539302ad172f547da56898a623f32b3fc75d2cfd5a1e02b80592a595a1606b80aead0712745c04ec5acc63d0c7c483a51d895a060728eb2acff0c74a95831aacfb3af40b68f36acf7249c2a540bb8b4e03bc05d567982c259de087813caceb0f5420b564b8d82592c2988db92ce71c2c6da56718d7e322ab37c12326055986b2e8fcd0aea3f6a9ddd66127763d52a7cc3a529f13b4e0b881691da559b644c812caccb1d743fc86bf0d8a1f8c18d83172c0e5992b35c0eb2cd3026405a552b8d7e1b14a95566781ea039c759566587960a02b23d6471921598eb318ec9073e3afab31c3a107463d1aa87c4312a1e10dab30c2b3055a3cfab2fc041007e3d2ab2ec57d0af23f1a9b6c25326d9596e07580f31d21596643a88711102552e44a954aacaf00f40208eccacab0efcb09565380a20134751434f8f560d3ab28c7bb2899590607580992c81593e088939690ef21dc32e564d811e024421c4ecb9d9618647db564b8d7e1b047088e0b9c0e1c2c7055373827e4dcc32c56498e163612b23c70b1929316e62b8c5b0a623152b22c8870191590e075809903a6590605a963fa59e08c2b1ec56f10e158ee35f86c1059a1cac0478438ac271afc36296129f1f3e3c7c685a71d0958e62e68562ac6f1b2c796563582c604fa490c921114958ce0c38438ac63014c0278eecac5f1fac3fb86c10d86193c32685c90ac558b62c9872a81a7034c2f1562b8e8a19bab14c6bf0d8a0b1c14054218ee214c4a1056279e5a186479b56258ba254bab11c3710f85588635f86c30a75587e4cf8872ac3b162429d5607808a581ab0dc70b2c333d5476b83a31f2d585e7ed87ad1f09585696a833eac270b1414056119e423c6c1d18ebcac1f583c79084f51e3d583e27b84f91edd58367e88fdd0c523bcab05c35d0f7d582629885471f89581e08c80a1260558164bc88410895580e2a38fd4a95b)))) (q (q (ReplayFast.packedGroup 6 0x130c96458758336116ac39c79f099b133442954578c16515ac38c6b90f1616744c2586f844a57b4c11d521039d55f613d957d304636a2a01c82b280561b602d94012be6048ac35c179269d37160cd8dc4b0a70e044019852b0d31e643805867900620b4c0ec609303961963a187d90891614e3049852b0c7217c43e58618f56493a4cac3851329617e2988ddeb0bb15dcb97585b89821172c2cc3852f6d615e26095e6b07714c4c1d58558cea4f62c29c81d18816146947932908d24a6ac27c05900b61c1ac26c28b11aa229298ec8230d1a4c72c25c67d27b161262cd85aa8be3251c2f85847afd2076494a58458196610e9be8230ac7f0264075963ea9eb53d409e55f1822205a4af85841807a010430f583f8d1225ec4a257f9831a5fe2c0ec6b930395046a088e5ab07b17b46ef541da83a1b42c1dc61f29aa049405881ceb073131c61758378d264cba0c4c147031160d6068810ab0671244a47533f844a088c068933eab7356e4a6a5831884a04d40a58188b05f1ae43c58984b05b27141e356a38f1621ba060c48b101a51fca56827b1b5250ecb51858d062a0304960582b8d1e054c1115829871e00da226c66f0e8a1132c13c2a10801609641482a10809608e29581250c3d5e06bc097e8b043241c3378741136d607ec0b97e8b03b20644db581b8f2e20843815817906625cc4bc89b710821d0c228527d831a49f24a1c5471286270ac05c16d2e5d4436419818d0b36602a839d1c120e607d488657e38d7e1dfca3f97e3302d60660238043062949963cf84c924c95e1e305818d0b365e1c93658158a426052c0bd47f295a60562c68538b02700cc0d2581196e6119c5a94da9901a36a2c07c8272765603608080c2b0174bbcbf45809a32a44fc0f590feb00f1de44c25805a0d6440c0fa91a8b0070474b98451f8a3e1692c00c4e92f135e2489581e320895e260ef81db2129410e82191a3220207d48345043af1244a40f19042afff45048d181eb22015ff685390bf03ea40babfdd00f1fd207d47fb547788fe51dabfcc60b0cfa167433857f78cfa4a52bfac1e320815fce0448087086d5fc664d840d19cd5fbe171845ca2a348340ec9150afcb201c29897e52fd3182cbf457ed92ea5fae9d5893728215fa62cd866eafcf245c4c157e5ab7a1b42bf1c51f0ec55f8628f853cafbf0b2421b573b89765ceabeec51f0a715f6e26092c8afb301d44a685f0afaf32742068ce8afab060409b57d380b6157401b57d1a5de19babe7c70b1ccd5f360bd8156ab430a84ad04c2f905230babe5c60b0cdd5f2602b8055044d5f1e08483768a4f149c30b57c59c9e37b433a8e36af870cfc9aa8346a62b4c5415157c1a5864e1c32957bf805e037abdec5a10a715eee331817b030e0ffaaf3c69301ba0892373c6e72bce09f2bdcc9930df112f61c584bd08c14cbe3d0932eaf6f0b8c2608460af6b0dbcbd9c77d0f855ec642a8e10af5f333c24e8baaaf5b215c70c57ab85425e5c2048401006605e40ab52c985c64b22bd4c11702ad5e9e1c0818d0c1a4a4ca4754278d1a509abd2c79506ba1df43df83170e120984367c76f10021b3aa87d50f07915e8e0cd97a1870a512abcfc77d05ba0c5abcec8011c2d5e6e3ca82db06ba1df419f92d5062d5e6616d877d0ec55e5e934955f2f2b161c2b0543f8b3650fa9b3c60126cd5e4e12184b50a2156c61be846b2b615b7e35c96deada705a4b6954b9906e52e2afac5772be90d160f08344aa4b163ca9243c382fe0f0ab32c74b2cc9000e0298002ad3f05a4b4f559982d656624a1c67d128552ae41794aaa80720dca01540780b6501a4d2c76b134949c62cd9270a8fb200ca3e56f3822a5bcab8ec0e92e3924862b88920ad9b0274b6655af8d0a56baac2c2cd2b09101e0228406a4d719fc935543d8c1650f2a2bc80728ad4b4e01e92d2938b0aec4e2578b87025e2abb9c1672ee55db62b8976ca6e3015c9b84dd78842375ab58c16b2d615b3e07496ceada303a4b6856c78af25b1ab5ac1672d6902e607480b8a9f30a9ca7c564382c6590ab4ac40b2d2956ae0b4812cab2b0ab4aca5583856256aaa62c5932b0508fe347823e84831a4c12043e58ce60f92709c67f1c2511ee23d94c490f71aec43d42558d7a095243cc6bd10f15e462c586628a371aec28d577982f65de2b83c2c72e0d5d9e2c39766aebf0b1cbaf554f858e553ab6ec2c52db95e3e1669704ae070b04b8156a18b1614e2b3fc74b2cfd085610a96a0ab0f05fcac349c38f16270aae1c77b2b8555062c19540819b038c0664bd785862f5a719c6871c651bd640986f4935f05844d749ad904626b24cdc2c91335591607383532c8a237a4d9c825136557de2c095f6ac43162cb105577904255daa3fc80d28fd519e2c09466a7f3160c9fc52d78b024b5a8dbc047236d5e363d080dd068d5e2e16a849f08915e260ed81df211d5d361c4974caf0f242c435866ea56705b495954d186ba5342bc2c825266d5e0eb7d8700af032434227577fa51a211aae7c3830842573abbec8290e0d4d961649364aef70b0c13e574b8b221eecba557798c7a0562bbbc57b01ea219abbac58f0cc55c1e2c69706aee718a408a8140aee31e84a97576f841a50aaaffc6232eda57fc32c576d8c4616cc2a44e6184fa398413f576b8122022c3ca8376aed3094c1365571aae2) (q (ReplayFast.packedGroup 6 0x43c0b497bd046222d444f96fb2d6a491abdecfc11f7e076c0e9909b22da50acbde8330b2ef1dec29f564389ca13e490784f1247213dc916997502f2590c89956c181d65b041849022b2eb139426884f7245a13e490782c932ea10dab60cfc11f7e038407980eb01ca0ddc924902321360c943dc96c0b2eb1394278923909ee48b426884f9241e4d3c1dc91d7075a0ef41ca82c92a2a43940e6902301d665bc1e98169007a3f047df81112d5604ac899889907e60fc4ad381570ffa47d4af9863500a20a9c923924d0ae24d12cb9c58b0092015407d93648caf44cc0af822b03a2089c06e832923ea195ccb880eb2a42408acb8c10f04625a7c45a8619113e490c09f96b50c42519c9234657821e013c01e83090606408c8eb80eb054e08c4b4f88b51172227c43a8657027d590e17583092046590ccb7c1b922d965b6241985ab2d70e4c230412f82da04440975969a67214c4adc593b8caa1864c9d55ff8ae257facb3c865115a064ac2dc2e30336616ac88c77d322165960df86b4b2c7183433a93b8b2c319d4a5a595f8b362612c82c46d08d23182abac2a72ae962863fc98a0b10f20c4c435331906e4cc2b8ec09d2e395b3607396ccb1532054c825875895e62a2a70c80729c11be640986f8af3b12acc3a5339900e4ce2b6ec8072f392e963b98ba4a893164ca24425b84b65b722f2c40b0bc956461569590a9531224a54431f86b20c7acaec23b0a154f1e3b98ba504d24f1acadc48531f1656634a9336b2af02a428f591d8a2a1f0c215991c973312245cc5955890e63c2ca9c4b52615654624498f89e6b121c79a4de98c1637a441d87330e6a26dc4b9926eb29f182cc9c5879904261e2ca6c7a91ee11d0e4b98979136e21043a1844eb297208494e59498d1a208c95b5947858e0f1ac71c77731c5651634a9566b28711ac61a52b790964adc427593f811e64faa31d4630b59650630586091c454a4606e9290b27f021c302593d85aa5e02c9dc5a90bd21ad2c9cc49d304163de3be979905b64f0c1ae938b0f7e1f0cc7b955ca6331a3498c54f3821e53cac9bc64b0b066222baec35d2eb964d61ae98bc9a0b24149838d04ac171df43ca960ab2670bdcae458078f1a601ac98c77d062d64beba8822ea9871e4ca61537382ce4dca682cd050ce164b612b975eb2570dbc3be93d08edb20cc16a876d13094c5e9fd9316a87350e4423528db20e19ec9465929aa5e0d0496a98bd2549649e02b814926cd648e2fd86b50a2a4f443e2874f324564962cd867f0cd9648ea3a94c5859a5312c90d521301a168c2f1591f8cfe384c336591d885a4d9ac8dc6851c4163ae12198eab2330d94c8bc4b527bd645616d879506ba0cfac89c71b2d71242e42089e1121621ac3068677108e1cf4338591186ba4f42c87c7950681520625a833e825f5204097590d9b0e570c6c0590b8d02359ac84c6b90519641e3c6867b108d64163c68681108d640e07a8870b2030b6c1a058ff8f361c0ac7ec24d0a290c1e17f83070ec563ee3bd933ab1f30d64bc958f7858e4d9ac7ac78f0e0963ce32f934ab1e30d94bc958ef8a8216f2c76c19901ae0892c75c4b52bcd574616e95d0b1d305d40ac5821870220c40c698d5304258aa0aec11f02b9639e3be87beb1cb4d7c22458e388de240c9afd35f107562f63c798bca52719e494958e185924b02ad6c5590a5153bea7789cc9e6b0d64ad642358d761af479a8865046937a64e689c7136e4ca46f44235917608ce11980690469637ead3815caf735ee44ae58bd8ef662f2ad6c2db2b5958aeb158450b1bb20cc16a98078b32601ac6dd6a70ca5636633f9293893a0e04419860b031a635433887418e8a1d0494989bcb1af110c4c258d5893a0e040c6981691871dcc46148db91b64fc2c34c82930d1634e1a4840b0a25634625095b0a6770d9499d52f989624be2c67c9b712e619a29c4c61d271219a2c66d32f0ec20d0aa2dc77128b64ce413087092ea61efac65c82f0d721e24a2758c9818a0d1ac63d28f130563161c184210801630e0f19090b18306e428858bd8e361efa4b0c46f12c250d2122c429048a144a936c18d24da242c420886b13a662f2c5fc48906de1442c5ec83b0e6a5f2ac5dc365067962e606e8226b16f219445d58b58ef61b7ac59c77d063162c614d8400b15f1df418d499d86de1df498b82db13395a8e35c96a2b0eb11f4c3a46f98f121be2c56c4870842143ab00c2b52c0162aeaf681ceb1530b6c1ac95a0b14f0444acc58a5a51e3452c51c0f901bd62863f186bf236e0f22c4fc82509664ed2c14c38d30516276a978340b137039411857a585b65e924ced52f063525869af899c91eb23d44b058998b121772c32c90530ca10cac4bc6530b0a4fdac4ac047008a0f3abd4c1752f51624e33f9438afdb5fb4bf457838f1e5e0aabec77f2af94a2e263928aaf071c6cbc186deb12319ec9ec588fa60e37a2c46c54124d1622e41493b2a58b131c962528da51a4ee2998c79526615e663ca9798b113193432586130ac5621e35c859d2d45621641a879f2661620e33992e6a9bb124ca6e58818336536ac3fc5890a7d61f60c697e8a9eb043c0b094f4a883130ca20587b870604d421283cab0f31e5c38058778b1614fa266c8230f3e1332bc3c2d508ce124cbc3469b887a2612266c69b0999607e305981ea593) (ReplayFast.packedGroup 6 0x51ce49d87890f0a397cc138d8a8d3724eca3988551b1636e4264876f12761adc3ff87e70d3638c497c97b131262f2234dc59b105e205433b9415296a50e434d8974af6310f449d84c90fce1f9434592f9179219fc2509457108e195440995d31cbd51cebd8893a887b24ec21e850daf62385a21ed953127620bc26486b70ffe182c286876f28e6662433d878d0b3a4f644ba886b10aa26144e88d8b05aa20ec616843d251a09345cc8817095e338acc4d989127551ce28684c90ede654c49d86b728e6662642a8de6a8e7182c417867b0f1a16749ec897510aa26146c58d3505a211e4a398df5091e338ccc3c81725191436ca9893b1cd237ac6c7850d32b7527c69d450d8b3a1e1c26486b732b62f3cbfc89751c261db4673850d1861656e26486b70b3a1e1cc4889750eda656c6185981902e339aca9c93b10ae24ecc77c8591cd1620e94e8cfaaf7b345ca4f8d609ad34a746c549439032250a5e2cd69318924eeca997bd09921f7c49d8e171cd22f3c6de87670a62502c6f58e4d2fee4b94c1e493b92762f12a71c1090c092f1670899530fbe4a74595c85b1ac12ca633c94149277654c3ef940b16562ca4264876f1bb636b43c385ed0b3214c46ef89351266249449d93390e121c2c721946f30f219ccc774b2b9c922ca6264876f32a65ef41ca87ff0fbe182c5e28bc916522cac6dc853129c625d44b9886b275624dc4a889d129c24ce4ba494d50c3e186c41d857f056603bc0b682f92cb1538ec2592953106379a5e2c60b09921dbc3ef9989330e2e2c2989981252a062c339882d0ffe1f7c42d92e7109e51bc5be8b9b09662f14a71983d16d22dc449a8381294d66264ba93ab126e216cc10929d1a91661e26487df3096216ccc49983252a19cccc35989a816365acc3d2e7109e354c2568d10b30b062c6ca59539cde39acca9885b1b21654eca984c91cd65ef45e88e6f1c3236fc7279983831a6606bf48975275624dcc10589ba6724e8441d57bdaf7a626ccbfce6b1b22216c737589b8fbe5d12bdec7df2f7a626c73757bd8fbe626cbde56fd822205a4b7e583b8c1660eabdece191cd6393c26497bd139e4eac49b98211b7d654ea4f8d3cb04314c499c87a72e915ef6264876f0ffe1f9c41d979d1a7a11bcca88c32877b090c25a83bd32a513264068e3d101a5ef42648e5b10aa215c72b8d7f30420934cbec365090e1442c10c80d2f7a132472d88571afe215472b8e070c161ffc2479821178212c42558cdf1a5a205c1c0928d1882378c23787930bf65ed46135821891e2034bde84c91cb6215c6bf88551cae381c33f997d3042378acbec48f0c164a3440b84af19bd60863c985fb2f6a309c5f5949f1a591326bde880d1c0e182c3ff87df32fa395c9da9337091e4c6434a8e27178213249748cdf1a5a2074c10597d90b64a746bf589b8972626ac13c421095e1f9c3ef9826985f30bcafc9268b2f708ecc5659798f6e1d8ac7ec48731f965de1219975896262b2cb9c4792e7565c6243996f849a143a22dc47908b560b6257976e877b0ef49b14d6988f235a4c1652f988424be2286c4af0842121428658cd898a626e34a884eaf931a5426557bd901a3962bb7c24d31595b96c158ce6ad83128c65556778e163962177c2ef0b59587eb0f8716ab974a54ade94e0aadb1e742ee53e58b0a15929b7c2e1067d4db63be936ea49f04744f2c0a70349266e2c896768997132cab046998bf61ad2055c15310561a643d080dd098e4a2c113899b13ca0a6c14a924f29fe572c32680ab0aa61fec1a189a10805493e0c280930b0a163c2ef49e5898e1a6497a87ed2f1a15641729828933703743d08107020a6332451c5ed0cfa45c243bc70926711c9e2a985de8cbb0a9c9b646579146234cab6430b812e032201cc4f909ca13c427b822b09a2483c91692390e4e074401c80e1020203ec811909b044a025c0d890e502d25b9201cc22b2f9207441648039249203cc185924d02e208c445b88952a2a439432e8877072a10e40bc865690ef04c40958619021e490c8998049273d197692481d101e65454872808f08720e54af8996e86170b2443b8187249203cc11597c903a20b2401e8169046222d445c88bb110e0c2c32e9973248615d44cd85930b0a493c923956305660ab48eb91f507720c0caf5499b8126011c19491d723ea0a9c02893448cbb5f240e8909b044e033c9f285850c76024c0108560861722d4443818703a20b242d880dd2136177c0658585012e024c0219022807308acbe481d105923f047df803913360ddc81182db05d60c2c075865d249a163c96090e502d208c445b9377016a025c84d96c30c09197607581d11f823efc0b89641046245b445b81b126ee439405a809721360834b619971226500e611597c903a20b243dc87bb2d82493401c817f02f2195c872403984565f240e880390bf21624921865d10ef5454872465d82e24e5c30c964f021e19748b6913312ce5dbc45c989b213500e6927857f02e2024c9608049008e00e402190e524861b8c8eb90230c321b2c4f282b301d621dab60c7bb249e1ee4164858f26ca4b0402480470072010c87292430dc6475c81181690d9615e44f282b32c8703acb8b472789a2139427c920f09e248e427b922d05925b04a8a90e532ea023c0438179030e44cc926810f272e490cb21872732ee))) (q (ReplayFast.packedGroup 6 0x4ce438494e10a6224dc4e5876f105a10f435b94d716fa1f14c138d5305de0d74601582795264eac26493390e12538401f8531126e272c3b7843d0f461ffc9d7877d180649cc6ba867f17895e969d584c926721c24a708531126e272c3b7882d087a1adc3ca83bd2c16300ca6b87bd0e9e0bbcc1b8d5285df24dc2cc82ef300d535e2f485fb304d516e3be836f090a516a939c74505dd2ab66a498c5049a121c5558aad275613244e5876f105a10f435b87ff24e6535c6cb87932f6236b4605846f1076271c947978b12e232f4cba8b8aa9af1e344c2859d1b5916be95e84c913961dbc21e87ff13ba27644ea93ab126e21a4a6b85e90bf616bc41d527385aa5e9460545afa60e13244e5876f105a1adc2d78da31b8e16646ff878d0cf619b4219818b05a2110c4ca8d168b5f118c26489cb0ede10f43ff98273126365c29894e124e616bc1308c11016226aac49c9cb09926244c4985311b59624e3b78ddf1b59609e6a4985f1aa5535e95e89dd13b2609c9d584c913961dbc21e87ff31263584a6b8c1508de5ef2c49d2bd13b24c1c4ed895109921ffcc498d490a6263bcc7986550c36182c6ba58f38d6a08f46ba8b7d0cfe4a52c77d3070ce64a546ba5893939627744ec9827260e276c4ad8951275613243b7843d0ffe0934a6b98930d6a635c610846f31b3527c69258d78ce6272c94a8c0b08de6316a4f8d06b1271ffc264843d13961dbca6b86550d425d145828b071b5a14c499c947d0e12387c3e298838cc263caba2c24d08c6272c21e84c90ffe1f9c30598910c3a186c09285311816365c2378d072f3a1a6c5c58cbd0cfe5244a578dab0316648c1ba9744b04f21a426489cb0ede1ffc41d54d7890a535ac0bcc1131223082a6bc36f29ae539295ec9cb10ae4af2bf6c67f0cf62e6a95ec6671c9e605c3338d3d1c3213244e5876f087a1ffc95e883b08c611d4619877d05ba5e840c58dbf0b365fb295ec667302e34f497c8bd1139638643058b41167a13243b7843d0f461ffc3f189cf139a271c9d5893712a24ca4c258ded0f264af461984751b7e166c298989b29c256e42d485ad0c360acc0b6857d01de252295ec77d2f424af40c585972f95605e33384c913961dbc3ff8469302e3864727860b1076273c4e689c7126e2544994985117a2609c3398693277237b2c13c60b047a36fc2cd85312b7264ec30d581790ae272abdcc7610baa0d1aba2c45f039e0ba406146678ffe132421e89cb0fbe6564a0593370ce65d1433357b18efa0dbc242991caeff50dc9ec46678ede2e9c5cd8bb927b225d443593ab13a220ec23186672f4a2d42333c46f08ea199aba2c7df25d21f7c21e940b0f22272c26487ff2e8a376c69297b11842122cbbf57b1b1c6532c66b577f9bfe5e944c48925127227346d6876f0a62166441d85a908d217a4bda8d74ae8b532c21e87df266e19cc9da848f28164c6426489cb0ede1ffcba2859d2efe37dc68e93d9031a25d45f592a12756306c23197a4aeff1ffc21e93190fbe502cba2859d266e19cc9da848f0c1a5dfc68b8ccb031a0e0440e98170ce15dfe3ff843d26321f7ca059745266e19cc26489cb0ede4f644ba886b2756274441d84632efe5e94a819882aeff1ffc3ef929308d24a7465a57459b8e374c68892931985272e4e58e6f0fbe5dfcba28bceaeff272c7378e17087a1ffcbbf8d3b1c9a4c64a658e3519ce4a4e40e9292aeff272c73787df25d158ae39587c4ab73182c298861ea9cb1df4ba987c2a8f71f943ef868f0ca5272e4e58bcf28f650ce33f8e4c939751ec4e58deb0cf639324e5d47b0ce613246de87711c2e50cc69d89cb166e2cec21e87ff01ba3934305859b0cee38d405585fb19ce177c40b83810abe632c731547b9b7a132470b89cb16722cd421e87a30ffe2f147265473905e1e342cc898512122774a3d8448a867272c21e84c90ffe393470b8dbd16722cd43d18bc50cfe2f3c97cc4812fb52f162cd860b0ee214c441786b72b964a54a2b897512e64eac49b898512a24ce42d685a90f12187c159857d01de05b4b0f49cb9c2e0b4439f87451c9a182c4e58c3105aa34ec24094eb30b62654b9d848f179e062c673867f0ce2205cbbf49cb891610f41ae877d1c2e393439b82d109920c5c18d8261016236f449dc5312b72538221ec93b087a393249dc93b087a2154724498f919623f243bd7b90c611a6e23c87e70fbe50cc21084a729ca069c5e2443d927610f4c77893b10ae10f2333cb71293e2df221ec93b10ee13243ff843d0d36199c42a8d8b293e34d243bc7ff099224ec21e869b0cce656c6c74667905e1adc333898f1c2e39a4673860b0f0a205c24f8381136e245c4ed8983108e19dc71a8d0f10ee36f24c7c82f0d6e1dbc4c788551c22362c671860b0486205c24f8381136e310448b8907126a25cc231894f2c56062cc1d8db8931f21547088ce31792205cc6c46678d6e263c3b78855105e38446718e5f0c16205c24f83810f1226dc48c8c41120e25cc4ed962b108e199cc6b498f905e1adc70b8e6919ce398c305881707021c2c48b8983267236f234dc93b28e61a6c70b8e691b1e527c69d97b11cc6204c4c78bcf0cfe1284a1c8dbc931f204c2648e170fce1f7c25892f9318a38d414386771396263c98392951b795ec634d98271b1d1a6e49d885528e61a6c6c599731a69) (q (ReplayFast.packedGroup 6 0x12847348de717d63254ba98c2d1306375c6dc4b6f96de39a26f3c37d07c225845e484a11c9219fc236948c9167033467188b32e752dbe42b83e091670f8423e995c819b38441f08961179203346f38e3313b24c1cc488e48819b0f844b08bc91c92033469a8e1312c22f247248db930fa3842066c0cd1c620f8440b89611792128c724867f116621ac4ef88470f12397c2af995d07ca0334718868b12c22f241f084a307a6392433f84a908fa45b4a3687ef0ff6636c96148b39b7225845e483e107ca649472443e59c9225845e4818d1a6a062c1f283e0819b0f844b08bc91c9203340c5818d1a6a0f96a35995c819b25845e4813b1c9218341f084a30cfe03340ff945b11661cf4b9e40cd92c22f2409d8e490c1a16c41f08817094619fc5b7867112ea25cc4bc886b126e256c45989df261a18c4ad788470caa08ac39887891b7203342f483e50d6903362b88e570a96245444580cd0b55395e28c85a896df39242cd8db887c339ac1f08d8b16de379c6b4c69128492dbe73583e116de38c44118d6896df39244b08bc90cfa16745b78d351cd60f846c594cb19c60e0424e818d0c1a19c44b9897911e62104a4b89bd050e0b5425b92ed18592dbe73583e11b1625845e484ad299650944d18ce30ce61a345b790911c610f8673583e11a6a395c71894cb19c652dc7248961179219e4a658ce3212304ec2618e490c1a4d0ca7389a30d22062c72f8de70b3a151c4b786709caf0f8469a931d1cd50f8673594cd12c22f242498e49031a39ac1c08e570ce61a343488e31296e379c306813b0b3a34141f04e5792c22f2424984d11cd639a42348961179239240c6948f120e0e041e9843b28de652472f8e3130ce38421f0c8af11e219c40fd83e112f213a4420948e92c34bcc6dc8e691cae34d4ae78c2d08de0b5411e8e4912c2123c24f849519c6362ccbd8c95100a0df46d089c7251e113c0c5982b31d638c4cb08de692c3392473495cf185a1ddc72b8d3508de0b54c7787c9192a65446f3995301ba166c237823d09a212d4c7584872122062c8d380e512c206ccaed59518cf651caae7d5cf32a2362acaecd8b2b9f215c7344e579cae4bceca28e6a9caf39a442b97451b15375e17795cf1bae4bcc72b595b893e614aca9c8571b15213e346884ea92f1274a4b541b8b3a658ca0d85c29217075484d469d8d3a559a228c6770c1a242c682845113b21cfc423591d8b061592c79c4b726b963be1be880531c9636640a8685108d4bc640c92f0b1af204c42358c589ee0f82c49c29f2ef949e693c98a8a64f182c993580b8b4603642f347d981de602a3a3c747320d1f263eb87c90fa21f6462058838d821afc39558498eea6122c1bc9cf304f4eac5d2581988de5e2ac0bc771100220ea461c6b710660b5446152ed85b64bb2bf6c2cd08695ef6163827e85cf0e441738460af4b0bbc1e783cb058a5222aedd1a721be05a411c88b7112a04c40968da10c22576aba9d32913aa19b4335873d0fa6211a978c78b25e15d160cd946aa5db1e7c976573989564baaaecc0a1006d4bce13094e0927f1be449f85c291831284343884688671e2c2a386b9118210cc979893d2bb2270aa75c2ef008e01141e644b389665582060c77f0181225e44b886300c204aaa6bc2af069a238c4648875001209aa32ec0510cb934560c68d150fb619aaa68c60d031a19c2a2dc67112f222cc0ff52bd88de301a939c5870ac549163be94d09bbf080cb9c4aad8966268a4e5c8432489203606a85de8fff1e4c2ee42fd85fa03b417d46678ab217722d7c42131f9132624794ea887b12d4cae42ef8cce13244e5876f0ffe1f9c95e82ef1c3236446df843d186620345e88243090e5e747278d3d0b362ab423797cb1076062c4e789cd126e2544c1d443d8cce0bbc21e92bd1b2212142d7480d8ffe132421e89cb0cce0bbc95e8d911b7e2d0c59f8e191c9e20346f687930bf65ed46198aad252a2ca43398e3728c2198432f934b090e0934c914aad8a621dbc4ba886b275624dc4e894e129aa0be441d480d8a621dbcbfb867d077a25d4ae593ab126e516ca6a82f918650ef633e977e85df4af41778d61090e0ef234dc4b127bd0ef621e8d61077a16be126880c877b35844e58c151bfe5ef423784c913961dbc3ff883b138e4a3c21e8971077a2e9a177c5af257a13244e5876f0ffe0bbc4a9895d12ea273c55684870d3620ec21e824d101a302c6109817252a17ec3398dde901b20343f287e30fc21f7c3be836f303214541d7842b085a5394ba993670c021efcc27872a8d37272c264876f087a1ffc3f392730bf651f434d98911b2e344494a979d2fd951f6237883aa4e7272c264876f0ffe20ec17589cb08de49cca3e94610d361954ba2547da4e6635c34dc7e71bb63494bce869b177238cc66b52739bbe635cc6c4ddf939610f426494610caa5d146d68b05160e14c4a3e824d1c3e620cc914aad887a13243ff8d490a6235d4305859b312249bc30d8d530ce619542fd98f285df4af449b93ab0992272c3b7882d087a1adc556853129c24ce438497a529ae377c1779273304e624c39e98370b51624e4c2859b1bb5609e9d584c926721c24c13843c9bbf1ffc264843d2756516c99c87090a62377c60898278bf6609a6efc9370992272c3b7843d1bbe60de2f4982786ca1f12a6bd3ab0992) (ReplayFast.packedGroup 6 0x1f0aa47ce7d1e3e0bd478d4a27944e5824b07948ea92f3b547c983a31ea5523ea479991144e5824a4b87f90fc66114b43571f9db23a740ed8ef8ad1b1fdc3ae87f90e961b143618319038e02fc0da94faad0f6644a478a272c12525c3ae874b2d1a664454c948f144e5824a4b96872e3e1232a4bc7f90d7e1f8c1e496911b06525c6c95609944e6644a4796870eba1fe435f874b0fc65f3ccca83c92c12360c6c98a9918c23b1408b930333323d1c1348c07017e0c72ccccc6115321d4c3ad87f90e96641423b8cff2e82301ab04d6091e4213ac792560989e25822ccad2b506ba6644a4796870ff21f8c633848d29d60f340d88133038e5d8c8f04a27b322523c95a999506ba289cae281ab29b557163fc87e3091a06f41e64a27a56a6654513835d064e6644a47875d0ff21f8c1e495c52ca626e47c48f9b09be3642b29c6bf1b2630d464f8d3f08ce5a247a34a278fc6523c3fc92b5332266543f5840127c65a1cbe7817706c266641e4810507a60d74bb1973b144e024c9b396531372666e61a8d3f08ce364ab29c56b2ca63ed47a38f891eb63aac7d38593007e0ac4129828b01d23eac467817310cd66663fc87e3038206f41e684bb299a1232513cb4514962a6451393d6b32f573422f5995a56a1d4c3a586b10f8566461269990b3273dbc7a182f51d09664695a998f895e4d72a47d2b50d7e1b14a4782c306ba09fab04c4f71f11523e95a87530e965824163948eb31b1d4c3a5948eb317121428a4355856a03c41aa54978eba1d2c18b969118c2525c603536b8d7e1b1402382c326d609fac16c6c10d8618ec2b257c19e7e1b2c7af53e38d7e4f8c72d55afab9a11829f1d3e32f825f3c59f96870e124ad43a987f90e961f8cad7952b06060b0c1e5817526ce1ef2ad7d5af1cde4f8cbe0982d1b221fe43f1998b07923d1c2398c9cb3174f8cbe0982d256a1fe43f1998927c62cfcb43971fab9a536aad7d3e32d0e1fe43f182612b5e5c7c59f87530eb61fe43a58c9d04d25d0461955af84c239bc9f197c1305a3644be79687256a1fe43f18d3d08d256bccc4c35d091a61160e583ccab5f098459f875d0ff21d2c3f183c91f12327413496631866045cad7831cb05b0d9495a57c18e124ad4b04c7530e961efa9f1c709256a1d4c3a593e30f7d525e23b93bea7c7102c7378709256a1fac3a987f90d7e1d2c1a482c92c121084214836f0a0632743de949727c65f0458e9366af8330cc69e847711d558261648e6f0e124ad43f587530fee1afc3a586c10d861ef4be08b431b222cfc73285fb26ce18042b18ded030e05e429d8dbf0c9e5eb4b048e36af9f1fac3fc8403064e54b2b1bd6371e3559960dd81a723c153363ae874b29630d7418c52b5819a611495a53a3af9e397295ad3a329623e5ca668395256a65fc3f587f90d7e599420092d51eaa5a241cf84891f695996257997ea99b1afc3608725299a4ad4cbf8487193d53369d192b532fe1fe43f18c9f0792533413a8359256a1d74cbf8df51a7e3ed49d196872cca3c6421f84af1f8553369d187f932fe1facc5094cca7474ad4cbf8421193e0334cbf98450d821afc3928421256a4e8c24496131eaa1afcb4453a38d821afccbf8725019a611421096131eaa4ad43ae8df51f6a2f549d196899cba09a461a53a39f6a1d743a58317063a2d2469f85032c0e3f0c21f8f18a56b65fc066875d0d7e1b0495a84210e4a611464e93a31bea3ed4b0dc46d1a794e8e066997f256a108464e86c10d7e1c94c2296131eaa1224be0826918654ad6cbf84d1019a0f4c35f9687305a4e8ca58961b32e63e5c76b816b256a58647aa8c8f0562105cacc88f9021a04449bb889526063c64098819f033202840538c8918a62d8474b8eb933065c9a95ac6bf0d8a1b0ca95828105063e1404884891f6a4ad41d0853b18da5a24647561b8d7e1b040238a4b163a586c591597b874656629d1c7f90fc64e8acbac03f05624e32cb9d845019960b6c16997f0fd61fe4af69972b05b60b4cbf5973895e100acaec7530eb61fe43a59740b2a70df423683a6b2a3649463059499d8618647bb592584d23d52939c6c10d8649cac22c6c13089636e0d6845eb1931afc3608d830e163622c22d7c10e163992be0c6bf1cb5372e6fd8dcb0cea380abb1c7eb0ff20cb41948400ad235a447928f2109ce3c7a181c6bf0d8a0c0cb9ec2c304fd5c7e24083c891d70df440482d504d24fc447583a6adcf19e4a5a568d839a0c62aedc31b2b9f0b7cad7c0bf260553be08e968ca99b12bc20054b78c761772a58c6bf0d821c927bacf8b1eea13cc7945497884e1d2c3ae87531bea14143df948f8f8652362c89882a8b71d443ac87bea85f03ac9c2c169045d4da642a80cca63b1bd4721530d8b3616746a052f38b1e4da2976c583012542463a497629cd7066c25e4e5f90ae2cda72bc58d2e5938cea77883a9c630eec2174913b052244a708c07900fa198a3cbc7971042613a6f3c5850b1e17726ebd32f323a4a426dcd1c10de246e26c5c0472dcd34d62c295fb0c7600cc2b04cf980ae016c3294c958fde5f02616d42f01952f2642b8cf88b97025cc2245c58b06172c30285c50ec52dbe1ed828e92c3045ca5848b380b65c7a22dc38508b50f9615a938487c30a1cc6440cd9c9225845e483e10cfe03346718e1116de362c1f288b31a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c36286c306b20c5c18d92a51eb60d041ed809f1dce00dc08e8f07031a391aaedc6c10ff251b46998b23164e13f43ae874b0fc611bc2368c2b19260d64aed56038d822c8c59384672c1234ca9c9c40d1daf09a47a14e318416583a29ecee707b63d6a27ece3127261d743fc86bf09fa3b5c7da853d0a061164ca4952b2c063d52ca4c4fd27263b5c718853d0ff21f8c1ac8a27079e3d54cc68fb48a7b4e4c76b874b0a7a1d4c3df80cd0d5a585a76bce3127261d2c5eac99132e514f69c9994932e61afc3618bd50a7a3f325ead393329265cc7f08bd52caa3b5c30c8e1897ab4e4cca499731fc21d743a584fd17aa665c0e4831cb32f665c27ec0d91ea238c43a9875d0a0a13f2ccbd393329265cc7aa8fe11f6a2f54cc6cc3305f2072474b5949a72638c43a589909c634e4c06c86bf0d8638c4cbf9949011e14eaca8c68f12c1631e7978f1d0de23cf2b43c5790afe3f2275fcf4b2d4a3d7a718d68701b2631c75f817f1c61631ecbf93930ea61d2ccd04f518d821b14af74ebf8d82036436293930e9665fc3a987bf05920a8cb4383032ade631c35f86c31c32654472d8e65275e3afcbe086f10ac63f127a6cfc50d963d3275fc6cb1ea2186475f595d9d1a3a4c30c8e76ad0f6544cbf939301b21d4c35f874b0f7e0b246df97df291205fc70c8d911cb614c479684f12d0d6546cbf939301b2061cca4c7530e965f7c3df58c7a7261d2ccbf87530f7e0b2406c83fb27261d2ccbf87530f7e0b2406c87bd2ade3f3436086c31fc210dc9d7817f02f2158c76b8ef72c5e3f5430c86291bf52f567da87f90fc60f3c5ea8ed70c3231fabe3c2c92f8d589eb138ebcb137186476b5637ac6e3cf2ba0c4ef09e23c7a0d1c1a103455a2e09980d72605068e0d19302ad1306642678346ad0f3eac7cf86191d91594e4039652aca365247be44fd89fa0cfab04c75d0ff2665ab01c3592d1154562488a7ca98f13c47cd54b18ea61d743a583672c120d029f1c6bf0d821644b2853938d821afc39282cd291a0364395808f086e1d2c99d52b5974a631cad84f198b262b6a6c1c7530e961efc3e1960f16930b34a464adb8596620a513c6bf0d8a5cf21ddcf4f1cfe169c7a540d981b22b6c6c840d9944e036416692b50e96523499d40d995b6289c9f192b5077603646c984212d162d247da40d9944e4f8c95a875d01b2360c210968b1f6a37d49ca4d8381b22b6c51393e30d7e360c6038f192c26654278ccadb153a289c78c92b481b32b6c51392b50ea61d6c3fc874b27262a7454c974101b14e4e3ae874b08420dbcb459613062d036656d8a27256a2a7406c8f19884610943a9874b2d0e1ef206ccadb19fe4f8cc828fb501b23c640da94b081b34f8c56d8cff320a3ed406c8f3d038252c206cd3e307763b5c088818b1f6a289cb0986bf15b6360c400876f15322a7417583d302d24e4c5c080d91dee5a34a9e813d332a626c4508e9726ee531a06ccadb15321b046c48a9d27c61d6c3ae86c50d86054c0a68d6f006e02fc05780d90ad2580c6ab539383ae074c7e183ed1ded0eee51392b527265a2ca8a92b5144e4e4cb458adb27c60eecb098f550d7e360c6308269180e2a74022995cad171d4c3a585050f7d545651393930776071ca58539395b6289c9f192b50eba1fe435f8fb52a2a584c7aa9393035e117cb44998d1b26641467f5689a72a5a2464f5395ad164e52cc6c75d0e960dbc18b568b88ee11bc6295393a7c6289cb098f551f6a2b6c3ae874b1d2e0c7417c8c07186a2f946fa9392aa2b4f8c7da8adb144e1d743a58421077e364c7aa95151d2e0c7417c8c06aa2b2a74022875d0ff21b14361960708be33fc2378c07026602fc01b4b49ac262f5464f4adbb31a54545a48adb09a2289c9f192b50ea61afc3a586c50f7e1ef41648bd72d0e10940bf8c9f332a5a2acc6cadb09a2289c95a87f90d7e1b143f1963b331a2f5c0e481cd079d6636166998caa2b2b6c0e49514b3430b243df599f80861d743fc960708be611405f81332605665618481b53323536c2465515aa2a66440e68adab3232b6c02193e3256a1d4c3fc86bf0e961b143f18fb508e611a423a9621079e2f5c3df56218ea61d6c3fc874b18a6293cba08be4aa2b2b6c0e68a2715b64ad416684d10ea61fe435f874b0d8a1f8cb1d948d079e2f5c3e14adb8d8a1afc51384d118ce52c42118adb04fe0ee492292b495b7289c2688c672962108c9f186bf0d82664456d95152c421caca46858d332a30d469f8dc108ce66767448f9f0b4e3e9accad8451d123e7c7d385a71b7d6116234847517f1588674b8f551f6a0be461a846917f12b6e51384d118ce52c495a87f90fc60f3c56d87530e961b043f196212b0a1ab43de4adb95b63b2e35f86c30a792b6e2688c672962289c212842327c64ad4765948d1dae3f847e6861915b65a1e59f93669d97134463394b108c6289c21193e3256a1d4c35f874b0d821f0c3de872b1a7a01f404281b9332a0fb4765849309ca5a1c11e8bd3308a2eaaccac7eb0fee1fe43f887e3280a0ca41968408b323134463394b10eba1d2c245831cb08b200c72d8dbf2ca71dbcc4d4ecb9f7a3b2cbd68e1aa963289c9f192b50eba1d2cb09963b29621234b2989b91f695a1e51393e30d7e1b0479e8e7d1d7a0b34395858d0b26164479696271e66169c6d2560981fa) (q (ReplayFast.packedGroup 6 0x3b5e0d1848f01b21d4c3ae86c11dae4a9419f8bc7144d3b5e06c8ed71db3104421e8ed89daf13f43fc87e3079a53ac16f81a3091e1d4c3ae833f068e015472a89b102664c0c06b8b752d0633fa5bac49709222dd275dc7530eba1afc3608411067e391e1b28724949709a45ea8a4a9c632fe435f8d3109fa1b141418ed718a5323e3a9875d0ff21f8cc5083c9144e0cfa615cf9707aa3db2525cf431eaa0f542088f3e8347068c16fc0d919d1068e35f86c103460b7c5258d9109fe0d945ea8c2a97cb258477b4a4b94960b7c268997f03460c0c27e87f90fc66622525c2df09a265fc0d1830309fa1afc72d835d18664e4c7ba443d8d821b1415e82a285bf13f406c87530eba2f947188e471f36133c16f8ee908790b7e5f280d90ea61d7416f8ebb06810b7e0d18be51f361fe427e82df1496318464780d91c62391c267875d0ea64e2cb454f9b83460b7c7bac481193938c65f287091db1292ea758a4a991f13f406c87f90fc6084c1e64be581b22f945ea8e4697cb068c16f8e3108c61afc2548f75090e314c5f28c8f07021ddc16a880131c93dd624481a29c630b7c0d18c9f090e38c2781cedb03ce3a7a774c0d91d77104476c42138eba1d4c9c587f70ff21b0436286c3042538c616f8c9f168a1d743a9938b034603643fb87f90d821b1436184811c62084e95283c506820cfc26780d7042e084ca7d4e3183460b7c64f84810916364c5a2875d0ea64e2c27e80d90ff21f8c1e695c5038e06c40998f7523c24c0c06b84ce85bf0b7c75d8e311db31d4c3a587bf32fd38c616f8ebb072a068c27e80d90e1258a471884831b225f5c619960f0382664a718c2df1d760e540d18cff091a10347184ebb834611f469e4e55808a1b1436180a7023200da723c7530eba0cfc2088fc299270264ae442df88760e5416f8c929c631d743a9938b09fa03643a58f8b1f2e133cb14841106320d0402182172d19324e27e80d91b225f5cb078f8b047a133a16fc75d0ea6036421d8bd50346122416f841106821afc27e99171c8e1d2c360872526764f44a58948d01be50ac046802b02aa324c0c68e309c8f2d5495a8bc29c63309495a8e4097ab1d2c3848bd498571c947e14b2787022a7616a98e4887b38c41a044118d821b1416082a285bf1afc3a589911a7a396c61999732569068e59382df1f3613f47c4843d0822068c9eb96088347036427e81a31f1210f4525960883471fe43ae845f1f1210f436087e329d60f241e581a3254a391a208c4fd1f1210f406c87f90fc62a747738c2b082253ac1e58961022e0744103821726063c94755809502de039429e80c88823104464e4c2b89fa3e2406c84d1099e081c27b8f24953b104427e8f8901b21fe436087e307b63d6c95283c91939104627e8f89087a036436086c5081a103c2088c2b1eb60a8c19b8327254a02341608eab1ee63d1c7628fb5153a3b9c72a8f072c0e3a2417a80972b91395635f809d03ce5914c64870b096a2f0a54ec117153930ae27e8f89082210341ca80d90d7e1b141ed8ee718562a7404681750502598a615c39509fa3e2435f86c10d8a1b0c08b811d2cc63c1cb1482811f6a02443788fa30aca053c5e88e4f031a34f254ec15503a2083c10382171e0e3c9475580e5149f5a5c29ec887116a08ba21ec05700b214f216fc4fd0d7e0b7c21e802500f24f9c52781371d8910f616f80d90eba1fe43a586c1087a2a74b3f946d06b20c5c9528ee9193a06dcb0d80d91a7e2f4c61589611db130ae5e984fd1ca2063475d83a11e052a763fc946d08cf4e5469f9943193d10f621e8467168a327c23296091a7d119e239847508d2292cb10443db332364a16fcb2709fa1fe43f183c908ce2a746c886c50d7e1f8c27e87f9079230ac13f80912f7a289c72a80d90d821f8c27e87f907924a941e594eb0ea61d74361960905be4c0c1a0843d014e036c4b08b750ac6324c9df81d3049a631a9dfcedd1dee1bc47764e558fc613f43fc83c91856289c06c86c1254a0f2ca7587530eba4efc72a81192606029c1a053bf8fc613f43fc83c9144e10f2774c7530eba520272acc2b09fa1fe43f183cb01b2258472a8b5508de2f4a72acc2b1caa13f406c86c10fc61fe41e492a51db313f4649818d1ca139562378c32985713f43ae874b06b230ac18d4c939dfe3b641ed8f0298571fe4a7587e32b9d2a7606c86c1254a1d4c3ae86bf0d8a01ec02a8a9d04fe0d641a0446781b21b043f184fd0ff20f2495287530eba1afc36284d108ce01ec02a827f06822f1e1ae997e88cf13f43fc87e307961d745e3845f08ce11a4c22999f248a216c69c44678ff21d745e3845f1a7e2f1c23384fd0ff253ac3f182df2606036436083c9254a0f2c3ad875d0e9630d405f91e106365a1419689611f163d741ed8ee8978f13f43fc94eb0fc60f2c08c930309a2036436083c9254a029c06c87530eba5734b444b278eba1b045938b231cce2f1c6c48c2b08d2580c2398d332c4257344ca4c2b8d822f1c6c48b23164e13f406c87f90d7e1b143f18f891f36103464983c907964a947ad83db1dce258408b820f040e085cb488bd723c12f1e3608e6709fa03643fc87e32bb63e247cd84b5178e30ac1e598a11c8f258429e4c2b8d8230ac35f8e550d8a0a0c9df8c92978f1b045e384fd1f121fe4a368d3316462c9c06c87530eba) (ReplayFast.packedGroup 6 0x3d2c0239613058a09fc1dc94771f3e190c75780e701c65132321c0570d821b0ca778f0d087e34cc3788fc50bb2190c2b4536ba6d605e402b83d300a22344a2382cd0d7e1b140238093291a15ac7e3887101de03d4a26ce8d17ae3dda7bac06b054e0aa41568f4b1eee3f341818f74a6d705e402b86bf0d82022ca4c82a705520ab47a58f771f9a4daca26549981c2022c02886bf0d8221c4a40cebf2db63f32a23d7251e95505e1e98f5f00a22344450803d0fd61fe43f886c10fc63bac2048161021e59e40a086211f363ddc15494311f963b6404580e1280e21c47e285452a213b6676c94171d5e076c7964ed9a82e3cb407881d310e23c34bb28fc7042a3b62a18c6210d821b0c313862d1f924f947e254178d521aac7e48fc70af6640a7cdcf9b03b6079c9efcf2d277f06b4786539585921b0436282a3064e0fc419483d31f6e3bac75781f32cf14e4e02882ad10e14bb6028804f1ebe0fc47754f75824a3e7c45b95891e5a060c284934f0ff21afc36087e3079e1c941ae8a2699c3060c5e3c509086d263e104815a8e1b1b1435f82c504fe1d4c360856b0e1a3f349f1944d2c463f1c6c58ed88e1b5a1cb2e8573021222cc7e2417d8836263c135401d81de3f1a000c2ab00a21afc362801d008a1c347ba8bc7272a3cb4082817d27264bb4670841b1dd623dc47e889f119e0a2c0008253268a3d2c1618bd71d1a038c75780551caa4bcc0498f0d1f92160cbb98fc4a72b00747ba8bc70e1a0aac02886bf0d8a13dc20e88f711fa233c145800104a64d147a580eb17ae3a32976c01d02ea015c7ba8bc7008a0aac082939319c2106c94b88f71f9a233c145829104a61bc47a58fc505864bb25e3c16f02e605947968fc91dd6045c02b87eb0ea61aa47e5884b01b2210c7db832d178d4bfe0288f4b2cbe094ca234f758e1a007402282ab00a21d6c3ae86bf0d8a0f4c1ed83d51dd63edc02b811712c24c0c9ca81d1042e083c0578f2d1d5e3c345eb816f27be5a5cb2f949899c33f1c20587f90d7e1b143f192ff072a3dd407980ef1e5a3a345eb81c107911c3620582870d7e1b04a0b8eeb2a5a0f6c9df8fcd19be1c3467053bf8ad62b6a00ec40b27ae4efc1ed8eeb003a505e2b58ebf15b63f3276cc56f1f89007620593d7277e0f547db801d1e5a4f7c76c8ecd1e960e8c0b59657055601449a288fd083d4f7e0728f9a9db3007427b8f2c9d7f15acb438573082760b47e2401d88164f5c9df83db1dd63b347a583a304a605acb2b82ab050e01449ca801d004a04340bb812b1126226444d88cf119623fc1468ebf083e3b642099345252e1c347e653d78ff21f8c18183cb2a554efe766816b05563d2c12983a30516233c47b841aa5ff0aaca958f4b04a60a2c46788f72cbe01449df8f2d27264f5c766816b082e3b6497f8866a7af54ac9df81bf1e594efe0b78f4b04a60aac14588cf11ee13dc20e5393872a54ac7a583a32725104e0828ed908263dd297fc56b15b659827bacfc70556014420d88f711fa233c145800104a64d147a596610ade011c16192af1f89104e08282ab00a20f6c20993951dd60074012810d022e3b34b2b812b11324d142b594172cc13b66155806d00d23dd47a5825309ea3ddc27b92ff1e5a233c76c828b1dd60f4c1ea939502ee3edc08b811d040e3b34786815b0c425ac444e896d0cb63f2419686b31d5e03a47e352ff89ee3cb497f8eaf01c63a342758f88a72b0f4c1ed83d51dd63edc0bb820702a94e4e1cf8ecd037a3e7a97fc4f71e5a23dc7ba8f4b00d20aac1968fb707aa134c20d8f9f074606f47664f9b865a3aba7bacf751eee03c407684e71e5a3a347c4c1c11f3d3dd618184eb1f3d3dbe35f86c10e4a2b6c3d183531eed3d0eb2a96131d9a0e5479fc16902553c0e2478eba9dd3289c17580b49dc7501c7e24ed985560f6c1454ed79f963aee4298c8f90860362615c0f1325e0d325f2c0e501e23a925ead68f2d2a3e225e3c0452cc92f0e9b48e5896ab1b0435f8725019a398c61896773249292e3a5899126762886160948c89fb1c2c06642df9e06074c0ea8e9a83473b7c08b8ec281b3288416f81a3091e13f406c8a4b050e3aec5ea8c2a9497068c24780d916aa292c21e8a2109fa4f7a5aaca210346123c06c8ebb17aa3db2525c6bf03460b7c5e38bc314422f9424784fd01b23b5c5b08c8f1db2292c5aa4ed981b2068c2478be5191e28843ae874b1db13b5e0d18a2117ca123c06c875d0e96323c76b8ed986b2122418b4ed781b2068c2478be5178e0b7c24e8c8f18a61afc5e18a2109fa292c5fc4bc39a6212745e14bc79442068c247875d0ff250c2510c0d91db2068c2478bc71dae0b7c3ae87f914422a645c0849d2b5e33fa510c1a3091e1d4c3ae8bc7068e3b5c5f282df09fa1fe424b8b7514422d84230840d29de3b8c1ee8f569daf1d4c3ae8e30978f068c24787530eba2f1c718c05500b20d1a647c7530eba1b04952952b067d2f1e6c881a305be323c76b848f17ca13f406c87530eba1b042488c531a7e11cc2068f891c622f1c19f83431ede4a94270968d040a3c8276bd5151531323e0d1848f0eba1fe497f4be58346123c27e80d90ea61d743fc86c10fc63b5c647833f254a0f3406c87530346123c3ae833f08220b7c27e8bd50a263e5c12183d717c9323e76b81a3091e13f41ac8487191d))) (q (ReplayFast.packedGroup 6 0xbac1e88f9f072a3ddc28299910861070678681110686007400b889503823cb40b4812b072a584c7a58543042a0abc1598f7727c63f322a1c01d0d821b0c2b5806d16923f3475f85731dd6150c7e288a50ac622342d885cd2d923aba1a1c05125da3d447af41c186863ddc0e08f89086f044400b889502560e541d296131e9507060c1801d0206010c00b88c702da05847e48eeb0b1e4ae49b88f5f058a3d2c0e08f9f05e653e21a1c01d0086044400b889505920d0c095816d02c23f24775858f26e10d0e36286bf17ae3d2c1d28f88842b3c340888017112a3cb40b4812b072a584c7a583a51f3e08547bb8505332a10c210acf2d02d23c3401e80f110ea222c10a97571d5d085601e8f2d02d203c47868043003a04943fb87f90d8a1b0c02a809f006e048cb128fcb03b213e49a3401d802e231c01e801d1ebe01441a483431eee0aa421b8f2d02d23f1c3d6821510ea238c27c8352886f0d0c7bb8017118e00747af834926ee10dc0e18e8c886f0f44b3493be87a31afc36282eb05ea54a47a54343802e231c00e8f5f06924ddc1a18eaf07a23a3404b88e11e5a02d41758a27086e3d2a470c3431d5e0f447468097002e231c00e8f5f0692014410a9377007a05a47748f4b054e21d445c823103c23edc386c1d11f36075477598031e190f461a18eaf002e231c00e8f5f0692014410a803d0d7e1b145eb8f4b054e0f440da8f0d013a0704796816903aa21d444580c887a31b1435f8bd71e960d0c164801d1ebe005c4638895024a1d4c3ae87f90fc63e7c1e783a529f20bacc0680a11e1a0444095816902c23cb4775850907a20d1a1a8c1111e7d0d0e00b88c7003a3d7c1a4889500aa15147a583431e5a05a41a88043013e4c0c08681cd1f3e190e1d2812a86a300747af8017118e0d242a28f4b042a0d0c79681691d1a0d447cf85051e960a9c1968fb725fe0f4c1ee8eeb02f25f7a2a2c0550592005c9bb86bf0d8a011cb09827f17ae0e541758e8d2a9659a40b08f0d29de3baa1a1c017118e00747af8f4b06863a3421bc1c51f3e0d4617c94f886870704a9083431f3d0d267e386bf0d8a03d407480ef01e63ddc7578e8d1e5a07045eb95211f3e3d2c1a1c2eb29f1007610a8fc7003a03d40748f7706523aba10ac56b086d007600e8f5107e23bac0b083eb1f6e4bb401e8875268a238c45293951dae3dda00ecf5107d63edc1f88eeb0d7e1b1400e88a7114a239c44682151eee0ca475781f30616033c74685b10b6a2f5c7e28f4b24e60acc7e64215857e3d441f58fb70d7e1b0436282af056e3d2c7e692d504fe0ee439282eb1f3e1e8c26a8350803b3d441f58fb707e23bac1e987530eba4e54b3c8f77068607dc0ee81e9055e0adc7e58f2d1e1a3d2c7e680f9042a011c7e292bb2ab63f2200bc8a1002e3d441f883eb07a63bac7db967903ba07a49ef40179ebe0d2477581611eea00f402888a10a8621c4321801d002e3f1a00ec0f501e63ddc79682c919c1005e00e8e8d11420d242a18eeb1ebe234449485450b1e160c2c88fc91f8a3f3431495950de2005c2a6454580863d7c1a48eeb02c23dd401e80511142150c438810f024a1fac3fb87f90fe21b043f185451f9258bca038fc52ab65ad41ee8fb71f363ddc07880e71e5a3abc02a809f035259ba2a2cf5f06923bac0b08f75007a0144450854310e21514a1886a71f9515160878161135e05041ee8fb71f363ddc07886b31e59150e77586c10d8615ac21b8b491f9a15cc7e285630aca17242e686211f963abc0fa89ae803b3d7c1a48eeb02c23dd4028803d0fd61fe43f886c10fc6150c00e808f030e060c7e48f2d01d621c421b85712c5e3b8a2a1c88901160384438843701fa041c7578f2d03b60c2a21bc6bf0d82505a00ecf5f06923bac0b08f75021e014401e87530eba00747bb833f086e3abc07688710ad622843f587f90fe21b043f1870d027e1884a1894071f963f1410e856f0a8a150c7e385d1172d1c3607688e11db23f2c0f581df1e1a3cb40d58f9f05ee13bc1a6443781da222418581f51db23f2a00ec3491dd6222400e8eaf01c60c2c0f98f9b1f6d00769de8f5f06923bac0b08f7500a22344450803d07ba0a2cb3c825303d207dc7a58f0d1f96011c3869765003a21c21a4c4371f6e0d247bb81790c86140cbef4349886e3edc0bc86431ebe014401e87530eba1b04361834905520d0410b815b02aa00aca23944d0116035407c80fd0ac63cb47e38fc502d258f2a26c64302f210dc7db875d0ea60d241a0821702b6055401594471ebe0aa4028803d0d7e1b04a268f2d02d221c42b59480a89b05e432184371f6e1d743a983490682085c0aa802b01be056ca238f5f0552014401e87eb0d1651347e4933d02da1734438857b1f8d513634587530eb61acca5b54478fd6038407a80f101be3f1c79685d10b9a1acc99e5417adb6598276bc0f509c61eb41a94437886e1d4c3ae848f067d10de24787eb0ea610dc42680d8886f123c7af88d1116e1d743fc86c10d86210c7e584370a1214147968f9f08b205a47ba941727c6550476b8fcca82f3f1c0799588886f0b240bc8643086d3b5e7e286f10522127c69946439ebe1fac3a9941707da3edc3218ed6a6d703cc11846438c8605a40b68f2d0d523f22321c3ed1f6e0f4c468803d0d7e1b147ba936b1f9a3afc9c9828b04a6) (q (ReplayFast.packedGroup 6 0x3e7c7968e8d002659ac9bb88b7069205c47e486a11f9613c40ec82328693000476681bf1e5a072474681b31e1a072c7cf80132cd64ddc45b80eb2b110c3e3f587f700ae016c327428380aa2f32140cd331a3a151c688426b822e4c0a109c8d511f9050602a8e5481431b04361991c802f4ddcb34401385d60be417b8f4b144e3dda000c001002e3e3409282b505623ddc9eb8f4a800302847e380171f1a05ac0008eeb021e050474682130256226400988cb01ea0d247bb8f5f2f9e10f2109c0171f1a1afc362839507460e847a58f9f061e0a0a0a0c0011dd6043c02780a11f8e005c7c6816b024a00f435f86c501de004c095839507463d2c9eb962905063ddc7e6966105d61eac27a93508027043c0278fc7002e3e340b5803d0d821b0c4498899113e4d142b596610ade3f142b2862102820f4c1ed84111ebd00060508fc7002e3e340b5803d00ae084c140889900020d2c757804d10e2231c1a78f4b07465ac40958f0d021a004c13584131d1a0be40dc8f9e88271b1436180432bb10d3e0508fc70002084c00b8f8d02d60d2c7578281113204943fc87e3069e0e541e5812b022206e4786434f802e04949eb8f77009a3e340b5803d0d7e1b14b1482831f9a0bac1a7434b81423f1c00082811132084c02b80171f1a05ac01e86bf0d8a0d2c7bb84131e96011ca778f0d022204ac1ca83a125aa58a41418f9f1ebe3f34175830f27263a349bb850888270a0444c834b1eee02847e380010426015c00b8f8d02d600f41d196b102563c34003801329de21c402188c71d1a0bd4135434b80ae005c7c6816b024a4f5c7a583a32d6204ac786810d29de0834040976302a9000600b8f8d01ea03a47bb8eaf00020d2a140c0a11f8e232c14080f501d20d247bb8eaf06970ca47af428181423f1c10980171f1a05ac01e87530e964d140298051009a3f147af8eaf0502161c7e683291eee1f043d580cc850300f40508fc70426005c7c6816b268a014c7e28009000a232c441894b024a1b0436185630b6217cc140834b2b0602d47a58e8d27ae070c0e696908697013475780511ebe0d2c1948f76850301447af8007002e3e340b586bf05024b547a583a307a2290411c824d1e590a0609287f90d821f8c1ca83cd2b320f4c95242138ad615ec2b784131f91028600b8f8d02d6049401e87f90fc6141c21b8f0d022202841ca83cd02564f5c44988991eee221c47282131d5e013407393450ad613d4b668eeb1ede3afc7e64213802e04943fc87e301420f349eb8f771f1a13d421b8f0d0222005c7c6816b01420e54095889b11fe04943fc87e3079a4f5c1e594eb0a0e1d74360959907a64a947af967507b63edc775821705023cb428094f7132a509c1094281886e3c3408880171f1a02841ca81250ff21f8c1e6816b0256225445b93d727323dda050c0a11e5a005c7c684f7002e10dc78681111f1a05ac140812b113623fc283841e8143005c7c6854300023d7c19380a11f6d150e7bb84371e1a044400b8f8d02d60a04095889b11fe141c00b8f8d02d6551a284c09901da02d2140c4371e1a005c7c6850702d6049401e87eb0fee1fe43f886bf0d821b1436187e307460e847a58f9f008e4f5c140962927ce0a0c96a830f1eee02447e682eb1ebe3a3407680512cd2220443a95631d7e3f14b1c9404886f10dc0d68f2c886f005c7c6816b024a10dc07880eb01ca3ddc7468eaf27ae010c0da80552eca53bc7628fcb1dd650c40ef94f2886f005c7c684f7086d141e35f86c1054a0ae415a8fcd1eee1eec2c88728886f005c7c6816b0472005c7c6816b024a22e445d88fb11ca0f447a593d71eee0ad421b8395083d10de00b8f8d024a4f5c7bb82b50d7e1b1414182eb06990f4645c88fb02d60ac41d1841e86871dc4add41c18b62152200ec0f12eb1005e00e8f7706863cb40788169002e13e445e4017802e4ddc00e8343038222547968f7709f20f440db8e8c87a303c41e880b5001a3d0c7a582af06990d0e0d681c081431fac3a986ab1e063f2a00ec1c1002e225435f86c5003a3a3402180a117ae06d47a58f9f074a06a4796816902560434087930300ae3baa00ec1c1002e4ddc28385091d5e025c05a82eb144e3d2c17c8f9f003a10da10ace5f15210076283801726ee14247578097016a0bac00e8a271e964f8c7e682b3042a0d0c44a803d0ea61d740b4812b021e3bac75f8875268a222c452830b272a1c341a345098a0e085400e93e31f9a070400b889500aa15140538f4b0566142479681690256043408793031dd602041068ebf02aa0ca41e992ff1ebd14263fc87e303061424954934e8a0f085400e81090382005c44a87eb0fee01a407580e302563cb4757810d021e060c1019765014e3bac06f81570d661734324421583820e54b098f4b074a3e7c10a80eb086f06ac7964215803a070400b93770fd61d4c10a80b5012e3abcbb28fcb1096036442193bc842b0e54b098f4b074a3e7c282801d27c63f341598343007a0bac13497c70f4608540af81872d0e1c6210ac3952c263d2c1d28f9f0a0a4d3a0e0c1c1042a3cb400b8f0d0222007444a85430255070600b93771e1a07047468507086e3dda2a1c16d0d663f22283c0ed07a259a221bc2151e5a0e54b098f4b074a3e7c2838183269d085678681c11d1a044400b889526ee05a4b3584370256) (ReplayFast.packedGroup 6 0x3d3cb038ed129f20bac061435781e604e47778125152207347d38f1103a60d5c44f88b5065a33847dd435781e604e40928a9100aa010c04f9303021a0ca47b18069027a0f74766434981e604e436281250d7e2f5c7a78a9106523d8c12980550086027c981810d039a01a446288cb11320d5c77783491d990d5e7d3804304d6190c768434980d60f74ac741398d8a049435f8bd701ca000421b81391d723a8436583571d6215242f388a700b210f419383d31d5a243c1a48e9d114a075c6f18bc10a8e054c713490f9d5a3ad4758822b00021fac3fb86bf1d36193c314892103ba3a645d79607043d229e072813906ae3ac40008125086e3ae436286bf17ae3a8436586c11d461bc472948a58d7e1b0472945e781ca04e41ab8eb10002049421b8eb90d8a1afc5eb8ea10d96010c07086c10b1e179c74d84a51d461bc458a93652f9e3a9c1ed8cdc8bcf163c2a4800101ca04e41ab8eb10a32049421b8eb90d8a1afc5eb8ea10d96010c03680e10fd61b0402b817b01260af475186f11bc2179430286a7266e24bc75b80d90d0215322f2c06d00d6267c38a454982720d5c3a9875b0bce1a9c02181390d8a049435f8bd701ca3a841ab854900ae16c47588001086e3ae4365806d01c21fe43f18eb50bee229475182bd083e024c75381750bca3a62452c0010a321b2cb638929118e2474b528537072a1864af68e988a9316c40728eb10bee039474d80010a32049421b8eb90d9601b407086bf0d82229475a962f0c5215247128ae112521bc448e8ea30a6e10f415e86192f9e024c0bf8e98914b039474d80010d96049403580e10d7e1b042528ea32d8e1bc44978b1511ae4d94a988ea6894b016421e93652f9d104e034806d09490d5e0008125086e039409c8eb90d8a1afc5eb8ea10d96038402d80a10b06053c2e4835701ca049409c8001086e3ae436286bf17ae3a843658583029e60b475a8eb90002104c30c81c91d31104e35f86c10bf6382c70243579d6e010c11587eb0fee1afc74d864d03be4d94be78ea7087a3a8c1ed8b670442065c20941a38b9a053a09cc1b70271051640b838108a104e602a8043013e4c0c09286c50d7e2f5c3f5814526aa0cb40d19625027261cc7a98c8f1e91053e36086c3173d04e600081390d96027c0a2812526aa0154021930306521fac35f86c104d658940a79873014203641ab8ed51d8222947674357813e4d543f5987301b2000436581d100aa010c981810d06521afc3608357074a07347d78f5b1f4622966e786f11c750d5e034806b0d7e04ac44988991156232cb52826f1dfe3da40078dcf032904e6092809f028a0cb49aa8139086e1fac77b8fc32c4a61cc6478fe2828b04e402a8043013e4c0c0868125086e1b1435f8bd70fd61d4c2d885d10b9a22940a2832d10a6323c7e141458d8a049435f8bd7086e027c02a80432606043409c85b10ba21734452835703b205121abc32900023bfc77e8f0f2d8e094c49788d72b29051636281250d7e2f5c21b809f00aa010c981810d027216c42e885cd114a1fe43f5832900d6000429587530eba1b040d1832d10a6118406e80d9028a5f043658f4d2d8e3d24378892f1a66235c24f8290828b17342e880550086027c98187eb0fee1afc5db8677175e19240a292f306ae54820d1c7f70ff2068a452c7f9024a0ca402f800100821d7435f86c11ed23d4c78a8ef31fa23f8c12988a50a321b2c37896c7177e38ec494821710c211840c88d2a886f164421b48a583ae0cb47df4139827207440e981df2a5e174478a44a5914a04fa09cc6c5024a1afc5eb809f00aa010c98187f70ff204e4091832900d60cb476f88a7094a235c77f8efd121e5c9276fc10d024a0ca402a806901c258d409e862101423b7c1ee83db1f723e2cb5a82c902fe4bcc7de4edf821a3d747b083d72d6a3d5c7b282c92e411296092832d038e015419486c50d7e2f5c03588a7113e235c45a84a5121e3d747ad8ce189ae08ca487c6c50d7e2f5c021806b01c20f741ed8f491f16094c16493e302fe0a340498fc30b061bc47dc44a5921e235c67084a51e925c947ae4ce19eb65c947a344a589ae10fc2524be5b09a04f2452c8a5125a1522092c0f101e61fdc3fc8be519c23dec02a809f00864c0c0928139036e068e0e48122824b0154021809f2606068c76f83492c4a3c047c081d9024a550c44a88b7046608ac0e697411ee5049602a8043013e4c0c0d18125000214ac35696509dc703acaa194df2ded3b6608881d52d3d3b5e2b793449d9b0cb47dd4ecbae5621c275fcb97083e58c2757c1112a753a3615b82af056a3d54b2a8f969cbf0b349a6426b80ae09aa72ac4f32719338607880eb1d052f360b881631de12e5e02980511ec12d560b78f90952303ccb4048e79fc25a4c7ea48e18d7e2d5472c48d59e523c6c1948f1d04a6043475e87f70ff23b6c09183dd036a563c79288930c8522f616692c091371e9cb0b488d8d82591cb3844fd8d7e1b045e1936926a63f8c27e8e628e1b0bd4ae44545893e03622a1ce8f0b763a52283c2072e61140646b888e886f1afc36087bb279d107e1f88f5080033b2c00044118ea61afc3a586c10e4a2b6c3e1434fac1a0d3c31186271dd90d3e7e7862d1de10d2e0bb96ee8693015c08e8412802736bc684818d171900060008ecd0366072c0df81c91e1a)))) (q (q (ReplayFast.packedGroup 6 0x444c1949121000a018cae4405d80a2444c026904d066e44cc1949121000a018c89584d5045a0174ae48ffc80bb0a0c8858051222601348268329224208b419b913309aa012c02e805f00c20194a9083110376443c85783a529ad0a0e0289113009a41341949121045a0cdc89984d5050508b6026904d05d60bdc1164283809a413402891130652448402f806100c65d52105c04d209a0144889833722660ca4890805d000e001402f806100ca018c10592a5221e0a0c175829722560c5426a834d29ae237c1d288ab215e06bc0dd90fb2216075c21f8192852f0a0c02583131ffa0bac026904d00a2444c19b913306524484002806309161224ae484e109b6442c89481832de10a0e028911304164a94887804d209a0ca48908a3305ea08b6a908ffc84170144889804d209a0ca4890804b0e9e55e477a8ef30dfa44f410597990ef646dca90910f1ffa0bd451786cb2bee44d2105d57900a2444c37e913d009a413419b95770dd244cc19491210f52017c032806314b22cc424c835311c624ac38b404b809a413402891132af23bd4779804b011603ec07e913906660cdc19c80d101aa44cc3b196af27ee44f43e0955f2aee082c6718b310946284a105c20b0f564482025c04d209a014488995791dea3bcc1998329066e0ce4a0496b7224244cc3b180df2d5e44f43d487bf2af2148c2cb804b13ce2af4116828324ce5e5c14e957714b200dc598849f14e206860d083932f6d0a0e026805100a6155c2668b1f16621e2c49f422d93ce148cb57804b27ee158437f8297053a557cabb809329fe5f4c52c8b31030a127c11181a114e1082e026904d00a20ca48894203aa665ac20e0c1ed2d2d06d6412940a83531c2cadd41258ee25782021c019024a010c0e18eda808704940e48125036e06a40928043003201a407080010a561fdc3fc86bf0d8a048c11681b51d7a3a7c08780e901ce3ccc78f858f17ae10dc2528f1b2c6e3c740e68f25074a04aca9996a4836b070c09241a9824a070410181a90386006403480011e6e3af474f8ef90c32043c07482df025a3ccc44981390142227cb5a8f2e83531b1435f8bd7000214ac3f180190ff206a40da8f371d7a3c6c74f8f25079e18641d280e918ee3ccc21b963684071b1409286bf17ae0064034806b0fee1fe4116812303520cb446a41c18032070478f8f371d7a039c07a810f1d3e3ccc0d18f2f0c52082a0e0c1250fee1fe40d48123045a07041418eb50c52080a141c62101d2039c7bd8f7d014218a47bc42039d4a3ac41019666838301b40e080e71d32043c1058eb4845b010c36286c30505082e03680010c324aca0e0c0010a563df47619651021e4aca0a0c6192a7904e63f587f70382193a092c12502721ab407680e301de00643f587531e663acc7bd86a91fb2212c06c88431d9904e609280ef00321fac3fb81390c9e1934345814f0d4a3cca09cc125003204e40a0822d04161ac476d422d8d623cda105c0ed01c60064034806d00021afc36086b11d3e3c7c79784370652146431498c70a9a369c71289270a62258c32c41418272049407180ef00321d4c3ad8f331dde3acc7eb823d0d4a3f642ee806d01c208b4a158f108273049407180ef00da000436086c3014215a47778eb31fae17647ec8627027208b478881411da218646fb41398eb61b043618dd6824b00643f587531cfa0494747820b1d2a0d5c74880e91cea04e41a443578d66080a1a4c20b003239f403686af000214ac74a8e790fd61fdc749864d0c4e08b473d814132ba37da116c62700021afc08a81eb26e62ebc2988b86841700643528e7c840702840e0c5832c5d04e61058ebb1d15049673c87eb0fee150409281390ce6194c31686731cee043c00085190a82006473e852b0382074420985b30a863a4473a86b304066574a9f8e7a8383006473e86af0c5a000428c806900da0384295995d1d262e8432c81eb03ea258c73d8e75124e0704a154139803239f43528e94824b00640df8e7c803301b400080eb01ca049409c965b1cea10dc1948e971d02068c74785190de2006473c822d1cf604540e983490a9a55ecb1a434983463a3c31686291d2a1a9c749422d8002068c747851902825d9473b8e9503be18b4022d70b135d00660758139024a596c21b8e9701ca39d41948e8103463a3c378804500aa53bc00c404580021afc3608047008a2c4a00cc13901d604940728e7506523a04b2d84371d2e068c74786f10eba1fe43608e7b00323a2422f8d33087e0cb474540458d9639fa00cc019008a09ac09c80eb024a039473a83291d02596c21b8e9703463a3c37880010d7e1b041818e7f0d960d2410b84ff177e08b46bd43499cf61afc3608e8b03ae035c5df401981d604e473d812501ca39d41948e812cb610dc74b81a31d1e1bc402a80010fd61d4c3ae87f90d7e1b041a483031cfe1b2c00c8b13065a4c0c745846103ae34cc5df8219029a214c2a28cdc803304e4075812501ca39d41948e811cfe094c000965b086e3a5c3658e770222068c74786f10a32017c03680410d7e1b0404a832d1d16075c00c8865177e24c445682192d8e15340ca86751d290d2611581ce8273049407980e10d7e1b140218bd702722a440e68f4f00aa027c1948fa71ec60d242a48f1106ae09ac1968ed11f760e9426b81d725a5152636286bf17ae) (q (ReplayFast.packedGroup 6 0x4422063c5990bde031c2e04a99a26e16d489c4a9183c207748264a7da42e46e4279923294eb4a54ade9338879b0bbc1e64a718c6e522a52ec2ef2bd919160bc96a92a9205540ad86452b4d142617b85089337006c4cd4a598c5a5bca523c03b1d9528ee0e9813e9467039476c472f82d60e8c20b46d9858a1ff41d7954f0db21cbcb6d878f312528c601d80ef10e528be16283bf2bbe561a512c1e30461286e2e680de942f0604bc8424f8036093c9a54a13900637fa4e4c805139128463408687175908de0b784f7046d282607596f6940715d42be925493fb00f401d8ff093ef16643c385bc85f711ac16a837d04d220243b989cf139a271c9d588dd11d24a3c93b82fb05fa654c1d5844f0af20ad40b58eae93cf202423582d506ae4f1c26d92b493af006c3f787fb19f256b401b49cb841e600a37dc3fd0df524fe9688238921f0bbc1c483ce91c7059c09f48dfa59e59aa46dc2e501b602ba46ad329251e4a6a453c01b00ae4e7a452c0e90b6a033a42cc63b2bf600cc2b243d787ae59e2429c803286e5f2a3f9c0410b4e15d4a2f472988de52d237fc5bb24291ba61d191788dc7216c0664643901231e2303c2ef250917c623e8df48bcf200c33d977e8b2f200c3ba94372529021629880848ac7182c9464215893e11bc59340859b424e8493b4083900e2f12040c801296901fe43588c2804312a400fc47d0a21006e59b801b003e28c49e19368803f020403f8083010a0854010801e842b2b4c59b8aab0ac650d44e39329252a2c1200fcb3715a6006c9b482151556158ca1a89c7251e273c9d583650f2a007c0418a5d2f1629d4171949f09520cfc52382a3317a0d3458b4563842a2cdc23b846f148e527c53a4215842a006a2abc8590199152633b94b48a8b0b8ca6d838b26460a84414978d13ad12fe17b91c888731dd4a1f441383de079c8854349a0e207ac81f42978b4e5c9a116d17b074a4662105d14529e244120d4d6050cd5006e00d8b3e809305bc86d401b80362b4ca658a7514ba509cca28aed142e207459b8803329e2c1200dcb3f29ce130c25f879f05c6020403f801b010602140cd89a310a24a8c34897c2808f1ddc54e40218ce64994116809300422b5c010822d0126011c56786771591011e1058297004208b40498ab1004208b4049867324ca2b5a010c20b045a024c1e081a90a8a19cc01084c702a6155cc409265008e4bd43f6856306f20e0c21c824330ea088c0c58049160a19ec55f4049955e29f45878a3b08ce64f2023c67309aa008426381530aae195441580470092499415085630ca651ec30387f30fee56142098349167d150e40394208693054c33984c7069208f411143498692118c023804902a60084150856328f619cc26a84c70aae561437285a51056194c3fb87f30c0e19540c5823d044e0ccc19c94a30a91104e02380490dca00842d286730872090c113822306660ce40c587630eca165c59f84130a85165ec788463167e15262a48803107627344e389512652186c2cb8aa50a622be22cbd7e90cf62a7a2abc82b08060ffc3fd82a10ac6194a2a4cac30cf62c222a2c20b03520a5e0a984c70ce6037414b44138cf6104c55d4543961e2c0442a8b0889ab20ac0a9864d31121fecc1c41a9845a024c0d48aa10ce6499455786771549104e42a8ac286af2e9423588da8353082c1168093035219cc932835708262c3c56e8681156d104e20986770cea2b12209c54315e90d5e339926508262bd41ab8af0882719cc9328b3f0ce619dc584835786ae03740108047009215946eb93d50e9e1cb437141a98416131c1168093004201243399265082615940d484d501ba4a442cb85450cee2be457e93d50a621ca4580870b1395151633985df0bd22b7c57185310ee2201cadd870b27aa2b9a26ac67324ca08b4049820b082606a426a8add0a8719ec55944d58ce6499411680930416104c0d48681157d06a6010856515ea2c8c58e8b0f100e1dc429886730b3619d456280dd0bbe17ec2f481a9165d104e26380210ce6557c3cd926905425e5cbdc80dd265e5d2c19e4357aabe1c6c9b4431386fa202c3ba8312869b14c493b431388da4d7c225420b845a024c339926507825b541898b0504160d5c33f8ad70cfe19cc932867d158a2d14401841329b629f41a68a99092611a4252d85124da271ca69434da4ca4c8c591834d165e1e0c9328a7d0d720934557987d0b362e644ba876d1475104e63381a486af19cc932822d01262c141058a250cf627f49918a1b10ae27dc1a6885514210d361b285fb27a256043e2420b841619fc33c8af486930bbc1c19894862708b4049867324ca2cfc1168093160a12bc33f89f710ae286a116c67324ca08b45a14297847a089a141c05900aa1d843ab8346845b08b41418297156a19dc55c42978d022bba141c05b00b2015c339882b0ca61fec20484c7050619fc3438ab8850727fc33d8a0c845b016c02c80550ce61e84bad8347098e286433f8b0684172894504867714050176b9385b50be1012e025822d1ff9012e02582eb00ba082c1e9804d209a0144889833722660ca4890800700c60bd488795eb072a0ee41e29129215e136cacc422d80960bac02695212099012e02e804b009a41341168ffd01ee027c18980c2845b0144889804d209a0cdc89983292242138c026904d00a2) (ReplayFast.packedGroup 6 0x5bccba4fc782f622ca73fc38b1cfd18be40a862e9f8b0e4c5a2464f904e193a7e1c37d08d60d5cc698ade9f7f166c93e4fbb8f5243f27dcd06b2286079c8814fb7a1ea45140ed905c9d9f3b3c0f681d703d240fa767c20b03aa074c82344138692104c0e981d920990d26767841306913b3e82890ed03ea452a00ac4f709f2432a006d3970c32003400a8ece802315d40084f9f903a1834c9c4f9b85de1b0441495b2828b06340a241838306041c4cd4f918c1a19e43354f8d85b61dfe35f877f0ec53e2ec4b8de29f1319fc7c0c5971a913386a5792e328690306245947f295a50ec060858d085a338274dc0551d353df62bf82b92e5d0fbe2b783ee9ef3096413e4b7b82da05c40b990b696f32de45c0867716f53dde2da971d1122152a7bac03d2cb13dbe07e8055030e266a302c1090f7616443024f698656163436d91b72dc20c1a7b2d5a72bb907ee306818d1a0a22bc47898c503f5104e0ea84129ec3415c89f81db21dd1bce304881d296510ce37984329ebf19dc94a425d84ba0a8a7aed01f0b4e48d27aad16121620e8c8a64c3f86fa0e0461f4f51a2ce45ac2d390029e9b03ec0494f4b80ae01641ff4229abc608a411180f901253d2602c82c101253d0eafb98990a7d17f640392832fd112fe306860b18250be62fe85f701250bce81084bf05e60be480c44bf897e40424dec38105aa26f279fd23b21c6186491f49878c86261c93b4f2f85f23cb63658c269e1f3c3c3d687a922e53c3e8ab87a722b93c363d4921a9c631d443a48e309e0743ec0ed90629887328c1bd8c429e03312c1bd8ca89dfb32bc1bd8c529def0cd49fd87629de7474491083a321bd0e1e1c3827e9cab0ad472a49b5892e0dec418860d027626d447894a093cf0df44f34ef1a1c60e8c8ea4eef8a62507ca7049d790625f42324c7ef07220e4c32489d68a8b1e6c17184bb0542536c2a297c3014e0d1a776c2c7059a0f326ebcdd7098e1d84647829b2f193bae23994b49dd31c6cc5a414d8542053276fd51d1916202c70343b9877209f276cc58d0a4214ea76bc11132f5225e0058009000e001444b95449da3117cacd87f907263a4239ec6b90a8e269239cc73d0e72633a767d6f90b4e55ca5f2c3830791195e01e816901e2219a007c2a90cae222c064800d001e2f92766c63704125ea2765c1150c4e28ea067c5b9019d3b0e268855732fd3b06071984306153aee111951f044105363cc977d0ab60374263834705ca0b847458037029a60e23edc2c30791112e3ed844a9d6f08ec75b4eb9896a08ec2874eb78962143a75acd2d189e2e945fa4eb38f12635a757c6b7074a0e6cbf386d08c9357dcb5d98770c91034e2ff80d29b535b5c061429985321c7cc45447f88fe5e8416e83851b521dfc13d81af06393ab6418995e95a31dbc5688bae9d4f13143c8869510a13a9601d80410b361daca318afa96431264946462f8d0a04ec3178b209d47206c5984ea1905a182ca2c93d89d3b20142a4424f8ef61a2c2fd93af27a21c8412795c119292c86342929895532aa45904afb8c166102568d3a11d392aa657d8ad115523a7e401860b3082254c49b803b00821dd4a6a4e9d807e010440086d098ab3154239846918853156676846d18a909ae1ed94f48037006c1354e9b80364bca74cc01b2c1122ce00d88b29227006c48940ab803602aa3e3c01b0f8d3a4e00d97b09d23006ca614e8f8036649a745c01b305139fe00d94029cf7006cc364e7980364cfa73bc01b26cd39d600d93709c77006cba14e2580365d32705c01b26c9381600d92969bd3006ca5c4de3803653fa6f0c01b2801373e00d94289af7006ca024d2b80364782670c01b276d337600d93749343006c4d04c9580364d2a647c01b264931e600d9302978b006c95c4bbf80364aea5dbc01b255d00de00d80368127006c049427180361df41384baf90024c024d4c01b0b1e26a213bc0912d9609dc29f4897807a225a5d6c82d1bd12e1e3459922957b014c55e4b7590624c9a46fc0eb11bd08563bb821496cf19d4a0d4b4f88da63ba228c81508a12d163fd8c948cbb00fc32e4b3f8ee2617a1dec80307792cde401977e9663200cca749f78bda27da1abc2d506ad23ae23588ea86ab13cc1aa4b2f900a654a44dc5e911352c9e3bb947c964712645ba48c18f1a230258fc8072b71250e3c58942963b1dc4cb4493b8ee224ea58bc67929212c563b897e4816f058405b4a1b81fa286a37dc2c10df5236e2d188da90b3161442c454589761512589c2a72e49213e411884e961f184cad6430b81c60c2a584c2ef30f52c16177948487930bbc1e443cf85de0f3a1e5c2ef0795203e177880e8097013c0254b0185de553a3f0c7e10fc61f943ef83c295fb20ccbd34af98ae6564257ac81331952bc6401926c95db20a4bd54ae785de4a9a571c82f300d2b7e40493c695bb1decbc14ad7ac960002569c76b30792b3e00d859305964dd23f9d6d126fa289205bc10f025500462d38533110202dc00280110fe52b265618ac58dfa501a561c2ef2d592afe1f89450957b03cc76b4abb82066034b5983770146579255cc5a714112ade2988c4695672ac4c088b7e95632ac4234847516992ac65b6846f169d2abe27284df23312aae00d875d2b5d2a96c1389dc95431d243a785e0953f1e5499d83650ea24e2a54ec1e103e6))) (q (ReplayFast.packedGroup 6 0x43548088169202e00ec97387df0f3a5b8c02a871128de17743a785a324ae168436f9343066e1c3c7dd8fd522225c5c4388f41112a06e463c812b24da42ac7f94fed8d4251bc3d192310d4251bc8e388510d5e3edc38890d5202e404401d816924124944a1580df1ef600bca659423066e5a841fd8fd5218d3ede357871110a21a84a3787a31d06471c824817b2d8a522cbc8956107da3edc1fc8fed2462198c86a901720223f542b5816920de444c89d50498d4251bc3d192310d421abc42890d520ce3f4484290809f7704340878111034a3eec8774f0f865a3a0a428c6a12acd1ba680b90110e2243540dc81691e1e0444af883950dd1131626298cd10a21fbca4a42cf84f20b3a1f7c5b307dd3f4686591789f9b166c4294f75a0863f447f4904923626014bfd97fd1f9a0e847ba50cba30e5fd489050ada15a4ffa840d0810f52436a842c7a70f5a487c89181f521091ba604c964104620bac45a86e90919431e888906e9ee70d2482587a71ee543068f59808a0bf417c8634ff384fa477c3d68ff28547532c15150b79c6a04ec673506f957a5c5c85b90fc8dd310ec9e9426b8dd209aa5a5cb5f169611bc5ab426ba1fe46248c0826b21692eb64018baca0bf4714865839f218135ee3f187f90fee35ea16fc2df2e3d412e837904b03aa443a825d05f03a6412a8cbc2ab23dd444e3d387ad242648649019084a0cf419c5be50ad89e213ac8c44f7ba1aa3c3c0e98f7b0f5a465a7bdd0d523961ea47bd50a1a01a216c83d50218056037a80bd0170f524082833c85b179d404685687a9202141061648f4c9ec33d84850904120ce444a901c5a700b944ee86a8f0f03aa42027bdcf7b1e1d42863d68f60a10342043d490a0a0cf07540e987ad209541063d6906e9ec33d8483381d503a64102833d06703ce43fa837d10920de079c8a44f7b83a644ea44dd61711361ea47bd51bd89ca13dc90150d5a37a435293ec80331c549ce8d6910903d2452292ac3952bd5477e8e291dea09f436c92a904e801f059400746ff8dfe42021c3c3cb070e0f1a091c7f90fee048a936ce250795499e08b98e88eff495c3bf51c5a18e0e941d091c4a4b73b1462d400f87b6003a855c5df2ada0cb48555049809e412285bcabd216e5c5a92bc58b2fb949560ef90a4a413024490452518116021c33152318b261cb4904c08d0cc53d067b98f4123d548060bd9026a3d747ac0ef81d322b5474e1658f4c863b1d2c3ae831c86030c041868762a39b4a94aae50ab8e9e524a7e8d0ab1fa1471e2c28566a2cf1034661513da27a136c27991aea27b483c26e919496c72c8c5b1849516d5438625093a687835b541e081a4a1b3323c2f050c7a38e48041d190cc96a7063421c4b4d969a11b45a950b9986211b45fa50b78af215cc92850b389e63f22116c22d216642dc1cf90b89fe7431c7f990e10746474a374d0b50dd24622863cff307420e7c863507bacee398a7f9d1cd21b20e949124fed80a60144026907a98f300b463c4fb7807a010401d8ff28e233fb47db470f8e1e1c4487ed25b0ada495a824c0532091429e0e991669fa33f448538165216d4036b248d7e9fdb03c47f64fb79fda03d4076900c9f0b00bcc094f739ee6074c0ec913c9ee743f40ef91769e831eac89c4e838bbe16149044e53ac6e523c6134a0380020c547418f731f0a3cbc7a047118ade280a387c7110e1e394a105cfb7041531e601881a48247048c63c520581e6013c0b197232e29478e27991e2a27348140e981d9227148560f1903ca4131e742b2c5e30bbe16842b24abd81e608c445c88bb10ea2af45015205a2e2077c87c5111809e4442767c5bb2461082e1058ecf20a207cc87651eba1de076489051e783a607740ef916ca1e344a40ec90f0a3c703c4baa51dfa19643348ef90c0a15705a485540ad815a00da8f0c051250d477e274839f1372317a888c05300a244428e8c8c704dd45f602c82bd012508b611683a1074645f28e5d19122ae074c88e5199a232169c88e404996f60122880c0972da13f460b5816902c244027e6cfd11f9943468cc90d09e9b01547a651b78782030a7dbcecf1f6e07840ee903ca34b216c59d5199a40a447413591e2a32f1e9c891501b85860b241e35017a0361e9c80b4fed9fda03ac07990169fdb401c07791909fd33fb47f49196953b2a748374fe981de03a47f45197a01a038c8374fed81d603cc0728fec953b2a748d6518783b6077c841515da9964572855c16f02c642aa8c1c27f079945ee02a80f7012543568c887a7232d04c60b48130a15b43543d390d097032db424f8b80927f42b449f902aa0af162482b5179a0ce43fc0fa919495fb207457e5173848e092c049514da29a2cea8aec7a31d85415e0819056a29b1e8c9b48b429d873b0ccbf93691b1d44fe27793fea26f1e6cc2742498a2a06141248092a26b016c2c08092a227417c887c1db21f143a63a8833ea1c7532ca455049809a412286fc02b0185436e0f181db227942c60f181db215d42b60ed81e12159415e1e0974ea04f04740ac493f83ba40d2098c93f026140863d69026a0231eb487450038aea4e3a1dbc2ef076e1ff27f8c6dd0a7d3f66182980c9fab3f547ec82b7055247aa7eccfd523be0ab49044fd585560ae415a91e69fa30ab415c91829f9b461c15591a49f970e841d291ca9f93) (q (ReplayFast.packedGroup 6 0x4bfe42b8d748f931f24a3952fd90ae33ea97bc8571a914bd66f688571aa54bce4008214889b1e6c14e87068897112c22652ef8b3a4bbccb152ed900a10e24edc9db13b2623c5ba4dd7829a375a228c37d08a11d0e4198742a5cf3edc4c852e3850e4bc296ec6092ab115562aa9868a5a75c14287445b8956116a4dbc81d070226da7f5c79506ba5eca778cef1244d13a62748feaa59f1d543af85dca58b116c97b8434801f039c00751338e9e1d5c3de51038eaa1d7c2f150eda28607ac8814b73a2662dcc8d744e989d2489c279920ca19745ac8a281f721d93d2e7a590caa5770bbc91898dea57310345b4500da01a0332939c2c504f941163fc8a27079d2d7e822927296b32d645af846908e62d5a94dd29b213607a48264f8d9f1a0b6cb0a52b7856a572243fc0ed056a21fa957c7230e42024a12cc2592e790656002800703294aa62c494709917322c6428c7b14ea31a2953d3fb0f720cc2951d1bf03ae493294dc1ed213521fe17b887f0a112d365e2972896972d345a55263813e0a6c01b513396e6498a84dd09b22da079c89952978b1a3d22948c383079533b6250849b19d913a627684e9240d41f6028804d20f9242e94881d712154a468b681e120c52dce5b991e721f6079487a45cb83c6172a8b5c1eb03e24412898c395045a43e67ec8305005a5dea822d04503ae074c8985045a2d6077487c4fe781d603947f34b7383ae074c8994b6d83aa074c8224b5996b22dfc2368b6c969b2d34235847716e54a1e85890389fdf03ac0728feea50b0d9401051e3a13644cc0ed91ae87ff0ca41ff4f01856a478a61dcc3b1e014a0e9be9512a4ff1084af652778f265ed2931d14b03d2442a201c7e90fea100a927c163045d48c617795b2a43f302c2988c1498ef200c400880518ed486617184a92e6d48562378477188d438e3bb90e2a42710a4213809297b311b42378bd8a4071adc419837d2fce49da5fdcbff184e14c45fd4b5f96e611945af51ef97fe11bc6784447888e26da8f5d2dd1cc13fae7f59194a3bf439491683a323ad472e83881f322151e3e3c791b0a38b12ac11151b19afa58aa8ccc7530e9610443de51878f225eca8c0c187269d02b663c8f85023a02b2380c78f0e3e1c028bcc0f101d640626bec5930b1e1f126afc82b2589351e6af8d7d0a62351a89fc5a700b944ee01c91aea24706941a4511380aa016c2ef429f853e00da888c60b2711115e1c984571d21443e1b0836701250dae1b58371012543f69f5920709ee465238cc6c70e3143be3a787570f8543a63c488132871312e2508cfc894b200c24984a49643205c59040d381a61d3c9f04c3b87020df461d4b899a062fcc691808518952e0e2cb8b8317121dbc59b50e38ede309a17dc9cf05f6609a870c78d0ef20b54ad8947310821f4498250dba7ea0cc2197c32730350c8e191832f0ec543560f7906c9ff349fc1854f778ade3dda795c5190ada1532785c88706153c0e8cc8ff88827323cb5e434988260d2478181df242928ee08a8a3a9df73c2c79d8efb03e23caa865ce8b080528960728a24802303bc00847f381e61fca02ec56f00b9172e0b485caa18f5e24c0244c58d2a1312856c49b21c101260b480488827062c2094145893e05127e2c83130e13bf61c58fc4987f30fc77e49bd893a26f244bc0eb112d034e3c980d2819f03a40674ecb82e23b2a51dc1631475284633d8a108e5f0ac439750ab854e54c2842c20d249d4206153976887730b141dc4aab8ff22aaa587c5a1161d41ce3b8983a9cf700c473d506f807e535a097c03d025d413e3ca98f69cf3131c73c4a4781d6291a02ec0ef00b905f6158817c9c67201471945cb81d6172a785d04f03b20794785504f9f82075c78b4fed913e26ba71dc5df1fda178c02d8e3aa093121caf650178c16150a808d4712df6194a7f9c58b2e593fb62ef93cb0eb61d4c2f1425f8ec2097c6474f0da43e3c349314feba346139c8d44fd5a27a481c91684e123451a06be286810cf619dc6e946819bb61a0470f4fbba49261849074fb78e9243a27bdd5eb28d210027bad1c1232a1eac8dd4f739ee603cc078921a9ee7465407a91ba9e8303cc072909e9e1f03940758fea95170b0c142c387050921467ff8ff703d6403a2d1c9b92a45132eb398db286ef36f442d8d4882571a84a1286a10256060435784cb0f4651bc4288f412ace55ac331858b24a248241bb934329964adc3ef95fd0b45132ebd484cb24cd214635094250d4204ac0c086af28de1e8c91897750366559cbd48f7b20cd04ae350812b2ace438a095c12b1e1e06dc54586a128de1e8cab586ad10a23dcc7a0c59325f93c3e545812b10a21ab4350946f0f4606dc9188f7a90a32144350942520cd2a2e0e1812a8f3b44fc85645a3a0ce42842d1477f90b62a2a095c6a1284a04aa387d7050a25168e827907282572144871812b0d4251bc2d196e30d5a3c3a2d1c12b0d5e2144350946f106a1e8c8e3956b2412494491883772686532ca11879f06460c9c17592b707f61f7c408870f30ee1dfc3ce81b920ce410c2d198011ee91e767b990668eff163ca71470f8efe57f2095c6ad02551ba669d86dfaf0e30c22d1cd61196a363c6ba8b3119f504ae42890e30d4251bc3d1923110a21abc7db8fed0d4251bc904812b27ca4d0c7c28f7b0dd2073a095c1b507f6) (ReplayFast.packedGroup 6 0x1fe435f86c52f7a0f3cb1d401182461fac3a9874b1eae0c0c20f84ff090e1224282884d0d6a036433980110f7a22349b488e0802313445008a1f00021afc36084110e4a161c3d18a4b148619747998e7d27963b6c008465d800214ac00c8f4f07763f247c7441f9eae06e409183031402287c3a987f90d7e1d2c36086b50ce6107c1e6865d0f7a223406690a12c31197618187f9079a000429586bf0d82104439285870f46290c32e848d155626c4a7383271fd2036498482df17f63d3c7ad82650775197636086bf299a1c9220fc6b50ce6118c5008a1f0fd61d4c3a582c9083e1ef4761884d0d2a54244fd441f941a0c0c00080410d7e1b0420887252ade161c3d183d31d7e532c06c82df06b23ccc73e8ef91db6400a1acc0010a56006411c8f4f116a0eec4678b131d02169c7b142df80021afc42b8dbd1cb214c470b412f8ff20f34b08812e824707340e481b705bd02fe3fc86bf0d8a2f5c1e78e99017e54842d18a32817f1fe435f86c517ae0f3c74c800105d602fc091986b1d8a323462d8bd5064e3e5c62a8c4d08d22ada16fce990ea61fe435f874b0d8a1ad4339865d1eae2f5c1e783591916548435f86c517ae0b7c3a9875d0a06107c1a34a3380023c947d58ec91e0e3aac30c8a3285bf1fe41e786b50ce61d4c35f874b05be322e762888d0f7a1c24645488d8d7e223216fc7eb0ea61d2c7b685030f7a213416f8fb501b10d661ac865c911b2234645489b8002010400c938c8cbb280474c8a1f0ff21afc3628f5717ae0f3c32e85a31d6119763fc86bf0d8a2f5c1e7800105d602fc091986b1d8a316c7908bd5064e19722abc0010ea61afc3a586c10f861c9444d85571a8d3ed635f8f4717853e9e76293089e4313ac2788f209f2f3b4c32ecf25003219727a7cf971db608e445d894b0bea3d3a7cbc001008201d49c6894d0bea3cca7b6c6c10d7e1c943a5933b2c7502be3f58753065a213200dc75b0eba006c78d9763015d3d5e3a986bf0e961b043e18f538e4a226c066404788de011a797c34f1545323600086bf18fa31ac2988c8c9d2b000435f8fe31d2a3cbc7a94f4780023d1c3658fb49d133a2415c82ad1ead3a267cb82ab1ed9291e0008fb51d123c1c2bc8a4697ab2f547948f2109a63c9278fc101236d2fee00086bf17f535ee3fc83cd00021afc62d8d4f292d04662d38e96811b1fe404682c707920462521cd7b06522e5a097cf371d7a3be49e58a43025d3c5618e80010d7e4f02788c0191e3e03b473e4ed59daa3c52566d89b1fc102ee000966901763c42551c0010d7e2a8c566853115c13b560008fdd2c9e3b5209bcfcf00010176000852b333a3e9c7448eab00ba3e8a08cc119026d3f5e3ae87f908be57b42d1816717ed0b7e16f821f16953d6e000804110e24e349bb8f331df25c4473e4bf79e4a3c1c77381d31eb5168e2d189b917c72fdc5f14f5b800214ac792999d1d1258fc7834f1bb2a2499a76dcf1b054e3c72769cf2502e23eaa32ecf470cba3d6a758c0011f563b24b278f06979b3c741558f2082cf2f340b34b559db62d5479b4d7b80a601347584a1f800215d42bb8fd6941b1fac3f880590652107c6bd4a019da659f24fdc32d0fd61fc416f8d7b1402287c506859713f54f2e000852b2c4d4f1e5ff8beb19e14f0e16383c8a7833c6c7928e7d1e5e3cf276dc17302e23c820b3cf3702ce3b6a76ec051009e3b727a7cf63054e3d3a9dfc2f520dd2d263a9874b16921efa9dec07d00f6620a202c2c108094ede057801a96932d243e153a78f224e222ebd5c3271117462eb87930ba20cc43e153a199d2124469e47b18f6265e2151c35f05454e7e3bd95572c3a1f129cbc3750eb21d4464a92af0f7a1624c5a5383856a0d4c9c18416a5732df495c8b5c8dcf1dec37353958f8a0b34c4f879113464e24047809108694e3e87981db20b54e263e295810f853f3e2b685771f9d4e061d1906e85470a8c1a3537d905610127c6cf8d2bd54dd6459864ca6e71e54887957ea3ab47546c8511dafe2363a88dd11d2dea446a9b8c751278149063c990910f8548ee2dd9512a32f0ae48cb51d5902e32d2796d24123aa48ec1798f2c9bc7192c02d8de2a6a34d4463d5167a2ce4bc2217c153029210ba9b3c6392795459e861867b21af5f5c6c850c398de459c6a950bd82a612c41134b7b85ea09b2024c04916f642f48d0507f8b7216cc83f50bd82d605bc85e507780a2013483b4fcb9f96430c1cf90d684fb0b1c13e52e1857e4b829b2c57b0cb54d469a88d60a44740742d39222a6bf4d7c26f84f5241d4d7e91684e3240d4d462068ccaa6971034668534585aa20ccb514fc39f864ad2993c5250ad13566306860b1ab1353e993867b0cee353a993d90b1aa1454e2729194a00340048a985a722ad4bc69938d748ab720549a2429f905261a4b6c855b053d170e724885b1ae910ce2a3843287c31e2c2a389411326170c1f092f096cf19d4418878b16cd4d1640b8cd0a67f03bcbec53058f0a4c127e1c48f1f854c9e642840d19ad4c962ce859b1a014c1640a867728714c0e9bc9380846f22d411b507b87060f32734d07b1cd13d0ebf08f42a603127c65a45558e3a1552977c80304294b8e0bc95a8a26f200c68b414d905205324b3c9670cb5053689b814c96cf151c35c860d27722d9c9778975018a0b444c992e3068d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3a3adcb8b174e594c5e047538efa0b7406c474b9c7219e4728473b976619dc5dd47399b9a1a145ca408192e2341c68e80811a591c965a88bc1174a2d72379c49b18951b168a391490b4e3ffa360c8190d8110462088bd08d87215472746c1886625d235fc8190865112e336844b0b36342232ecff72212169c88345f5a1ee169c7fa4595a50e5ff22abc20b0a063d8227ec00101f6436a265c49724f510f633f991a886f126c2518cb6883f43b40ec81df21e5104e6df85ed1bd910469b48bce84732dcc11c90cb23ce43d21ddcb71093e2da21acc1e521950d3e1a781ed03e207940fc905083db0d3c485914b03da41c21a7c34f06b243548a2435983b2078c82e434f921646ba18ec42125210c6e69896531a350c3e250849b19e100462ba801086074d2c64042ff80aa498a17bc18b25350b7e404920284b3444c209423983b245aa0d1c4e710fd05fe0a98d5e82cf13e48de414f814a147a09cc2ff04b104de4039072826733e47c5412f90123aba091c03d2005046640e89b481b320dc76840bf8e761ce205dc8031d4102be40c88768143161c564408f893a2bf2046c16f1e01017634186f28087201c777401985623b5a008c5a701de5be44a385f48003000402d80570fd61fdc0088cf91c223cba008c001277a016c02b807d0d7e1a843519199061e2a8c4738ad716350036084858f1c15000600686b10d5a1a8c00c810900220174021860106de638464a8a2716aa05d4000404380ba134400680430022006421b87530fd61a8c42580d90d5a1ac43ad875d039206cc0468b550a1e0c9c744808f015e02840d193b7027102be09b8a431135023e35f86c1011e3cf2046c4370ea61fac42580d902fe0b2417c80ae80bb010c008800d0032042421b87530fd61a8c42586ad0d621d2c7618601275e63840a78bb516aa04dc52186811e723ebc7f18f9309e20ae444d404383960042000c43700020104360804302725f3c050843d14860d3c9dd8e2d30ba542a008c00d003200441b2800d0e96023435686a3003210dc00893af176a1d4c3f5884b01b202ec02e93d705be35ea02ece99248a017205dc00d0e9602343568019086e00449d7814f026e1ac40db80be811b006400684370ea6004435686a30e964ebc5da87eb109606e43408ed480331d4c00687eb0d46212c06c86ad0d621d743fc874b003202ec30087bf1b064f445a49883176a0b1c08c808d062e14541e4845f1a9e168c7d741198396006205dc7530fd61a8c42580d90d5a1ac400080410a561d7435f874b0d821c940e48f1103960c6c76184d10a2a59545018e531f6a4da47468e691fc23a5c2bb817105ee28dc9c640af976a13f200cc00d0d461ab4358800100821d4c3fc86bf0e96280400886010f7e360c9e88b49310628840a78bb5054a3bb41638137172e00647888875117202bc28a925a815f0034356814f026e1ac450081b9047204ba00cc7530fd6212c06c81cd0a2a35ea008c6ad0ea61fac351884b01b24da436086bf0e4a00042868e691599003600680190021023e9b48e6880374da46de40198ea61d2c78c87bd0fd64afc06c80010d7e0462008c00d0e961d4c35f86c12afe3d4a006c7eb0ea61fe43a5800d0d4a07140df81c3049a212c06c85571d861ef418183cb27ae3e9a006ca1f00021afc3608123001a072c0d98f570022006420f801b1e6639f478a8ef91e7a169c513809909960baca6c401b815e00662688a1f0ea61afc360872515b61ad43d197b51496161c5138a4300322d5400d865d00863b6c7ad401995b6161c52186c10d7e1d4c39297b5144e292c3d186b509a2287c281808f0086059c5fb8f5b00323b6a047d27f1e35006600c80010a563d6c7a78411077622dc15393771d023bfc55c8f6280233d5c00681b30396048c50f80010022023c5aa80bb05d659fc0998d2b06523a2418e8f331cfa3c7407785a723c10c76091800d039606cc7ab8011011e02be00c80ae81771fe451383c91fad02be5aa8a1f0d6a006cbe78bf7087a3c847448edd1eb5023e74c80010a561fac3fc86c50d8659540bf82c9269e5f7c18e8f15026600dc6958329065a3d349dd84090b2a035cb99808f1d2a2acc0ec81e51e11023e78a80010a561afccce8ed31e8e2a9c5234011943e2b6c35a8587148600445aa801b00865f3c5fb843d1e423d6c5e68f5b011e1b0435f87250f461b1411c865d116e5ef49bb82eb0175023e74282ab1d01004656d85871486023c36086bf0e4a1e8c74c80010d8a1b0cb2a964d2fbe0c7409983d3006e34aca65832d01ae0ca406c80111e6639f47928f290b4e33b45594011863a287c16f83591da605c45598f1303ae3ef2006c7f900223d5c00680af083e0f2c9eb8ec50ea61d2c35a87bd0ce6223220fc0010fd61d4c35f874b0a061ef442680d902334da45e1850d0a6236f2057c6bf0d82391a006c12300223a647ab80010a561fe400683cb27ae59fc2d18ec51f566674764861918c5003609180111eae0c0c006405d80021fac3fb87f90fe21b043f19045144e61acb2684310b463d1c326940707a63eac7648fa312423b9a006ca1f00021fac3a9874b0d821b0c35a87bd1d861a34a0580af0ad2017408c84f11e663cdc73e800d1d79046600086bf0d82351c806837702323f6a181c6bf0d821c949228302882308e426b94c68607) (ReplayFast.packedGroup 6 0x338e1208c4d198263c42318bc30cf6179c2cb8cdb8eee302a661d28d0faa205c0238be69983200c10a4cb786ca12d4c8c868f0d6a088c7479593059a4b9a10acd2519ae0854610431b8636342a653d90519fe11cc6294ca5a49a490c30c90e497df34cc6798b6719dd2f6e90a8bef08da2f6a644d8ab044530266328fea97bf302461387eb17bd2ef65de8e0319b6309493e8d2898cb4c5c5134c599a365ebc68d8c1917d62eaa622cd45180231640428d70969311d41de474b9b62380c6bc8c251c8211d404294e91912273c6ca8481275606cc3a594e096571ddc3ba8c08953b1cfc04142418182651412045f79d5a273a2dfc19b098909060988e4d019a09047614409996e661c6aa424182624fbc06085f70b7e1024286824100361dac2cd9353252a25d44a08e351bd6205421989f7311a398a2dfc5f70b7e04c40608e17048226f66f599810c162d2494649bb88d643822fbc1311cdd16fe06097451d8504c62df81311c9110263478409137516fe09886c288131fec4158153098e63b46f0829b0811116e0cd91c508fa12ac944845b30dd04c60988ec2846b165c59b8d9a82630334060974509a204c425a8241173221546df8ded1a7a17b43c38e9f0b36200c3b481d1168230cc2378b2705aa165ccb08853139e3f1475686730316063c0c8893712821aec35e8235044a21845698577018a24a428c85be848312d4349824131d662e435a81b90bee3ae4bc9835f114d04c642a8e18818304c472680c1299604c45dc81310182170c50984b7192e2e642e0cd2519ae638c6104131818204c4a6580cd179e170470b8a9d06ee385c54e88350f3e325c71a8d8f0cf24a544b9897911e6210467393591a7626f464d929305b65f8c4038e58960b19e433e8dd4953b36f4a5d8e350cf24a544bc8841096e2e644decd3b19ce26f4618492189022c12098c0c102620334a658920927f4ca4c258d0130a23502490c5c112422cac833880310b635ac67d8f9f19692486595837720ce239c49086790cfa374a490c59708c62702473c691268504c606680c12996030409885c18d1a208ca0c946f0d6a64fc99e8583173e4d84c444131818252ec09885c117164a7440887df9a0e2cc465e45c19062166ca128d69253a12dc339881110422e6494a859712ea25cc4ad85c108de30a460d8be716a2017460845c19a66239c68845578cf219f44904131818252ec41a94251ad24a7425b87df1732371c5d38da30f0e16743398d170bda0634336897510d625044e880c70b82031409889c908722c9c2368be082631a8c268839532e219142ab8a9d036604c449f4bcb900633b461c929318c91f4633c867d1b8511ee401860b106234cc23d8ca729da312223dc94330ce31141bd8ca48183030472693691c9e030623d80c11d86006c9b48bcb0a1a1044066867f252a21ac4ef89750b361e1469d84a128723acc3e8876d1cc661d46184bcb8b36330c6608d3719c62f2c709987c9983166c6618bcf0cfe3302661cd19199a2ea40c6991e81833b0c7378cc308f603046df4ced831a200c1be846d1076214c4e387453149030670c84111a7a03343ba859b031a214c236846f3306327472d8c33070603021a1c59b0a6229d41a186730bd25182661cdbf1cde11ec7618bd1019a0c4e70c880319d234f4c71818d330612746198e5b06263cd464e447b9d86319c23d801b0a1a0334660867f0821330694a885510d6277c4ed8bce88f736fca4f8e19198211f470c847b0ce64c3ca3684a90fde1feca2a850e99831044646847b88f639bc2cb8c9d08ee30ca646c6791c6d322e23b859698b7386c5d58da518fe37ec60c880508ee5b9a5fdd91917f64cea626c5fb2751168634985a11bad312e405849906f6303e30580bf28712ff634886b497f7180c300921297ef0deca554bd788d2614a5eacb9b0cea2ec25e6c4a323c52f0e6618dc71a224bbc6084bb586de662a5d9c2e314192e7615a948708391ce65088738972f4da4727450381fa50aa22cc5030a0a11625cac18d25412dde33f8b558cf62e725a4cd3b093e339a000c0012b151ec600087b0963700049b34afd80024b8a1fac00107e92b6e00092a6876f00041db4ad780024aea180c00106012b36000923088af000422b40ad800202b2191c00106452b2600096ea95770004ad44ab980023bda55bc0011ec92aae0008f68954f00046d4464580021912551c00115750c1e00083068db3000436c45c580021712489c0011225292e000904e948f00047484a4380024cc251bc0011cf528ce0009884944f0004bcc4a2180025b0a198c0010661287e00096b6875f00041d743e780020f9a1e1c0010785283600095e494070004af94a018002569a4fdc00125b11d8e00087628ffb00043fe49db8f0a4a6467349b5877a37b24b7c7770eea303a4a3c42b085a39da490cdd11982370c7518d0c921704ec31885471cc5239e3b484331a3923860a88de29137215c7c445198a321532446c8031c3121fe4ed929890ef151c4b74761b07e17ca2e8c0010f261d443b085d0909b1d443ac87bc909737ac256ce630a8e38d2151c4ad13461e7c17182a325f51fe63ca975c8fef2e2c5ae8bb91d3a2ec22f0d7f3204251422e8c5d10bc11d2e1308606887b10f43a547f196ee35446778beb17f91fae23696528fc72f443aecb7d10ae)) (q (ReplayFast.packedGroup 6 0x271a34cc673192e2e2c2cb8feb1561116e5dc8c971aea387c22d85c199ae2f5c692445b8926125c654440981b2090404786b508124a72225c8030b811026243884926150a763bd92af0f79046623a9652811f090406c931902320a74410946f32b21a8cca584312b8639345e78c971fd6363c71a8409091a5fc47c38ce71a763b7c047429d88f64c6434c844b0d4618042b39945053a10c46c78bcf2fe22c14425923288971a6423d93190d6a19cc34a8e17053a10c464b8feb1b1e2f3c71a85a3091a2abc22588f319ce4d6464d444b920e25cc2259295002510267f585a2853b2eec66c8d771c0238846438ddd1c8a4d6447a805c8233090406c847b2632272434c886908120a74ca287d128de31ec35195c30232116a23dc5fb17f90a7634c840926a221a4ca2843113924c6414e86b50c02159c3e891a3246e48cc2b8847b244e06e40e581cd22c2437480f8ee3022252d4959447ba6421e4441a8c9708f51f463e88b910cea2e8214ed3190d460a7222dccb119763bac663429d8ce6272414e8c97174e10e46d144098d3221a4ca29319081251bc35a9337264217ec40888f1192e155c22d48f18f2220d464b847b0aae26f223dc46313721df41ae8a2715724734c8044098ce6102464b845b91e2165c5c58d491872328c1be949c88131a443518673192e1e4498c82650b2e1024ae1845b08f626f65d685970702310a23dc60b18aa26e45ac94130efa2cc44b9847b0f7923c64788c5d08d230da478c47308da3282434cdff0d32651498c8bb9192e35d470f8c8519ae11cc24b935917ae23c4681886929d11a66a1286a30d3110e6a5a8439031a344a2abc55717a911ee384847a8d3363cc25b8365272919ae5a58b82823319ac63b8699170a350c6ce8c630232367a34cc66b18ee1a645ad8c731f3e325c62346998cd6325c3ba8c7704ca3faca5a883b1826344c56582fb1be519ae6ad8df118ea37f45d18cc908e64d649ed8bae89330dec2398bac88b7207440d8da6881331547f58b8321c62f2c1de8d00853b325c132cfeb1371053e61d8b89008e2f7a06cc0d91cde036470b80d919ce116c0a780d904820994204829d0ce61a645bb429d8932205c305928d053a12046ca818b036619acba9860710d6260c13089df1d6636f473194e11bd6644c72c4409881217ec35a8673137a36f440b8c4b2611046635b8118937b182c6a58c5f16fe4a544058bf6881312645bb8408893312642518b7e8813182c40b8409251a36646258c7088b7036422d8ce68ccf323c33380368e7f4a346f5445b84ca053c06c82410c1631346c78b211bd5053e06c8e1701b2339c12080d9029e0994942829d8c162f3c9358d3a84cb0364726414f8482036422d8c4d137a393206cc14f06863644bd6814f0686364414e824104ca2bf439f80d915251cfe39f87751b7d2bf66c8896f0e7e2bf45b58cbf17d2166c23a978710a666146574afd92de1cfc446896f1b2236fc5e88c330b3611d4c718853330a34f239fcd911b7e2f4464e8473077a165c6f686730d3109960a783431b220a7412082650e7e5e8c549cce909160bbc3058dbf0b3636fc3ba877d111a4e8469e838108d253a462098e5139e204440d82d11cca5fac56e8e5a8e7f33a497c8d911b7e30cc23a94e9138e4a3c9e28d3c84cb31340e893ef0e7e65b486b84311b222234674896f0c1636fc59e8b411bda3274619859b08e60dec7198da1166e04a44e789cd0ce624dc4a888e90d6a64ec1d385e90c36468413298490a5e590a39fc60b111a36fc6f68ca70eea53a459b89cf139a19cc49b86b50bd22cfc39f8ce9187e529c72d99351cc91cfe6538c3f08623644619848d155e011c69e4343829e0d0c39f8bab0482223454992851a352a4e66798e30f92306239fc14f0686090414e995508b631346f68d1b1b4a223463f98f108da06e4cb08cb71bf50d0e120814f06861cfa547c13519291cfe5e8928519d2223469e98e30f9230ca1a1c14f048236fc3ba829d189a37b4c7884630372121c59b8cb70d010a76727814f8686053c14e825d0932128c5be429d86860a740a78cef06860904041c60b04ba205c94687a30eba215c33f8a8f152635246a994390bf61cfc3c480831b0a570c6bf425d90ae32d20a7ccef19820d0c0a7825d199612646b0425d891e3714975885710864c246a48c8b1805053e677834315fa090206cc48305ba1df441b835d144e4914bcf81b71b2a512c06c87e7248a0d743ca877d2a5e053cc8092d523663ba412e4cef86864bfa671c19b30ad33061a1824125fe0a743058cc10eba4bf442b926b1969330657e92fd10ae4c0257ec29d0c16215c62691d5251a354a14ec8571ac1096630a829d04b1143e23a8bf286870904942834288b711f441b819b0956116cbce845d0a22143c34787e70fde0c9457e821e868709041a187c98efa0dbc9e8848931e21e5416d92451d2664a418b434384820d0c6ff855b0bf63134a30868b1996345c5d381451bed156e68b8ccb093e30546e38da30eee11bc16a867b0f910d0e1208ce319820d0c1ddc3bb09425b045b843438c16200c1b28cf9198634342fd93d128c21f143bd86730d161c24677855b181e0d0c1c08cde9a1b30445cd867f17d533e64018cf30bf64f443e2877b0e12341c1a18d2c99e7182c5e19987195533be5c58beb1815) (q (ReplayFast.packedGroup 6 0x31e486385a307060f3c584829d04fd155e1a497a92f9a437c0e744a79fd64944a90942b01be073c01597a92faa0e0c25343599fd61e542b083590cc60e3c1c68181191e178ca9089e5039d12467f581cb037212342ab87e286b31e5492884b309221584705982506b2112e196844a8ac3164c8998de689231e5490484908aaf0e0c7f5879524a2129c0bd97cd0966198c14e803100560bec6be973d01be07b41f683cc894f129c1a444b382f657e433187ff0b2644ca253c795241208e419684918f8a35f49c497013049112e19497ba88131f14b8090fc84930204124989f09661a8412042498102319c0408249092210442578b9926d22e5c225840918b5124625798ac88972e5c9b48c8c8493020412486030c02484ccc742498102092435a837301b10c76243831c86e70d9499d84af05423eda124c24901010c4e3c985e284cb118c3ad42498d5a0d94cc797010f8902060488081049204ac13280cd0d421ab49a1920928de11ec9908ba717722e2c7f5832d15663a0c2ab859684cb0244124812b01020334350946f24120fec356948b266e4c8423d87ef26860cb41a481b303720f2c13290c68493020476180810fc602440408655010636fc7278e37089633a2041c85725fe32d46b084a3010502060488081241211f4a4f84a925a5020604080910d420924189936917a10c4e09580cc84934da4a128dbf019a0c4c3614081812202049048490829f1f14b8085148103024435686a10caa02047f59425177a0dcc5e8408181224824356836526763fac3e28d7d0eca1dec3849701049263f428984631392123c41d89c7251e02040a78dfe81031fdc33f808089230d94a4f84a90e1d11ee6be93a6889b0cbc6bc86851acd00866e7802086eb12445eb437386e6113423d849d06e911ee62c86791bf511366858d21089719e4a0a9443162d0dd640183812526011c60f4373995e333c65f8cd517d2200c33c87288237438c4dc8c771076271c994811b188a3564986866e86b31e4c2b2432f8cfe19e46b7423996e60d6411c42fb8f9e1ce43e78a110cee19fc5c942359f0235d208dcd5d18ae2a0c67882fb17fd0366351808f0482036408d8dff046a129c1ba832f0d3d08d63398235084262b45da848f174e345c5f58c14846b1a8c7f589c90ce62f6c6d18ba716a6345a08dc68f266612c4cbb98bf13922f6c6ff8e191b4615246fb40d9811e090411a8241011e1a8c08d868f0d160dd433980d91fd60dcc99d87650ef61104676866a81b31a8c7f580d886eb17c423e84a70eb239fc9b89313101e0dd414e40d99656200c1b2933b095e036208dc08f0482046c11ac421331d046e120808f0d4619cc08d82350d3e1e4cbda844b094e0cba225c80306ca4cec25785110f8a1d943bd84630e1220ec4e789c727564ca4947926f0e8a1c9468a8372881325bc23385971a1633b46364373989e341c6458bf4846b313499984b1317e08d4c788bfb08c61d942f385971b2d08d64b784670469046e120808f0d46046c25786a30d3e1e4cbda8b2b10060d9499d80d981b21442197c8370be211f43a885d126e24c4c9d7837306ea2eda08dc4b1317e2cac258880331e22fec1b280d988c61f147db883b0e120a1c4e78993263a393a047c24101b24c6404782ef0122116c197882128de2b74cac86a3192e38d408d8bcf1a32546c7008ccd1c122074b6e9938865f024412080d908f64c6419786a3266e204470b99451c9a2f3c71a8b050c1636f46738deb252a510c485432f88b6024412080d908f64c6435a86730d2a0cbc7008ccd1bf237245d48e0d02762074a8d887732c50cbe64b811b9b1e2f3c7268feb0dd236f2048c08f0482036423d931908122084a3799590ce61a8cca5869928de19cc41082ef15ba268c0488379070a3fac08d8709065e1f1208dd0e30896046c4788b8b1092527423a8bec8237200c6a48d6b0b2e29d45588cf71f3e32ca048c82105de2b749558c971fd6113429286170ac200c408d80912ade460a226d46f104261e4380867305de2b747f5844d21c65ef422585c108c621245c145c185de543a225c44b17711026047824101b211ec98c84090bd21a8c30093372642159c3f7881110d21704ca28dff0fa22e9c6658c971ac2326468b45c1891e65142e08c970aae212c49f87df1715212e2ab8d490b2e118c47a884b1565170664b85c0927f165c23484f1050246e247ac60b10064c346a4926f12ea25cc49b89512e9255f42988d7e91e3540c2cb45c19aea170470f48698c02121c4a398fd151e0f2a204c24101b24c6435a86730d2a102422d86999bfe325c6658ba71fd637dc3068d1713c60e0416a949d17fd116e12080d9011e12dccbe440981b2325c12080d9263211ec35a86950812116c34c867311e2123c7f5884b0b2e212439b8777281a2fb2425c8f510d2212a47acbe708ea11bc650486990062074434929312b24c94a22432386461f0a478c24101b24c6423d808f0d6a1a54204845b0d321e4441a93b51fd619cc47884630b2e336c42448f18ce6204447890e31092204487188f517ce11bc65548f59662540c5f748f1900619cc3bd87bd0f861c841b3910f154e04d40e7818b295e25cc4ad88f117ce2cc44348bf091e31ddc670847508de2fba434c60b252604ec1408630909735ac23495189093200c2cb883b127e) (ReplayFast.packedGroup 6 0x130c7f584b726322c1c01180290b6216942ce8791106a123c19187650ef6281c33a8a952a0629dc5ca8a18945701e403e8695047a198c35a4a0795c2281c2618feb299620045358a2b31c6295254fcb3b153e2a665a1885715292a4e348911284772b0411d91130d222d0a11dc05500b62a8459d885726762a5211ac7950469087e02a8057047612ac0cd821e951f41e48f885b523e5292602c80553175267602c80550f2a0d1a460c8c1242d264697b8dbe901b215c6bf4687af5a358233ec6870cfa39423ccd7ff21e2077c0e9916085f3343c2c9931b0582209c3cc984f0cc20be440680929183420c2da921a9033103406c47cb85de38943fe4303860635aa2adc55b07911f26405981c8b7f327c232cca71a7e11946c944f7994e327a220cac30ff9036606c8c9a8867182c2cd946481b332142198c8101b23174984885b193a06ae98c80cc81b306ac64e936901b231a20d5c433284e320206cc4331902110452481ab18de4f442fd868b01b251820d5c1ab189e1dd42198c812632327433d859b09ee09342d88441149216fc5ae818d17d64a845f08463133a12bc3e445bf932264645fd978f011d13de0d58c4f0882292424f84a109ed10ce0d58c4f088229242198c9d26124da433b881518d2505443589df267617ec63799071182127c27bcb5d17f630f2219c1ab189e65145ae818d09ee10cc62e84690f9616fa219d94516ba13dc0d58c4f031a20cc7c88975035230f455681b5313e324463780cd103216743b48432835306343068381093a3e7c41c81a88b7f06ac6279833299630f227bc67d0cf231bca0c8c80835713dca358c9b03562a3a27bc441193606ac64e819b2612129c9b441ab938216fc5ae847d18ba216c06689b3263230f42188c81092e04eca7384c3035613da547d309193928962d3933e94275c4cbd44a1181e239524f1d15f03d6449227bd31f09ed26f616a84a108d63efa05fc80b0c16205c1bd80be937344ac0e991a88c93192431e948a936b280431a97cc92b31dd47e6493f823a520a485c6db1db20eda1e1c11702b25de41e148f5877e57aa43fd1330ffd21de0c097a912c2045caf692c70c6a2b32434d5a52a25212e1da87fc87b70f6c424c1632a2d0f0e31a83c28fef353c6bc86751add1fc6072928314491f862c88f488b931724a3347d9aef21f623efc961022e5ea41f983e90fc21f6631a87fc8fa34fec51395208f9f0b345db47c7a33a40242d3919e8b7316e484792350b6a48ca2dcc5b9211616cc84645b98b723b3a3adca992099038e07580e320e11d2e0b98f7c8e730e4c0ce944a8e531e5473b910f0f8513de88284f7224d116e350845a8e4b180cb11470f8eea31dc41d44ff89fe1232380c4a328711ba65c084a3093a33fa370c11507ba04f2361c04d01d600ecb8b46998f421e6c96b466b8b26024c16699468c9328049c34617a83204ac04745cb8b72172a2f1c05727d917464e68951139e24dc9d5860b0eea200c29894e126722c7cba494d50c360acc2be87d88b8309346b5447988f237d22adc1cb079902fe05f887e8aaf4b9459f453988d24f6459b89790e6e21049ad45018b3a1ddc9a289c7164d13d638d93b32bd61b8214fd86900b60a7a253d219267611369fd8a428637128433f90e884cb1ae440c92dd13850856280830a82cf059c10a84df09c6462210ac167233613d48c64091849a3b0a041c0910105036632f866119290246cc78365084e10a473b933b06e61f14a6280d90d69020e040809104ca198432f86ad0d4219547f59373221e1d943bd880f06361f8c10a80831b2238643a58c33169237b210ac2150fc50c6e3e2877b0e9e1d3492087ff01b64d0458d8fb70c92133a132c0810122198432f86ad192a1f1c38486ad0caa4a1499d8feb0eca1dec18d8bd116a209945cd8bb90cf6156c5c58b3728ae11bc69642658ef61c241328b8686371ab499d877b1fd64a1432a831b042b11345e183bb042a156c401860b198633ca10aca13042911366df8bbd1c32396c046945686371ab499d877b0eca3fac9428b8708c6121c4e4883b139e271c9d59329251e0c6c10a89711d690c6e6df8bbd063661f470c408d8cfa19fc6f640818102532c046424999ea11bc600408d8492023476141ed889a2de2046c08d0d460204633867304923fac0f6950306320d6695e8cfe86334bf42378c02846b4dc41a041ed9fd608d4bd688571b7e23c4727411b88ee300a046c2490fc61e541ac86b50bf60bec040808d02361df4922835d05b606dca978341299e0fe42ab411b811a02041ac8c670f2a1ad42fd82fb0c02180c12481ed031606cc2818f850a720c642d18fb1218e3cfc05697ad0ef6046a18cc38307962c242118e7683db1e5417d83192f52073cb599521018607b417283ed07f24a441a085a31f62283218cc79505f617a411c83490aae123c19680c501be1d343bd802f0056203c30b83e70f3a1fc46c88d611aea1e34a07408d81020d643ca86b50bf60bec3008603049206e40e684a705d61df4b05835d05b60c641638557114e023463283f915726402046cf3b1f2a02347c1455784720d2455c8ef51e76074c78b44a788c61ad42fd82fb094e215c11ac2351ac1129e4b784919c9e26d470c43598102319c35686a10492020424887e306b23fac3ca920924a2129c2ab81b32d8a)))) (q (q (ReplayFast.packedGroup 6 0xd7416d98b3016261242f48fea894f1f3460c877d0fd611b468d9739094d1fae3e68c1909121df43b888091076273c9d586cf04c20c7a0c9c1931b7d1f36c1b8da08327036499c898912aa2c7c0938b1d13064ca4bf480990a62182c4048707124a273453a85430b3604942bd80ef00761dc435b883111e2064c6d08b471106252445687cc83274ce44c48955163e049c58e898326525fa404c860b10121c1c2a1859b024a15ec077803b2cd2220443e888510ea22ac4a685f32fee2d1c3f5819291e3036499c898912aa2c7c0938b1d13064ca4bf480990a62182c53a85430b362024092857b01de00ec3b886b71062018c44188ad11e259a44408885129a17ccbfb85b70b66064c437851b05ae218a478c0d9267224944e68da11cdd1f3699497e90b3620c43e6488381de00ec4a588830be602d42db85b310de146c16988648f9b5fdc2db819305aa21ba383c60b0a622c7c0b6861a817f19fc05f46518aea2892275c64d0ff64df21f1c6a50d42023a140c8f113421884a65879f195634ec6928d11103a183433a996312e623cc4ad994516e204ec3188541050220844d1929d0e0e123c67d82870ca20f8c3e684eb296923c669289a1299632ac34e8b711a762ca44b9895b162e195433c88351ad2023c67d91371a2e091ca5a885b11e2118c4d4ca4b01992686a138d1c933b201ca0e861a93370fac5f2466da95e19b42cd8da2802f005c4b2494787060bbcbd48ac907e60f2a489c42304ea2f92482c82b1599240e16d835d098e037498846338d1a663a2d0c1533071065e263823d0bf61a4c05595e7265e065c2d0455d89025cea191c07724d212bc61795a10c6615743f387f505ca0c8a45ec68b05f1228e0f99388909f058c9cd814285f3157c17c4823a2f24654076900e8f9705ec25c402380461f2a335c0230cd5116e011845a8c2f008c30b472980461ca2098c0230261020e01180828f2f008c5fd434380460d0a2d0c0230b41199e0118666853b008c14e477f80464dca010c02300411d6e01189468183008c060424180460902047c023011d020601180808ea7008c3a9400d80460032396c023272d060e01181828de3008c86c46e380464aba346c0232425115e0118456815b008c056464b8046443a1b5c02306d5097e011825e8bc7008c93645cf804645ca127c023049d16960118e5e8973008c4d44271804609c2219c023159d0f06011899a86ef008c45e43238046244a055c02301550b460118e928547008c523428380463a2a10fc0231cf107ce0118e76834b008c70540938046381203ec023269901ee0118de880f3008c6f040778046373a02dc02319b9016601189a080af008c647405580464b0201bc023006d00a60118092804f07cc87d402583be41b2011c02500462cea012c4330052015410f921905062852011c433004600a40128a491605009621980cd005212bc24780250546009c03b805900aa17ec19183650f2a0d04168945b0e12015c4ee89d91326241402d89c3146a01e45328d3315c601f435b8a6e80f3123c03b85fb00ae27644828029095e240c52f405b94ce28a44818a5280af009c15198a9158100961518029004e01dc02b85fb1492123c25a802524f227fa02bc43300462c0a012c4330052009c25a84af142a27d44f88323303227aa011c027107a45340148027004612d4524807a8047008c151860d004e205403b8a150bf60ddc94689fe80470a8c014824d004e0094011805500ae0744219805b05060694539820b028a01e2141c1d1050600a4126802700aa015c23e973b09520f045e68a5a80b70744014824d00b6009c41e8077004a008c02a80570bf6486434f91228867009c41e914c8783016c0148027107a01dc02c805509520b8c34f85cf068d0a8e02d8aee8507016c0138077160e19dc15185fb15d22154579405b80b6015c141864b0d5a01da1bbc029091e292219ec5a514190c8e16d835d0f2a4e2a151c6770cf62ad2014c027107a2a6459d4027968600a40138a950dc646945964029b28a0a8c03b85fb106a009401180290b4a06945d9805900aa130c19e42a380ee015402b828314321ac41a442838d4601da013c24d004a008c013805500ae12dc1519945034a082c50c407d80b6016403e423b88da3102095c771086501f638d98f480f74da45964079895e296a03bc07904762cb403b9369166501e68a680778476651450c8077328a008c141802500fa03340d2805500ae01e482585ed096e0dda03cc07d0256651406686a500b6015402b85e30d6a09340d6807b20ce01e41bb86830bda228c3ad81e7213d04ae1418077019a04ac3468323234a2a52191c4b9049a0094011805500ae06941a48a1880fb2a4c560407b95d22a1c42d8af280f32c0c3bf8b0c80ef0a0c411899d15262b0403d879700fa1cb403c807700b6015402b83231432213c378912f2132079c1e091688de31bc4503484f909e1e5c012802300ae34cc57294cb14ae04ec0d28aff031a43d2503d09d0b6a492a4cec84f14550a0e26182829047123c4118283850638c4519482394ee123ca6488232996297c24e899c847708ec59d432380b6016402a8a8e847708ec1918a4915310c8eba38323133b28ac50c4323a6420c8c171899c8647074403c807700aa015c03d807d07821a94105423b84762cec54f93191456) (q (ReplayFast.packedGroup 6 0x37b40c98d0f1b2238dcb9c8b2917a102c63058dbf01b2202429880030166005c021861f09060b743b8859b0d6e20c438580b1025e049c9d597eb29c21df41ce8e6d16ea2734c0b412790121b1c35b89cf12321c3c1bd8cea8163000c38580b3002e120c6df860b01b24dfc40d8113198a3394bf4818b0ea5010e24182dd0a621dc42cd860b05d61c2440486b71062254c4a793ab126e5fac99494e129aa16a43a4877d2fd2098413380b1013203bc0c58315016a512c93a888106f21fbc1c5892b122e0c9c38180430e16206c67240438ee2166c29885a90afa399cc108716802f02cc6df85310ee2005c175800301b229ec53f8d3f032633fc244804312a64eac49b94e129aa09840589821135634e2021cdbf01b2182c05980171a7e044cbf4818b000629ec1758a7f032633fc244853110121b1c30f8127126a24dc49289cf00865382093c24d026d044e29888090d8e25d44b9886b275625444e894e10c3e010e1d2870e802f000c06c8809002e1b2402189c702263704236883a8227010c4e3894f1266000c00b86cb01b2099c364803f06fa02cc17588090d8e166c12a8e1b0c16535458f87070c3616a407783a50afe2d1c43893772cd202d404d97808087000c00b86cb01b2098c364803f01660bac36393291b7e166c0218ad90226386c236825525da504c4e7818f0322183c094411380862b6406c80030166005c6df928f0d96098c364803f06fa0bac40486c70d6e20c40938113122e183c30886651c36166c1be846d04aa113c4e782d9025324dc43185a90b5a220407780b482272b642cd93290fa6386c12a866f139e063c0c889370b5216b42be80ef022659a2093c04315b2036400180b3002e36fc2cd93290d96098c364803f06fa0bac40486c70d6e20c43068e1b122e0954315866f139e21ec0c78191126e218c2d485ad110203bcb34404381b2000c05980171b7e166c99486cb04c61b2401f837d05d6202436386b71062182c94a97e9122e063c0c880430c56189443d812b0c36254c4a88937139a535412a80ef2cd22d1cc31404381b2000c05980171b7e4ca4bf48191031e0df440486b71062182c48b92950b361b2c13186c9007e0bac36380430256186c2be895312a224dc4e694d504aa03bcb348b470227220448a886310f616cc377854e8087036400180170d921b2c6df9329252a61f42cd86c7008616a449b89cf04aa39ba021c0030afe195433980d9002e099c01f837d0876202436385e9008604a4383817312ae254447689cd07520954a3085be8087196c4b1897b0d1217bc5a0972e802f36fc093932900860b5c16c87450e6e03641be80b305d62024363801715b22b5470d846d04aa273c4e693ab11d21b441d583a70a5a05ac1448113022219ba144c8652cd9005e35b88310c1614c458a94e11276572c48b899d1312189449c89550b521c1c077801726c9010e06c86c70086182c6d1828b138e0a22145c0430c16368c3b8859b15aa2b64308860f01b20df400188090d6e20c4947886f1c3611b45a7883b089e27340c888e9165e0eac15c816b025a224c467885f10f21bb41ea8290808703641be88090d6e20c40938043122d049e06c86c71306271c09394e10513386c12ac46d0e1d049e6e0846d253d010e06c837d0166000c404928f00863704236876f089220ec09389cd07b223a45974043a652204400186b71062166c3b8886f0dd6095470d853129c224ecae5987d008626242bf8625127216a407787a50b6e1d8212ac77110621adc2cd886f0f020364994837d00061c2440486c708da1c3c3378ad1139e27340c78191275623a4a7086d107560e9c56c8e0f0a5a05ac096870311260a1c12a885e824f369465f8dc10ede33b45c787092abe36dc38598871b76240c6cd40b39b7e049c70c860b000603644048531186609a4042834d1276572c0218989007602cc4aa870708ce34fc5a3837d05be261c3128f7c824f30cc6df8127049a11f406c828b0512386a145c269069a2c544c4818b1272255409b428981b236fc0428e18824f386406c8127180e02146c94127800603640938a39147a30d40c9c5310ee2166c4048473107625644e789cd275624dc4a894e10b5a5d243838267013215f40779390824f0364404808504d20d342388b151316062c476952729b633aa001c0031b7d049633c94d08007064c06c88090d6e20c42cd8e190c163a942988b1d14ea4ce42a1898313124ca44aa97e9163e026409380030cf2188c312851b122e0df41bf8b4132cd000e70c80d9032620c43058b1d14ea150c404859b024a03bc2bd933913064ca4bf4898912aa2c7c38385310fd6049c04c85ed1d4a1adc32d896b12c625944b689a7124e25ec9bb8689016a611c0f881eb0512000c48b837b06fe0e64145854f0a36217c5638af7164a4c8c530428ba672262c43689830ece5cfc17684fb10b9000e99c865b12d6269c46b8969130626343b387a30faa2b7c178881f0f065cfc169885d082a000c14586f685e319549e4840f2e5e2a6c12682408513249c477876705e204bc1cd83a12e7e207c2a783df0a36014442f828900e91fae2988767010a594cb34812f110218944b346cf8d16129e45e95d28327036440481931c2a368c3b88e1b0f9a129c6b284731076273c9d586cf04c2368c6b284731076273c49b8e151832) (ReplayFast.packedGroup 6 0x23fc4df83952bda3b1c01e86572eee3c8c7d285911ce9080615881510296024c7d283210c82184c7d0820101d203bc75482ff1d0d0c860378fa90562052c0498fa50af6188406082c107f23e641f88f8707fa0fdc1e98e710d7a1aec35c86b7120a1ff4af68ac31d8e3d141d1826f118a231c49388f90a9a1cbc7d084dd176e041479142b181820fe47cc83f11f0e0ff41fb83d31ce21af435b82b10ffa2b3456195ed1e8a3b1c1d1826f118e23e426f872e85630ff41fb8e710fca0ac410082d99f42161c56242b187fa39c41588fa501e603a47918ea9040a2ada158c2c10b2239d479180e506523aa2100c06f1f5215c402980c107e23e1c0338e710d7a1adc0b98f9d15562f947a295ed007e3b1c43883a323a105ce0378fa90ae2014c1e980670d761adc020969b00ea23f448885370c32106c76383952bd9030616083f11f0e0ff41fb8e7100d601cc0b982b1056a04847a28f7104ae2aac1958f9d0182028410089c504fe05d436a809306520c8437893fd0ec503063f2806f1f52019c73886bb0d72188431f81531406052c7d68fa1012615347d289272bfe16cc4a286190be63b1c0df87a301810806293830680df05ec037820105b23d641f88f8725220ae415882b51f663d147b885931e920d6caf542d9840239c415582a7055a0b647c38f451f6620ac31a863b07d2164c36c42d985560ab4131cf872e023eca100c34b05b23c8c1e986bd0d7208047ac828f119e22d4028806f02f6019c1cc81d126d6098a1cccf231d8e00f403397cd00665a847ce86ad1f4a03cc2ba886686970b641e986bd0d7208047ac828f11b224c403786bb0c4218dc0a9863b1f5a3e84b7a85511f4a16c42dd8ea92a5e140c0e742d987a61af435c82011eb20a3c46c89310d760d2c31086370c763eb47d096f505b10d2e1e986bd0d7208047ac828f11a201440378ec7007a1aec1a58f0502220d0e430809903863a1a100c2010d5e3c8a178c2bd00b50b5e31d8fa100a6019c0b285732e3108061fc8f9900de0fc49488f871d8e05ec1e984dd05da0b5c7ce858b05e218dc7d681e5270a22d445c892711f61cbc7a2816504010bc60bd866285af05ec1f88f8707f23e6426e806f1d8e00f416b834305e20dfe0298355abf23e821a1c1d103ae52f478242f185da019cb7f93470af23eca176c0f301e23e947b882bd09710b5e0378ec7007a019c31b863b1f5a3e840f280530ada4d1c079819284c75dd47d24201b25a3eca0c9c6ad1f4905ce73882ab05720ac47ac8fb31e8a0fdc1fe844082db4dac7d241658d761ae4310863b1f4215cc2a6416185520ab47b884331f6501be0378161037e3c8a037c06f1f0e05ec73882a5056a0aac15c82b11ee23d647d98f4509720fdc1fe95ed1216164c1db8fa51f3a00a47a6863502023aa40508e87227e3e820b0d5ed00de3e1c1e980671ce21af435c839502c2233c1478f5907f23e6426e841710ee23ec0e888b9046505860378be505de0e547c3817b07a6019c73888f7116a105c27984dd1ee23e6416184b907ea3e9431a80f3142501be0bd80671ce21f7c1f881d102a657b47ac8a1708460efc02892511f3a22cc7a297012eea0104153823d1f4a2af479140678d7a1ae403780671e4605a40b781631d8e3e1c772816107a60fc4af68f592a6e099a0b0c0671e46058c77281691d8e05bc7c381711f52057c73883c280cf098c03380711dca05840d38ec680e3080449f406784c601a403886bb1e0a019c7c3817302d605947d48ec71dca3b344b092671f5a074410286210c763aa47d085bb10d1019e0df8ec702c23b940b68fa904c639c403382ef047a1922033cf05037e3b1c0b08ee502da3ea4088806700c201bc0af86bd0d760b5c4cb88cf10be0274754819304aa3d6216bc2632f1e3ecc038806f0d721adc38982d72e090b663598fa485af0b24ca642678d7a1adc133426384c63ea40b682d684cf0e541df826684c7098c772816105af06fc76342d381320a7e0dd8e8685170274144c1a71e09099e1378f4484c708f41e9806700c201bc35e86bb0d72098c7548267021a047408b8f051d8e02740b588611f0e23441f8828f1eb1099e1e9807100de057c73886bd0d761ae4aee959d258e188431a8fa1159a153449788d7051e099a131c07100de057c73886bb0d7203e413195dd2b3a4b1c31086351f422b342a6892f11ae0954133cf5907e23e1caf6816b1d8d098e038806f02be1af435d86b9006600ac0a8811701be3b1c2d8816b1f0e0fc41f98f59051a2364498854b1f4216143e78b4c84ab1af4c844193840a03e415f83f12b3e2efc45994f72bde4b84ae3414d96461ba209bd09b025f04bc0f781eb208d04be82e81f521e904a61aa97512731049e2ab989082273e6caaf92690b4205342929794816712844dd40b188ca13da021d4db2e76062c2318852802f3864001c0b305d6000c06c88090c1636fc2cd8531002e0b74241804315f6186c32a80b102265fa4c25818b28960e2c0948127049a0d0a093cd910326049c511412997a6049e11e808e822714c44ba8113126e5fac569877d1cd902c605980170e72120c16e8dbf0b36182c001870901b21b1c058838b2896062c0cf97e912ea044cbf58def0efa0a7c9d18e6c816339bc0588e6501b220246df860b000602cc00b804315f60bac38481131682))) (q (ReplayFast.packedGroup 6 0x3dc403e8fa501ea019c0ac8005013a02647548e87042e45ec7cc82a509c24d1c2b7835482b304440648f23007a074403e8fa500ce1af435d936b116a0dfc42f40c983a201f47d2806f0d7a1aec35c8071040e08241028f051f323eb47548f77009a02747d080cf2bf62224086811710c200f4763407d80b63dc4037858900fa3ea40ac8f231cea01c41528f05040607441028ea901ce0274064888b122a232446982551eb20afc15d82c11f0e3d147d9826f02ca499c763415980fa3ea4037815904070a3c9c3415983a214747d0805b1ee203c403e8fa902f601bc0338231116a249c46786a71f5a080c0ac828f80665a62101c17b0d761ae431081650a9a15447d980730b7609547548f5905823a6a100d6fb1f41070607880530ae2395203ec65501f6162402d8f7100de019c35e86bb02ee39d40388107054a3c1403e94f729062584310802b021a047c763803d03823e1c2d28bc51f663d642bf805104023aa4073809d2559080635e8a1b15f23e820e0cec7054a1ae435b81c11f660b1c3f08f45057a3d620e0cec7005618842c48e710d761ae42bf8201132e266449388c70a9a09bc7d08f451fe228da03ec06f00e23c14152817700b63dc435e86b9040e08147cc8ea901ce070444588d312560a347ac82bf252e3e1c1008fb280b701bc35e86b900b6162408482a71f0e01f479181771cea024c8be82a505863ecc7ac8f450d663ea410089971332233c463828f04de0f547638f99040e258203ec05b054e3e1c037829324ce3b1c03e8fa90f96480415282c31e0a080c7a2429380b60a4c0bd87cb01260a941618fb3055a3d12153c2c90695056e32a808e80fb1954149405b80de016c03e808e81831af435d815902b604340e8885f2e1d01f602d8f2301823e1c7d2817b0b160a9c7d982cb23a601f475481011d0e198c35d86210c6e18ec7d68fa122022244b7a42a782f603cc03780670d7a1aec15c857d054e3d1416180291e9a04047548e87009a00ecac6809705ae217c0868158854f0ae4037803f05ae48049338f051d8e080e101826e80b703047c3806f0d721adc1538fa90b1610cc02d82f11f66465c1618f591e8a0ab49338ec7057b0e8caba42ad807e1ae435b816505ae179449742a7820a05dc0608f871f4a1af435c82a722fa00a47ac82a505963ecc1009555132d0a9e2bd817700de1aec35c858d0b023ecc7d08201132e249c2a6976d0c42263c7d640c180de05e416480c1114e162c1498bc71e450a4e11580fb80de023a060cfa500de019c35e86bb01c2041407d81011e463aa4743804d012e00ec1498fa90af60304433885f021a1b0c0e894508527025c03780670d761ae43f98fad14e2565c10d8f051f323ddc1aa40c180e6040474380fb1d52025c0828f2301c205e47d2806f01823b1c2e58fad05260d8c4af42939ce20e54177864503a20844af88f04818301bc73886bb0d72258493381d10c4257b417783b114063e842a688912d9d01be03380c11eb20b640bc83ed1f320a4c7ce806f054a0ab41548fb31ee201f408280fb02023c8c7548e8703c23b02037c2a71d8e00f41498f9d05b205e40608f5900a201bc7d483d300ce1af435d86b9051e236446788d712620af416283211ee20d2c7d2857b2b1a21cc74380e101e603a489a8f231d523e84102952f0b62152a1a5c5890212229a190c2d9057a0b141e986bd0d7203047ac828f119e22d41538ec7007a0a4c7ce83ed1f3201440378fa900ce5ddc7d285891cea229c791810301fa13847438ea903c250ba15ec3d30d7a1ae40608f59051e234446382931f3a0b640bc806f1f521adc7a2908105d60af42bd857f1f4a3ecc04982cd1ee2415c17a8e86857b0f4c35e86b901823d6414786b705b20a9c46c897f11ae3b1c01e82931f3a05e4028806710e603842d287151f650a9e16c80c11eb20f4c35e86b90d6e045caf69587072a3d14153953885270b640608f5905263b1c08b82bd054e561c7a2429380de3ea42bb80c11eb20f4c35e86b902e6248c46b829285b303047ac806f1f520f4c35e86b91f0e0aac14788d1123a0b6476383211f3a0cae2bb817286433e1c0608f5905560f4c35e86b9051e234446382d91d8e09bc7a2929100de3ea446c897f04023ecc2c686db2ebe00d429d426f8d7a1adc1d1826e85b301bc7d48f8707a61af435c80c11eb20aac14788d912fe08047d98e71057a3e74af6858d17ca242c16386db2e110af61e986bd0d7203047ac828f119e01440378fa900ce01042bb8867037e072479182b181d63a1a100c6b90d6e0ae42bf871481830fe47cc83f11f0e0fdc0378fa907a6019c35c86b701823ecc15c857f0e2a26644bf899f123a240420e841b09ba136c1ca8f231ee257b40bb8105057a3b1c01483a31e8a27141828e8702e63e742c085891f423e940298a3082e71aec35b86190a6d03061fc8f9907e23e1c1fe83f707a639c435e86b7018208047b884db02e61ff45668ac32bda3d14763872f0746474447c417387fa0fdc73887e505620b641008f7101820b041fc8f9907e23e1c0378fa907a6019c029857106423e9407a81731f3a1484aa98be51e8a57b401f8ec707465802190c5911cea3c8c0788173302a3e72158c2011ee2030416083f91f320fc47c3806f1f520f4c03386bb0d7218843208fa100a615c42a6892f124e) (q (ReplayFast.packedGroup 6 0x30408388d11b16231c7a2826d05ea0a7a007c01d1dca003c04ac1d303b6077c7828ea92eca3eb2007c593001e3aa47b780fd1f0e033c4678236801f06040498f710b260074772809506ee3d247c3800f1eb1025635e86b902063a1c04a8f59042a0a3204ac1031d0e025c00e8ee500ce1bf404a85b10bfe032ca248887046e3e1a04ac6fd2ece471c01a86212e060f4c7fc814280b7010400e8ee51246246c48e891111ae221c45b889d00b63c8c04e856b00e601b42bb85750af215b47d48fa51f663e8404a8ec7019e03f40818ea91d0e076c1854095913e0074772804f0d7a1aec08780c910be07440ed809514363aa2067c01d1dca1af435c818106ee3d247c38b6f1eb1032600e8ee52cf202dc9c283d3072a1034bc78f86813b016c791891b113e2444020801d1dca02747d480e501ea3b1c0c080c901e203cc17680cf1ee23e947ac8f05001a0f6c7c340c981ea3b1c020891100b63c8c072809d1f52247445b801d1dca013c0338075054a03247b882b5055e3e1c7a283bf2c66134492740c9803a3b9402780671222010403a82a5013a3ea407a8ec70302247425c8fa501923aa47a685931f664e4c07d40c9813a3ea407a8ec70302247c440891b124e010407f8fa10192040414b8e8681ff1aec35c813c81eb0104488805b1e46039404e8fa91236227c493801d1dca013c03386bd0d761ae4087885f135e1884082807501fe03d47548f71012e3a1c08081111f0e00340d28fa50b0a3e8409ec5b50a95044600e8ee505560f5c7ac83271f31041602d8f231222227449188cd003a3b9403580f101d603cc7b88e871f4a003405b8f87072a09bc87c8f4481ff007477280e5135e1884027806700ea03d47b880ff065a3e6207fc01d1dca59e41ee80fb86523d6207ac2b5056e098a072c01d1dca013c03381db03ba3aa47cc832d1ee203c403a82a9066e3d6204ec05b1e46244444e801d1dca0274763810f0c3256aa067c0eb035e3a1a04ec0411236244402d8f23013a02e60d98f04813b227c00e8ee5009e019c35e86bb1476074c08a8ecb0c4218a409e885f1f5a3e841e9809d01323aa474385d92a5e08747cc86e11eb20ca49588f711f6603c415b807480df0724743405b9236010403780b91f52186402d8ec68173248c46b80c1123e2204488891b00820074772804f00ce1af435d86b31f4a033c070810501f203fc03a8f711d523a1c0b082b5055e02e404b8f591f0e3d14175885f11ea043c76340cf8d663e940c2892311ae030448d89270082007477280c91f425cd43548fac81932444491801d1dca013c03386b90d6e161445982a500ea03a407a8ea91ee2474c2f28fb28183007477286b90aee15d42bc856d1f523e947d98fa1030a041c3f081831b1601f67ac8f8721563d12037c911113a0074772806f2aa23b1a037c91b0082016e00e8ee5009e1af435d81bb034e3a1c7828099022a217a00ec01d1d8e06fc02d401d80de016c0388f05003a3e7402086bd0d76044403e82051d52013404e885f12360cac3578fa880fb01bc02d80711e0a044400e8f9d00ce1ae4a7b862100fa24a47958fa10c763ea430c9565065501f6037805b00e23c14088801d1f3a010435e86bb123a0cac7d4863b1f42014c1a1405b81f6016c791801d1f3a0104037806702f601f48138f0501923eb410c8ea9009a039404e80c0819305ec037807d204e3c14791805b03a200747ce806701923e8469a85b10fe2037475440c980ce1aec35c856d0d5a3e949b585b32cf622d203ec05b03a23c8c00e8f9d0d72188431b863b1f5a3e842b68519122a222c4be807d1e0a032475482171f32033c4218688819f3e842d981928193039491d407d803a3e742b686b90a32245402d8f23041a083c7548f990b760d1202dcf23003a3e7403780670d72016c7d496a7291629c431d8f050c423eb47d081d90ada146449388b50d5a05b202dc06f12c23b1c00e8f9d00ce15dc30c8173123a24444b2889d0cb2550c310931f1e09007603780c912c201f47d2805b1ee21ae435b801d02ee53dca4180cf1302232c0ac8fb3056e15f43d5871282b300ac01880331d8e39c40b28f870bc60ad4137975f1e89033e064806f003a520c0158031006653dc0bb80cf1e0a25847638e71113205647d981651f0e178cbaf96b11e89059630a97ed121e0ebc413970682b325a4064806f003a53dc31089611d8e00f402d8f7100fa3e9407a8067056e0b5c9b28fa8803b016c7b880671e46056445d801c82b3032403e8fa500de1aec4968159291629c4310863b1f5a5bd47d04159925a01bc06489611d8e3c8c01e807d1f4a016c7b880670d761ae47d4857b2df63e840e0854d1f0e1884aea40cf80de032403896a702b63ea2064c05b1ee201f47d280f500de019c0e880c900e2083410782111e463aa47cc8fad09c214f406740c983a2016c7b8807d1f4a03d40338f0501923eb4104821904363c8c7548f9909c2293a064cf05040201f47d280c91f5215ec0e8805b1ee203d403786bb0b66188c4348ea9040a023a064c05b1ee201f47d280f500de39c40bd80c91e46059478281591d8e045c93395ed2bf65de431a83c3076e3e847c38f4500a615bc859416583a201f47d2806f0d76565c08e9201041a3eb4afd86211d523e84b7a88911149056601e80c91e46162c0bd81d100b6) (ReplayFast.packedGroup 6 0x2045bf41338d4a1a8412086a307c619cc0e881330d1602046ac8d6d1a96358c6338feb19fa1bcc602831b031a26f46c3897718be49a4150855508c62c242ec864b046904ce35286a104821a8c1f1867318ce3fac6c7812da61a20f4343880324de21ac4e88cfb164e300a08ac059049a5932089c5431719044637187c4821f56d4c3f87c4808f594c0238c26821b1dd42cd8b94821320cc4db4107905613aa082d2ff1c99040e21d930281ff1fd422b40ab8156135207dc383022503d6403870681e706d430b40f1847a338a076c6a508b5039618a8f2c819f0bbc71d40cb89564b12064c07902650306264830e8173397400b8e50816f02dc251849d18a502de5ab849f16c102767e58ef281331fec3f793751689025e2868e18812b382468c8c7d06ae305a049cb1b0bb901f62c98f4880eb164c0d24073825a4b449c2406f811e0904bc282fa80cf023c1208147053207ca02dc5b10fed0116bd48961120a57b2020c3d52cea084c589401d8daa5ef2007c11d041a2afa006c00f1f52025400e8ee5001a3b1c08780411f3a011447188a92df6016c2b88fa0808b011403786b11e4500fe2fd8502801f0034763804500ea3c8c0078e8701d601cc01f8fa1003a3b9403386a704623eb445a862d1fd901d6359804480e701cc022403f80823e7428e8044801f01140068ec7003a3b940078931115200fc4d7807380de032201fc04500823e74b7d8fa1003a00fc772400f80823e7402296fb1f425a64017800f1f6615cc00e8ee50d761ae42a6803f8c5a02e2007c04500823e74ba782eb02060034763801d1dca54947a2800f1196226405b83a31f0e061c1e0400f801a3b1c35e86b72102560c7ac8bbf1f0d00360208f9d008a162435e86b700e6060404c800d1d0e040c03a96990a7e00a47a280332d965f5417594ad04da54d4067400d80823e740398181008a00340078f7101263ecc2b9851d1f41003e00680411f3a003c7d985730401003e04c8073030201047ce80450b121af435b803f111e003c01480cf058e23447a288c716f500fe006806d013201047ce8073007e01142c4801d1dca013c35e86bb11ae2334067810701fa3c8c754806f012e01f445a800f1116218c08697d504ce3e1c279924e801f01cc006806d0132003c022407d808a01047ce8589013201cc46b80cf01fa3aa40838f2300de3c2a006c09900e600fc0208f9d008a162400e8ee5009e019c04e8887119e00347b880ed10e6267c03e8fb3019e003e08380fd1e463aa4037800f2dda3e842dd80b98d4e3eb203ec0990d721adc060400d80e606040208f9d008a162400e8ee50d72003408484b922fa0b0c03e409d813201cc01f8045003a3b94027806710ce03ac064409980823e740398181008a0a9425c8f71056a0adc1578f871f663d1436d8a2e812b188402280411f3a007477286270c523eb42e48fa0807f01047ce8045007a3b1c01f8f4500763a1c03a8fa90d722aa400e8ee52df64aa47d0864f0c522baa03ac1030b12060413b8028808b3e9403a8f2301e601047ce801d1dca019c35d8095008a3eb411888b5124e0fbc1004045808a1a847d4409580ea3c8c0228fa9003a3b940ef86a11f5901d60208f9d008a3ea42c58fa5003a3b9402780670d7a1aec0c281ad1e0a04540e18e87007603bc04c886100ea3aa407c8029054a21c42b7820080eb0074772811503ce02e2022c0751e46011404a801d1dca07ac04e4095835a3c12022c0751e463e940228ec7003a3b9404a8115051102567d280751e46011476380cb1d52025407281a705a63c1204ac01d1dca189c04a8fac81cb0074772804f0d7a1aec47188a101ca2182065cfa500ea3c8c0228ec7019602e4072c03b053d02e607480411f3a0074772804f00ce1af435d8861017222842d885b5027e3e843109466819701141458ec681731af435d8c2c808b011404ec6a51f59011600e8ee50af601047ce86bb0d72189c022820080eb3e942bd80f300ea3b1c01e805b00ce22fc072823080b701047ce801d1dca24c402d4075803a3b9403a81d3017102560208f9d003a3b9431086292d3a3e8203acfa501e615ec0208f9d003a3b940338231116a249c02dc2010d761ae4314854c808301047d4805b06563b1c039c01d1dca06cc78281bf1e46023c1e981c905625aaa020c041032501be00e80951dc901060378ec700b61aec35b85750a6a169c74380411f0e070c7918073003a3b940e981b71e0901ce07986bb0d6e016c2ba85350b4e3a1c00e8ee5036e3c14af896ab081e4812020c6bb0d6e016c2ba85350b4e3a1c02081c31e45010635d86b700b615d429a85a71d0e01bc763804101e6061c00e8ee5009e019c0db8f0503a601cc44a8351072a08c445a88b9113e21d442482a507a610d2039c1d3009e22dc4508871270a212415284d12a1901be02d80410d761adc0398fb30af214d40df8f2300de3e1c04e801d1dca013c03386b90d6e00347b882b701e201d44bf80c18f521c4a037c1bf1e461aec35b805b00e63ecc2bc85350302010400e8ee50d720ae40608f7100de3e942c78109097245f41618f591e8a42ac38a897f11b103263598f2281830074772804f00ce2842039c1930d6e1aec02d807300de14d204ecfa500df169c037407383021af435b807300da15d42b68fa51f42024c7b8800f1e46))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c07980970c1639bc446801b049a04c432a818b037206dc0d985fd12b25fa472d897312a2186c295809101b251fc03a846f1a7a5d140cf819d0c0e02041398b0f006d02463d180f3049a069c737813108da11dc69e80752e8a0244040836906da197c3308028835312c475b90410a21032e255847d0336007ccb782c90195069e35082408043197c3308020803f093400f413b849a023a09bd3231b0903ce3d18ec301e6216c0d3813711ce354a09bc7a31d86509c0d380f30ed2216c41687a31d8635ac09d8b7d0d2a1314a3781370316361430686750b3a1b04338413b81e61e8c2e180f310b635ac341915d196a04ec40e81a70f463b0c0d487dd1b0906a62ce860d0ed220b42a386bf12ba18c20d3c7a31d86532c079885b19f61e8c7618cb5034e35acca29067026e19e40d441a78f46509c76140f38f463b0c0d3869501e5069e07987a32ace3b0a079d0670f463b0ca1394cb0f3e38d485b8ce7103a03cc6f58683034e4ba426182e3104204dc2568e630c1a167431883e112b9069e673881d1b1e125c69d838103f604da079c7a31d86532c67394271c6a363c833869101e64d0c1158d3b1c9a0e0424b860d0cf2063468288af099504de3d185c31c9904964068e5a81df33a412e8ce680e301c4b53808e81d30e0424e860d0e82049430698d4804f0bdc09b802720c5038624081a701c1039e073905922c2078c8a040e781ce41a40ec908e81cf07540f791a281c30e14bd2406da2c2423c0f3912880d301a495284210d1a1c8496a40698e3a1c6c13192d4800301a40368f7301d2027c7ec917f00da03a47b980690002470479d80e12a5e5dc41948325065a46148d7825301ce0bac18683090602287c8d482b123721c146dc95951a66234421f88c7229653e40d790be81cf01a4036952101d10386034806d01d23dcc07080e386ba5482070c06d01d23dcc19691af00d246ec00091c1039a06dc8d4985b22965484c7c9423087e1e9c103406d826601a4036919501ce41c402080012c1501b60348f3b06ca0d841ae8aa280d301a4036406b8b065532034d00f01de46ec071882300023cec3d187b900d60c941948a0d065a0d848c291af00d24fe4291980f2e3501d66198855186101b680780ef026646ea035c35d104501a680780ef2376208c00091c100da01ac8dc8db90e2e265c46795950522094412983d507ba45fc8d1910b054e3982020c09f2e9d00060208823232a039c8389521000241c40739195008301043dd8132800301a441180411e760b6c2c881b7000207349fd955d0d5a0b1c10f808e8003000409940699e76010416d860505965c34510404180d246ec7b980e901de403c194832d230a46bc1568305061245fc8d4807523460e7c269804080eb3dcc1ae80e100ea0902158c32d30b649d40ce95e900ae13f2156c0e9237603bca90900e81d33d048dd80e920e10aae31a8904854b045c15242a985de212a152c7d924cd0a7e17783ad0ff90a5e0b4937b2cf10a4e61380171849077e0ef8ff4801b11ac006876c851f1adc298859b0ee20b543058833069a09a416f89832b962114437428d8006396a145ce07256a3052137d08f20720e8c83a4139807e04e41379371051611e4136428b84de023a144c02906ee4f0a137c139070a00fc9b8845f0f8a06cc1e58eed293e0a2209cc139070a06cca3c4139870a0bbc1e583cf04de1164216872d027109be1c283cb043609bc144d73b07f509de1f383fa84df00fc136c12d0d6900fe358803f04cf5cec0474263885a10ac014425b825a4cda12ac2e9006d00fe1c2803f07960f3c0c382c503e500fe0c0803f03e5087616693c2807f0e1411b8181043a5f6c3ca82e3068200fca3c4237857e0aec1e4421d8972086e16487da8433108c2128028842b1ea43d6926084270dacbd942118d721e2440984471309083e1c698b0820b0414727412f825e07dc0fc81f1207908263cd9356840f34e45e48d3684073c3406642019bd64da46f6409185ba62bc995809105ba62bc100932b0a2a3b0a100d5d1062a096ca3682dd265662bc76141ebaffa42c481581df0b29076e4f1922683830f1c1e7838307f506960d284970936124c6758c671a7d06966c9843718ce1bca0c9c43d0e762f4a00dc01b1b7d06164c88dbc830705345b18b6482e746ac853912c82db0dacc73416589c6454a0b0c02b006220ac470413f8aaa0a642e7413d847a0902099c6ad0d620902096c3e3299604cc0968e6e826704b41f186a50d4209040998d91025a0f8c35286a1048204cc09e8673027d056635286a104821a2c6268080827f1a1c4c8859b252a165c4ba846308ea11cc23493ab126e30cc64e8d3d0efa11fc16e9410827b0f8c35286a1048204cc0968e4e82675f2498c8080825b041409f813d0d4a1a841208c4d0eba1a8c35286a104823fac09e868b189a020409683e302661b7c70b413f827a1a2c35286a1048231340408dbc827b04b435286a104821a8c1f18857027a2f3c6de8e1702663fac36f413d90ae0f8c3478e350c1a20546f5928d092a04ce6338d3a825b04cc096868f0eb904b6099813d261a20f435286a104821a8c1f186730d3e3564334813f0d0e35242cb8463265a3fac096413fa61a352c6aa878d10d625d46338feb19fa301416a88c30ef23f14c86413d8d4a1a84120868b189a) (q (ReplayFast.packedGroup 6 0x5433b8d90823335f4088810e8227004c05980ed030a35f4008823d03a208fc08c822102c61c44089814e82c71f140e6952122f60b1ca72414f802208f405980ed002608fc08c82230c4206143e28d7d03a2053c0a59191200e169c8c7810f0da61dfa0a7d0ef0f8a35f48908ee11e06043cb7d901128e21b5c36d87230ffe1fbc13b855b22ce44520a5c1632de608c48ad9001116a5becb5089270a2e052a08cc18526e21f146be81d1036606e40db819b0e2262bcc1a807d00521b8c33582cd058e043c2d1879d04d63c0c88b82972199044e388862107a620ac8088f03109e464404dd0070b4e463a009c011047a03b404d86ad1afa004c11f8113011204640a984b1318208a208cc0ed0022044c044823d01360464caa97048297446cb7991572dea455208cc0ed32320042089c0ed002208f404d86ad002608fc3e28d7d00520b34c8c409ba8c2023c30186010d1a1a6a009c0ed00221ab43e297013231004607680b30026044c04d824d01062f3c07680b30026044c04d824d00220934a30808f0c061804319409b8136195435786ad1afa482404081850326385ca2b84091b0204463ca85d6813706143f1809b01021ac4123824b038607140c887c526e262bc0f6867f0e121b8c088409b830a166c3f181931c2e064490e929504da069473789750bd224dc04d92110b52043c39898bd1c5e50e2089c0b3020a02cc076824d01063932008c6ad029e00440dc84b32181004e07680b3002617ec3c9924127a21f1487797b32a421d343bd8e570ffe51d42a993892db60b1c0898105049a518428a80832bf206e48608bba82271f143848119022606143f1867f243640642d392108227203c3e28709049a5184c7e85130a2a020c32a95f91636114c0dc80952182182c0898bc08233046412698fd010602e208cc1850fc636440888e17186a02e4bc3855b070a34fa088c6871866046472d4013802602cc3f18105011a03b400980b3030a0444082859b0d0e200c3ba87e30f4606448ca859708c613c40ce85310a5e052c90e91110d5a05a490d8f730b4e530480c88bb2a5e252c0c785f2829706448ca984712ea24dc305859b0caa05c4c9d808f0d6a434c2f481b3039249c48ad90c1031a237c0a595ed05e607cc09c827919ed0676908943d0caa067a0c8c6b1048e092c0e187c52436406437185a7021e4842088c0ed016604f40c89211021e06740cf86b1048e092c088419f811e1ad441586012b7d067607680b3027a0644908810f0ef635f4330877e832302cc07680131c2e04f43f181850a62026c90e86af0d5a35f4330921b0efe169c3bd90191bca54bc0c7409b813618648ca81bf21a5026e30c90d3039606cc8a884f11b1d004e07680b3049a020c09e80110d5a180c300808f243a1a3441585152b7e072c90890d30c32385a008c0b301da0934041813d1efe1e8c3e2937124361e54942933b0eca1dec0879211032254bc80c85a70022368c6cc8dc11b5e004c2cf809b0c161e344eb419186824d040988dea831f3f44afc8130827b04f433e8ddd16ee37ba09ecbbb16aa2f4a099c5a7203216cc80a4131918241fc37f40f38d4a069a059c0b301db003406640b38166032e096989f07c502ce98c879128de4cdc05987ef104a023c358824d048e092c0e281bf0f8a461c14e97a5086256dc82f80d881671ab4904847a801b03cc0068097a84a532c076407585aa167441795b130ca21044ec87468043128400dc18d08a10036079802110aa02cc5e78243001a118c3d1801b0ed61e14417847d090e122469d80d900ea0b5404b8e350262339c065813304021cf473192690a8227dc4d28e4d127a1f5c98393b8826712c412181b92bcd04c640a978b093e21044f08847019719dc726409785aa0df4347813d1c9a025c2cd860b10165e0457a818b1cc60be4100867b1376123c24f96e48167003407987a30036008442a8785019634ec2509433090e122406c8075016663446f5884113c2276cc6c8eb31c6a4c8c73140cb801a11f4079400d81e61e8c00d802110aa0934726824101e609340108855026204cc247996f0a224c4c21380cb179e003471a865f0d1e3d3485e40cb89425cec69d400d81e604c4099848f2ede0364989859b004221543c287a3019634ecc7c8075001a025c4ba8f5e8267008442a87a3026638d4982850c826704c4079824d0042215432f866102662f3c34781a9217904ce3d180f3012e198432f802110aa1e1433f943910260c8c7314131804221543c287a319ce205c0988e35012e04cc208867f0e0104ce07986610cbe01dcbc94131804221540798ce70caa1e14306862f179e04c4ba28d3a8263008442a8ce7093e4c1470b4091895e2e62010ce4f0f4603cc73780910402104c0108d3d049a04c432a888d0036025c0958e5b0f0e182c2cd81330ed22cf45a084d1033a2f4425a8b9900ea11bc5938853139e27340c8818f126e1db44a885ab0d761af4798861d316e50ba0cec76901e60ef4676846f033e0362010c24d02625d140108080812303cc048946b033a036404887a301e6025c73787691a7a33b40fd419d81221e8c0798e6f049a04c40d3819d1cca0be4c758080833b03cc04886b90f06067469e81ef03f763ac5e841ef8f4603cc04b801b1cde1da4cc1910d1cb60b540cfcf3500e90676a4f80f28123) (ReplayFast.packedGroup 6 0x63c3ad98fc831f306c1b7877d090a1344a7287c304ea09ec3c785c10b5e023a0c1d4cb07c6508a0bac2cd291105c6a29996b28a104e6240813882d71fbc0b584c3025a508a0b5c47d288105a63a8874f0e9a557c3d895a082cb12ec254843082c70d94126933b0eb614520a8c2e31cd615120a7c24d010500ce019802b02a23d2a0a6d20f22da48b40d19022804b07d4012408d811a041208bc593030e00a207bc43b092a4e82071c24908d2143a04fc41f1372459203fc85100fe07640ef407f9ffa074c8024045a846053c04f81d10472073cbd48ec302ea045c07b814d1df60d3c0558877008a57b40c281050d6a1fec30994a50b3617ec30080fd15b607cc138807f0432101c14482ce813f0d3c0e880f701c65fbc0a7814d04723bec04f85a31812508c761409faee2027c584894702a22414309807905fe4dba071c14f28460d3c0718ec2829f03dc1a7823932de058c0e781750842053a07bc34f047207444b081cf01ee058e5cc952081ef0d3c0e8823912c2073ca118efb1d8603dc04f80e302c60b84ad1933501864a94c98416381c603dca979771013e058c19980c30fa21df418b87c105461bec5808a0082c76454a90414d829a058c0f281f12285058e8d381d922c505360a69238829f4b7c0e7414da2ca075c8d440e9aa0e363a042c2b5055e473a02ec80301d201741ba814d252612740428d74829b65140a1405d80ba4d0c0a5405d81d26514339869100ba052e1408d0680bb1e4441a84c329ce270417189a31812062c231814b1772376c7218c2100ba5174a1a414b99c252bc6088c2912ea16741f040e9b28a4c6441a8e1f01d2347426194e713824d0c604818b08c619cc6708c1a81d3182c98c99451762200cc9c8811266e502c94e86731ba614e46b54085849a12dc1b2851108c6614a00dc01b01de614c0778381103a200c2348d911aea19dc60781848037006c00680cd047a200c25a98f106ca62fc231848701b202146748cbd0a92335a042c37d100620b4cad896f1b7e30cc41d8085139a396c3e498bd1cc9006e00680cd1006053c0748ce916d2335c1dd868500362fac06c814d17cd03a6401838101d2052c5e892931c9d03a640e8803029e1344416846f08da03a406c414f8fc603bc949810481d30034066814f029a1f8c0748d74829f2d440748c20829b09343ca82d082970eec40a88030c1231020a1c0ed26322f3c0a08b7d02862dc45d88ba706ea532c5b44143979e2e9c9a19319176226cc5b4881d10062e2c3398bb9296a126423192c901b105065e78141049a02020a0d319049a020c5e741338d9e4c6c2af868b04b101fea838d5302621e3418c8cfd180a360403f97f882630d64ccd4125898e1fb414d80790332035c945411982ca44ea089c14d030642b46578493197104460bd8aba82170b9c12a84608173049472c40b384d21dcc4048909120e237447493f105fa190c1d5816b07c90256b6d84050e5501d63c6807480cf063433f8971121a19b200ac49b0cfe50e2009c6850cfe387a008c0b3002219cc09683e30d4a1a8c07985af0f8a4dc438485f10026056493b93d10ef600546938c8700b7308c7e18e3e802704b41f180f30d464dc42f887c50e124fbc2d786a50026019c04189c909621444c5f8463165620ec4e793ab1656272406c8c211bb634946d6805b05aa1664c178e3d317a390a033cd27190e3fac99d998f18461dec20588eb1c7d004e09680f30d4663ec09683e301e61a8c9b885f10f8a1c242d786a50ce6004c2588511317e118c00a8edf21c620ec4e793ab01b2016c70385971b65016e3e6921f0d99005604a8e5914ea342463583571819004e0418e5900263fac04a401394ea36f2008c0b301da00440e8823d0026005435685fb0c02023c02d810500ce1a040a9882b311262f414c81f3306202e400b88570cf637aa05cc0b910ae396a05ccde50cf602e2055c6871c2d019e1e9919521fa00e427883ed241a44840dc81cd1046044a02dc011047a0054356808f07a603b430085fb0c06004c0e880b3030a04146a980ab00b618840cf81531056622414c81f300aa057c0888233116a227c0a19121223e4464854867b0c32359202dc1050b36356402d941312ea25046c885e90f1a16f46b5921d0c52151c89080671b0902ae0598013002a03b42fd8d53020a0614008823d0d5a023c1e9860103a202ac02d8f7f232a481c11988b91b2235ac6b08d8f11f6205440180bb296a0e5c20c40ab847a026e055808e802b004c008823d01da02cc00a81191afa05ecafc87c521de061433181050ffe054c0a0810b042e026c0b387111b22354c33d91952436485c90381330bd6014c7e492112ec24722085c7c5028243bc3ff81311aa61e740e6810b00fa08d20a0c2cd07f504660098011047a09b200ac011047a0054009826c82275aac427915b0c4e4562088d19321fe42d40a0918e802b004c008823d01da02cc6be87c526e2041408992090cc65c040c08015037206dcc57879d02220a141c3905f18b90056110809b0e22005204dcfeb2a41005690482210232088c6be866303021f14b808185039e400400a8f0303a23fac06e84c1066e1234b74839521a2026caf890d314b2433a00ac185044204648008f031afa088c3e281d1006a1e547f584c1066e175c24697bd072a09acaf8814b21a6))) (q (ReplayFast.packedGroup 6 0x63452240d5a7e6014402989f3143a28145058a2313da283c1be88050c1a20543c496de816f06347aa40798096015cbd4803107fa0fc401b8257057601e419480d5054202dcaf582ef01b63f5418e80a081b7012c0298177156e1d347e98d8b23d502de018804b065201e41f880db32de00dc05b40db809600dc01883f100f20ca424480b7a6be02865318a89031a2df203cc04b00ae00c41fe83f107ee0f4c007805322de3c5c8b085db0b9a1754050832922ee45c478b916d22b6136c3d5805f00c23e341ca938280af012c02b85cd0bb600c41f883fd006601e406d86668013002402f8061241e48b481191d71f760bd40a68b9d02fa44f40de91de80f3012c02b85cd2b3e4e740254057809600c41f883fd041e014c025803107e20ff4019800f22de0ca402b80b701b601e205bc053248e012c1f89233242e136c7e983d3120a57b4873801923b61e847c64031801e012c02981f122de491c0fd80b7157e00c409084a72bdd02de01b805303e2491c007916f03f61a5c19480db0226012c4b090e72466144cacf948300f2047c25392a5079a476c1d180b683f7014c025896121ce001c02f80612baa53dc91991b909ba075c0d88a1d140a282c03989ef087e111440e8bac83e317340f892b1065207d20f8c5cd03e200c4194970303eb1f1410140b7816e28fa0f8c04b0c760116a41808e806f003c02594db01ba036c1718045066e0b9c230839302ba00dc2ac8efc808b0b8c3d080db01ba003ca6d804b00a2014c8fc85cd008a0b9c23083930cce0572022c2e300a2037400794db008a118c19691e5038a46144ca81658952012c4b0805121924d0c02f806500c605948f484f315122a5c5be8a9b1f125b4a0d8c05f00c2075c9659349045d068619b97ee808b003c02580dd008a536ca41839328f10116022800f00a25fbc19b832d230a47b427691e4808b068400781b101ba27e4022804b00a2536c19b89611b2a43248f68a4102ca0e848f441b18342003c025804f00a2014c062822b040a5fbc4fc848f03fa22c44c988e715361be4a6d8337151a4c6ca7b41a1a61e003e02580c50316083484281ad001e123c19689cb08aa13a4254804f151227e40ff88af260e52bc541400f8342012c842800f0bb606e4053811d041a57a4333973b263d003e025811d035a4214028805323f2003c1948a7d03ea015caf4825703e2476c0d880532466439c49083a3148107d6b5e81a1809606b48428837000e017c031805100a617342e985c723f246e41948333268606cc19b800f1faa392c873924724663e348ed83d107464e1452684a32b31044602f806100ca403c8ca93e9277e45fa07fd2f51bd503c60cd883703425d14260985b32da4be4bdb82e70fce1fbc3fd80ff01e20714096808f044663b4c3b86ad022205ec69a80370cbe192c877852881ff1fbc3f384c10f2a0b8c37384f50ef64c5452180ff32ae0d1a0f8c47d210905360a6923883df30745f8846d17b907b668f8c1d08d6320a0efcf5d245d070e0b58c3482db05b40cec19d1a7505b667e92fd19fd059e0b384e502da059c271918a82db13640b3c16702da13c4905416d89f2059e8c684ef234d010e0b38e6f090630cc3bb848101b254046c8814317a2393c4168da1139a23cc70c860b008633a49ac837b294e216c02e8e65026704cc06640439cde010c2cd8dbe82cf39bc2418c330eee36440a5814309222f420a1d745047a066c72788371b2204b470c94db2f6e130497c996d01e210c43f3839131da08940b3828d1d861b9c28f877b0661006e70c8e6f1b22052c00680cd0876200c727814300ba006c0e193a0828736447278e6f100608f40a5800d019a1e545a08b3d0c4236fc4ac94e90316271c2e8928f0172050c674808f278a197c3308c3302da1c943714143898e050a00dce4f1cde200c0a5800d019a10ec02e801b0387065c6f699611b7d06d6b2693d10bf601640d4d18104d9050e11e982b2bce017434094b4828305040a187e2834f62f439188a283333ee45b6938e82d705acca2819882d706640768b5118421e4498c84bf034e502c0da85fb010220440b58be70496091c605829d0502309c4009938834f30440c1848f16a2325c60a8c2102960ef439b8af117e9066642b8c3281c304e40708d948297215c0cc814b08ea325c61941a58d163d0c58741998296118cb9d814b09a206940cc97a101c204e476141a5992e052a0d1c5f90e4d067e1b8936c8297052c234819d90ae34f20a5c4690295066623980d8803b1f1400e87c2832307cc99d41338bf604ca0c7c47708d634ea02ec19900ba38dc0c88d1d1c6a4da442b8d6b06ca063c3c687891ba638b42fd98bd06e6389c9798cd0831f067402e8e371c6a4da40cf818f1c3d067e0ce805d1c6e38d442b8d6b26d236ac1b285c10332064468e933b27a218043018dd30c66637466889093031067671a805d1c6e4da442b8d6b06ca1adc35c8e27317a38b20c7c1911a3a066416a8e350eee063c3bd8e271b5617dcc0b419980ba38dc71a8c1b26d2215c2e08d6b09120dbc28a80698efa0dbc9e882db0f2a582cc7c831f248a1c94034989c831f064468e8e3508da11bc23480d9031e35aa02ece35001a0334a658cd100ba37da0c8cc971c6e38d442b8c971c6e35ac2e08191250a03320c8c8551c69063e0768c1b06de) (q (ReplayFast.packedGroup 6 0x12c002805f00c634d490e90eb205264cc91f806b00720e241d983ad290604448ee82f5112d01ae98f94f722ea46fc95196fc809f0bbc01b8031001e012c02983f907ee0fc41fe804f00720a8499391c71fbe2b32027c2ef1fa649744fd82ab2f99010617789612f520fdc01c8fd30556497201cc63b1fbe280a01bc031001e012c02f805303a208341028217065200dc027811900e600e41ca82ef0082499c26680771a6a1904323924d1fbe1ff4154806a80ef012c01b805300be003c0e8820d009e00c41028217065204640398039072a010493384cd05de3f4c923925d054a0ed4035c3b100d501060208d3522de5bf48734041a2ea5bf4875403980e600e4018804b040a085c1948037009e046406881d1001e017c0308063045e30ac45d82eb11ca57ac1a9807700f234d48ee90eb07a20bd491b902902f21f3c020821480f3012c029925d02f601f43d4925e80ef57b402540738096081401b815a80d70ca40d0850b14c6294424f8a9a80af0bd48ec40398062012c1028329006e003c0298039242d013e0258205006e003c02991b9007334d4047403781a200c4194804b042e081402f806100a60f4c1f8814702a60a541508fd5006e46e48ca91a3176e01ac7ba83e4806f012c018832905420a540a9814701a200dc01c804b042e00c4194820507e23f540e88053009e485a01cc04b042e00c4194820507e23f541e981d100be01840318053007240949199217045e30ac45c82eb05ea23ec8ed9255082d00e602580d10062051c14a83290542054c01bcbb700d607d2018c05300a247e47b5800f0096017c01881d1041a08148a79185006e00e42688057072a5bf4864926701f6471c03586b480af00e4268805300a247e4007803728ce012c018821723ea08148c2820d229e03440e881b1087e47b403b91e500ae01cc69a8829238d01ce268805123ee012c003805f00c247f482490c90c3201ca03bc36506be3f1c120405780a200c40688039009608348a7821723ea13441029185036210fc8f6805f03a2018411788bb11ca015c8f48037091222dc44a805323f2003c0318c2b06a601dcbca803500f209f48e1407985ea5ac480981c7219101de8ff87ab23f663fc035405789a2014c02891f90096017c03181790a0a1f3c8f291ff0f520d4a01cc05100a647e4007803728ce47dc0258031042e47d41029185041a453c0e88f6700ae01e4c39803900be01840328063152e2a045428a41036208bc54d881500ed01e6028805323f2519c8fb91f5229e07447b3805f00c2019403187ef10225edc01c8a9715022a145318a41045e01de222843f100a22d445c88ab032a658405d853280af00dc028804b0062085c1029185041a453c007985900720bbc1ca805100a647e4a3391f723ea07447b5804b00be5bf453190c9087e499c8f680fb078a55a48e186e5163247fa01bc051009600c410b91f5040a4614106914f00a647e47b581530c8e1904266803700ae137426b84e123d247b48f282c9053e10ba02bca511536127c0d84037809600c40a4820500ae01dc01b405780a2012c02991f90c76160c35a403789a200c40258051042e47d41029185041a453c03191e5006e0cfc17082db00ae404c0d88c93087e0bd48f691c30772144a02bc0510062012c102918503a2013a01bc05123ca012c01882171f6e014c8fc8205230a03440e887590f2a1a648fb80372026013e03080632a420bac615403780a601448fc8f6b000a018496688b726ee5be42e291fa80630144007804b006247d401b98a31bbe00ac8a7948329b6013c12680a0809f01440078ddf229e07148f6843f029629e201bc0510062461401c803700a2461401891f5001e54bc809800700be0184027914f03ae06c450e822f087e22d445b91ed11564ddc0ca8a090b2e01cc03c404fa10a012a01bc051230a00c48fa805323f2012c21d82e3006e013c99a81b1229e0474ace8240809f00dc21d8051006247d4007942d0362453a01bc2e300a200c48fa800f0096137427091e923ca05c41f4942d136100c6028800f2a5e404c025832d23ca00c48c28037097612a402784f30bc247a2027c05109760014031993323da12040b2403780a200c48c2832d23ca13e402991f90096421405b914e8063014419691e5001e012cc518ddf0056453ca418507097612bc8f480a109ce036a007c05f00c20194031805100a616c4007803700623dac8fc914f0b9a47ec06e804f23ea0cb419a91e5143e05348c28057143a27cc0e291ed08da11bc0a58c9320de02bc4f4414d80a2014c8fc804b045613e405bc0a1095e023c31d948a80af01440188f6b00a647e42d88037001e453c2e691fb01ba013c8fa8335143e0cb48f2918500ae29b405b80db838a47b205bcb0b00be0184032806300a211b4237814b192641bc51680afa0260c448e1405780a2063402b8a78809f01440278a7913e6075c8c28057838a47b40a5824d14c5013e028843f23da013c50e8a0b038a461402b80798396432202bc00700be0184032969f0b2e4e92027c48f09420634a118b1080630cdc06e8030803345bc923923321ce46e48ed84dd003100c601b800f009600c41f883fd2d7e015cbd4807920f60a8402597a901aa013c5888a4d016e29fa027c04f00a2014c06d8d3314d229b43c4860d015d036e250916d23be) (ReplayFast.packedGroup 6 0x260298c97019a002495c9351223a036402f92f080a7435c077930900124ae49a880bf25e100260069351223a2724978860b0012435c42b930901de4754029809925f9014e1bd805280134d44978860b001a44744e481650d3a0a1418180bb21860364c2a8675019a25cc4bc8b3706fa210439b87330892042424780091969033667d88191955007e00f80cc816f02dc06641b5836a0332142cea70199026604c80cc834f069c066428186ca0332078c0f1019905060a080cc84fb0cf4066414f829e03320d1c1a3019905a60b480cc803b0074066419183220332034c069019904e609c80cc833f067c066425b84b6033213dd9110199038607080cc816b02d406642798ff20332053c0a7019900fe01f80cc84ef643c0664275a6ba0332139c44d019904fe09f80cc8427084c0664271b2560332087c10f019909ae42680cc832f065c066426990fe0332131c7290199020e04180cc84bb663c06642598f2e033212bcc090199095699a80cc84a70a7406642518efe0332127c4b3019909261b980cc848711ec06642418eb6033211dc7ff019908d618980cc815f02bc0664233989a0332118cfeb019908be9cf80cc84571ec40664229a7120332113c5d70199089692080cc84434dc4066421fb15e033210ad1330199083e37180cc841b2b6c0664207a1de0332102d3110199034e06980cc8407192c0664201a36203320ffcd7d019907f6bd980cc83f7093c06641f5853203320f9d45b019907c6c5a80cc83d7582c06641cba48a03320e3d919019906f699d80cc8363645406641a1948603320cdcadd0199065651380cc831f07cc066418daf6a03320bfd79b019905f6b5c80cc82f34d8c0664177aafe03320b8d5c3019905be9e880cc82cb26b40664163a66e03320adc71b0199055e39180cc82ab1c84066414d8e3e03320a4c71d0199051e1b380cc82571ee406641298f6e0332092c7b5019904863d980cc823b1ebc06641198f2a033208bc793019904463c880cc82171df406640fd8ef6033207dc35d019903ce2fd80cc81db180c06640e986c2033206dc601019903563e180cc81a31efc06640cf8f7a0332065c7c5019902ee065800d019a03c418192b901b219e488e8839029618346a48b290176435c5fb80ee8177325c06580ed263202ec18140cba23a052c62e846d19f502ee0c19945091e447495c8679021a0a0200fc365003d02de2fd819b109a12f407840b5890e058a035c4f300d502be3c98560815347bc6b1402583ee0092053c3650d350286403812a81336204078407d82962f8a03dc2cd022d01e606580f2800b001483e40778b2e10e2039c155013101be88180ce80d705bc09440658ce601ba031c0330a2901860a584a480bf0634676846d06fa1cdc39a844f121a5f2a029c49f0475013e0c5807a800f131c0034037809e00dc84a81e12471013e8d3906b03f246a2022c0810325010640a805c807352d42cb8dfa806f0794c61403386ca03b200dc81519a5003e00d800e806300c486340039bf6388c0018e2a8063410c1d081ea8037063c06c400fa1720362005c0e92a0e5412004c00b09a2060c761800f0011006642b8142801f536c078400983061344004400b830613440cd800982da125400d4007870605fc0a9882b0fda049415f8425044e194c32680d11165001601c8655001e00dc00280df314603f435a400580be0114018833700960ff4002803305420fdc1e983390082003c01b83292a5e00bc05380a90216001cbb38b9f03e9001e025806100c6014c90b9025246645bc0508007072a105cc5388f921ce4ddc82485092479001e02992171fa6012c7c695ed23b601ac873400580620114150829500960ff41e9833700be01040078037065254bc003800500c6014cbd48009005e00ac05385692bba485c873902524664adcacc801905d60e547bd4009809600dc0048031008a499415083fd001e014c06f98a30116021c2b394bd02ae3f4c8b791b929b6048456b81d701a90026018804505420cdc01b800f00a6491c00485670ad2022cbdf400980620114150800f00a60cdc92392d71f82012c1fb83d30672017c01b83292a5e188432089051406002c01780a701525d9c5cf8f8d0011002e921800f006e54bc8118053248e00e432a804b0016018450d92490b4e57d452e8ca4808b00dc02580390caa011401b80390caa003c027405f80721954018800f006e012c1f88abf009f00acc51808e807300e4020c4d1006e00c4007804b00820fc42f0404180620ca419b935e807300dc018800f009600e402083d307f20fdc1f883fd009e57b402f863b15da471a02fc0370096014c7e990e72466017c4da87fc80bf014c00780372a5e4094025817b0062002c003800500be019403195990746476c15d95eb25aa3a6c17586c70dba496405a92530b4e55c2027c04b007257b4018804b00820fc491b800f006e54bc8148329243a0f4c01c8007000a018c87595990746013c8ee406b80be018403282f52701010601c8031001e00dc194952f009600140318053008234d490e902900d61c348ee406b8096003c0298063000a00c401b952f065200e40208d35243a40a4027d5eb05d65722020d217204a572417582f52bd6476a01cc031001e00dc194952f0096014c1778041009e0cdc01c8fd30c92497201cc2ef072a)))) (q (q (ReplayFast.packedGroup 6 0x29d471041a5801a03f407981170d1604cc0d2880f032a42442ee8095071e0a0c4f288da8207025c68c8d271a5e040c53a4095801a161c41580fd0e9a280c04a41fd801a03cc08b81fc81af003417280d704090a26006849b05110306060800b1135030633f80c1278d0a4e0b58c00852307340e483ce851b1e343c48dd881c3003407042898132014a142c24d04b9044600680c9032608f4119401b902e006a081c67f1a4d0246126809081ab4de408180d48073044401c40c9822203220ccc11103310526088814880df044403741438222050a001c1110005010e08880428033044400c416d822205b2046c11101190676088819c829f04440a740f7822203da098c111026102e608880b88227044408941058222041213dc111052503be08880ee827b044409e40ab822202aa07fc11101fd064e088819284e3044414640178222005a058c1110161099e0888c9c81070444041425b822225ba12cc1112a01093e088888c8487044475d423982224752081c111020508d6088868084570444233422782226502112c1112f5907c608882fa83df04449f741ed82222fe20f4c1111b11077608884ce83af04446f641d3822234f20b9c1111c9d05c60888d9082bf04447324145822233fa091c1111add03760888d5681ab044469f40858222318203fc1111a6101e60888e1880d70fac13b4057838a06e41a4404b83da07bc23b846f1891009602980252d8a0d3a022c0450d8a03740f4865c808b2d7c022804b03ae17d2025c1730b4e3fea022c1dd03a63d42008c00d0362051401998fd02e2018ca5492090b62014c08b80f300f207fc06a8663044e057c0c0817b30ee43143508045002206e40e6804b010a1e6403f8057229646ec85f81232369015e025913900d6194402b41c3801a09ea0a2c00d00f205140b8d2090d661aa42e7800d015d051604080b7015503768d5900b0b4e46b205bc00d0caa03cc03c81050c16007c0e180dd1cb2515c2fe85430ce6064c0c58709049e08f405b8eba81bb070c00f800d00f204140799251022e06c407e817d02e205bc2c980dd00a6064c0a28837028203841718aa7001208acbee86a103bd037600680f3022e1a4c06e8564838700340cb801f001a01e408280f3022e19540c994571cb203f40be817102de164c350844b0ac905160b680ef1c6a051473740399bfe372c01c41b1801a061cb8086550d5a032c140866323025e4403c86a105de007c0558105015e07c434094570171033e3a68755019d058e0e8848d0b46058c0e7419f838a636a0cac1172a42648411241918f9e17720c2c00726f105a64098e6281934d4c6f78e390cea393a04bc1111cdd01a66ff8e0d16ce37e200fc069003e04446e04069812e01a42688184812f01e442d806980d2014cca2801f1b7d01a60348097049a0744006808280d3003400f80791a99007e0e1801f00d102ce41581b105360a546f180c92c66100c0ca4075895e093408c828104ea0914213818f0d6a09240ff822880d301d4029883d030a36f442b885500d20f4c683824d095e5dbc048825d17b2302c214842701b20b54c68819106fa02cc07e8db280eb36b40348dbd00ea21540cb40759b2e01a42638dbd00ea215442b816904b2352203ac069098e08f46838dbd107a06140488db518165dbc4e4850080d336f442a883d030a093403a8c0b091201a4a5440759a0e36f465e849f033e036423682351b2e1ddc03a8dac846b36f442a819f1a0e20f406c8185197a03cc1408271093e05bc0658c0b01fa1c2495a8db2833f32f441e8185001a341c11a8dbd050263f4120813b0442032c03d819f181611bcbc5884113a650d46d14235890e070a0edc00d032d070e41e81848333052c0cc8c3108e24c220ccc14b193e11c461a40f981f2168cc2d80532e7600242188199038606dc04783e30d5a0034082818503b661dc92b80fd0341076e3e381df09e219fc6c840d581aa032c07e95b68387616cb9d9479072606ae029808f07c64e1c3cc40f98b46616c029973b001210c40cc80f9048e06b4a3c97ef07260cb419d94832a420f8c35786b1002253f40068105030a13bc129810f065e077a0cccc970b45060e06c84771b1d05d6079823482c75ea40cc401f8952003400f414d8066144a0a4c1c3180d04bebb582528223003403cd945192e01e40df811100f2091c126805303561a9412d86b1035a071409787ef2f4a5f7ca7b80090462168c0ed411180f2093402981ab02221a9412d86b1035a071409787ef03fa032cbd294f702ea168c00481da821305340a4802880f301e408481b3025e023c08481ab2916014c0c1834903020cb40ff8662821306ac097808f291651bc029818302120d2419692090d5a090a084d425035604bc047948b02c61fbca378053030606e4904925107f60f2c0049043065a50ac0798242804b009408442239c6a052c6b541f7a44e48840fb912480df01bc046420b826a0f2a0f3d03903ce42ba097c82502c501be00680f2804b01bc012904703c64412013c12f004d06be1d0922c821304248f14141890620dc0068141048e26a20b2c00d013105060a0848304cd0506006810b01f604640bb41099522472a066c0532a5e06bc10540bf8472088c02940bba11e0e8481c406f804a07940fc903e80bf03743d085df0c7201ba029c00d0281) (q (ReplayFast.packedGroup 6 0x16cc9144039801a03c402981ab01ce1e6408f832d08c100860068395001e023c32a80030196004c0968009086206e40d98021028203c40298071006203e419681f6804306dc0dc818b003e004c1ca800f001210c400180210b4602ac082901d244a202c30597e90b4e4ec2010c00d04f1003e358800e803302340364013801a000c14080cb049a003e356808e8007004c1268019000610a40c3808e8007003400c82cd002609341408003072a10d40c78d8d003e016c007809704b208ac12d8083107612c44e38511265206e4c1581b100721ad41138673282605ca007c00d072a000c009801900b6007c166818f086a093414087090042011440280830962144423181b9107660ac4e781b113261ad4339805d296a003c6ed815b1386390a022c00d00420e5400180130032016c00f8281059a063c11084351b1a093425781bd049201d4288825501fa06e40e683f12b6a0114029868f00c634ec7268e59051e30c2031c00d023201a46e4405b859a024421a4021801a004c00c82cd031e1d940de4019801a004c0e3800d0032004c01080fd037900860068013029e025c029801f049a018c23e846329521c24081806700b500660068013050204740928177001a004c12686a300ea023a00bc00d0509004e006800301fe005c04b80770032056c7318e4d0cf6204c0aa81570b9e03f43c682630026067424a801f2872385a009c00d0cf6021c384809905c60684144805327ea3acc4a189dd00ba264c33086f504da0a1c0094019801a01dc00b809700061c2472c80191862279c5d293c902da260c077809902a2275409e8e6305123aca00cc00d000603fc00b801f1cb2025c11885e91c9a049c70b4017803201dc42b83950172005c0b94019801a01dc42b814b100a000c38480fd02aa055c0ad80ff0b9e057c00c816b028206741be807d00ba00840b989c7251e537402982630d1e198404d407d905a099411240198eee215c0af878b0d72052c0b98da10156007c4e783bd31ba014c00c816c80ef000c1ca817100ee363c07f8c0303061ddc6ba85e71ac101de6c781410006354c0b88077138e4ca46ba867b27b2358203bc805003e52fc023c46d02d9008604b94bf003d004e30282768007007c0098105001a03cc009804704da08f402980030042201433c94b50097052c236847702da050460140478d5e004c2c98003004220140238141020a012c2a488570235012e31081430101011e006862101e60e54331801103021a4c118800d01e6168c24681950156073c082818b12b100860068003012e004c08286770c4203cc08b8709008e012c03e80530936008469d8077028209b46188247049604fc1298e631cb22a9475940778006004c310807680fb003403e404b801a000c04b8013020a18840258cfd0042014c03ec23d046601de05b80aa809700340018013020a011c02589830c421c240a08c05174a36040aa81570b9e076c00680f3002209b2025c0970cee18349949412808f004c6c78003012e004c0828677102a339c6258e168027003400180f3022e1c24140818d049a05bc3b280fd0026363400780471c7e308c7e18d26808f0034001870901e6045c0c6828102de1d9407e8013001e025c6c68207049a19dc2578275048a011c01080530d26034c0c840479a5e29d468c400f9b1a0e5400788051b1a011c613804b1a46152403f404b85aa38f40068805049a1884a5a8673169e020435a848f036205e2023c805049a0e540238fc31842152413d4013801a0a040b780fd049a03cc08b818d00061c241ca813b2f1e09d4031848f08c611f4009804b17ce1f3466f404b8026201440e837b00ee38f42a4804b00fd01de1bd881d100a011c95a8c21009718346204047900a1f345f9854903d9004e0f78e4d1862396430686b710122e9495a89832bae32b2001c00d01e6045c38483950006004c04b801f008e006c669804b050204ec0c6824d02de5e3c60e80fd04ea018c714848f08fa4ad468f404b9c42025c6b68df9016e04446254047801a0e540018013003e03cc08b87090d16012c2188009008e395c11e823f011e03c42c98d8f042601f40ca848d24464892025c00d027607ec32a8e171c9a405c72c4047801a014c34583950006004c00f80f3022e10c40048e57008e077c0e18194808f50cc04b4013803e003400180f3022e1c241ca8013050204ec0c6824d02de081cbc7874d01fa0534031848f08c611f4006880501e6045c1ca805d0d16203c38785dd139e2c6c9d583791d6a011c1454013801a1dd40798231001a017409980ef06f6041440281ef002608e40558d851806182c35c949b1b41004e1bd8105100a215c0a5883b02be273435c881b16ea02aa001c00d01e60e54001828102520174009826d0b2619841284013801a0a0409481b50d160b2c0798117048e092c2e7843304a62edc0d1816132ca071411d92c306520cb40bf8a8b04bd000e001800d071603cc08b870902de0884103801f01fa39ac009804b0d1604cc40780950bb9012e0c98282802700347358d8d071603cc009819f04d9004e00680fd071603cc08b80130d5204fc2ee880f012a0042009c837001a03cc08b81590102203c0494003801a07f4079816f040e065c00680fd003e1c241ca8053034a012c0018013050631dc03b8dff2ca63872141cdf91c52) (ReplayFast.packedGroup 6 0x50409c824b154d004e001817101c2363c97e800d000603846ba81710472363c00f8d610c16200c2cd8775105e003c2378c03021603bc1c0849f24d6303c946981f00a619cc41f8d530316110c11e8175289e045c0b78243042e39cc180401184324a42007c003001e1574008801f1b1e05c46ba86770b2e02aa008c00f003e363c3ba81ef02e201746ba8cfb0b36358440194e90bce256430589cf139a354c1088136801f35840078d7502e2363c00f88030a9235aa007c00d000603846ba8171003e363c3ba8d610bce226c2cb89591aa6014c339818b022e03cc099823d011e090c7f988590c7a18d458792cf3016008a004c18f046100162ae80e0800700049848084800300340008053072a003c0968009098e08f404c800501f6123400185a3028e63b40618c890316007caaf80ab020a05b4405860b12b25fa41be809702d21d0a002c00d000a000c0008053001e00242638099047a0e540f5848d02cd001600680030002014c007801f01320024aaf81970022005c00989cf000a33d46b98d51051a1ae4c6e81eb0525001600680170002014c00780990032011c0024019801a0004029800f0012065c07f4005802e0004029800f0cf6001200bc00100a6003c6c74013900a0004029800f009652fa008c00d0002014c0078009098e035c04c8395012e02c4008880510d6007c4e894be8023003404b88050002014c00781730132002426380032abe065c1ca814501ba07a4cb185010246052434781530165003e00680090502004c05340059ac2165c00f4001801a000c00080cb001a003c1ca95ed0002002400180f30d5a1a8c08c807518ce07ac068848d0b4602ac07e808d021e3cfa000c00f0002005c00680fb001a002414081c50d62000c6338215025a00140ba81bf072a00842d1808d1de1001600680030d6206fc0e28281025a0e5413c802101f23bc40468105015605f433f82708003003c00b8009072a0044af68001004a0fe4196800d004e0a040968395006200d427f800520e2010c33f92ff286500160068031006a0734140812d01ce0124001839500324294851903904de3fbc002857f057200f438c93dc803300640ec8621205a41948308fe720aa00f4028874a806b0034140812d01ce0e540e7803921f244c40ec9053073e416a018c00d050204b40dc81b7007200643108031006a41a41d0902e806b06dc0dc8049006a00da018d033210e00c483540398176425201bc00d03720a040048395210e319c2d1403580120f4c0018031207640dc8188fe5206615fc15c8051007603ac96d4031800600f41d08f0f2126425c83b874a804b00341ca95ed050204b400b802500620d3c0dc80370176079481a83a1211100c60068281025a07440188837210a3bea018c00d050200c2012c00d03a20a040968009004a1fa4415801920e200c6106826c804b00341ca95ed050204b40e880170012000c01281b9069e3bec106827906524eb42464025801a005c0048395045a0b0c07d8f7a80030034007801700220e54af68049050204b4062804d004a0d3c0dc81b7006e00c44fe800103f242ec1d0919a800300241e98003235e00048e091a3237e134c2bf93cc8063078c0f081af21c900960068281025a0e540138025106e314427f8f2703c63ec2012c00d0012003c0e88027072a57b4140812d0022005c01881e303aa09b40958121004a3d5463380ac80630034140826d001a009c1408395004a01bc9f44025801a03cc161977b1ef200d4016827c80330744040811080230034007817b0022197c1014011801a003c0bd81d1050200241ca94bd2f9a00ac096801126aa009401384bb301a058a00bc00d05020e54c35400f801a0e5400780190502005c08a81a8802f0034007801905920a040e8839501da036c0958031007209cc07d848d002d00c60068019001e036c02c8281072a04b402b90c7004e00c200cc00d001e0024001801903e600ba018c1990306300a017c00d00d6081200cc00d0006032c00681d101e603b401c952f01be00bc016800d0012536c08c800f0026000c1ca81eb01a212342d1927301fa08bc00c86ab00de039200cc12d013d005e02a85cf3045004e0068009000610a4213818f0195003e006800f03a2000c0098017006200640658039801a03cc2814031801a097400440198006003c009801700120e5409680bf003200c425d848c806303e404f4019801a07aa009c009065a0ffa007c00d001e0a0400c812d002500663588018804f003407d4019801a003c14081d10012000c10a80310072015c0ba86af035a06fc0138019064e041c0f88ef11eaa0e840f34039801a003c140812c80630034001839503d60086006824704960b0c0148281025e4f72007c003001e005e00686b10195003e007801380ae0d240d98030801f04b400b8009801a003c1ca8013001210c4001812d019609ac10a80cf004208f40e281ad037e014c01c845d022648b4910809d011a168c08b83068073003411e8053035a092c123812d03ba0cb40cf80e902ea00641c9807302b900860068003001e0e5410a826b0196004c09680090862023c0108039008a07749978147065a03a494080ff1f8e16e2022c00d072a004c2188009025a000c00780cb04d6008401c808f017e57e413480ef02da03fc02280f7093e05c2022d22d2456))) (q (ReplayFast.packedGroup 5 0x14c129804116722cd400a8a9d0171002e064929510d6277c0088deb012e000c144800a8023000c0b68deb012e1254005c041320d0016001800b0cc2061c0c08005012e01040048921015604140ce80b71bd612542b1400f90ae000a002c00310ae00340018009000a2c24245816b0eee002c0c381811242052c330824f02e6017403c81d300c220ec02989c7265261540cb81d6801700240028247000604d45849831084a118c2408189033a00340298003092609b40798065003e04140868067012d00161238005011d002600080d8800b0004002930904cd00160c08187124205ec33082470006001409681b9017e07741219281046a43f2002c181030e2484330824700060014557819d015603bc082860b00ba614c40e8097016e1cfa002c0030296088c04b8e170036035472680b70c124a3407f40038006003c231800b000a2c24004400b8006003c231801104360e0c0044005800a0026004800f000605c40708012800b0034001800f0012001435781390015001600680030706003c2318011003204b4004801f04da659411e824b0b9e0f3c029976b000a098412981310152005c33f80c12b96360200cc00d0d621ab404783831612086c0c74009801a0024007846303950046006800f08c6000c008803f01b603b435886ad011e2c24014891300150046006800f08c60024110821f000600441c2813100270c646c74011801a032c001800f08c608740048221043e1c2400881ff00260034043800f0006173c09c8655003e02a400b860b0a8600646c080fd04c50066a82800e802f003c0718d7680270874014807b0415004600680cb0006003c231821d0012088410f820704da08f4123824b176e083c35281bf04760f3c13f802d01be5e94006800f08c60884001802f25210026006800f08c6000c0098b090022244c0044011801a000c007846300262c241c18011301a040410d802d1e3e063cbb5825304fe0a42008c00d0006003c231801316120e0c00b80bd002208f400c80cb04da083c084821d040100660068003001e118c00b80a32a42004c5848383031e08dc13b4011801a000c00b80a3017a00ac0169521001e118c0098b090706006400e80f301b6063c0088219046e06ec06692c7080100760068017017a00b4001800f08c6004c58483830196083c084821d04fe58b4573826c80330034001800f08c62c2408c8341052a266c0c7801c802f0034a9080132e9e030c110808b0112046410482288027003400b8013014a1d5c3a7800f08c6000c04781c902ee406c7ec81c0802f00340098017014a1d7c11e824b03ba095c0614017801a1d5c3af874f0006) (q (ReplayFast.packedGroup 4 0x1c001800d000263f412080cb0b5e023c32a8709003e393470b860b0a86396407e80b48003000464d4007849a000a002c033000700340058011001e000c0798005031e005432a85e90d1e08f400f8097001202ac08280ff05de05940c280a10ac6396440888130336398a001c00b00221a3c11e826d0006017c0044003820a02ac00580110c16000c11e868f000e0022001c00f012e000c6f58b2101dd003e008823d00160014009801704da197c0074017801a063c3568015801a1a3c11e808f1056054c0fa9936801f0044007823d003e05cc1368655001a093c001814b297e27344a880050156182c30d85310232080c05c81a70195004e00880090016003434780f3047a017c11940118006004442b801300120e0c17780030016014c008801f1056052c0b9824f297e271c46a807903a62564240804e802700440298003001202ac082885701c201840e94011803e00340298003012e126c005800901560414177867f252a2cd459c897512e621ac9d5894112a2277c7598e63104e04cc0cd80ff1cb21e3409393392b9603d406385eb0566587a005c0030016089400680030016215c0b9814b003e00142cb867300ba08d433c80f300a608f411980af0cc5002e00f80ab020a00340018097000a002c08b80f3016e0444136823d0496) (ReplayFast.packedGroup 0 0x240028007001a000c00084870a2212d40a74001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40069 : (runProg 6 (evenMask 217) (s40069,get4 s40069 0) p40069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h60 h64 h78 h87 h110 h112 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40069 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2951 57),Z6767,(R u1 Z6 1)⟩,⟨Z732,(R Z4084 u106 106),Z7633,Z732⟩,⟨Z1389,(R Z5119 u109 109),Z1389,Z1389⟩,⟨(R u112 Z2073 112),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩,⟨⟨(R u68 Z165 68),Z3375,Z6976,(R u68 Z165 68)⟩,⟨Z914,Z4427,Z914,Z914⟩,⟨(R u78 Z1532 78),(R (R Z5387 u60 60) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2418,Z5978,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z372 68),Z3587,Z7191,(R u68 Z372 68)⟩,⟨Z1105,(R Z4634 u109 109),Z1105,Z1105⟩,⟨Z1635,(R Z5521 u102 102),Z1635,Z1635⟩,⟨Z2660,Z6246,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z587 68),Z3763,Z7411,(R u68 Z587 68)⟩,⟨(R u57 Z1248 57),Z4990,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u68 Z1848 68),(R Z5641 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z6482,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z3036 121),Z6845,(R u65 Z23 65)⟩,⟨Z753,Z4118,Z7688,Z753⟩,⟨Z1421,(R (R (R Z5169 u60 60) u109 109) u124 124),Z1421,Z1421⟩,⟨Z2189,(R (R Z5794 u109 109) u126 126),Z2189,Z2189⟩⟩,⟨⟨(R u65 Z206 65),Z3424,Z7025,(R u65 Z206 65)⟩,⟨(R u87 Z961 87),(R Z4478 u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1569,Z5418,Z1569,Z1569⟩,⟨(R u112 (R u110 Z2481 110) 112),Z6046,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3637,Z7235,(R u65 Z428 65)⟩,⟨(R u87 Z1156 87),(R Z4701 u126 126),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u65 Z1694 65),Z5558,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2704,Z6306,Z2704,Z2704⟩⟩,⟨⟨Z637,Z3800,Z7439,Z637⟩,⟨Z1300,(R Z5012 u106 106),Z1300,Z1300⟩,⟨(R u117 Z1909 117),(R (R Z5668 u102 102) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6541,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 Z3220 64),Z6905,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u112 Z793 112),Z4263,Z7766,(R u112 Z793 112)⟩,⟨Z1452,Z5327,Z1452,Z1452⟩,⟨Z2230,(R Z5827 u109 109),Z2230,Z2230⟩⟩,⟨⟨(R u78 Z268 78),Z3477,Z7083,(R u78 Z268 78)⟩,⟨(R u68 Z1006 68),(R (R Z4544 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u87 Z1593 87),Z5455,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6118,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z517,Z3684,Z7296,Z517⟩,⟨(R u87 Z1178 87),(R (R Z4727 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1765,(R Z5587 u102 102),Z1765,Z1765⟩,⟨(R u53 Z2731 53),Z6354,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3861,Z7486,(R u78 Z692 78)⟩,⟨Z1329,(R (R Z5044 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2001,(R (R Z5707 u102 102) u126 126),Z2001,Z2001⟩,⟨Z2908,Z6592,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3319,Z6927,(R u4 Z145 4)⟩,⟨Z864,Z4367,Z7835,Z864⟩,⟨Z1499,Z5351,Z1499,Z1499⟩,⟨(R u112 Z2275 112),(R Z5864 u126 126),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z334,Z3546,Z7131,Z334⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4600,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1614,(R (R Z5500 u60 60) u124 124),Z1614,Z1614⟩,⟨Z2608,Z6188,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z548 4),Z3724,Z7350,(R u4 Z548 4)⟩,⟨(R u87 Z1215 87),Z4951,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1813,(R (R (R Z5614 u60 60) u106 106) u124 124),Z1813,Z1813⟩,⟨(R u117 Z2751 117),Z6422,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z713,Z3886,Z7568,Z713⟩,⟨Z1364,(R (R Z5085 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2026,Z5738,Z2026,Z2026⟩,⟨(R u121 Z2931 121),Z6682,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2955 57),Z6782,(R u1 Z10 1)⟩,⟨Z738,(R Z4090 u109 109),Z7641,Z738⟩,⟨Z1393,(R (R Z5130 u102 102) u109 109),Z1393,Z1393⟩,⟨(R u57 Z2086 57),(R (R Z5777 u106 106) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3384,Z6983,(R u68 Z169 68)⟩,⟨Z919,(R Z4439 u109 109),Z919,Z919⟩,⟨(R u78 Z1540 78),(R Z5396 u109 109),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2426 u48 48),Z5990,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u68 Z379 68),Z3594,Z7196,(R u68 Z379 68)⟩,⟨Z1116,(R (R Z4642 u109 109) u126 126),Z1116,Z1116⟩,⟨Z1649,(R (R Z5530 u102 102) u126 126),Z1649,Z1649⟩,⟨Z2666,Z6258,Z2666,Z2666⟩⟩,⟨⟨Z595,Z3782,Z7423,Z595⟩,⟨(R u121 Z1271 121),(R Z4996 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u68 Z1857 68),Z5646,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2817 53),Z6494,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z3040 121),Z6875,(R u65 Z27 65)⟩,⟨Z757,Z4148,Z7698,Z757⟩,⟨Z1426,(R (R Z5184 u60 60) u124 124),Z1426,Z1426⟩,⟨Z2198,(R Z5805 u126 126),Z2198,Z2198⟩⟩,⟨⟨(R u65 Z214 65),Z3430,Z7041,(R u65 Z214 65)⟩,⟨(R u4 Z976 4),(R Z4493 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u87 Z1581 87),(R Z5423 u109 109),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u112 Z2487 112),Z6061,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z456,Z3644,Z7245,Z456⟩,⟨(R u87 Z1161 87),(R (R Z4709 u60 60) u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1706,(R Z5565 u109 109),Z1706,Z1706⟩,⟨Z2715,Z6314,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z680 78),Z3806,Z7450,(R u78 Z680 78)⟩,⟨Z1311,(R (R Z5019 u106 106) u126 126),Z1311,Z1311⟩,⟨(R Z1945 u46 46),(R Z5676 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u64 Z2877 64),Z6549,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3256,Z6910,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u78 Z798 78),(R (R Z4304 u60 60) u124 124),Z7784,(R u78 Z798 78)⟩,⟨Z1469,Z5331,Z1469,Z1469⟩,⟨Z2236,(R (R (R Z5832 u60 60) u109 109) u124 124),Z2236,Z2236⟩⟩,⟨⟨(R Z302 u23 23),Z3491,Z7104,(R Z302 u23 23)⟩,⟨(R u68 Z1013 68),(R Z4554 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u87 Z1597 87),(R (R Z5465 u106 106) u109 109),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2573,Z6130,Z2573,Z2573⟩⟩,⟨⟨Z526,Z3691,Z7301,Z526⟩,⟨Z1182,(R Z4732 u126 126),Z1182,Z1182⟩,⟨Z1787,(R (R (R Z5595 u60 60) u102 102) u124 124),Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z6366,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z3874,Z7509,(R u110 (R u78 Z696 78) 110)⟩,⟨Z1336,(R (R Z5051 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2008,(R (R Z5715 u106 106) u126 126),Z2008,Z2008⟩,⟨(R u57 Z2916 57),Z6610,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3331,Z6935,(R u4 Z152 4)⟩,⟨Z882,Z4387,Z882,Z882⟩,⟨Z1504,(R (R (R Z5360 u60 60) u102 102) u124 124),Z1504,Z1504⟩,⟨(R Z2316 u46 46),(R (R (R Z5869 u60 60) u124 124) u126 126),(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨(R u4 Z341 4),Z3566,Z7161,(R u4 Z341 4)⟩,⟨(R u117 Z1069 117),Z4608,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1618,(R (R Z5507 u60 60) u124 124),Z1618,Z1618⟩,⟨Z2613,Z6198,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z557 4),Z3729,Z7363,(R u4 Z557 4)⟩,⟨Z1219,(R (R Z4963 u60 60) u124 124),Z1219,Z1219⟩,⟨Z1817,Z5621,Z1817,Z1817⟩,⟨(R u53 Z2755 53),Z6438,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z717,Z4051,Z7585,Z717⟩,⟨Z1370,Z5101,Z1370,Z1370⟩,⟨Z2030,(R Z5748 u126 126),Z2030,Z2030⟩,⟨(R u121 Z2935 121),Z6716,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2999,Z6803,(R u1 Z14 1)⟩,⟨Z744,Z4106,Z7664,Z744⟩,⟨Z1397,(R (R Z5145 u60 60) u124 124),Z1397,Z1397⟩,⟨(R u57 Z2102 57),(R (R (R Z5783 u60 60) u106 106) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3390,Z6992,(R u68 Z173 68)⟩,⟨(R Z942 u23 23),(R (R Z4458 u60 60) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1554,(R (R Z5409 u60 60) u124 124),Z1554,Z1554⟩,⟨(R u112 Z2435 112),Z6006,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3613,Z7220,(R u1 Z392 1)⟩,⟨Z1121,(R Z4647 u109 109),Z1121,Z1121⟩,⟨(R Z1656 u128 128),(R (R Z5539 u60 60) u124 124),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2678,Z6270,Z2678,Z2678⟩⟩,⟨⟨Z619,Z3787,Z7428,Z619⟩,⟨(R u121 Z1279 121),(R Z5002 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u68 Z1863 68),(R (R Z5651 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2834 117),Z6514,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u53 Z3122 53) 57),Z6888,(R u65 Z31 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z4178 u60 60) u124 124),Z7712,(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1442 u124 124),(R (R (R Z5190 u60 60) u124 124) u126 126),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2215,(R (R Z5811 u60 60) u124 124),Z2215,Z2215⟩⟩,⟨⟨Z228,Z3464,Z7065,Z228⟩,⟨(R u4 Z984 4),(R Z4514 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1585,(R Z5433 u106 106),Z1585,Z1585⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6074,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩⟩,⟨⟨(R Z466 u14 14),Z3651,Z7259,(R Z466 u14 14)⟩,⟨(R u87 Z1165 87),Z4719,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1729,Z5576,Z1729,Z1729⟩,⟨(R u53 Z2721 53),Z6325,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3830,Z7461,(R u78 Z684 78)⟩,⟨Z1317,(R (R Z5026 u60 60) u124 124),Z1317,Z1317⟩,⟨Z1977,(R (R Z5686 u102 102) u109 109),Z1977,Z1977⟩,⟨Z2892,Z6560,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3261 u128 128),Z6917,(R u4 (R u1 Z91 1) 4)⟩,⟨Z811,Z4319,Z7797,Z811⟩,⟨Z1473,(R Z5338 u126 126),Z1473,Z1473⟩,⟨Z2240,(R (R Z5837 u109 109) u126 126),Z2240,Z2240⟩⟩,⟨⟨(R u87 Z315 87),Z3500,Z7112,(R u87 Z315 87)⟩,⟨Z1023,(R Z4569 u106 106),Z1023,Z1023⟩,⟨Z1606,(R (R Z5478 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2585,Z6146,Z2585,Z2585⟩⟩,⟨⟨Z535,Z3710,Z7333,Z535⟩,⟨(R Z1206 u23 23),(R (R Z4918 u60 60) u124 124),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z1791,(R Z5600 u109 109),Z1791,Z1791⟩,⟨(R u117 Z2741 117),Z6382,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z705,Z3878,Z7522,Z705⟩,⟨Z1340,(R (R Z5055 u60 60) u124 124),Z1340,Z1340⟩,⟨Z2012,Z5720,Z2012,Z2012⟩,⟨(R u57 Z2920 57),Z6642,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3351,Z6943,(R u4 Z156 4)⟩,⟨Z895,Z4407,Z895,Z895⟩,⟨Z1511,(R Z5371 u126 126),Z1511,Z1511⟩,⟨Z2321,Z5914,Z2321,Z2321⟩⟩,⟨⟨(R u4 Z351 4),Z3574,Z7177,(R u4 Z351 4)⟩,⟨Z1084,(R Z4614 u126 126),Z1084,Z1084⟩,⟨(R u64 Z1622 64),(R Z5511 u106 106),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2623,Z6214,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z564 4),Z3735,Z7385,(R u4 Z564 4)⟩,⟨Z1224,(R (R Z4976 u60 60) u124 124),Z1224,Z1224⟩,⟨(R u4 Z1827 4),(R Z5626 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),Z6453,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z721,Z4064,Z7598,Z721⟩,⟨Z1375,Z5106,Z1375,Z1375⟩,⟨(R Z2052 u48 48),(R (R Z5753 u106 106) u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2939 121),Z6733,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3013 57),Z6826,(R u1 Z18 1)⟩,⟨Z749,(R (R Z4112 u60 60) u124 124),Z7671,Z749⟩,⟨(R Z1417 u60 60),(R Z5156 u106 106),(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2151,(R (R (R Z5787 u60 60) u106 106) u124 124),Z2151,Z2151⟩⟩,⟨⟨(R u1 Z180 1),Z3417,Z7002,(R u1 Z180 1)⟩,⟨Z952,Z4466,Z952,Z952⟩,⟨Z1560,Z5414,Z1560,Z1560⟩,⟨Z2445,Z6030,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z418 65),Z3629,Z7230,(R u65 Z418 65)⟩,⟨Z1125,(R (R Z4683 u60 60) u124 124),Z1125,Z1125⟩,⟨(R u1 Z1663 1),(R (R Z5549 u106 106) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u60 60),Z6286,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z627 78),Z3794,Z7434,(R u78 Z627 78)⟩,⟨Z1291,Z5008,Z1291,Z1291⟩,⟨(R u53 Z1874 53),(R (R Z5661 u102 102) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2844 117),Z6533,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3171 64),Z6898,Z35⟩,⟨(R (R Z784 u14 14) u48 48),Z4185,Z7738,(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1446 u124 124),(R Z5315 u102 102),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2223,(R Z5816 u126 126),Z2223,Z2223⟩⟩,⟨⟨Z251,Z3471,Z7072,Z251⟩,⟨(R u4 Z990 4),(R Z4524 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1589,Z5442,Z1589,Z1589⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6094,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z493,Z3677,Z7280,Z493⟩,⟨(R u87 Z1174 87),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5583,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2726 53),Z6338,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z3839,Z7471,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1325,(R (R (R Z5033 u60 60) u109 109) u124 124),Z1325,Z1325⟩,⟨Z1986,(R (R (R Z5702 u60 60) u102 102) u124 124),Z1986,Z1986⟩,⟨Z2901,Z6574,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3273 64),Z6921,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z843 65),Z4355,Z7820,(R u65 Z843 65)⟩,⟨Z1495,(R Z5344 u109 109),Z1495,Z1495⟩,⟨(R Z2264 u48 48),(R (R (R Z5860 u60 60) u124 124) u126 126),(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨Z322,Z3506,Z7122,Z322⟩,⟨(R u53 Z1043 53),(R Z4587 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u64 Z1610 64),(R (R Z5486 u109 109) u126 126),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2601,Z6170,Z2601,Z2601⟩⟩,⟨⟨Z543,Z3718,Z7338,Z543⟩,⟨(R u87 Z1210 87),Z4939,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1802,(R Z5608 u106 106),Z1802,Z1802⟩,⟨(R u117 Z2745 117),Z6409,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z709,Z3882,Z7543,Z709⟩,⟨Z1348,(R Z5076 u102 102),Z1348,Z1348⟩,⟨Z2021,(R Z5727 u109 109),Z2021,Z2021⟩,⟨(R u57 Z2927 57),Z6662,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3357,Z6962,(R u68 Z161 68)⟩,⟨Z905,(R Z4415 u126 126),Z905,Z905⟩,⟨Z1527,(R Z5378 u106 106),Z1527,Z1527⟩,⟨Z2414,Z5962,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z365 68),Z3582,Z7182,(R u68 Z365 68)⟩,⟨Z1093,(R Z4626 u109 109),Z1093,Z1093⟩,⟨(R u64 Z1626 64),Z5517,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2639,Z6234,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z580 68),Z3741,Z7399,(R u68 Z580 68)⟩,⟨Z1235,Z4982,Z1235,Z1235⟩,⟨(R u4 Z1834 4),(R Z5631 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),Z6466,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z725,Z4071,Z7615,Z725⟩,⟨Z1384,Z5114,Z1384,Z1384⟩,⟨Z2062,(R (R Z5759 u106 106) u126 126),Z2062,Z2062⟩,⟨(R u121 Z2943 121),Z6752,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2952 57),Z6770,(R u1 Z7 1)⟩,⟨Z733,Z4086,Z7634,Z733⟩,⟨Z1390,(R (R Z5124 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u112 Z2076 112),(R (R Z5767 u106 106) u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩,⟨⟨(R u68 Z166 68),Z3376,Z6979,(R u68 Z166 68)⟩,⟨Z915,(R Z4431 u106 106),Z915,Z915⟩,⟨(R u78 Z1534 78),(R Z5388 u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2419,Z5982,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z373 68),Z3589,Z7192,(R u68 Z373 68)⟩,⟨Z1113,(R Z4636 u109 109),Z1113,Z1113⟩,⟨Z1637,(R (R Z5524 u102 102) u109 109),Z1637,Z1637⟩,⟨Z2661,Z6250,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z589 68),Z3775,Z7412,(R u68 Z589 68)⟩,⟨(R u121 Z1265 121),(R Z4991 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u68 Z1851 68),Z5642,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),Z6484,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 Z3037 121),Z6853,(R u65 Z24 65)⟩,⟨Z754,Z4119,Z7689,Z754⟩,⟨Z1422,(R (R Z5170 u109 109) u126 126),Z1422,Z1422⟩,⟨Z2194,(R Z5795 u109 109),Z2194,Z2194⟩⟩,⟨⟨(R u65 Z207 65),Z3425,Z7028,(R u65 Z207 65)⟩,⟨Z967,(R Z4480 u102 102),Z967,Z967⟩,⟨Z1572,(R Z5419 u102 102),Z1572,Z1572⟩,⟨(R u112 (R u110 Z2482 110) 112),Z6050,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩⟩,⟨⟨Z436,Z3639,Z7236,Z436⟩,⟨(R u87 Z1157 87),Z4706,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u65 Z1698 65),(R Z5560 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2705,Z6309,Z2705,Z2705⟩⟩,⟨⟨Z639,Z3801,Z7441,Z639⟩,⟨Z1302,(R (R Z5013 u106 106) u109 109),Z1302,Z1302⟩,⟨(R u117 Z1913 117),(R (R (R (R Z5669 u60 60) u102 102) u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2859,Z6542,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3221 64),Z6906,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u112 Z794 112),(R Z4275 u106 106),Z7773,(R u112 Z794 112)⟩,⟨Z1455,(R Z5328 u102 102),Z1455,Z1455⟩,⟨Z2233,(R (R (R Z5829 u60 60) u109 109) u124 124),Z2233,Z2233⟩⟩,⟨⟨(R Z277 u102 102),Z3483,Z7086,(R Z277 u102 102)⟩,⟨(R u68 Z1008 68),(R Z4546 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u87 Z1594 87),(R (R Z5461 u60 60) u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6122,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z518,Z3686,Z7297,Z518⟩,⟨(R u87 Z1179 87),(R (R Z4728 u60 60) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1770,(R (R Z5588 u102 102) u106 106),Z1770,Z1770⟩,⟨(R u53 Z2732 53),Z6358,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z3866,Z7498,(R u110 (R u78 Z693 78) 110)⟩,⟨Z1330,Z5046,Z1330,Z1330⟩,⟨Z2003,(R Z5708 u106 106),Z2003,Z2003⟩,⟨(R Z2909 u128 128),Z6594,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3321,Z6929,(R u4 Z146 4)⟩,⟨Z873,Z4371,Z7840,Z873⟩,⟨Z1500,(R (R Z5353 u102 102) u106 106),Z1500,Z1500⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z5866 u60 60) u124 124) u126 126),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3547,Z7134,(R u4 Z335 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4602,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u64 Z1615 64),(R (R Z5503 u60 60) u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2609,Z6190,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z551 4),Z3725,Z7353,(R u4 Z551 4)⟩,⟨(R u87 Z1216 87),Z4952,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1814,(R (R Z5615 u106 106) u126 126),Z1814,Z1814⟩,⟨(R u117 Z2752 117),Z6426,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z714,Z3891,Z7572,Z714⟩,⟨Z1366,(R Z5086 u126 126),Z1366,Z1366⟩,⟨Z2027,(R (R Z5740 u60 60) u124 124),Z2027,Z2027⟩,⟨(R u121 Z2932 121),Z6702,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2956 57),Z6784,(R u1 Z11 1)⟩,⟨Z739,(R Z4091 u109 109),Z7643,Z739⟩,⟨Z1394,(R (R (R Z5135 u60 60) u102 102) u124 124),Z1394,Z1394⟩,⟨(R u57 Z2089 57),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3385,Z6985,(R u68 Z170 68)⟩,⟨(R Z938 u23 23),(R Z4440 u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u78 Z1543 78),(R (R Z5405 u60 60) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2432 112),Z5994,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z384,Z3595,Z7199,Z384⟩,⟨Z1117,(R (R Z4643 u109 109) u126 126),Z1117,Z1117⟩,⟨Z1653,(R Z5531 u102 102),Z1653,Z1653⟩,⟨Z2667,Z6260,Z2667,Z2667⟩⟩,⟨⟨Z599,Z3783,Z7424,Z599⟩,⟨(R u121 Z1274 121),(R (R (R Z4999 u60 60) u102 102) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u68 Z1859 68),(R (R Z5647 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),Z6498,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z3041 121),Z6884,(R u65 Z28 65)⟩,⟨Z758,Z4156,Z7699,Z758⟩,⟨Z1431,Z5186,Z1431,Z1431⟩,⟨Z2206,Z5806,Z2206,Z2206⟩⟩,⟨⟨(R u65 Z218 65),Z3441,Z7042,(R u65 Z218 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4502 u60 60) u102 102) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1582,(R (R Z5428 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u112 Z2489 112),Z6062,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3645,Z7254,(R Z461 u14 14)⟩,⟨(R u87 Z1162 87),(R (R Z4711 u60 60) u124 124),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R Z2716 u124 124),Z6316,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z681 78),Z3808,Z7453,(R u78 Z681 78)⟩,⟨Z1313,(R Z5020 u106 106),Z1313,Z1313⟩,⟨(R Z1948 u46 46),(R (R (R Z5677 u60 60) u102 102) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,Z6550,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z88,(R Z3258 u128 128),Z6911,Z88⟩,⟨(R u112 (R u78 Z799 78) 112),Z4310,Z7785,(R u112 (R u78 Z799 78) 112)⟩,⟨Z1470,(R Z5332 u109 109),Z1470,Z1470⟩,⟨Z2237,(R (R Z5833 u109 109) u126 126),Z2237,Z2237⟩⟩,⟨⟨Z303,Z3493,Z7107,Z303⟩,⟨(R u68 Z1015 68),(R Z4555 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1598,(R (R (R Z5470 u60 60) u106 106) u124 124),Z1598,Z1598⟩,⟨Z2576,Z6134,Z2576,Z2576⟩⟩,⟨⟨Z529,Z3692,Z7304,Z529⟩,⟨Z1197,Z4905,Z1197,Z1197⟩,⟨Z1788,(R (R Z5596 u102 102) u126 126),Z1788,Z1788⟩,⟨(R u117 Z2738 117),Z6370,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z3875,Z7513,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1337,(R Z5052 u126 126),Z1337,Z1337⟩,⟨Z2009,(R Z5716 u106 106),Z2009,Z2009⟩,⟨(R u57 Z2917 57),Z6618,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3337,Z6936,(R u4 Z153 4)⟩,⟨Z885,Z4388,Z885,Z885⟩,⟨Z1505,(R (R Z5361 u102 102) u126 126),Z1505,Z1505⟩,⟨(R Z2318 u46 46),(R (R Z5870 u60 60) u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u4 Z345 4),Z3568,Z7164,(R u4 Z345 4)⟩,⟨Z1076,(R (R Z4609 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u64 Z1619 64),(R Z5508 u126 126),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2618,Z6202,Z2618,Z2618⟩⟩,⟨⟨(R u4 Z560 4),Z3730,Z7364,(R u4 Z560 4)⟩,⟨Z1221,Z4965,Z1221,Z1221⟩,⟨Z1818,(R (R Z5622 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2756 53),Z6440,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z718,Z4052,Z7586,Z718⟩,⟨Z1372,Z5102,Z1372,Z1372⟩,⟨Z2031,(R (R (R Z5750 u60 60) u124 124) u126 126),Z2031,Z2031⟩,⟨(R u121 Z2936 121),Z6721,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3010 57),Z6815,(R u1 Z15 1)⟩,⟨Z745,Z4107,Z7665,Z745⟩,⟨Z1400,(R Z5148 u106 106),Z1400,Z1400⟩,⟨(R u121 Z2123 121),(R (R Z5784 u106 106) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3412,Z6996,(R u68 Z174 68)⟩,⟨(R Z943 u23 23),(R (R Z4459 u60 60) u124 124),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1556,Z5411,Z1556,Z1556⟩,⟨(R u112 Z2436 112),Z6010,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3619,Z7224,(R u1 Z396 1)⟩,⟨Z1122,Z4674,Z1122,Z1122⟩,⟨(R Z1657 u128 128),(R Z5542 u106 106),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2689,Z6274,Z2689,Z2689⟩⟩,⟨⟨(R Z620 u14 14),Z3789,Z7429,(R Z620 u14 14)⟩,⟨(R u121 Z1280 121),Z5003,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u68 Z1864 68),(R Z5652 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2835 117),Z6522,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u53 Z3123 53) 57),Z6891,(R u65 Z32 65)⟩,⟨(R (R Z781 u14 14) u48 48),(R (R Z4179 u60 60) u124 124),Z7715,(R (R Z781 u14 14) u48 48)⟩,⟨(R Z1443 u124 124),(R (R Z5191 u60 60) u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2217,(R Z5812 u126 126),Z2217,Z2217⟩⟩,⟨⟨Z244,Z3467,Z7068,Z244⟩,⟨(R u4 Z986 4),Z4518,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1586,Z5437,Z1586,Z1586⟩,⟨(R u112 Z2498 112),Z6078,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u78 Z472 78),Z3671,Z7262,(R u78 Z472 78)⟩,⟨(R u87 Z1167 87),Z4720,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1734,(R (R Z5578 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u53 Z2722 53),Z6326,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z3833,Z7462,(R u110 (R u78 Z685 78) 110)⟩,⟨Z1319,(R Z5027 u126 126),Z1319,Z1319⟩,⟨Z1982,(R (R (R Z5695 u60 60) u102 102) u124 124),Z1982,Z1982⟩,⟨Z2895,Z6561,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3263,Z6918,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z814 1),Z4328,Z7800,(R u1 Z814 1)⟩,⟨Z1474,Z5339,Z1474,Z1474⟩,⟨Z2241,(R (R Z5854 u60 60) u124 124),Z2241,Z2241⟩⟩,⟨⟨Z316,Z3501,Z7115,Z316⟩,⟨(R u53 Z1030 53),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1607,(R Z5479 u126 126),Z1607,Z1607⟩,⟨Z2598,Z6150,Z2598,Z2598⟩⟩,⟨⟨Z538,Z3712,Z7335,Z538⟩,⟨(R Z1207 u23 23),(R Z4919 u126 126),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1796,(R (R Z5605 u60 60) u124 124),Z1796,Z1796⟩,⟨(R u117 Z2742 117),Z6390,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z706,Z3879,Z7525,Z706⟩,⟨Z1341,(R Z5056 u126 126),Z1341,Z1341⟩,⟨Z2013,(R (R Z5722 u60 60) u124 124),Z2013,Z2013⟩,⟨(R u57 Z2921 57),Z6644,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3352,Z6944,(R u4 Z157 4)⟩,⟨Z899,Z4408,Z899,Z899⟩,⟨Z1513,(R Z5373 u106 106),Z1513,Z1513⟩,⟨Z2401,Z5918,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z352 4),Z3575,Z7178,(R u4 Z352 4)⟩,⟨Z1087,(R Z4616 u126 126),Z1087,Z1087⟩,⟨Z1623,Z5512,Z1623,Z1623⟩,⟨Z2634,Z6222,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z566 4),Z3737,Z7386,(R u4 Z566 4)⟩,⟨Z1226,(R Z4977 u126 126),Z1226,Z1226⟩,⟨(R u4 Z1828 4),(R Z5627 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),Z6454,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z722,Z4067,Z7599,Z722⟩,⟨Z1377,(R Z5107 u109 109),Z1377,Z1377⟩,⟨(R Z2055 u48 48),(R Z5755 u106 106),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2940 121),Z6740,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3014 57),Z6827,(R u65 Z20 65)⟩,⟨Z750,(R Z4114 u126 126),Z7675,Z750⟩,⟨(R Z1418 u60 60),(R (R Z5162 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2157 u46 46),(R (R Z5788 u106 106) u126 126),(R Z2157 u46 46),(R Z2157 u46 46)⟩⟩,⟨⟨(R u1 Z181 1),Z3418,Z7006,(R u1 Z181 1)⟩,⟨(R u87 Z954 87),Z4467,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1563,(R (R (R Z5415 u60 60) u124 124) u126 126),Z1563,Z1563⟩,⟨Z2446,Z6034,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z422 65),Z3632,Z7231,(R u65 Z422 65)⟩,⟨Z1126,(R (R Z4684 u60 60) u124 124),Z1126,Z1126⟩,⟨Z1680,(R Z5550 u106 106),Z1680,Z1680⟩,⟨Z2693,Z6294,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z628 78),Z3795,Z7435,(R u78 Z628 78)⟩,⟨Z1294,(R (R Z5009 u60 60) u124 124),Z1294,Z1294⟩,⟨(R u53 Z1879 53),(R Z5662 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6534,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3183 u46 46),Z6899,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z787 78),Z4186,Z7745,(R u78 Z787 78)⟩,⟨Z1447,(R Z5319 u109 109),Z1447,Z1447⟩,⟨Z2224,(R Z5823 u109 109),Z2224,Z2224⟩⟩,⟨⟨(R Z254 u14 14),Z3472,Z7073,(R Z254 u14 14)⟩,⟨(R u68 Z999 68),Z4538,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u87 Z1590 87),(R (R Z5444 u102 102) u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6106,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z512,Z3680,Z7281,Z512⟩,⟨(R u87 Z1175 87),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1762 u106 106),(R (R (R Z5584 u60 60) u124 124) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2727 53),Z6340,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3840,Z7476,(R u78 Z689 78)⟩,⟨Z1326,(R (R Z5034 u109 109) u126 126),Z1326,Z1326⟩,⟨Z1995,(R Z5704 u102 102),Z1995,Z1995⟩,⟨Z2904,Z6578,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3279 64),Z6922,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z845 65),Z4356,Z7821,(R u65 Z845 65)⟩,⟨Z1496,Z5346,Z1496,Z1496⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z5861 u60 60) u124 124),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩⟩,⟨⟨(R u87 Z323 87),Z3530,Z7123,(R u87 Z323 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4588 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1611,(R Z5487 u109 109),Z1611,Z1611⟩,⟨Z2602,Z6174,Z2602,Z2602⟩⟩,⟨⟨Z544,Z3719,Z7340,Z544⟩,⟨(R u87 Z1211 87),(R Z4942 u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1803,(R (R Z5609 u106 106) u109 109),Z1803,Z1803⟩,⟨(R u117 Z2747 117),Z6410,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z710,Z3883,Z7549,Z710⟩,⟨Z1349,(R Z5078 u106 106),Z1349,Z1349⟩,⟨Z2022,(R (R (R Z5729 u60 60) u109 109) u124 124),Z2022,Z2022⟩,⟨(R u57 Z2928 57),Z6666,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3359,Z6964,(R u68 Z162 68)⟩,⟨Z908,Z4417,Z908,Z908⟩,⟨Z1528,(R (R (R Z5379 u60 60) u106 106) u124 124),Z1528,Z1528⟩,⟨Z2415,Z5966,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z366 68),Z3583,Z7185,(R u68 Z366 68)⟩,⟨Z1098,(R Z4629 u109 109),Z1098,Z1098⟩,⟨Z1627,(R (R Z5518 u60 60) u124 124),Z1627,Z1627⟩,⟨Z2648,Z6236,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z581 68),Z3750,Z7400,(R u68 Z581 68)⟩,⟨(R u57 Z1239 57),(R Z4983 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u4 Z1836 4),Z5638,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2780 117),Z6470,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z728,(R Z4076 u102 102),Z7620,Z728⟩,⟨Z1386,(R Z5115 u102 102),Z1386,Z1386⟩,⟨(R u112 Z2064 112),(R Z5760 u106 106),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2944 121),Z6755,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z2953 57),Z6776,(R u1 Z8 1)⟩,⟨Z736,Z4087,Z7637,Z736⟩,⟨Z1391,(R Z5125 u126 126),Z1391,Z1391⟩,⟨(R Z2079 u102 102),(R Z5775 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩⟩,⟨⟨(R u68 Z167 68),Z3380,Z6980,(R u68 Z167 68)⟩,⟨Z916,Z4435,Z916,Z916⟩,⟨Z1537,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1537,Z1537⟩,⟨Z2420,Z5986,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z377 68),Z3591,Z7193,(R u68 Z377 68)⟩,⟨Z1114,(R (R (R Z4638 u60 60) u109 109) u124 124),Z1114,Z1114⟩,⟨Z1643,(R Z5528 u102 102),Z1643,Z1643⟩,⟨Z2662,Z6253,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z590 68),Z3778,Z7420,(R u68 Z590 68)⟩,⟨(R u121 Z1268 121),(R (R Z4992 u102 102) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u68 Z1853 68),(R (R Z5644 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),Z6486,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z3038 121),Z6866,(R u65 Z25 65)⟩,⟨Z755,Z4120,Z7691,Z755⟩,⟨Z1423,(R Z5171 u109 109),Z1423,Z1423⟩,⟨Z2195,Z5802,Z2195,Z2195⟩⟩,⟨⟨(R u65 Z208 65),Z3427,Z7034,(R u65 Z208 65)⟩,⟨Z970,(R (R Z4482 u102 102) u109 109),Z970,Z970⟩,⟨(R Z1574 u23 23),Z5420,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u112 (R u110 Z2484 110) 112),Z6054,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩⟩,⟨⟨Z440,Z3641,Z7238,Z440⟩,⟨(R u87 Z1158 87),Z4707,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u65 Z1700 65),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2713 u124 124),Z6310,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z651 u109 109),Z3803,Z7442,(R Z651 u109 109)⟩,⟨Z1305,(R Z5017 u106 106),Z1305,Z1305⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5671 u102 102) u106 106),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2865,Z6545,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3228,Z6907,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u78 Z796 78),(R Z4283 u109 109),Z7774,(R u78 Z796 78)⟩,⟨Z1459,Z5329,Z1459,Z1459⟩,⟨Z2234,(R (R Z5830 u109 109) u126 126),Z2234,Z2234⟩⟩,⟨⟨Z281,Z3488,Z7087,Z281⟩,⟨(R u68 Z1010 68),Z4550,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1595,Z5463,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6126,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z523,Z3689,Z7298,Z523⟩,⟨(R u87 Z1180 87),(R Z4730 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1773,(R (R Z5590 u102 102) u109 109),Z1773,Z1773⟩,⟨(R u53 Z2735 53),Z6361,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z3868,Z7501,(R u110 (R u78 Z694 78) 110)⟩,⟨Z1331,(R (R Z5048 u60 60) u124 124),Z1331,Z1331⟩,⟨Z2004,(R Z5713 u106 106),Z2004,Z2004⟩,⟨(R Z2910 u128 128),Z6602,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3323,Z6930,(R u4 Z147 4)⟩,⟨Z875,(R Z4376 u102 102),Z875,Z875⟩,⟨Z1501,(R Z5354 u102 102),Z1501,Z1501⟩,⟨Z2308,(R (R Z5867 u60 60) u124 124),Z2308,Z2308⟩⟩,⟨⟨(R u4 Z339 4),Z3548,Z7142,(R u4 Z339 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4604,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u64 Z1616 64),Z5505,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2610,Z6193,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z554 4),Z3726,Z7359,(R u4 Z554 4)⟩,⟨(R u87 Z1217 87),Z4953,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1815,(R Z5616 u106 106),Z1815,Z1815⟩,⟨Z2753,Z6430,Z2753,Z2753⟩⟩,⟨⟨Z715,Z3951,Z7575,Z715⟩,⟨Z1367,Z5087,Z1367,Z1367⟩,⟨Z2028,(R Z5741 u126 126),Z2028,Z2028⟩,⟨(R u121 Z2933 121),Z6713,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2981 121),Z6787,(R u1 Z12 1)⟩,⟨Z742,(R Z4092 u109 109),Z7649,Z742⟩,⟨Z1395,(R (R Z5136 u102 102) u126 126),Z1395,Z1395⟩,⟨(R u57 Z2095 57),(R (R Z5781 u106 106) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3386,Z6986,(R u68 Z171 68)⟩,⟨(R Z940 u23 23),Z4451,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1548 u126 126),(R Z5406 u126 126),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R u112 Z2433 112),Z5998,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z387,Z3596,Z7200,Z387⟩,⟨Z1118,(R (R Z4644 u109 109) u126 126),Z1118,Z1118⟩,⟨(R Z1654 u128 128),Z5533,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2669,Z6262,Z2669,Z2669⟩⟩,⟨⟨Z615,Z3784,Z7425,Z615⟩,⟨(R u121 Z1276 121),(R (R Z5000 u102 102) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u68 Z1860 68),(R Z5648 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),Z6502,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 (R u53 Z3110 53) 57),Z6885,(R u65 Z29 65)⟩,⟨Z766,(R Z4159 u109 109),Z7702,Z766⟩,⟨Z1432,(R (R Z5187 u60 60) u124 124),Z1432,Z1432⟩,⟨Z2207,(R (R Z5808 u60 60) u124 124),Z2207,Z2207⟩⟩,⟨⟨(R u65 Z219 65),Z3446,Z7044,(R u65 Z219 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4504 u60 60) u102 102) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1583,(R Z5429 u126 126),Z1583,Z1583⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6066,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩⟩,⟨⟨(R Z462 u14 14),Z3647,Z7257,(R Z462 u14 14)⟩,⟨(R u87 Z1163 87),(R Z4716 u126 126),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1718,(R (R Z5574 u60 60) u124 124),Z1718,Z1718⟩,⟨(R Z2717 u124 124),Z6318,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z3809,Z7455,(R u110 (R u78 Z682 78) 110)⟩,⟨Z1315,(R Z5021 u109 109),Z1315,Z1315⟩,⟨(R Z1949 u46 46),(R (R (R (R Z5684 u60 60) u102 102) u109 109) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u64 Z2879 64),Z6557,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3259 u128 128),Z6914,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u112 (R u78 Z800 78) 112),Z4311,Z7788,(R u112 (R u78 Z800 78) 112)⟩,⟨Z1471,Z5334,Z1471,Z1471⟩,⟨Z2238,(R (R (R (R Z5835 u60 60) u109 109) u124 124) u126 126),Z2238,Z2238⟩⟩,⟨⟨(R Z304 u23 23),Z3495,Z7108,(R Z304 u23 23)⟩,⟨(R u68 Z1016 68),(R Z4556 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u87 Z1599 87),(R (R Z5471 u106 106) u126 126),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2581,Z6138,Z2581,Z2581⟩⟩,⟨⟨Z531,Z3696,Z7317,Z531⟩,⟨(R Z1203 u23 23),Z4907,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1789,(R Z5597 u102 102),Z1789,Z1789⟩,⟨(R u117 Z2739 117),Z6374,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z3876,Z7516,(R u110 (R u78 Z698 78) 110)⟩,⟨Z1338,Z5053,Z1338,Z1338⟩,⟨Z2010,(R Z5717 u109 109),Z2010,Z2010⟩,⟨(R u57 Z2918 57),Z6622,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3339,Z6937,(R u4 Z154 4)⟩,⟨Z887,(R Z4391 u109 109),Z887,Z887⟩,⟨Z1507,(R Z5362 u102 102),Z1507,Z1507⟩,⟨(R Z2319 u46 46),(R Z5871 u126 126),(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u4 Z346 4),Z3570,Z7173,(R u4 Z346 4)⟩,⟨Z1079,(R (R Z4610 u60 60) u124 124),Z1079,Z1079⟩,⟨Z1620,(R Z5509 u102 102),Z1620,Z1620⟩,⟨Z2620,Z6206,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z561 4),Z3732,Z7367,(R u4 Z561 4)⟩,⟨Z1222,Z4966,Z1222,Z1222⟩,⟨(R u4 Z1822 4),(R Z5623 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2757 53),Z6442,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z719,Z4059,Z7594,Z719⟩,⟨Z1373,(R Z5103 u102 102),Z1373,Z1373⟩,⟨Z2033,(R (R Z5751 u60 60) u124 124),Z2033,Z2033⟩,⟨(R u121 Z2937 121),Z6725,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3011 57),Z6822,(R u1 Z16 1)⟩,⟨Z746,Z4108,Z7667,Z746⟩,⟨Z1405,(R (R (R Z5154 u60 60) u106 106) u124 124),Z1405,Z1405⟩,⟨(R u121 Z2125 121),(R Z5785 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨Z175,Z3413,Z6998,Z175⟩,⟨(R u87 Z948 87),(R (R Z4460 u60 60) u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1557,(R (R Z5412 u60 60) u124 124),Z1557,Z1557⟩,⟨(R u112 Z2437 112),Z6018,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3620,Z7227,(R u1 Z398 1)⟩,⟨Z1123,Z4676,Z1123,Z1123⟩,⟨(R Z1658 u128 128),(R Z5547 u106 106),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2690 u60 60),Z6282,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z621 u14 14),Z3791,Z7431,(R Z621 u14 14)⟩,⟨Z1288,(R Z5004 u109 109),Z1288,Z1288⟩,⟨Z1865,(R Z5659 u102 102),Z1865,Z1865⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6524,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u117 Z3142 117) 121),Z6892,(R u65 Z33 65)⟩,⟨(R (R Z782 u14 14) u48 48),(R (R Z4180 u60 60) u124 124),Z7720,(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1444 u124 124),(R Z5192 u126 126),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2219,(R (R (R Z5814 u60 60) u124 124) u126 126),Z2219,Z2219⟩⟩,⟨⟨(R Z249 u14 14),Z3469,Z7070,(R Z249 u14 14)⟩,⟨(R u4 Z987 4),Z4520,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u87 Z1587 87),(R (R Z5440 u60 60) u124 124),(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R (R u112 Z2505 112) u128 128),Z6082,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩⟩,⟨⟨(R u78 Z478 78),Z3674,Z7269,(R u78 Z478 78)⟩,⟨(R u87 Z1169 87),(R (R (R Z4721 u60 60) u124 124) u126 126),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1735,(R (R Z5581 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u53 Z2724 53),Z6329,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3835,Z7465,(R u78 Z686 78)⟩,⟨Z1320,Z5028,Z1320,Z1320⟩,⟨Z1984,(R (R (R Z5699 u60 60) u102 102) u124 124),Z1984,Z1984⟩,⟨Z2897,Z6562,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 Z3266 64),Z6919,(R u68 (R u65 Z115 65) 68)⟩,⟨Z833,Z4336,Z7801,Z833⟩,⟨Z1476,(R Z5340 u102 102),Z1476,Z1476⟩,⟨Z2242,Z5856,Z2242,Z2242⟩⟩,⟨⟨(R u87 Z317 87),Z3503,Z7116,(R u87 Z317 87)⟩,⟨(R u53 Z1032 53),(R Z4585 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1608,Z5480,Z1608,Z1608⟩,⟨Z2599,Z6158,Z2599,Z2599⟩⟩,⟨⟨Z540,Z3713,Z7336,Z540⟩,⟨Z1208,Z4920,Z1208,Z1208⟩,⟨Z1797,(R Z5606 u126 126),Z1797,Z1797⟩,⟨(R u117 Z2743 117),Z6394,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z707,Z3880,Z7528,Z707⟩,⟨Z1346,Z5074,Z1346,Z1346⟩,⟨Z2016,(R Z5723 u126 126),Z2016,Z2016⟩,⟨(R u57 Z2922 57),Z6646,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3353,Z6956,(R u4 Z158 4)⟩,⟨Z901,(R (R Z4410 u60 60) u124 124),Z901,Z901⟩,⟨Z1515,(R (R Z5374 u106 106) u109 109),Z1515,Z1515⟩,⟨Z2412,Z5954,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z353 4),Z3579,Z7179,(R u4 Z353 4)⟩,⟨Z1088,Z4618,Z1088,Z1088⟩,⟨(R u64 Z1624 64),(R Z5513 u109 109),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2635,Z6224,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z574 68),Z3738,Z7389,(R u68 Z574 68)⟩,⟨Z1228,Z4978,Z1228,Z1228⟩,⟨(R u4 Z1831 4),(R (R (R Z5629 u60 60) u109 109) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),Z6458,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z723,Z4068,Z7602,Z723⟩,⟨Z1379,(R (R Z5112 u60 60) u124 124),Z1379,Z1379⟩,⟨(R Z2056 u48 48),(R Z5757 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2941 121),Z6748,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3015 57),Z6829,(R u65 Z21 65)⟩,⟨Z751,(R Z4115 u126 126),Z7679,Z751⟩,⟨(R Z1419 u60 60),(R Z5163 u126 126),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R Z2159 u46 46),(R Z5790 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3420,Z7007,(R u1 Z186 1)⟩,⟨(R u87 Z956 87),Z4468,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1565,(R (R Z5416 u60 60) u124 124),Z1565,Z1565⟩,⟨Z2447,Z6038,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z424 65),Z3633,Z7232,(R u65 Z424 65)⟩,⟨Z1127,Z4690,Z1127,Z1127⟩,⟨(R u65 Z1689 65),(R (R Z5556 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2698,Z6298,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z631 78),Z3797,Z7436,(R u78 Z631 78)⟩,⟨Z1296,(R Z5010 u126 126),Z1296,Z1296⟩,⟨(R u53 Z1885 53),(R (R Z5663 u102 102) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2846 117),Z6537,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3211,Z6901,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4187,Z7751,(R u112 (R u78 Z788 78) 112)⟩,⟨Z1449,(R (R Z5324 u60 60) u124 124),Z1449,Z1449⟩,⟨Z2225,(R (R (R Z5825 u60 60) u109 109) u124 124),Z2225,Z2225⟩⟩,⟨⟨(R u78 Z256 78),Z3473,Z7077,(R u78 Z256 78)⟩,⟨(R u68 Z1002 68),Z4539,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1591,(R (R (R Z5451 u60 60) u102 102) u124 124),Z1591,Z1591⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6110,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z514,Z3682,Z7290,Z514⟩,⟨(R u87 Z1176 87),(R (R Z4725 u60 60) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5585 u60 60) u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2728 53),Z6342,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3854,Z7477,(R u78 Z690 78)⟩,⟨Z1327,(R Z5035 u109 109),Z1327,Z1327⟩,⟨Z1998,(R (R (R (R Z5705 u60 60) u102 102) u124 124) u126 126),Z1998,Z1998⟩,⟨(R Z2906 u128 128),Z6582,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R u64 (R (R Z3287 u48 48) u60 60) 64),Z6923,(R u4 Z143 4)⟩,⟨(R u65 Z851 65),(R (R Z4358 u60 60) u124 124),Z7824,(R u65 Z851 65)⟩,⟨Z1497,(R (R Z5349 u60 60) u124 124),Z1497,Z1497⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5862 u126 126),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨(R u87 Z327 87),Z3531,Z7125,(R u87 Z327 87)⟩,⟨(R u117 Z1058 117),(R Z4590 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1612,Z5494,Z1612,Z1612⟩,⟨Z2606,Z6182,Z2606,Z2606⟩⟩,⟨⟨Z545,Z3721,Z7341,Z545⟩,⟨(R u87 Z1212 87),(R (R Z4949 u60 60) u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1805,(R Z5611 u106 106),Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z6414,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z711,Z3884,Z7558,Z711⟩,⟨Z1358,Z5079,Z1358,Z1358⟩,⟨Z2024,(R (R Z5730 u109 109) u126 126),Z2024,Z2024⟩,⟨(R u57 Z2929 57),Z6678,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3372,Z6968,(R u68 Z163 68)⟩,⟨Z911,Z4418,Z911,Z911⟩,⟨(R u78 Z1529 78),(R (R Z5380 u106 106) u126 126),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2416,Z5970,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z367 68),Z3585,Z7186,(R u68 Z367 68)⟩,⟨Z1101,(R Z4630 u109 109),Z1101,Z1101⟩,⟨Z1633,(R Z5519 u126 126),Z1633,Z1633⟩,⟨Z2649,Z6238,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z583 68),Z3753,Z7401,(R u68 Z583 68)⟩,⟨(R u57 Z1242 57),(R (R Z4988 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u4 Z1837 4),Z5639,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2783 117),Z6474,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z730,Z4078,Z7624,Z730⟩,⟨Z1387,Z5116,Z1387,Z1387⟩,⟨(R u112 Z2065 112),(R (R Z5762 u106 106) u109 109),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2945 121),Z6761,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2954 57),Z6781,(R u1 Z9 1)⟩,⟨Z737,Z4088,Z7640,Z737⟩,⟨Z1392,Z5126,Z1392,Z1392⟩,⟨Z2083,(R (R (R Z5776 u60 60) u106 106) u124 124),Z2083,Z2083⟩⟩,⟨⟨(R u68 Z168 68),Z3382,Z6982,(R u68 Z168 68)⟩,⟨Z917,Z4436,Z917,Z917⟩,⟨(R u78 Z1538 78),(R (R Z5395 u109 109) u126 126),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2421,Z5989,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z378 68),Z3593,Z7194,(R u68 Z378 68)⟩,⟨Z1115,(R (R (R Z4640 u60 60) u109 109) u124 124),Z1115,Z1115⟩,⟨Z1644,(R (R (R Z5529 u60 60) u102 102) u124 124),Z1644,Z1644⟩,⟨Z2665,Z6254,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z592 68),Z3780,Z7421,(R u68 Z592 68)⟩,⟨(R u121 Z1270 121),(R Z4993 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u68 Z1854 68),(R Z5645 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),Z6493,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3039 121),Z6872,(R u65 Z26 65)⟩,⟨Z756,Z4134,Z7694,Z756⟩,⟨Z1425,(R (R Z5180 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2196,(R (R Z5804 u60 60) u124 124),Z2196,Z2196⟩⟩,⟨⟨(R u65 Z212 65),Z3428,Z7038,(R u65 Z212 65)⟩,⟨(R u4 Z973 4),(R Z4491 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1580,Z5422,Z1580,Z1580⟩,⟨(R u112 Z2485 112),Z6058,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z450,Z3642,Z7239,Z450⟩,⟨(R u87 Z1160 87),Z4708,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u65 Z1703 65),(R (R Z5564 u109 109) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2714 u124 124),Z6312,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u78 Z679 78),Z3805,Z7444,(R u78 Z679 78)⟩,⟨Z1310,(R (R (R Z5018 u60 60) u106 106) u124 124),Z1310,Z1310⟩,⟨Z1937,(R Z5675 u102 102),Z1937,Z1937⟩,⟨(R u64 Z2876 64),Z6546,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3237,Z6908,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u112 (R u78 Z797 78) 112),(R (R Z4302 u60 60) u124 124),Z7779,(R u112 (R u78 Z797 78) 112)⟩,⟨Z1464,(R Z5330 u106 106),Z1464,Z1464⟩,⟨Z2235,(R Z5831 u109 109),Z2235,Z2235⟩⟩,⟨⟨Z290,Z3489,Z7089,Z290⟩,⟨(R u68 Z1012 68),Z4551,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u87 Z1596 87),(R Z5464 u106 106),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2560,Z6129,Z2560,Z2560⟩⟩,⟨⟨Z525,Z3690,Z7299,Z525⟩,⟨(R u87 Z1181 87),(R Z4731 u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1782,(R Z5594 u102 102),Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z6362,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3873,Z7502,(R u78 Z695 78)⟩,⟨Z1335,Z5050,Z1335,Z1335⟩,⟨Z2007,(R (R (R Z5714 u60 60) u106 106) u124 124),Z2007,Z2007⟩,⟨(R Z2911 u128 128),Z6606,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3327,Z6934,(R u4 Z149 4)⟩,⟨Z879,Z4380,Z879,Z879⟩,⟨Z1502,(R Z5359 u102 102),Z1502,Z1502⟩,⟨Z2310,(R Z5868 u126 126),Z2310,Z2310⟩⟩,⟨⟨(R u4 Z340 4),Z3550,Z7155,(R u4 Z340 4)⟩,⟨(R u117 Z1067 117),Z4606,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1617,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1617,Z1617⟩,⟨Z2611,Z6194,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z555 4),Z3727,Z7362,(R u4 Z555 4)⟩,⟨(R u87 Z1218 87),Z4960,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1816,(R Z5617 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2754 53),Z6437,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z716,Z3959,Z7576,Z716⟩,⟨Z1368,(R (R Z5099 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2029,(R (R Z5747 u60 60) u124 124),Z2029,Z2029⟩,⟨(R u121 Z2934 121),Z6715,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z2998 u106 106) u124 124) u126 126),Z6790,(R u1 Z13 1)⟩,⟨Z743,Z4103,Z7657,Z743⟩,⟨Z1396,(R Z5137 u102 102),Z1396,Z1396⟩,⟨(R u57 Z2100 57),(R Z5782 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3388,Z6989,(R u68 Z172 68)⟩,⟨Z941,(R (R Z4457 u60 60) u124 124),Z941,Z941⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R u112 Z2434 112),Z6002,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3611,Z7212,(R u1 Z389 1)⟩,⟨Z1119,(R Z4646 u109 109),Z1119,Z1119⟩,⟨(R Z1655 u128 128),Z5538,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2672,Z6266,Z2672,Z2672⟩⟩,⟨⟨Z618,Z3786,Z7426,Z618⟩,⟨(R u121 Z1277 121),(R Z5001 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u68 Z1862 68),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2833 117),Z6510,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 (R u53 Z3116 53) 57),Z6886,(R u65 Z30 65)⟩,⟨(R Z779 u14 14),Z4167,Z7709,(R Z779 u14 14)⟩,⟨Z1441,Z5189,Z1441,Z1441⟩,⟨Z2212,(R Z5809 u126 126),Z2212,Z2212⟩⟩,⟨⟨Z225,Z3462,Z7050,Z225⟩,⟨(R u4 Z982 4),(R Z4510 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u87 Z1584 87),Z5430,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6070,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩⟩,⟨⟨Z464,Z3649,Z7258,Z464⟩,⟨(R u87 Z1164 87),Z4718,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1723,(R Z5575 u126 126),Z1723,Z1723⟩,⟨(R Z2718 u124 124),Z6322,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 Z683 78),Z3823,Z7458,(R u78 Z683 78)⟩,⟨Z1316,Z5023,Z1316,Z1316⟩,⟨(R Z1950 u46 46),(R (R (R Z5685 u102 102) u109 109) u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2891,Z6558,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3260 u128 128),Z6915,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u112 Z803 112),Z4312,Z7794,(R u112 Z803 112)⟩,⟨Z1472,(R (R Z5337 u60 60) u124 124),Z1472,Z1472⟩,⟨Z2239,(R (R (R Z5836 u60 60) u109 109) u124 124),Z2239,Z2239⟩⟩,⟨⟨(R Z306 u23 23),Z3498,Z7111,(R Z306 u23 23)⟩,⟨Z1018,(R (R Z4558 u106 106) u109 109),Z1018,Z1018⟩,⟨Z1602,(R Z5472 u106 106),Z1602,Z1602⟩,⟨Z2582,Z6142,Z2582,Z2582⟩⟩,⟨⟨Z532,Z3707,Z7329,Z532⟩,⟨(R Z1205 u23 23),Z4908,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1790,Z5599,Z1790,Z1790⟩,⟨(R u117 Z2740 117),Z6378,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3877,Z7519,(R u78 Z699 78)⟩,⟨Z1339,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1339,Z1339⟩,⟨Z2011,Z5719,Z2011,Z2011⟩,⟨(R u57 Z2919 57),Z6634,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3341,Z6940,(R u4 Z155 4)⟩,⟨Z888,Z4400,Z888,Z888⟩,⟨Z1509,(R (R Z5370 u60 60) u124 124),Z1509,Z1509⟩,⟨(R Z2320 u46 46),(R (R (R Z5872 u60 60) u124 124) u126 126),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u4 Z347 4),Z3572,Z7176,(R u4 Z347 4)⟩,⟨Z1082,(R (R Z4612 u60 60) u124 124),Z1082,Z1082⟩,⟨(R u64 Z1621 64),Z5510,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2621,Z6210,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z563 4),Z3733,Z7380,(R u4 Z563 4)⟩,⟨Z1223,Z4975,Z1223,Z1223⟩,⟨(R u4 Z1825 4),Z5624,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),Z6450,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z720,Z4063,Z7595,Z720⟩,⟨Z1374,(R Z5105 u106 106),Z1374,Z1374⟩,⟨Z2034,(R Z5752 u126 126),Z2034,Z2034⟩,⟨(R u121 Z2938 121),Z6728,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3012 57),Z6823,(R u1 Z17 1)⟩,⟨Z748,(R (R Z4110 u60 60) u124 124),Z7670,Z748⟩,⟨Z1415,(R (R Z5155 u106 106) u126 126),Z1415,Z1415⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R (R Z5786 u60 60) u106 106) u124 124) u126 126),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩⟩,⟨⟨(R u1 Z176 1),Z3415,Z6999,(R u1 Z176 1)⟩,⟨(R u87 Z950 87),(R Z4463 u126 126),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1559,(R Z5413 u126 126),Z1559,Z1559⟩,⟨Z2444,Z6022,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z415 65),Z3621,Z7228,(R u65 Z415 65)⟩,⟨Z1124,(R (R Z4682 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1659,(R (R (R Z5548 u60 60) u106 106) u124 124),Z1659,Z1659⟩,⟨(R Z2691 u60 60),Z6284,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z626 78),Z3793,Z7432,(R u78 Z626 78)⟩,⟨Z1289,Z5007,Z1289,Z1289⟩,⟨Z1871,(R (R (R Z5660 u60 60) u102 102) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2843 117),Z6526,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 (R u117 Z3149 117) 121),Z6896,(R u65 Z34 65)⟩,⟨(R Z783 u48 48),(R Z4183 u126 126),Z7724,(R Z783 u48 48)⟩,⟨(R Z1445 u124 124),Z5313,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2222,(R (R Z5815 u60 60) u124 124),Z2222,Z2222⟩⟩,⟨⟨(R Z250 u14 14),Z3470,Z7071,(R Z250 u14 14)⟩,⟨(R u4 Z989 4),(R Z4522 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u87 Z1588 87),(R Z5441 u126 126),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6090,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),Z3675,Z7275,(R Z490 u106 106)⟩,⟨(R u87 Z1172 87),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1736,(R Z5582 u126 126),Z1736,Z1736⟩,⟨(R u53 Z2725 53),Z6330,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z3837,Z7468,(R u110 (R u78 Z687 78) 110)⟩,⟨Z1322,(R Z5030 u109 109),Z1322,Z1322⟩,⟨Z1985,(R Z5701 u102 102),Z1985,Z1985⟩,⟨Z2898,Z6570,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3268 64),Z6920,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z840 65),Z4352,Z7806,(R u65 Z840 65)⟩,⟨Z1478,(R Z5342 u106 106),Z1478,Z1478⟩,⟨Z2244,(R (R Z5857 u60 60) u124 124),Z2244,Z2244⟩⟩,⟨⟨(R u87 Z321 87),Z3505,Z7119,(R u87 Z321 87)⟩,⟨(R u53 Z1041 53),(R Z4586 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1609,(R (R (R Z5485 u60 60) u109 109) u124 124),Z1609,Z1609⟩,⟨Z2600,Z6162,Z2600,Z2600⟩⟩,⟨⟨Z541,Z3715,Z7337,Z541⟩,⟨(R u87 Z1209 87),Z4938,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1799,Z5607,Z1799,Z1799⟩,⟨(R u117 Z2744 117),Z6406,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z708,Z3881,Z7536,Z708⟩,⟨Z1347,Z5075,Z1347,Z1347⟩,⟨Z2018,Z5724,Z2018,Z2018⟩,⟨(R u57 Z2926 57),Z6654,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3355,Z6961,(R u68 Z160 68)⟩,⟨Z903,(R (R Z4412 u60 60) u124 124),Z903,Z903⟩,⟨Z1518,(R Z5376 u106 106),Z1518,Z1518⟩,⟨Z2413,Z5958,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z361 68),Z3581,Z7180,(R u68 Z361 68)⟩,⟨Z1090,Z4619,Z1090,Z1090⟩,⟨(R u64 Z1625 64),Z5515,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2636,Z6226,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z577 68),Z3739,Z7395,(R u68 Z577 68)⟩,⟨Z1234,Z4980,Z1234,Z1234⟩,⟨(R u4 Z1833 4),(R (R Z5630 u109 109) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),Z6462,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z724,Z4070,Z7609,Z724⟩,⟨Z1381,(R Z5113 u126 126),Z1381,Z1381⟩,⟨(R u112 Z2061 112),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2942 121),Z6749,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3024 u60 60),Z6836,(R u65 Z22 65)⟩,⟨Z752,(R Z4116 u126 126),Z7685,Z752⟩,⟨(R Z1420 u60 60),Z5164,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2161 u46 46),(R (R (R Z5793 u60 60) u109 109) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3422,Z7024,(R u65 Z202 65)⟩,⟨Z958,(R Z4470 u102 102),Z958,Z958⟩,⟨Z1566,(R Z5417 u126 126),Z1566,Z1566⟩,⟨(R Z2453 u109 109),Z6042,(R Z2453 u109 109),(R Z2453 u109 109)⟩⟩,⟨⟨(R u65 Z427 65),Z3635,Z7233,(R u65 Z427 65)⟩,⟨Z1128,Z4695,Z1128,Z1128⟩,⟨(R u65 Z1692 65),(R Z5557 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2699,Z6302,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z633 78),Z3799,Z7438,(R u78 Z633 78)⟩,⟨Z1299,Z5011,Z1299,Z1299⟩,⟨(R u53 Z1891 53),(R (R Z5666 u102 102) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6538,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3219 64),Z6902,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u112 Z791 112),Z4255,Z7760,(R u112 Z791 112)⟩,⟨Z1450,Z5326,Z1450,Z1450⟩,⟨Z2228,(R (R Z5826 u109 109) u126 126),Z2228,Z2228⟩⟩,⟨⟨(R u78 Z262 78),Z3475,Z7079,(R u78 Z262 78)⟩,⟨(R u68 Z1004 68),(R (R Z4542 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1592,(R Z5453 u102 102),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6114,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z515,Z3683,Z7295,Z515⟩,⟨(R u87 Z1177 87),(R (R Z4726 u60 60) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5586 u126 126),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2729 53),Z6350,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z3856,Z7480,(R u110 (R u78 Z691 78) 110)⟩,⟨Z1328,Z5042,Z1328,Z1328⟩,⟨Z2000,(R (R (R Z5706 u60 60) u102 102) u124 124),Z2000,Z2000⟩,⟨(R Z2907 u128 128),Z6590,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3317,Z6926,(R u4 Z144 4)⟩,⟨Z859,(R (R Z4360 u60 60) u124 124),Z7830,Z859⟩,⟨Z1498,(R Z5350 u126 126),Z1498,Z1498⟩,⟨(R u112 Z2273 112),(R (R Z5863 u60 60) u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z329,Z3545,Z7128,Z329⟩,⟨(R u117 Z1059 117),Z4598,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u64 Z1613 64),(R (R Z5496 u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2607,Z6186,Z2607,Z2607⟩⟩,⟨⟨Z546,Z3722,Z7343,Z546⟩,⟨(R u87 Z1213 87),(R Z4950 u126 126),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1808,(R Z5613 u106 106),Z1808,Z1808⟩,⟨(R u117 Z2749 117),Z6418,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z712,Z3885,Z7567,Z712⟩,⟨Z1362,(R Z5080 u109 109),Z1362,Z1362⟩,⟨Z2025,(R Z5731 u109 109),Z2025,Z2025⟩,⟨(R u121 Z2930 121),Z6680,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3373,Z6975,(R u68 Z164 68)⟩,⟨Z913,Z4419,Z913,Z913⟩,⟨Z1531,(R Z5381 u106 106),Z1531,Z1531⟩,⟨Z2417,Z5974,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z371 68),Z3586,Z7190,(R u68 Z371 68)⟩,⟨Z1103,(R Z4632 u109 109),Z1103,Z1103⟩,⟨Z1634,Z5520,Z1634,Z1634⟩,⟨Z2659,Z6242,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z586 68),Z3756,Z7408,(R u68 Z586 68)⟩,⟨(R u57 Z1244 57),(R Z4989 u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u4 Z1838 4),(R (R Z5640 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),Z6481,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z731,Z4080,Z7630,Z731⟩,⟨Z1388,(R Z5117 u106 106),Z1388,Z1388⟩,⟨Z2066,(R (R (R (R Z5765 u60 60) u106 106) u109 109) u124 124),Z2066,Z2066⟩,⟨Z2946,Z6764,Z2946,Z2946⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40069 ok40069)
