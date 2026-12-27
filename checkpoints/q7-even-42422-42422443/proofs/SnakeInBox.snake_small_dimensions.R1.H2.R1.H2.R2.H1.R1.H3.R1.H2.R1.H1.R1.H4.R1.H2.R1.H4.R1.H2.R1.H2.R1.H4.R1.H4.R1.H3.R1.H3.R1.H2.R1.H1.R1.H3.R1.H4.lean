import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s32009 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227961) (lf 8191048004439824875540) (lf 286725)) (node (lf 127005338443943) (lf 126452897726548) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 7896134307331279798330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 1022407285433204758) (lf 893003) (lf 893003))) (node (node (lf 1384601) (lf 3359079) (lf 1153029266813255702) (lf 1384601)) (node (lf 8707709976289488437388) (lf 136350985551916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523155985) (lf 139653278580836) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992432) (lf 1130512369261789222) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 963865986829303854) (lf 6789149506826970382372) (lf 14161191059)) (node (lf 33538930286613) (lf 1080959576402952238) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 113258019897422) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523817079) (lf 1044959921408114758) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894349) (lf 1089620) (lf 1153030368875036732) (lf 12684894349)) (node (lf 9224227823600260169882) (lf 16107044918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 1022398488668962828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099734106334) (lf 6789077437138304417806) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1138823) (lf 3342661) (lf 1153035863748902932) (lf 1138823)) (node (lf 7046832169) (lf 1144031961552699399) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 102262903619642) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 1022407285701640218) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 7969714100451206758426) (lf 9887652990688889487364)) (node (lf 105015240155303) (lf 810743598760230958) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 1080977167783411788) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 1022431476434206768) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3691175955) (lf 98962086723591) (lf 1153018272770555942) (lf 3691175955)) (node (lf 9002857885867424759972) (lf 117659824472116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825607806998102042) (lf 1144031961552699476) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2039929) (lf 1044959923018727518) (lf 2039929) (lf 2039929))) (node (node (lf 6375612431) (lf 16107233392) (lf 1153043563551637572) (lf 6375612431)) (node (lf 4228341807) (lf 1144027563506122806) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 1044959917515800588) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211529) (lf 8191048001141289992206) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3293521) (lf 6936696430122569564182) (lf 1155205)) (node (lf 3154468875) (lf 1080990363466727526) (lf 3154468875) (lf 3154468875)) (node (lf 44535388872717) (lf 13825163342) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 828750299010629664) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 1153035864151556122) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 131953073193006) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106587207) (lf 1144031961552699468) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023669) (lf 1044959920468590648) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 113258757996598) (lf 1153049059096592422) (lf 5972893717)) (node (lf 1515577) (lf 1026919677798547508) (lf 1515577) (lf 1515577)) (node (lf 139652943757518) (lf 136347764326484) (lf 139652943757518) (lf 139652943757518)) (node (lf 141303956054201) (lf 1153003977374351372) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319057) (lf 9060384844) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 8322236470) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 1022424877082640398) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162391) (lf 7010510423617259749390) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3277145) (lf 1153012774138593302) (lf 335889)) (node (lf 33538124849165) (lf 11543167020) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300559) (lf 125358687682646) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 1022420480512458788) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 810742499852582956) (lf 7969849211738563002400) (lf 11879456911)) (node (lf 1080961229026328720) (lf 9371873826633658515502) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 963883575726997582) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1022431477373730878) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426299748362) (lf 12483354682) (lf 8191210153817619808312) (lf 10404369013426299748362)) (node (lf 136351858360472) (lf 9150666023434607001652) (lf 136351858360472) (lf 136351858360472)) (node (lf 17248755921) (lf 1035953265466703962) (lf 17248755921) (lf 17248755921)) (node (lf 14020088513050675347516) (lf 8191183108030599725068) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413499043) (lf 1035941173053407310) (lf 99517413499043) (lf 99517413499043)) (node (lf 125357547602052) (lf 12482986042) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835915977) (lf 1022408384810631188) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457325) (lf 1153029266276384782) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 1153009475469443092) (lf 548871)) (node (lf 1035920284480454790) (lf 9060712532) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 963872580610719802) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1130500273559961622) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 3506535) (lf 1153030366324899862) (lf 1006739467)) (node (lf 34637904994343) (lf 94564040409132) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901283135817486237712) (lf 139653412798566) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363537) (lf 1022439172344627238) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013756563) (lf 1080959577141149742) (lf 8191147092427720228900) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 98962086740020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384921) (lf 9150621001731984375886) (lf 14564384921) (lf 14564384921)) (node (lf 8523800679) (lf 972891875365814352) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220749) (lf 14362402902) (lf 1153049060572987452) (lf 1220749)) (node (lf 68723570860077) (lf 113254932774966) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 1022407284762116108) (lf 128108474179749) (lf 128108474179749)) (node (lf 9408965512754617893054) (lf 7305586271203111387150) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3293511) (lf 6493947550754970746902) (lf 1204363)) (node (lf 12416524455) (lf 131950321729626) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 13825065036) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1022420479841370138) (lf 1859755) (lf 1859755))) (node (node (lf 9731940491) (lf 3359091) (lf 1153018271965249562) (lf 9731940491)) (node (lf 131404458762415) (lf 95663551856686) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 6040485964) (lf 14430134419) (lf 14430134419)) (node (lf 9445818463007429755056) (lf 1130525564072607792) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 83573018345606) (lf 1080962875541815348) (lf 8560118003799113007142) (lf 83573018345606)) (node (lf 9002857885867424645268) (lf 131953475846196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376087639) (lf 8322236500) (lf 6376087639) (lf 6376087639)) (node (lf 13872496543863466164280) (lf 140754334580840) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375563287) (lf 16644104312) (lf 1153043563685855302) (lf 6375563287)) (node (lf 69823216672815) (lf 136347495596086) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 675618016075104270) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326217) (lf 6789122473134578204686) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3424597) (lf 7969714098252183502870) (lf 1105927)) (node (lf 11611234443) (lf 1144040758250029158) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 136353267253326) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 1022425977802244128) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973581) (lf 3441021) (lf 7305649331493499338784) (lf 1140973581)) (node (lf 91882494582086001678942224) (lf 927837185985052718) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 139646433181772) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 1022421581634715708) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 9060433974) (lf 1153024870511509552) (lf 10268893333)) (node (lf 66524279136297) (lf 963869282344288308) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826977) (lf 1080981565830021206) (lf 1826977) (lf 1826977)) (node (lf 9445854497302812229816) (lf 7305631306099873546252) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3422871587) (lf 125353251864652) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1117018059967332406) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 1022431474152505358) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211553) (lf 8191147080333092323342) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1106053) (lf 3391835) (lf 7305739397988488773654) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 1116987273641377836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609573945487) (lf 14362312790) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194319) (lf 1022439172210409508) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879587985) (lf 94567060308012) (lf 7674728328156437577760) (lf 11879587985)) (node (lf 3691421747) (lf 1116988373153251374) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1144027563506171982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131061) (lf 1044959920871243838) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797013) (lf 963872583764852794) (lf 7969885253729721565240) (lf 10805797013)) (node (lf 94905178124558541550665754) (lf 963872580610506806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153043564894748832) (lf 1144046255204073562) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 2089087) (lf 1153035863212032012) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 1117005966346223694) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 136351925076026) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388457) (lf 1022421578950361108) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522863) (lf 1153030365788028942) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 7674638249566820237332) (lf 286739)) (node (lf 2751782949) (lf 1026938369496236039) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1144016568389894202) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 1130512368188047382) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 3359083) (lf 8560289131788860375062) (lf 13624254603)) (node (lf 25841409253391) (lf 963864884029325356) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595529) (lf 16644014200) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 140752723427366) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182836929063844724740) (lf 98964972421172) (lf 8191201135623248773156) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 837768491838160948) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711884953) (lf 9372062995410194464846) (lf 16711884953) (lf 16711884953)) (node (lf 7986798647) (lf 140751447810128) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813719) (lf 15301910628) (lf 1153049060707205182) (lf 2214813719)) (node (lf 12685107381) (lf 136347495530550) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 1022420478901846028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249018097) (lf 8559964868217642598414) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3490125) (lf 7305604289999667413014) (lf 1597587)) (node (lf 15637749925) (lf 139647037456474) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 15301640268) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 1022431474957811738) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3154255887) (lf 3539315) (lf 1153024869035114522) (lf 3154255887)) (node (lf 7010555477762724118670) (lf 9150422825756193669166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 8322187340) (lf 46734814781461) (lf 46734814781461)) (node (lf 958515) (lf 1022420481854636088) (lf 958515) (lf 958515))) (node (node (lf 117657878806662) (lf 1144013270459334708) (lf 7231979452087373643814) (lf 117657878806662)) (node (lf 34638441930775) (lf 98961684267060) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364418639) (lf 1117018059967332436) (lf 69825364418639) (lf 69825364418639)) (node (lf 141303956299961) (lf 7674485122781442850828) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 4228046863) (lf 1106044) (lf 1153043564356943952) (lf 4228046863)) (node (lf 12819316910) (lf 1035945568885194806) (lf 12819316910) (lf 12819316910)) (node (lf 9076870067985174806694) (lf 1022405085873045518) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326221) (lf 7305631307199385174030) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3408215) (lf 6125057705276382412822) (lf 581639)) (node (lf 12550758539) (lf 1144050653854679160) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 737364) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211047) (lf 1022439171941974048) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 3383707) (lf 8191147090228696973344) (lf 2214731789)) (node (lf 132503030849709) (lf 1035923578652557358) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038389123694614) (lf 1080990361923141708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 1022431477239513148) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 126452763508790) (lf 1153035865627951152) (lf 10805780629)) (node (lf 11511308765289750265880) (lf 8486529193584326639668) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14966988961) (lf 8486529212276024311894) (lf 14966988961) (lf 14966988961)) (node (lf 2056315) (lf 7674584201973245181964) (lf 2056315) (lf 2056315))) (node (node (lf 11476983971) (lf 8926494796) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 126452159529014) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751456828358694338600) (lf 1044959917650018318) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 1153022669206519822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3539291) (lf 7010609507207108591638) (lf 1646727)) (node (lf 130304007577765) (lf 11543347244) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 16107044954) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 1022413883576811558) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 1026915281966759980) (lf 1153030366995988512) (lf 1204243)) (node (lf 3691405331) (lf 8855401021365870575662) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 8855401038958056620110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564565) (lf 1022435875822960708) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094669) (lf 102263642095674) (lf 1153035866164822072) (lf 10403094669)) (node (lf 105016045559987) (lf 1144016568389681206) (lf 105016045559987) (lf 105016045559987)) (node (lf 811043) (lf 9150621013826612281444) (lf 811043) (lf 811043)) (node (lf 14093884496544365527102) (lf 5534689832924518449166) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526040113757855876) (lf 117656670355540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 102260219150394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063176) (lf 1022431474555158548) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260721) (lf 1153040261392826382) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 7010609506107596963860) (lf 1138821)) (node (lf 3288670245) (lf 1080981567373705302) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 9150548933142830039098) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 1130525562327777302) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 3506539) (lf 6789122479731647971354) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 8855464070661142249516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948553) (lf 963883575726948428) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314353) (lf 1022420481317765168) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147925139) (lf 927840488345157684) (lf 1153035864822644772) (lf 12147925139)) (node (lf 134702591025317) (lf 9371783757939645825076) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002698) (lf 1035945568885194836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16712130775) (lf 1044959922616074328) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214780943) (lf 15436128358) (lf 8191291225207982391364) (lf 2214780943)) (node (lf 1564735) (lf 963883575726948406) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1022425976460066828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 7010456380421731205134) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3490127) (lf 1153006177068728342) (lf 106501)) (node (lf 1400875) (lf 1117018059967332359) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1015884) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 140752723329050) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198713999) (lf 3424633) (lf 8191210137324945391642) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 117659421818926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486623764) (lf 1035945568885194828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811091) (lf 1022431476971077688) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 1105974) (lf 1153030367398641702) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 927840485325258804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038159) (lf 126452159529044) (lf 14967038159) (lf 14967038159)) (node (lf 136905641238713) (lf 7231790286609372577804) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613441822734) (lf 17046757502) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 17047216302) (lf 1144031961552699446) (lf 17047216302) (lf 17047216302)) (node (lf 57731273498697) (lf 1022413881966198798) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227925) (lf 8560009904213916385294) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1630343) (lf 3539287) (lf 7010510428015306260502) (lf 1630343)) (node (lf 24741897609229) (lf 7895990184446622285868) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 16643981396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 140754333990944) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 3506559) (lf 7231970441589584003104) (lf 5436088337)) (node (lf 132503030833297) (lf 927837186387722286) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 1117024657037197388) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 1130531062436134972) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 8926494774) (lf 7010609525898806263864) (lf 14563942553)) (node (lf 101716906541208) (lf 9371972909123995729972) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777825) (lf 9372026971011221946454) (lf 1777825) (lf 1777825)) (node (lf 1007675) (lf 7674638245168773726220) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 113258758045774) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 12482871354) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835916005) (lf 140754333843470) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162407) (lf 1153025967741452302) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3391845) (lf 7969849206241004863510) (lf 1646725)) (node (lf 8707709976289488486564) (lf 11543461932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 126459138850916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 1022421580158320678) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 11678031918) (lf 1153040262600785952) (lf 5570207763)) (node (lf 12550824099) (lf 1144009971320176686) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 1026933971449757774) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114357) (lf 140754334285892) (lf 16712114357) (lf 16712114357))) (node (node (lf 1548443) (lf 1105996) (lf 7231979464182001549372) (lf 1548443)) (node (lf 9224227824150620029098) (lf 14362001462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 1117019159747559526) (lf 1859747) (lf 1859747)) (node (lf 141304358756543) (lf 1153002877996924942) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88858040197222780681601030) (lf 9060434004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 1116994970222952506) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579047833768) (lf 140752723279892) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424567) (lf 5682272796012252938260) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 6789122476433113088020) (lf 90119)) (node (lf 127005338427555) (lf 131950321729620) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 8412643141396086767674) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 1022408384944848918) (lf 892971) (lf 892971))) (node (node (lf 1646745) (lf 3408231) (lf 7674737329858134196246) (lf 1646745)) (node (lf 1433647) (lf 11543740460) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 131956831289446) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 936839988602601510) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 95666572050478) (lf 7010510435711887654948) (lf 10403111059)) (node (lf 31339638464533) (lf 1116988373421981742) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601361141784) (lf 1144027563506221134) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8121147495) (lf 140750776721478) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319053) (lf 688135) (lf 1153035866433257532) (lf 1319053)) (node (lf 1548349) (lf 16643981366) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 1022399588180606988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9445881521099734106302) (lf 6936651389728249266190) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1153043560330412052) (lf 1204359)) (node (lf 7046897705) (lf 1144031962157006934) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 9371972912422530613306) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1022408385213284378) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 8191075029336124031002) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 11677384750) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 1117005965339246668) (lf 6107603027) (lf 6107603027)) (node (lf 8892402629997261095088) (lf 936845487771353136) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5838921751) (lf 1026919680013271092) (lf 6936804525309719674918) (lf 5838921751)) (node (lf 9002857885867424759956) (lf 12080332852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 126450683035732) (lf 1826911) (lf 1826911)) (node (lf 66528305946681) (lf 140752723886174) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6375858209) (lf 16643981317) (lf 8560226107782356140102) (lf 6375858209)) (node (lf 69823216705583) (lf 117653516222518) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 140752723214348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227913) (lf 1153006176531857422) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3342673) (lf 7010483406417541988374) (lf 1220741)) (node (lf 11745468587) (lf 1117019160485757030) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 125358150811726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501005) (lf 1022418281220735008) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190414786694) (lf 3375485) (lf 8191327230915257237530) (lf 927837190414786694)) (node (lf 62125695672361) (lf 136351119769646) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 125351037190220) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 140749837197368) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 8926167094) (lf 8560118009296671146032) (lf 3825475609)) (node (lf 31339772813353) (lf 1116991671688134708) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827033) (lf 1144050653250650196) (lf 1827033) (lf 1827033)) (node (lf 136904835801273) (lf 7010456379322219577356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1335331) (lf 117656804573260) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 139646433181750) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 1022425976594284558) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211543) (lf 7674593210272011567118) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3293529) (lf 8191147084731138834454) (lf 598033)) (node (lf 90671650296583557193433100) (lf 94563100704812) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609573945543) (lf 126458199326806) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 1022424878559035428) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 11543814188) (lf 8191210140623480274976) (lf 14026940559)) (node (lf 1080961229026295952) (lf 963865983540953134) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976533143) (lf 113255738146894) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 1022435875420307518) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627475) (lf 102263507484730) (lf 1153025970560024632) (lf 12550627475)) (node (lf 1116994424494424216) (lf 12482723894) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14564335777) (lf 125352647884890) (lf 14564335777) (lf 14564335777)) (node (lf 1711436586065756220) (lf 1153022669072302092) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 125905692565667) (lf 1080977169192976462) (lf 125905692565667) (lf 125905692565667)) (node (lf 125357748953220) (lf 125356808634426) (lf 125357748953220) (lf 125357748953220)) (node (lf 136904835915945) (lf 1022413882368851988) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359023) (lf 7674737325460087685134) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 1153011674492731412) (lf 155659)) (node (lf 1035923583082487942) (lf 139646903238740) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 1080966172667183162) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 1022420479572934678) (lf 909355) (lf 909355))) (node (node (lf 1812045835) (lf 3211625) (lf 8191291199919214952470) (lf 1812045835)) (node (lf 26941189316623) (lf 1116987273641558060) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226540187664) (lf 136355548954736) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507191877809) (lf 1130525563401519142) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 1116988374160179246) (lf 1153018272636338212) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 1116991671687888948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043081) (lf 1035941172315209806) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800663) (lf 1022435876628267088) (lf 8523800663) (lf 8523800663))) (node (node (lf 1548437) (lf 737285) (lf 8191237178713918963774) (lf 1548437)) (node (lf 68723570810925) (lf 5637767222) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705543946405) (lf 1022408384273760268) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304358969585) (lf 7674521152677973508110) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1335435) (lf 3342663) (lf 6789095455934860443670) (lf 1335435)) (node (lf 15637749927) (lf 136348502523994) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 688204) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 1022421579353014298) (lf 2056395) (lf 2056395))) (node (node (lf 11610988683) (lf 3391859) (lf 6936804518712649908250) (lf 11610988683)) (node (lf 131403519221903) (lf 95665833558062) (lf 131403519221903) (lf 131403519221903)) (node (lf 117661905731730) (lf 126450682986572) (lf 117661905731730) (lf 117661905731730)) (node (lf 974965) (lf 1044959919931719728) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 1116991671687872519) (lf 1153022670817132582) (lf 963853893275631750)) (node (lf 34638441930803) (lf 136351522422836) (lf 34638441930803) (lf 34638441930803)) (node (lf 69825364451407) (lf 139646433181780) (lf 69825364451407) (lf 69825364451407)) (node (lf 13872496543863466033208) (lf 5534662810227242549260) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228079631) (lf 1015813) (lf 1153049061244076102) (lf 4228079631)) (node (lf 8523341879) (lf 8322187318) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394278) (lf 1022399588314824718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 6936696425724523053070) (lf 3195149) (lf 3195149)))) (node (node (node (lf 122887) (lf 3473749) (lf 8191075027137100775446) (lf 122887)) (node (lf 12550791339) (lf 131950321827952) (lf 12550791339) (lf 12550791339)) (node (lf 44535523139599) (lf 13825441870) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177901) (lf 1022431475360464928) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 3473789) (lf 6789149504627947126816) (lf 2214731791)) (node (lf 11216124826914795094032) (lf 95663149383726) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151174) (lf 1035953265466703948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 1022424880169648188) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 125351036895237) (lf 1153025970023153712) (lf 10805780631)) (node (lf 66524279136281) (lf 9371909858729212428340) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967054545) (lf 1117010363385856086) (lf 14967054545) (lf 14967054545)) (node (lf 9187586568371679461560) (lf 7674566187574735667212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532131) (lf 126452763508812) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 125352647884854) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 1022435872199081998) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244321) (lf 1153018271159943182) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187975) (lf 3440987) (lf 7969822184643240591382) (lf 1187975)) (node (lf 97318390292645) (lf 102266124582956) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439694991) (lf 139652339056726) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194287) (lf 1044959919126413348) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027071633) (lf 927836090298646572) (lf 1153029267484344352) (lf 14027071633)) (node (lf 3959857203) (lf 95665833803822) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 963883575995449422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 140754334236734) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797005) (lf 1026922978548154426) (lf 8191246182614638837816) (lf 10805797005)) (node (lf 94905178124558541550600218) (lf 102260621656118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859683) (lf 136347764326490) (lf 1859683) (lf 1859683)) (node (lf 14093884496544902529118) (lf 1153040261258608652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412490009117514285188) (lf 113258624155726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151012419) (lf 12483264570) (lf 56630151012419) (lf 56630151012419)) (node (lf 136904835899593) (lf 1022424877485293588) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178801) (lf 8560226076996030562318) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3195197) (lf 1153018271562596372) (lf 548883)) (node (lf 3288670247) (lf 1026938371845161046) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 963872580879171642) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1022431474689376278) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3391851) (lf 1153043560464629782) (lf 10403045515)) (node (lf 34637770711055) (lf 94564040474668) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948559) (lf 139654620758136) (lf 16174948559) (lf 16174948559)) (node (lf 141303419347153) (lf 140748629434406) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981044251920580612) (lf 12080685108) (lf 1153024869706203172) (lf 10182981044251920580612)) (node (lf 103916265447589) (lf 7600896326860307644468) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117012018962432152) (lf 1144027563506499662) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986667575) (lf 140752723771472) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813711) (lf 15301640199) (lf 7674737355146901635140) (lf 2214813711)) (node (lf 12685107373) (lf 8322121782) (lf 12685107373) (lf 12685107373)) (node (lf 9003056068993060733092) (lf 1022421578413490188) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304291852528) (lf 1153003977508569102) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1597603) (lf 3359055) (lf 7674539171474529533974) (lf 1597603)) (node (lf 12416589993) (lf 1035953267547095140) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 15435874380) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1022435873004388378) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3252619) (lf 7231979445490303877146) (lf 5301739535)) (node (lf 8781505959783715651750) (lf 11677564974) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 139646433132620) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 882806688678707256) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 102263507337270) (lf 7305766428382346068006) (lf 1253401)) (node (lf 31339772698647) (lf 963869282075770932) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376054863) (lf 1144039658134208596) (lf 6376054863) (lf 6376054863)) (node (lf 136905775456473) (lf 8190993956846249820172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375530511) (lf 17046683653) (lf 1153049061915164752) (lf 6375530511)) (node (lf 139650796044462) (lf 1080981565829988406) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 1022407284896333838) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 7674566188674247294990) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171591) (lf 3424599) (lf 7305649325995941199894) (lf 1171591)) (node (lf 1417261) (lf 139646903238780) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 15301640276) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 1044959918857977888) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 3408255) (lf 1153018272367902752) (lf 3288473613)) (node (lf 132503030849705) (lf 1080959575597350958) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110882003) (lf 1117019159478976588) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 1022435875286089788) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 126452897726518) (lf 1153040263674527792) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 8855464075059188760628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17248805025) (lf 1026938371106963542) (lf 17248805025) (lf 17248805025)) (node (lf 1024123) (lf 8191093036038052151308) (lf 1024123) (lf 1024123))) (node (node (lf 12013854883) (lf 9060712524) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 1144040757645852726) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751488355205487591464) (lf 140747018625038) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 8191201123528620867598) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3318163) (lf 8191201127926667378710) (lf 1187973)) (node (lf 103915728511117) (lf 113261241024556) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 16643981402) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 1022418281623388198) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 1080958477495304236) (lf 8191291205416773091360) (lf 1543675923)) (node (lf 12550840499) (lf 963865986091106350) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 9150548944137946316878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 1022439174357893188) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269909) (lf 622597) (lf 8191327247407931654200) (lf 1269909)) (node (lf 105016045559979) (lf 622646) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 1035953266943115364) (lf 1876195) (lf 1876195)) (node (lf 115457101795695841518534718) (lf 5903624714399380570126) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 117653516222471) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 963872580610654266) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063144) (lf 1022435872601735188) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309873) (lf 8560289127390813863950) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1153024868632461332) (lf 1204357)) (node (lf 3825541157) (lf 1117010364392734806) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 963872583160873018) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 1044959918186889238) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3539307) (lf 7010483408616565243930) (lf 13624369291)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948497) (lf 113255738097740) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 1022424879364341808) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147957909) (lf 98964972666932) (lf 1153049058962374692) (lf 12147957909)) (node (lf 134702591025301) (lf 12080218164) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002650) (lf 1080981565829988436) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114783975) (lf 140751984681048) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128791) (lf 15435874311) (lf 8560226106682844512324) (lf 4228128791)) (node (lf 34638576148527) (lf 113255738097718) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798918) (lf 1022431474018287628) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 7231817309306648477710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3211601) (lf 6125039690877872898070) (lf 172037)) (node (lf 3154485291) (lf 1117018060974129252) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 17046683724) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 1022407286104293408) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198697611) (lf 3449251) (lf 1153025968546758682) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 11677679662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308434414017740820) (lf 1080981565829988428) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811059) (lf 1022435875017654328) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 8926101558) (lf 8191291208715307974694) (lf 5972893719)) (node (lf 93696104703966975552176150) (lf 8486430114392524308532) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 17114587351) (lf 1144040757645852756) (lf 17114587351) (lf 17114587351)) (node (lf 136905641107641) (lf 7674512144379207122956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1318945) (lf 113258623778892) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 125351037190198) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642343) (lf 1022418280012775438) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 1153009475066789902) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204807) (lf 3178841) (lf 7305658333195195957270) (lf 204807)) (node (lf 33538393350181) (lf 783720899202629676) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644899552838074382) (lf 1015892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 1022408385884373028) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 3539327) (lf 7674692299359418548256) (lf 5436219409)) (node (lf 797232803100295312) (lf 927837186790375470) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881943) (lf 1144046255204073548) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 140752723607612) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 9060712502) (lf 8191201146618365050936) (lf 14564139161)) (node (lf 136351858458792) (lf 8855473082258443518004) (lf 136351858458792) (lf 136351858458792)) (node (lf 2105553) (lf 1117010363654537302) (lf 2105553) (lf 2105553)) (node (lf 2089211) (lf 8191147079233580695564) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 963883579015348302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 113262180548666) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136905372803303) (lf 1022401787740766228) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 7305793436785970806798) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253521) (lf 3424613) (lf 8191210135125922136086) (lf 1253521)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 131956697071716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 1130507971215212582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 11678048302) (lf 8560289137286418513952) (lf 10134659219)) (node (lf 12550824083) (lf 9371972905825460846638) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 1035941170838716494) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547829) (lf 1022431477910601798) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805747853) (lf 13825515598) (lf 1153025970828460092) (lf 10805747853)) (node (lf 9224227824150620029082) (lf 737334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1144040757646032998) (lf 1876069) (lf 1876069)) (node (lf 140204310388927) (lf 5682272792713718054926) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811084653856798556166) (lf 125353251864660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 102262903504954) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052578913616040) (lf 140754333892628) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473719) (lf 5903633724897170210836) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 7674566191972782178324) (lf 155655)) (node (lf 783718705347707014) (lf 136347495596039) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 9150512904345811009594) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 1130494776001740822) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 3424615) (lf 8191246163922941165590) (lf 1646761)) (node (lf 26941189349415) (lf 139649520484396) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418129) (lf 136354877866086) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 1022431475763118118) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 1026916381612605486) (lf 1153012775078117412) (lf 12013723795)) (node (lf 33538661720085) (lf 12080037940) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384969) (lf 8486529207877977800782) (lf 14564384969) (lf 14564384969)) (node (lf 8121147479) (lf 140752723689542) (lf 8121147479) (lf 8121147479))) (node (node (lf 1548449) (lf 1106004) (lf 1153040264479834172) (lf 1548449)) (node (lf 33539064504365) (lf 1015862) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705812644037) (lf 1022401787203895308) (lf 134705812644037) (lf 134705812644037)) (node (lf 9445881521099733975230) (lf 7010438366023221690382) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1153049057888632852) (lf 1335431)) (node (lf 11342766245) (lf 125353386082394) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1080966173472718906) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 1022413882771505178) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 1153009475872096282) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 95662612332590) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 113258019799116) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107209818288) (lf 1022435874480783408) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517546404981246148614) (lf 1026919677798285319) (lf 7010591501604692099110) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 125356405981236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909938767) (lf 131948912263252) (lf 52232909938767) (lf 52232909938767)) (node (lf 66527500640313) (lf 140754334498910) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812127759) (lf 16644087928) (lf 1153035867104346182) (lf 1812127759)) (node (lf 8523341883) (lf 6040485942) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 140754333827084) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260681) (lf 6125039686479826386958) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3375445) (lf 7231844335302459260950) (lf 1351813)) (node (lf 11611234467) (lf 126452763689062) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 126457662455886) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389500973) (lf 1022420480244023328) (lf 8389500973) (lf 8389500973))) (node (node (lf 927837190347636870) (lf 3391869) (lf 1153043560733065242) (lf 927837190347636870)) (node (lf 62125695672337) (lf 11677958190) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 126450683035724) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 140752723574840) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 117656670355510) (lf 1153022671488221232) (lf 5972959257)) (node (lf 31339772813337) (lf 98964368687156) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827025) (lf 139646433460308) (lf 1827025) (lf 1827025)) (node (lf 9445854497302812360920) (lf 6493974566855176880140) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2617548835) (lf 8926216268) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1035953265466703926) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227529) (lf 1130512367651176462) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244315) (lf 8191102044336818536462) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598057) (lf 3342681) (lf 1153018271696814102) (lf 598057)) (node (lf 90673421238059478307651620) (lf 94563637575724) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967751) (lf 131955757547606) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 1130511269615927332) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456909) (lf 11543830572) (lf 1153025968949411872) (lf 11879456909)) (node (lf 1080961228892078224) (lf 95663552102446) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804653068439) (lf 1117005965339295822) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 1022439173955239998) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627467) (lf 927843786745823290) (lf 8191237175415384080440) (lf 12550627467)) (node (lf 1531963) (lf 102259682132022) (lf 1531963) (lf 1531963)) (node (lf 17248755873) (lf 1117019159478976602) (lf 17248755873) (lf 17248755873)) (node (lf 14020088513050675347516) (lf 8191201122429109239820) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413531813) (lf 1080977169327194190) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 126456320278586) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1022418280415428628) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408175) (lf 8191246159524894654478) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286731) (lf 3473723) (lf 6789149498030877360148) (lf 286731)) (node (lf 1035923583015338118) (lf 139647037456468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1116994970223018042) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 1022424877619511318) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 3260777) (lf 1153035863883120662) (lf 9597722763)) (node (lf 61026184060967) (lf 1144008871808434220) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396716465226405969936) (lf 16107143280) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 1044959919260631078) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 95666572329006) (lf 1153022670682914852) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 1144013269854765108) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136903762043033) (lf 9371981930616901648462) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800631) (lf 1022439175163199568) (lf 8523800631) (lf 8523800631))) (node (node (lf 1548429) (lf 1089626) (lf 8191327250706466537534) (lf 1548429)) (node (lf 1423171021246464044) (lf 117653516156982) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074085041039229124) (lf 1022413881831981068) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067257) (lf 7969669057857863204878) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597579) (lf 3375437) (lf 7010456384819777716246) (lf 1597579)) (node (lf 11879653541) (lf 8926494810) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 14362001484) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 1022424877887946778) (lf 2056363) (lf 2056363))) (node (node (lf 11611021453) (lf 3424627) (lf 8191183115727181119514) (lf 11611021453)) (node (lf 105015105904783) (lf 102266258800686) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369477) (lf 131948912214092) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 140752723509296) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 1144013269854748677) (lf 7010609516003201613862) (lf 963853893275631750)) (node (lf 31339772796967) (lf 12080611380) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376087631) (lf 1035953265466703956) (lf 6376087631) (lf 6376087631)) (node (lf 113643491687329514818043960) (lf 5903597691702104670220) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6375563279) (lf 1089660) (lf 1153040265822011472) (lf 6375563279)) (node (lf 8523341871) (lf 139646433132598) (lf 8523341871) (lf 8523341871)) (node (lf 8781695141208057757862) (lf 1130485979371716622) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244301) (lf 7010483402019495477262) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3490133) (lf 8560009908611962896406) (lf 188423)) (node (lf 11745452171) (lf 136348502556792) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 139651802185806) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676909) (lf 972865487086747680) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473615) (lf 3506557) (lf 8191102054232423186464) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 963865983540887598) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151126) (lf 1080989262411497548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 1022425979681292348) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 125353251864630) (lf 1153029268558086192) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 1026919677798596660) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967054497) (lf 117656066408534) (lf 14967054497) (lf 14967054497)) (node (lf 9445854497302006923448) (lf 8191075021639542636556) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11476967587) (lf 126452897726540) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1144039658134208566) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 1022439170734014478) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277089) (lf 7674674275065304383502) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253511) (lf 3473755) (lf 8191183113528157863958) (lf 1253511)) (node (lf 103915728511141) (lf 837764093791649836) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439662223) (lf 15301640282) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 140752723410980) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 94566926155820) (lf 7674737335355692335136) (lf 14027202705)) (node (lf 3959873587) (lf 1144009971320127534) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 8412679181188222074958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 1022425980218163268) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684894363) (lf 1080966174076698682) (lf 1153030368606601272) (lf 12684894363)) (node (lf 94905178115550791936065562) (lf 1116994970222805046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 1144050653250650202) (lf 827491) (lf 827491)) (node (lf 14093884496544902529086) (lf 1153043559793541132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526037914533249156) (lf 113258758373454) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 139650460008506) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 1130511268542185492) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211569) (lf 1153035863346249742) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 7010591491709087449108) (lf 548899)) (node (lf 3825541159) (lf 1035945571099918422) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 8412679170193105797178) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 1022435872735952918) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3441003) (lf 1153049058022850582) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1144008871808499756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448465) (lf 17046683772) (lf 14027448465) (lf 14027448465)) (node (lf 132507057660081) (lf 140754334040102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83418980840614172431630340) (lf 12080021511) (lf 1153025969217847332) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 7896044232040197341236) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909905995) (lf 117653784674388) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114800375) (lf 140754334384208) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228128795) (lf 15301927012) (lf 8191246189211708604484) (lf 4228128795)) (node (lf 12685058221) (lf 139646433067062) (lf 12685058221) (lf 12685058221)) (node (lf 9003074083391570215076) (lf 1022424876948422668) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162371) (lf 5903651735997144842254) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7969687076654419230742) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1035953267681312868) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 16107044940) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 1022439171539320858) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301985295) (lf 3375481) (lf 7674701303260138422298) (lf 5301985295)) (node (lf 8781442908838841073806) (lf 113261375242286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 117653784674380) (lf 64327135043605) (lf 64327135043605)) (node (lf 974931) (lf 1022424879901212728) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1089590) (lf 7674701309857208188966) (lf 1677910037)) (node (lf 34638307581975) (lf 98964368621620) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604055) (lf 1080990361923141716) (lf 8523604055) (lf 8523604055)) (node (lf 136905775325369) (lf 1152999579327774732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375858199) (lf 17046741118) (lf 1153043564893814872) (lf 6375858199)) (node (lf 17047216314) (lf 1117010363385823286) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243941) (lf 1022408384407977998) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178773) (lf 7969714093854136991758) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3473751) (lf 6789149499130388987926) (lf 1237127)) (node (lf 26941055131685) (lf 139647037456508) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 15435874388) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 140748226584608) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 3441023) (lf 8191183119025716002848) (lf 5435957261)) (node (lf 132503030849681) (lf 95665833738286) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441748119) (lf 126452159529036) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 1022439173821022268) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 131950321729590) (lf 1153043562209460272) (lf 14563877013)) (node (lf 136901614280873) (lf 9150611980239078457396) (lf 136901614280873) (lf 136901614280873)) (node (lf 1777873) (lf 9371972927815693402198) (lf 1777873) (lf 1777873)) (node (lf 1040507) (lf 1153011673955860492) (lf 1040507) (lf 1040507))) (node (node (lf 8338730055520019054755) (lf 139646903238732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 131949717749814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751488355205353373736) (lf 140752723230734) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 1153024868229808142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3514795) (lf 1153024868766679062) (lf 1253509)) (node (lf 103915460010125) (lf 11543412780) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 1015898) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 1022420480646676518) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 94566926483500) (lf 1153035864554209312) (lf 1812111379)) (node (lf 12148170915) (lf 1026916379263713326) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 963883578277150798) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 1044959921273897028) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684845197) (lf 1089612) (lf 1153043562746331192) (lf 12684845197)) (node (lf 105015911276699) (lf 13825065014) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 9371981942711529554020) (lf 1892579) (lf 1892579)) (node (lf 141304358953151) (lf 7674512145478718750734) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 56628540153895) (lf 117656804573268) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 102260621803578) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8855486620552901755048) (lf 1022439171136667668) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424565) (lf 1153043559927758862) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 8191210134026410508308) (lf 1335429)) (node (lf 7046766629) (lf 117656670666838) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1026922976333479994) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 140754333909014) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7231844337501482516506) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 810743595539005486) (lf 105015240155307) (lf 105015240155307)) (node (lf 1080978823360086160) (lf 1026933971449659468) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419117745) (lf 1130512369932877872) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810731505810817156) (lf 98961684070407) (lf 6789194543922755797030) (lf 810731505810817156)) (node (lf 134702322458773) (lf 113261777895476) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696389844702937114) (lf 1117010363385823316) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17114783959) (lf 140752723837016) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612439) (lf 15436144742) (lf 1153035866970128452) (lf 6375612439)) (node (lf 4228341815) (lf 1117005965339246646) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 1022435872064864268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3383707) (lf 7305604285601620901902) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3244369) (lf 6493974572352735019030) (lf 303109)) (node (lf 3959791659) (lf 125353386279012) (lf 3959791659) (lf 3959791659)) (node (lf 113263322349706) (lf 13825114190) (lf 113263322349706) (lf 113263322349706)) (node (lf 8389501029) (lf 1022408385615937568) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 3473785) (lf 1153029267081691162) (lf 783705509597364358)) (node (lf 1450033) (lf 125356003328046) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 1117010363385823308) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 679987) (lf 1022439173552586808) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 9060319286) (lf 1153035864956862502) (lf 2214797333)) (node (lf 93696104730989123407757334) (lf 927840487606960180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114587343) (lf 1117024657037197396) (lf 17114587343) (lf 17114587343)) (node (lf 141303956185305) (lf 5903633720499123699724) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 158331889188880) (lf 113258757996620) (lf 158331889188880) (lf 158331889188880)) (node (lf 1597507) (lf 126450683035702) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 1022420479036063758) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293461) (lf 7674584203072756809742) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598023) (lf 3211609) (lf 7969741119849947774998) (lf 598023)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 17046683732) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 1022413883442593828) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 9060139013) (lf 8191201133424225517600) (lf 9731956877)) (node (lf 1080961229026328744) (lf 9150512897748741242926) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441649815) (lf 136347764326476) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 140754334220348) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 139647037456438) (lf 1153024871048380472) (lf 1269787)) (node (lf 136351858458776) (lf 9150620987438333214772) (lf 136351858458776) (lf 136351858458776)) (node (lf 1712289) (lf 9372062999808240975958) (lf 1712289) (lf 1712289)) (node (lf 2056379) (lf 1153018271025725452) (lf 2056379) (lf 2056379))) (node (node (lf 88255274378863047984037892) (lf 113258758094926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 109964384813188) (lf 12482936890) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789404873) (lf 1022405086275698708) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 7674728318260832927758) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3457381) (lf 8560145016600784257046) (lf 1384593)) (node (lf 8707709976289488486540) (lf 126455380754476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 136354743648356) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 1022424878693253158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 95666571935790) (lf 1153043561135718432) (lf 10403094675)) (node (lf 1482805) (lf 8855473078959908634670) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 1080977167783510094) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 136355885383860) (lf 1022435875957178438) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 12684894357) (lf 13825531982) (lf 8191237177614407335996) (lf 12684894357)) (node (lf 9224227824150619963546) (lf 15301640246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 124807724097604) (lf 57731139018789) (lf 57731139018789)) (node (lf 140204310257855) (lf 5903633721598635327502) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88859811120682653817520134) (lf 125351037140999) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 1144016568389828666) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 1022401787874983958) (lf 909421) (lf 909421)) (node (lf 3522871) (lf 6789077440436839301140) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286727) (lf 3359035) (lf 8191075026037589147668) (lf 286727)) (node (lf 8486285992611741450374) (lf 8926494804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 927843786141843514) (lf 1646665) (lf 1646665)) (node (lf 1007727) (lf 1022413882503069718) (lf 1007727) (lf 1007727))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 8560181045397803286550) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 94563637755948) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396576851988690042896) (lf 15436054630) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507192074417) (lf 1022435873809694758) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 1035923580867362862) (lf 7674638258362913259556) (lf 14161207443)) (node (lf 64324987297813) (lf 98961147215924) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885015) (lf 1026933973060452430) (lf 16711885015) (lf 16711885015)) (node (lf 8121147447) (lf 140754334302278) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684796045) (lf 14362386518) (lf 1153043563014766652) (lf 12684796045)) (node (lf 68723570860085) (lf 17046683702) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644005) (lf 1022405085738827788) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099197104318) (lf 7231799294908138962958) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597575) (lf 3227975) (lf 5903651740395191353366) (lf 1597575)) (node (lf 11879653543) (lf 126452897726554) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 9372062984415078187066) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1022418280818081818) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270329483268) (lf 3482023) (lf 8191147086930162090010) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 95663149203502) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 117653516222540) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464106941382832) (lf 1022439173015715888) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118207768879251) (lf 1035926879402246196) (lf 7231952430489609371686) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 126455917625396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451415) (lf 136347495645268) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466164312) (lf 140753059471464) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079639) (lf 16643981319) (lf 8560289158177139441734) (lf 4228079639)) (node (lf 4228309039) (lf 126450682986550) (lf 4228309039) (lf 4228309039)) (node (lf 135805189808295) (lf 1022398488803180558) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293449) (lf 6493974567954688507918) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3391829) (lf 7674566193072293806102) (lf 1613957)) (node (lf 12550774955) (lf 126452897906790) (lf 12550774955) (lf 12550774955)) (node (lf 12249124496039062568972) (lf 131955220676686) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 1022424878290599968) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 3416479) (lf 1153049058291286042) (lf 1187857)) (node (lf 11215841098488869093392) (lf 139649654702126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 8322236492) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 140754334187576) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 117656804573238) (lf 8191201142220318539824) (lf 5973155865)) (node (lf 66524279136309) (lf 1144013269855010868) (lf 66524279136309) (lf 66524279136309)) (node (lf 2105567) (lf 1026938369496268886) (lf 2105567) (lf 2105567)) (node (lf 9445854497302812360888) (lf 6936696424625011425292) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2885984291) (lf 9060433996) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1080989262411497526) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 936826794463068174) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522847) (lf 1153012773601722382) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 6936804516513626652694) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 94564040228908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 136353804124246) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734831) (lf 1022431475628900388) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940557) (lf 94566926090284) (lf 7305793446681575456800) (lf 14026940557)) (node (lf 1466419) (lf 1035923578652622894) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 113258019848270) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131093) (lf 1130525565012131902) (lf 8121131093) (lf 8121131093))) (node (node (lf 102264984453258) (lf 102263507550266) (lf 1153029269094957112) (lf 102264984453258)) (node (lf 94905178124558541550665770) (lf 927843783054671926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248690337) (lf 126452159529050) (lf 17248690337) (lf 17248690337)) (node (lf 1711436585663037500) (lf 1153024868095590412) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 125906229502117) (lf 1117005965339246599) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 131953878499386) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789388489) (lf 1022420479438716948) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457327) (lf 8560181040999756775438) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 7010510426915794632724) (lf 548875)) (node (lf 1384489) (lf 117656804606038) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 102262903570490) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 1022425977131155478) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 3309929) (lf 8191327228716233981974) (lf 10403029131)) (node (lf 61026184060943) (lf 7896134299634698403884) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448521) (lf 139654083887216) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856721) (lf 140748629237798) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 1144009971924451374) (lf 7010609514903689986084) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 102266661453876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885001) (lf 1117005965608026190) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 1044959922079203408) (lf 7986798679) (lf 7986798679))) (node (node (lf 846764701211852940) (lf 1106010) (lf 1153043563148984382) (lf 846764701211852940)) (node (lf 103916399665325) (lf 6040420406) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229092) (lf 1022418279878557708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067249) (lf 8191029986742780477454) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1335443) (lf 3457357) (lf 7231817313704694988822) (lf 1335443)) (node (lf 12416524453) (lf 9060712538) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 737356) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1022425977399590938) (lf 1663147) (lf 1663147))) (node (node (lf 774698310208405636) (lf 3473779) (lf 1153022670011826202) (lf 774698310208405636)) (node (lf 105015105872015) (lf 837765194242801710) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369429) (lf 136347495596108) (lf 48933972369429) (lf 48933972369429)) (node (lf 958547) (lf 140754334122032) (lf 958547) (lf 958547))) (node (node (lf 117657945956486) (lf 1144013270325116980) (lf 1153024869840420902) (lf 117657945956486)) (node (lf 34638441930791) (lf 139650057355316) (lf 34638441930791) (lf 34638441930791)) (node (lf 8523604059) (lf 1080989262411497556) (lf 8523604059) (lf 8523604059)) (node (lf 13872496542763149099064) (lf 7305550241306580729868) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375858203) (lf 1015815) (lf 8560289163674697580624) (lf 6375858203)) (node (lf 140200551866543) (lf 117653784674358) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076843046387410583718) (lf 1022401787338113038) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260685) (lf 7231844330904412749838) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3359063) (lf 1153009475603660822) (lf 319495)) (node (lf 12550758563) (lf 1144050653250650119) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 14362001492) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1022435873407041568) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 3359103) (lf 7674638256163890004000) (lf 5435957263)) (node (lf 97318524526761) (lf 95663552036910) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511405016791359471638) (lf 1117018059967332428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 1130512370738184252) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 125353386082358) (lf 1153030368069730352) (lf 14563877015)) (node (lf 94300641405253634983526424) (lf 1035926877187555380) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17248805073) (lf 1144031961552732246) (lf 17248805073) (lf 17248805073)) (node (lf 9445854496202495295672) (lf 1153009474932572172) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12013838499) (lf 136348502523980) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 1117019159478976566) (lf 55531042021443) (lf 55531042021443)) (node (lf 108807456308923179341512744) (lf 1130525561790906382) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 8191183109130111352846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3490139) (lf 1153022669743390742) (lf 1384583)) (node (lf 97318390243469) (lf 837764094731173932) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491791) (lf 15435874394) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911055) (lf 140754334023716) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252850316) (lf 94567060422700) (lf 8191246169420499304480) (lf 7674638256168252850316)) (node (lf 3691405347) (lf 963865983809404974) (lf 3691405347) (lf 3691405347)) (node (lf 9076770979996205891734) (lf 8486466157483194499150) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 1022431477776384068) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319067) (lf 102263507877946) (lf 8191291218610912624696) (lf 1319067)) (node (lf 94905178124557991190806554) (lf 102262903357494) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 139646433460314) (lf 843875) (lf 843875)) (node (lf 14093884496544902398014) (lf 1153049057351761932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526040113556504708) (lf 1144027564110495822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 927843783054819386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803241) (lf 1022425976996937748) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244337) (lf 8191327224318187470862) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1153022669609173012) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1080981567239487574) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 8855401027962940342330) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 1022439171270885398) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3457387) (lf 6493974574551758274586) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 963864884297777196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595473) (lf 113255335444556) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 1022418282294476848) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981059645284720644) (lf 12080701492) (lf 1153030367264423972) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 837768492777685044) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909905947) (lf 1026938369496236116) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712130791) (lf 1022439175700070488) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612443) (lf 15435874309) (lf 8560181070686570725444) (lf 6375612443)) (node (lf 103916332548268) (lf 113255335444534) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892455) (lf 1130511268005314572) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 6789095451536813932558) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3457359) (lf 8191048005539336503318) (lf 1089541)) (node (lf 15637881001) (lf 1080989263955099748) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 16643981388) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1044959918455324698) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 3408249) (lf 7969849208440028119066) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 11677630510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623812) (lf 1026938369496236108) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974899) (lf 1130512370469748792) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 442375) (lf 1153025969352065062) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 1144013269854945332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523604047) (lf 1117019159478976596) (lf 8523604047) (lf 8523604047)) (node (lf 136905641238745) (lf 5903624713299868942348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6375858191) (lf 17046683655) (lf 1153049062854688862) (lf 6375858191)) (node (lf 139650796044462) (lf 117656066375734) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755045) (lf 1130494775464869902) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195157) (lf 8191075022739054264334) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3490135) (lf 6936723451720333836310) (lf 1368199)) (node (lf 33538124898341) (lf 95669054717996) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364581849158054887438) (lf 16107044948) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584210991) (lf 140752723378208) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 3473791) (lf 1153022670414479392) (lf 3288604689)) (node (lf 132503030833321) (lf 1144009971320061998) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881991) (lf 1144040757645852748) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 1044959920737026108) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 131950455947318) (lf 1153049059767681072) (lf 12416458905)) (node (lf 136901614280857) (lf 1026919679409291316) (lf 136901614280857) (lf 136901614280857)) (node (lf 2105561) (lf 1035945570361720918) (lf 2105561) (lf 2105561)) (node (lf 1007707) (lf 7674593209172499939340) (lf 1007707) (lf 1007707))) (node (node (lf 1351717) (lf 139647037456460) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 136347764326454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 140747018821646) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326245) (lf 8191210130727875624974) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384581) (lf 3375461) (lf 7305766419586253045782) (lf 1384581)) (node (lf 6936768500368374268044) (lf 117659287601196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 17046683738) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 1130506871703568422) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 95666571755566) (lf 8191327234213792120864) (lf 3422724115)) (node (lf 12148170899) (lf 95665833852974) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 9371909873022863589454) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114405) (lf 140752723673156) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269901) (lf 622599) (lf 1153049060304551992) (lf 1269901)) (node (lf 105015911211163) (lf 688182) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 1144039658134405220) (lf 1859779) (lf 1859779)) (node (lf 141304358887615) (lf 8191020979543525720078) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 56628540203047) (lf 8926216276) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 1080966172667117626) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 1044959918052671508) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408183) (lf 1153049057485979662) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8560145015501272629268) (lf 1597573)) (node (lf 3825606697) (lf 117656804884566) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1116994970223067194) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1022405086678351898) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 3375473) (lf 7674566195271317061658) (lf 1155085)) (node (lf 97318524510351) (lf 810743596478529582) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1035941170838618188) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 936845486160740400) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 963869285364187188) (lf 8560081975002093977638) (lf 1237015)) (node (lf 6936804533563976614036) (lf 12080283700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388194831515674) (lf 117656066375764) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577781975) (lf 140754334449752) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128783) (lf 16107217008) (lf 1153040265016705092) (lf 4228128783)) (node (lf 69823216705591) (lf 113258019799094) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563297027211302) (lf 1022439170599796748) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178761) (lf 7674539167076483022862) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3260753) (lf 6789122477532624715798) (lf 565253)) (node (lf 3959808043) (lf 1144039658738401380) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 117661569302606) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1022413883174158368) (lf 7315693645) (lf 7315693645))) (node (node (lf 927820697673220230) (lf 3187075) (lf 1153030366593335322) (lf 927820697673220230)) (node (lf 62125695688749) (lf 126455514972206) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 117656066375756) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1130525564609478712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 113258623778870) (lf 1153043561538371622) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 963869282075836468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 140202699579599) (lf 1144046255204073556) (lf 140202699579599) (lf 140202699579599)) (node (lf 141303956185273) (lf 7305586270103599759372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319065) (lf 8926167116) (lf 1319065) (lf 1319065)) (node (lf 4765294659) (lf 136347495645238) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 1022421578547707918) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326229) (lf 1153011674090078222) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3227993) (lf 8191102048734865047574) (lf 204817)) (node (lf 33538393350157) (lf 810742496027377708) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945547) (lf 14362034262) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735119) (lf 1022418281489170468) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 8925921287) (lf 1153024869437767712) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 927837189072076846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 139646433460300) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 1022424880303865918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6107389979) (lf 12483338298) (lf 7969849224932702535736) (lf 6107389979)) (node (lf 1116994424494424216) (lf 9371981916323250487348) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 2105505) (lf 1144031961553010774) (lf 2105505) (lf 2105505)) (node (lf 1711436586065756268) (lf 7674674273965792755724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88255274414891845003001860) (lf 1026933973798649934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 117660227125306) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 1022407285298987028) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 8191237152325639897102) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3506533) (lf 1153025968278323222) (lf 1646737)) (node (lf 8707709974640019669132) (lf 131952938975276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 15301836900) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 1022425978204897318) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 927837189810274350) (lf 1153049058693939232) (lf 12013707411)) (node (lf 33538930286629) (lf 1035923580129165358) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048106303450790821912) (lf 1117005965339344974) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023543) (lf 1022439174492110918) (lf 2023543) (lf 2023543))) (node (node (lf 1319061) (lf 688133) (lf 1153029269363392572) (lf 1319061)) (node (lf 9224218816401005428890) (lf 15435874358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 1022395190134030348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140203773386943) (lf 6493929531958414721038) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88859811120685952419553286) (lf 126452763508820) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486430125394151096454) (lf 927843783457488954) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 1022405086409916438) (lf 893027) (lf 893027)) (node (lf 3178809) (lf 8191029990041315360788) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p32009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f462f28c7f0bca1f428fcc6cb0d861d140ad87468fa347e41c38be28bab1b0c36585d50e8e176c2f685ef0e924b1431092db25ba155435285070fa218ac31092d9010e482c0298a3514263c1c23a83ed13bd4b6678a862b0c4203846ec85431e4a11dc22892d919f14b7636186cb0baa14443a452dba58a1d6c64052d98a4e14ac67652d7a3f61e822eac5d50e8617b49628f1f18a6062c6fd84b31df20f8e02383e28f4b1e94089889d0f754b56281922380ce488c43052d38f4622cc41e49c985b2021a3e8cf15008e010477c8da5088227222ead2c50d96188436186790e421a8434f8745046603b4215815b1e524b4c129827304da36947378039043a4b542ea888b11821f440ee81c51d2a264490952d5881e10547838ef900b2011c04352d384660b6c967899125a318b43109213010e014c15d52cf8eb61d741da52c58da618843ae86c30bca4b14350858f04da0e5a966c0e3010d4b2e0c6827aa593056c04352c78c8a29ea962c6d30d961be42f287470626163a15bc2d10cd60ada961d1c50dda18043af52c186d64af429051c78726471a936c75b0cea49b295fc75705da057c8ea851b257b204440b8870a5771d6c38d866d0f050cfe389833ea52b4a543c152b990d61344429c8bb10a520e643a8838a56f056c11980ed010d4ad640b8810a5671fec958c8a7110d48ce3ac839f24654abe3ac82ed073a0d9a956d1e111854aae1f68f049067234441952398ade48e2954c7090cb21daa953c0e1017d0cfe091833ea4f70fb42cd5253a4f6494a2f9c5f3254b08cc1b152a38852021a950d22300cd20064598800a53f0d6c8ba480590e6201294ec4a509994a6e3ae83af0f0d4a662d185f6a52f194c3ce52958da20de2949c6530ed54a4644b8612a51f199c3c0528d8cd60aca945c71d0f012d0e1f691a8918b1bb45a147978f2e2312944c47f0d0549163ab84350c864912943c24b0c614a163ae824b075e19d43c486d107011e763ab927b0f3a494a93bd27710a5219e3ae824b075e19d41bc86d10f111e76433876b0f3a1aac461875ea507234443352538eae147428d860924a51dc63aa8770a503197c3b8527f8cce1e1a93ec70d0edd49ee3a988cf11a61e743cb88c310d249ea912c067244a0d4a93dc51d0a361804357875ea4f3040c09844f18ca647aa170c23505b50b76170807d05b913ae27886cf09d51db633087550e1a0ea43b652779176235293ac43b087200d2939c7550ebe48b4938c7550e1219643b6459f8ade167a937c5750cde0fec38f85b08ecf190c3768766a4db0ebc3c1526b845608942c752698aea15e4103489190ce224428c86b90c25499e3ce88910c2549963b291bb8c26230c468889090df21bc8dd91ea8f331e6443752638c864986295875524be1d7c461879d10ce233c8ec525f8a5610dc32f87550d561abc3b591df0a3149764638868a4b71dac8efd1df10d1496636f925781360f2c0858034a4ab221446a52538d6a1daa928c5770af200d2927c70b0a621daa926c8cb105f229c417524b8d02231446388a0a49318ec91d86810fc6234444f5247886a1d54922c8d30f2e21a4467879d11861d7c3578518a487194c920c7550ed948fe12582b6a47b15cc3269214a45b48b446747e9816a3f2a3cdc79b0fd1221645d8884a47708ec15f829486bb0d74309523987da167a91bc887114e215291ac61310da229c44b523385da0d9a918c4a109951dae3aa876aa45f219c916c8d111851f9e45387e6a4571f9c45388d682570314061802900f604aa914c0fb0239489e1a88067244b200c911c89d0f4916861e083fe854b015c2d082a5040d48860228225039607b2194c03f028212cc08b431f863e1b2419447318e620d8290fc8c10f9103fe08080ff0dbd4876179837888cb107c232849c89b31b4436e84e889a7134c26c86dea437010c0a98086a41b168c211920ca43315d42d28630a42f072c0f550e9844e089413c50e7a1ce102c20490e8a1cf43b420890e6a42b1d741238630a41b015c906521380ae08a40435211876219d41da520f843e0d328fed1fd058d483610480330801482e02c8423010d43fe87f867d21e9482613982e4a40f15d43ad871b0dbd48161b083590df20c9a901c16902da0c9a0bdc17b03020c9a900c73f0d320d8404185f8a3ff10b439f86970bf1224e309859d1126231c44151fd8fda47ee46087d0a3e7015c8f951f7844a47da8fcc3570bca2c928fbc057039608228fac2a123e147ce104801d010d47c602b82270415208e45f8822a3df1d4c407851d06d2219c35891ed8f3a230c3b2480f8ea6201c407879d0f32230c437851b0a3a1abc3008764a3d71d5438683ab0ee547a62168086a3cf479c3b288c30f3a201c45483670c1e1afa8f3c5ff0c061afc1b391e5915a22ec40551e38e32142c27451e191a2201a8efc79711a5472e2b686f30c82472a8eec2f3064d476e2b9858ca3b31d5432f84370ed61ad428c51d7884e1d128eac15f06dd474e377864507161d828e8c8d3239f231c40451cd85d60d9a8e5c1d90b0547263aa886710d21e743cb88c311a61d7c2fe876aa38f091c1be435d918e224a1adc35d01020d6a8e2c7572387128c28c51c18782107437b83dea37f1d5c0af836aa37b234446751bb8f3223628dcc3c7080917ce03d808105c917c62f880850be5) (ReplayFast.packedGroup 6 0xa9c1c0487d80ce3714053483b8cd2124c34f4515848e14523dbc6670f051eae0228047220244a42be91268ea319942d546c38e32141c3a245d58ae61bdc2f2858c8a2b0e4c13f415982b2010402285150baa18b43d5869b04f6176c2b6875b0ea21d7441d863f0d8628b4529896f148a23d421a823d0cb2184c44b88a710da124c4f58a070a56470a361c63f0b6615b43ad87510eba1bac36187b690bf229c43e483b93aa272c4b189d111ce271432c823d0c7a1bac1c48493137614ac21b91ed11211eae3d581588f6f259c47689bf141627fc4fb8389047a196421a92648d871bac31e804300820114023856d0ea21b5c36183d30afe365c6f68e6510f622ec464876507060984182832711c11eae020804712ea3c5477c84411b491e8e1d58b628d9719642cd432991661e8c03341c389164b4c033415986521b0c36592df0a2a17bc3108dad0d4a17549678dcf02b2176c2d9857b0ea21b5c33c87211e2a39643d587430f6e021c286814f02aa37ec70c8f0708163aa401d8e1d009a3b1c0a18f1501b21884352885f04a60b4441d803303860f7c74a8e6f04360c0c75bc06725ae076a74acef91c3a3b1c78a922104de3a546d2833308822dca754c6eb0c7a15b4192832303ae0e0c2c087611d3b21ec45d88c890bf1d7442f4e199bf600ec06c86d70eba1b0c200803307823be4208883b05a207ac192885f872e29ac76e483b9c3a01347638143040e3a541998215244d1ede07082d51bb21d6c3ae819f23f11eae78a86c30d96056472c80d90e421d2478f8417028a122c41e883b1166230442f87ab0a06140425f87b708020f0477c803f07a612cc6fd921b031203846d28dd90112028a3dbc4bf0eb618ac3108f07098e130c70e8f25029a021c07084750a810ca636186cb25be14542f786211b5a1a942ea92cf1b9e05642ed86790e42112478a8e5901b23aa43a48f1f028a0ca42018e9d1e0e03842268087029a3862194cf151e3e105c22486d50d9612fc280885f10ba22cc460883d0f6e12341948e9d09de03840a6808686530ffc2d0802d1df211046d280e5015e063413781891dba39bc6fd830506513aa678a8ea90a1a021c0708dd91d3a114426b8f249d5311242018e9d01c23a02745c2a1040d05660ac8e7b0e911f0645f87c09c331d6c3ae8541076a38640cd8ee69d0314440434e7b82ae39ea6e7c6210c7a18ac029805908ea373c3a18e811d3a3a2a455c8c711561afa74ecf151e0e113c6ec4e8b8daa015402c86cb09de276c78f84c71e0d3a0602a8e1c9b9f18ac029862100b211d402a875b1b9e387474083331d8d3a0602b8e949b9f25244a0926112b936b62ea851525be373c6d64a6b9d0229ac1c38a5c9d030e241c58b0e9b5b1b2c3618dad0e921a6c2ed85ef0af63abc78f8e81010e486c099835702ae05346fd8e591c3a00ec07980d7009a3a2c9688209244200cc73783df04323be420984b30f4b1e940334e8b8eb61d7410583b31d2a3bac19a828915453a0678f8eaf0daa1b2c316862100aa014c02b80591c3a376474a82b51e0e13bc14584c71201381670281131c232174704c8c10f6d373e96f85d50a2a4b3c6d6869b0b66031c07380eb01c6373a702c4130a05373e375863d0ada1d447578f1f1cb236946ec814500720224025875f1196229c43e85810afe086412e841300ce02846e2cecf0f4136de3e581bc9b5b126c3a1869b0bde18b431085110a96124c28392e5241601540298057056a36dc6e28e091c3236b4708828b08a623fa6e2c0531d0237147028dce9d0336dc02b86210c5a014c15a8e811c0a3afc9748ea89c0b13247024e8180ae18843168053056a3a749748eb69c0b1d6c4ed8a230a56283a6dbc05700a601546db8e051d023a2c264845313b54ba6199828b11ed4b9e0a78128a43f487c3d552e58a224b8e24d8086a59f4b3c3ad875d1cee32523fcc8bb0ff14b3e9678eeaa5c31bcc456c8bb115a1afa96dc8b310bd4b463ad862d0c421d74962c3b5056547e61d98eea9cef39dc5f54f298e1e132c91b859a9db320ec767c8c10f5505660ac8e7b81d2021a73bc39f170914562ea92df0da61b2c31086c30d421a7c3a391f9046603b428a8e77010e484c02c85ab0fa2291a28ac5151cef01140238f291cde15f477c45158dd618f407686c30d961d1c8fc856d0a291f467948e950b323c1a28ac6210da61b2c90985ab0466021c3ad87510eba26e44b0898f133a196438487d105a24b444728399047a0e2449c82ed246620344058811114e22ec40b8897115a236c30986bf0a2a1dca3e8c75b13721d744b088fb07460ecc49c81f71cf5175696f86d30d9618843ae86c30baa1f4496285e50d421a7c2c687470b1e08cc0768047010e484c02c85ab136225844ce8e7707120e1c47281e7122d39de76c8e770b323b3a962d2df0c424b1496d82330bde1a8296fc6cb0c421b0c2f6869f25bb10ac3a252db8fa2175496f8c7f0eba3b7496d82d925b94b7e3e885d50c5a18843ae86a518fe3b7496d80e704fa4b765f1838914f54b6e4c88995010d4b660758086a58b1f442ea86cb0d861d1c2f785ed1dba4b64962838718fd4b663ae8be2a58b1b5c3618b25064631fc021862d0712265453d808705b202b6056827c8fa3175436b86cb0eba1b0c8fc85e51dba1f443a48ec702aa0c8c6fd83011649)) (q (ReplayFast.packedGroup 6 0x1afa309c89b0c25225644c86128f53225430940678f52019a3d3c7a700cd1e863d080668f3f1e7c03348db87a618fc3788447013e09fc0eb85829023204440b88db0ee521a629783a502be0da435e875506d6184435b860b0ee6234c46388690a4148763aa928086cf1d641b3436f8eb20dba1b4c75906d10db63ac836c8ebf1d4c3af47738eaa1dca28ec7570a3914863ab85208a331d5c28c451b8eae146a28fc7570a3d16062b685808b0715b42c1445d80b21172754c0531d51125e3258496a42f015497348878eb6221a3dbc75b0f6d483602992a68ea315d43a851c78eba471a15bc243056d47fe3ad927ea3f31d6c94751ed8cea4a6a8f2c75b25150a9611382a4a3a715cc93551cd808648a22d0c0590b41470e02a9278a383197c92751bf8eba48728dcc225242d4496115920ca22b08dc8ff420580ae0812103c057040d082602b8208841b015c106440180b21002202c05908090ffe02c83fe87fb01641fe440380b2100a881c05923711e163ad87848f071d6c3c147878eb61e1a3c0c75b0f011e263ad87888417015c10541eb808a07aa1c0c75d070107562bc81d48183014c06040c580a603122d8c5750b6104b602a812c82630154098412f80aa04ba061c053018502f602980bc817f014c05f40af808202ba08ec043023904a602a81288b1f15cc2c745938ae6164a2d7c5750b5d16b62ba85ac8b5715d42d545a98aea16a20f4c04503d107c602281f083db01140f641ef808a07ba1eec04707b90f8602383e087bf011c1ef43798eba0de21bdc75d06f50df63ae837c86ff1d741bf51018ea6474a2c8c5730b2116562b9859488c3014c2304e658ea639926d2c0451b49175632485d4937f192c4df509d80ae49a2829c047238141461c48f5582be203c8df479584be096c7aa40178f2a005a822c0bd012a403e04b86309f5f455c8a9872522893c966468ac5057e2a0a78fc4010aee0f2436f4f158dbe04347754f078c52094412786df1df3129c25480349dd718a477549eb828200fc4f54eeb8c4e02749284ee7806200a421e43cb879610f401484aa9d8f19642ce446181c61184754445d88ba0f1c1ff4ebf8d8a1b343a24ea9812e02fa74ac05300ae0ad26e2c6f70ae6163c3a3822f1b893a063308537016a47ac91582989cdf1bdc2f287449ccb1d5c3aa8d6e8e9f1d3c72cc05909d538762bc862903da09ea24bc2d9092d163637b91d70b191d3e38c84eb09da0f241ff474d8e9a1b043a74e198a1e3a02700c14f029a1d22286c50d09dd37163a2874702b60d626d2c06f004a07b2529cfaf208a069484e44978cd2125c35249f78cd217b4248869e900f1d4c40349c58ade197438881f70b39135636384d50e91233e375863d0ec31d4c3b048098aea37121b9c24704f501a64d68753008e17540ac8373137e01a44c8891311c618f437589351bf6257c11e83891012221c4da88072465221e38a87b690130bb44df88e3071208f402385d513221bac31e8753073227da034c373137e26b402385d5008a0bf44c888e3071607644e2837300d226d43b2c71524d901a60348373008e17544c889bf11c6076449a804507564452034c07505fa01dc4d68373008e17544c889bf11c607641ac89350c7a1bbc039801b00d2011403c812910121d942ba8e5f1c0247cc1998e5a9013006c03a8069025224d42b68073003e011403b80790e2e1c644cc91f30802261c32c81230a6a414482991eb0b32235c42f85808ecb0dcc4d680470baa26444df88e3126a0e2c31e86ef0ea61d944cc865914a647ac8f688ce8fc3229c3f047658cd6176c2d582a11b490dce4d68753008e1754021804506e61b142ba86db110e20244c888f912be2664489863d0dd60c9c192893507060d041cd82ed03ee1c443b283370ff223224e5c4372389221e034807706e649a42ba80730082011447c89991012244c6f6838f126a0b6c47181f71ce2362c12e8e5a90130dcc2ba899911f201a403b926900ea010c02282fd126a0d640fb8e731bc20c0c72d4515808601146f38e6106063ac21b9c0470baa010c034801d008a01dc0ac837313961da428a899111f2257c489856d0cc208fc1d18205126a0ecc6e2870d05da26640fb9131220615f42ce8883110e231c45388090ff648cc19b838306820c7a6fdc3911bdb010c02286f923b9272e6f685158086011448986f913950dce02385d500d2007403b82051b8a0dcc28a8dfa9c0b19a424984789bf71da403a82fd00ee0d64034801d040a010c02283b311f2257c49a8999074607dc6fd45158a2a26426fdd125201e0c0c8814515926a23e44cc81f700d201dc00e8205008a145447181d922090dce0ac8373136a1c542a4928e86e705641b98ded936a1c541d887b68ec71d4c3b14dcf847e47321b9c07700e6056428a82db136a1c5494786670f6e1a9400c801f1bda0dcc6e74ded8086010400c801f031e0ddc6e7c63108be10f26e2c5db0e2e1d426d6c66909261a926d2c5db1b2f19943504a538a5e2632522c4a50a4e146a41bc8a7106d281e293876a93ef0d9c403d1ed100d27ae2598e0493ab1d6411f839b06cd145602080450a292746021804513970bcc1c88326938b0e5c88949bf80820114168824304f526ee31286a491db1f9c40648e7a3ca1afa3f1c8d10fc523861088e8c912f37140334891853e) (ReplayFast.packedGroup 6 0x4d961c882f326ca4f5a9d8c53b27614f661c891bea763319462b93b118694f5e1c8939ca7ab0bcc78391bea7a708b417153d1886e198c22d5385849649b49c286d1279f05e41c053a985da0e749d453cd83ee0cfa9e5d2750c611e6e3fe86be8c2702d421982990f36184a97ec6fb25f94f263af922d0edd4f1e783837ea70f1e143c386d1270d4f162ba871f0dbd4d4e3379352a7871bec8ed53458dee4d129e0c60d0a314efe05a8ff5260643129dec38102f20de29ddc7150f094ee60468034a76f19143af446588ca15a29dac7170b614ece32c93a111aa47aa9d8c6ed259d4ebe09184f709994eb632192f6a757048c1f684d0a75321c43cc92b511b222ec30591ea90df057c745851b0c1621ba9d3c1e70b1d4e9638f85aaa7471c440fb89c525674acc19b53a18ade1c44456539f82e60dfa9cec2f306f5489e331922684a309441be539b8b6616aa14bc0b50cc60a5a83cc191032a41e29ccc6e30dda34f29cbc881118544de0fb9136a72b1b8c96b529d82464a729c9c62f04f94e46091871325394e3e21b80b50cc611629c6c2ed06d14e2e0a7812ea71308a410553878c4a0de29c2c6750496234292cc7770eea496490a53838c0a1daa9c0d22f0a394dfe0ab8360a6fb1e6446692d6a6f70bcc191531587264c529bcc10f031d4dde84781991fdd4dd60a58128a6e738243d0537183ce4dbe3268594a6db1bb496b922f23b14dae25084b6a6d3091c1bc536785e61b7a9b2c37f26c7092c1dc53618f3223643b7535f8e021b8c8e4535d91a61e5c3af535b8c7a1bac3af5359812a03129abc247237d4d560f08278a697128c9a553458e2e4d129a9c3fb08e14d461e283dca69f1c6c3368780a393472428c86010c121d7c916876aa69b1bd4456534b8dda3a048e4851911a64d2a93bd27709994d2e304876aa69316cc3a2484f87a618fc37884a1096e212c422885f109e15fc26593478b660f942d453458bb2474a99fc0b51fb1474e2d485af0c2a19c48e9933f04094d0e2d984f50e4d4d069168760909b2134466533f8396163a99cc2eb070e4ce299ec3c107f94ce63b092ad06d1178638d85e126721d122f5c6e30e0a4c3427b91c507ca21ac2f585a8a6771b9425284f724f94ce6336871b084210bc2d45337832241fa99ac12909dd43c687a90f1089e3eea999c22b04094cc62599022a65f497428c532d8dda4b5a995c3d5102a019a994ca450e4e4c9e43a88b48bd721ec2d987268b1b17ac2c6532586820c8293ec3d324f94c8e04980bca64303ec094531f8f2e22da98ec103263705340945319846e17d298bc6e50b6e1ca298ac24706fd4c4e1c8837e911308cc1ac4839886e1294441888924ba20e442b852108b6069426853118f4e1f7c0fc530fa4ba4712986c4a509ee4714985c4cb2613214c435530784960de2982d2f70a394c0e04980c4a6031e9c3f982caa5ff16dc932c63f24c949f693e91d8a5fb079c19052fb91a64be692e91d8a5ef48bc3b052f58c8a1d82979c223042a22e2740d25d0f2e3a02978c02d01794bbe04980bea5db19d4975c7150f014ba62d984f50e994b9e33a91e4a5cb19d43c352df8afe12dc426887ea5af190c3af52d38dc64b3a968c4f723694b3e321929b258748bc3af52c181c6030a95fc83710d94a9e33991e4a537129494ac4350a314a461f2859aa51f19cc29e8780a5173eec0cd8f92a50308d42fa527f886e146293ec4b7109221aa93dc031025149e60818128a4d71e9c3f982cca4d313ac27484a9025149961e9857ea49f08fc1b75249846a17e2923c715247719cc3c0522b906a214c265522981c2030a913c23b114911ce3118472a41345d439291b4a4030f0420051e789ee1c9a8ecc435238921f601c887ca3ab1d6496050518ea6479a822c23d20a13ca602990449c3b15cc70e4ec78ade3ca2745c39d257d3a063a992c29cf70afc9244dcf874e3a022c6c5730b192916387927a91a31d6c94a48c78c6e491a460c233240122fe29591d891771d648ea48b98ade3b1a26ac6cf09a922463ae889091671d646e746cb8ade1b2a458c0571d1522be1198e7a91531d54522450d8e321432453c14d06b1227632b923a8257015409548998eaa49f2446c0e524110dae3ac836a8aff15b42bf4111807604422cdc56f0b35077601e81dc83bf00f40ef41db807a076a1ebc03f07ad0f5601f83d487b300fc1ec40a580720292050c0390141028e01c80a2814f00e40534125809a049208ac03b022902de02580b683f7013c0fd41fd809e07f20fcc04f03f1045e01d811687b700fc1ed41ff809e07fa089c03b02250fc602883f087e701441f943ef80a20fba1fac05107e91dbe3aa876e8b3b15bc2ce4847918e211a43cc8c710f12206468889890eb2344440484f91a2213a40fc89d103d1f4e44e87d28f5f22743d7483f913a22323f8c89d0fe1209e44e883e903b22cc40e47dd91661f723dcc8b30f71205e45988268ffb205c3fe47c7902e1f1a42bc87510ad213643a884c906321d441848a5914e4a42447c8a7114921ee45d88b88feb22ec3fa484991762122410c8bb10f5205640a882090cb20544324843902a210a415c815105521ce439888e8fe721cc3f947df90e61f7a3eac8730fa9206e460881a902723044094017917e005a3ecc8bf0fb11afe45886be913722bc35f48999152))) (q (q (ReplayFast.packedGroup 6 0xc6c37c86fb1f7e3f442718fe10b4e3fdc11592988b4f1c942be8a3889c70f041ef43f780a23fa427384dd1fe2138c25f804f1f8e0fdc211841f083a47dc7fb8fe11f7e15f42d184b31ef216960bf85688b47002402d805d09fa0f6440f886089cf13840278fc700a23fa48928ff709ce3fc42d28083010a10740968fe1005e03ec1048f790b4612cc502872506c23f422d2c4e71fe201447f4804f1f8e44947fb813109c201447f48031005e03ec2008f790b46162c37d83df1fc212cc50289fd0e4a15f47e883191f7d162e270804f1f8e52647e88725140a24ac25983031fc23efc2c583de8b4701447f4804f1f8e169436086f920a61bdca7d8fe11f7e12cc2be89fc89cf01447f4804f1f8e44947fb84e1029e1084096851301f61be4829873b0dee3de47f08fd124423efc181857d124913860278fc700a23fa46ec8dd509c2053c26e8421025a00c408385a7080113867f8804f1f8e01447f48dd91baa284427084e70dbe074c2d18209045608a47fb87451fa21c944d345a380a23fa42718ff51baa376427381071fe2013c7e383fb0b4653fc9a78ff713ce1c9498d8fd0aa0b1f24527ce090221279e527853713cd28460278fc700a23fa450885a71baa3764900c107026128467f8804f1f8e01447f492011fc254148fb91251f7e164c7fb857d13fa284427b8a38aa0b4494a82814d0e9954160969125005e1d34a81c2290411540607d8149025953fe2d185a70e8947360a491cca9fb072c0f454fb83da488411885aaa9f30be41278378a97716c499985a8a28f165411891daa2231b94a5d4f659eca444412e9146a9ef1a543458630a9eb129429054f38e1a4902a59d4b3116953c633285db0d3d4eb69d6929a8d534d043b546a78d5218543534a458ade2912a77d22f0a3d53b63af922f24fd53ae3af931f0e4d53a61fd93f929c213cc2d89217045600bc10253298caa15bc2dd9328a9cf053409754e590ea230aa71c8cb111e19faa70c3fb0e3e13a2503c70b140d36de1948db6a9bf193413e54dd8b861c9a998d1a1266246d2a6dd4b90b01536606982c701423b3c3f654d78e4e4c9c2cd54d5a482182c1b354d38fea21ec456830b095e1caaa68c72910f6228aa67c5d70cca1a7aa66c66723c9532e29e934e90ff217c43648318afe110c418887ea3af0f8c21491d6a99310a41f154c785d22202358c6b10d561abc37087f910a60ce4266834109ea1d22a62c23d06cd530e2d982bd0d014c9646b88d510be21ec2c0872903ae4c92a60c6d1064152fe0f3864d04f152f643c88a0a8a3514446a54bb8b8615faa5cc879116d52de8de9240a96b0bdc08c8322a96746f43b554b18dde0e1c3b053a78c9a4e9a9eac75d27a952be376875ea95b17bc0348086a9571cdc39986dea9530c0c0ed54a7825a041e08381050dbd52960179374a94712cc0798114a76b17d49da85faa9430be4127837ea93f04441a688050f7952762cc81faa93719342c75499829a08a41af549781a200e402680f30f491a1634786850c61525618b811ca92719242fb54918aae1554352548f8df61652a46c4b3077e0f5223cc10f060612cc1928b4088e711cc23c548b8cda1e223f9c7a70fe60b2240ac3d50f6320543d8541181025042a44c01103f1521e2118402a90b20543df5483845a09fa925c637249552062078328a8ff0214171547d8c3618bc13c547b82924c82a3cc14101e6131c0925477a562226aa29c0dd28a551d62c483de8213042436f547381e6044aa38c1cf03d951be1128204a8db044400580a0a8d703d4089546988c6138c1fe54678fb21f3aa32c7d50f79518e19981c503f902de04480b6a8c3023406e80bea8bf1acc35d945da48247441b3545b845a07b2925d24b0ebd516611781eaa547011c95154578b120f8aa2aca6b165a2a0c1c28beaa8a70234057545190f61ca2a27ca8107122fa2a26c4a5094234a2a25c5fd248151263838705176d511e1769050908321cc420544582a60c9aa21cefd1d0e166478c54419c261314786543f894a1284695543d829a0d82a1dd31f0ec550e6384927124aa1b2aa1bc07b06c150d604680bca867020c1b05201883a4802a18c1c503b550be13781eaa85b37dc1828e6aa8570a9c07082daa85307dc6e7437b86fe4d8c1bd5427848e0df29f8c4a127e150960a5812ea847037c0615421834a3eb2a0fc2e9274150768e19042a70b0ebc9c2541b84964f629d8d3b118e150661d7824b24da1b441c054178dc61d8a9d7c4a1275d4bd637692f4a82b18fc9ee54138f5e1eeaa08c07b05c5503e1258380a81b10d4223540b8e021dba052ced901495026081812ca80f182428c540585d20ce29e7c24b279e4c1aa01c24707260de2466c8d9119a1dc43b785fd0d561d7aa00c12306714ff61d88782a69313d49a453b1991a4ec464793fd18ad4fee92293faa7ff1c049e453fda6961c345c046b790e21e6495a88d90d6d4fee9f98b80a7f319bc38f83fb0b514fde21785faa7eb07643798580a7e70eac44c53f185d222b29f7c61106dd1ade1d287710ede182c35b836ea7db0eb49f648b3870e22ca9f6c6610ee14fae3768762a7631da49d88c8ca7d31c0c45653e7874208fc45d53e5848609f29f1c15f06d92a6631e864515314f86251851aa7bf19d41d78788a7bb0f4c2c153db83ce0c9a9d8d3b1191d) (ReplayFast.packedGroup 6 0x4bca54cc637153122e638488b88d971c2436548b1844e22c2446c2331119016e025805a89c7107427140dd81ba54a2a45c42725314dc638d948aa67b1bec9b84619883a4cf222ec41f08b9056630c81588b4310742d051b9808a46e2af2c71b2975578e0cc819d1f9d57069ae94f285ef0bdcae0431d82820c729f2c2d127c94e3e296938eab771c54add55e18bca175433295df878216a2aeed1df0ee551762fe860328b94b2611992c8abb708b40f455d9885a1a6c11a85faab2322ac3fb83368f6310ac28943db88525642053c0d508820f6c3d880a6a78707a49e181eaabaf021403f82db0cd60b92aeac2170afa07760e281dc8b1f1bdc2c7406580ca018405387b107ad574e071846925dd574630d8476ab9f141c27554578852515aae6c58903d9572e32586a2903b130c28043d5828e1c942814009807e2074194800907a9572607093229f0706847c155c78606045a90fd21f0379571602380e7010e009c1ef55c381ce02ba8f4c23523d1026604d80990c61492634d9248ab830bd401a55bf806607aaa37c1cb28dd56f6321843508854b660a592d8ab771e2c8fc53678eba4d9aadcd315242a56de0b2816324a156d614f95b381c23ca2ad8c43308851356275871909aa13a2ad7c5770aea1b6436684e91a07107c1ff42b9857233dc2968d4e857314cc2948d0285630ae431282b0ab5b15bc3289266ab5714f45cf4fef9fde131c7f255a983c60752ad3c8cb10be160a994c70f09ee4ca2ad2c3ed0b6e3b1aa39c13528e5218695088610a01568e1ee83c1078611c2ad0c0d91b6d04260858108ab3f022406480a2ab3b0efcac0559b838a07e239dc421010d1cd639a873b01fd566620f846707f9564e0719592ab2f022cac255958116035444b9584ab27119c05f428182221ef4402835284ef09dc30e8280ab2316242fb5505aa0a06f2ac7c15b06c1563621483deab17108c200405d83d201740f6558982b61d0c2178512949f293c412558780620ef409684bf07dd0f061e0841d07b9561606a84410145560e04580a2aacb1c7429f9564ab03102c1f7557f846e021aabec22906b155ee2f295798c921a82abbc14f294d221e3c58886aaeb10841fe55738f9206f2ab8c23124151e1e3398786a9030144a40556f8036008c043556d80320084043431986320c4436f546d9d9e51b2ab5c3c307bd55a618881ecaacf08dc2fb546b827a51aaa3ac42928e953f611294fc8f4b00ec3d25409877e16641f852dd8c964b72244c14f2811029620880cf088202240528488aacb19cc3c452a78a7e4a9aab1c64910750a7e14f82ab0c6109a607a83030221098e131860304d15586027955f8f4e20141a6431d863a044aaaec103242d556e10881c503bd556611b822f0b1d555e23692eea3d303b48f45555898e386a441c58110f321e4441555381264942aa6c6292a9955463d18bed073a2e1a3d1c3a50f453796a9d8e5f1d620c146f2554f81963722aa6c27f16c209f2aa5c67d1c9555266ee81411c9d34b62dd8d2c9a6f110406a80a699b30c0409f811099a716ec63c4b538aea2d4c69b83d319b22d562da8cd296a7170c2db8cd107a634d25a8c5730aea2d445aa85bb16a5551e0869250aa7354d477a84111e1d2386a9c88e11cd555161829430aa871a642f85433a86617da6f9c145027a37caaa0c0dd286954fe022804104fd54f6068945b811602825b0c5730af2516a5aecb6116b954eea9d8de705fe377aa9dc30106063982a22c35b288a0d82a9cc21d042e396aa9bc03f007a398aa9ac419082a3bba75bc1c51d6d54bea9787a0aa67034406c8d9aaa630ca43d087ad28db3824a36552f9c12045aa90c03b007e37aa724c6cd0db213a430f862708e237747258e491c9e5264a908e50aa5b0c5c502552b809e012c6da5529811a0302907c67d241d39c67388eab04263a32738c221042e39c2911c4212445549e34d9318aa4b03d44f55523810602141b15521889a130c670551f9bd212cc76f4d378ae615d469e8d319a6216d469b551d8b6a32125b0c5b516c1546e2db8b5aaa332c7c59283d31635545e20587a0aa2b15cc2ba82370bee020c1b14a058ae615e450255139d723ad42208d8e9c4f389c71083031bb5544623383feaa1f15f4723550d8ae615d468c85b71a2d542e36686d90aea15dc27784ed08c60ffaa84cf271e3a1c9476255078c22147aa7fc5730af208c40f652df8c7e0f4c96f54fb9dee12cc78e54999c8e12cc72753a788d2518296ec2d90d494a662b9857707bd488e2ba857709ae1002907c28b0fe5449616b82370d411ce60218738a0a715cc2ba807100de17d26ecce5f0afa3ad251cc6cd0d8a10b496e4a118fb21e7a502c22f03d927f67218e3b060637724f3ceff1e2e131c70b492b85a21a82492c23706b11ce607e808f24a1168e2b985750b17020c04085f48b0b21c495a836889cf194c380924089c31bec9d3405b809a016c7c943f7a44613f218dc7a7100a483a02ec64d23b5016e27080511fd2139c26e8ff107ee0c6c7bc805b1fc2414c1e084e30df616142c58ff680b70c6c7bc80511fd2139c26e8ff1097e13840278fc70966016c48e85a30af648847df857d06063fdc7e887392931016e25984bf000a016c02e82fd022a0c763df886509f90c6e1fb80511fd2139c26e8ff109c2013c7e391cd063a)) (q (ReplayFast.packedGroup 6 0x496c8ec47cf8bae577c8ed4017802e1f3c0ed56c182be14bc35b851aad7f14ac4e556bda4ba4f02307c7550c1d5356293934aa6c3149c9b088a8a96f1984920545fa96e230a95ac7970ec51afe8ef927e8c1f183c35f88ad256a2354a6a460f8c1e517ab5dcfd50342437a943c66b250d5ae68c2917f0966406ab5bc52f269557ae33595eaad6b13b427584a707fd5ace11382daacd715bc21b966aad631d6c33a9286a8ff01fca3f56af8a464d3ab56d4d3119141ce9618ed8852f41cc14b530785e60e4498356aba86e3f4ab54c42507c55a9e0af9636a60f0ebc98354c78e0e531ab52c66d0b515a8e21383e2ad43011c0228594ad3f1c74274569d81be3ca2b29c5b327f149f6251927ca1b701ac01a50d98942594a7a3cf4721b6110486c569b9d3a4f729f4c56f27d15a268f39689096d5a6633583b8ad2f175c2705695829a4a92b49d22f26b5414617686ed20a15a4620d8860ad1f1c6437c82f31e0e4c4ab46c5d927f15a2e37687530942596a828c4a120a1451e37b9146a6270bcc98954018e265002b44c5b3079a476aa8fd51f1dc55a1e2098860ad0b1c5c2d45683827e12e2b40c525139559fe21988a4acfb198c45250518e264142888c727095a4442b3dc05700b216c2b1ec6512c79511e3839446acf31c7429d93de9db314b44e544879db2121ab3bd637032e47622cec6510b761c0c2ce567581ea0442b39c03b007e12ea44ac5bb0e061ca242bc70f0ade10dc29283ed10ae2252b2dc56f2cb556c623f95b0ac671bc431c963324c959c625184ba8cf70f4c378856d086a18e442f882f114a499433d8442acdf1994ae5566d8ade196c452566b8cb6499a8f3c6e723cd59a628f96678c220daab0ec6e72c39598632a9660accb0f4c88856638cee11c28f3c70523cd598623f867eacbf52f433f565d9016147c30688acac1b16acb0685b0acb71c3c4565659a5624a42b18d33d2c6209141e094baa73707cc9cd56578b6613820eac2f503a941362518657047e1d6431c9637209a1acc35d964cacab19b438d85aaaca713dc25c565184722292b26c75910d621c445692b50c1e0dbaa69c6e729a5578e21383dc90730fb441c8a44a983050443050fba88a5302826c4352bc53ee687d8fb9036641320eac24503a958c62b9864d267a58c4b265611ac22059ab27c045008209dab25c1f30b550f161e2964aac9b4cf4270964b88520f72b24c03102cd591e0848166a7b71bec9ed564584ee05c418f5643810201ec16d564181ca02baaf1d2352c6d43760b8827ea12f434484b81a9207941ce92e87e4a083191c4524fd384660b6a7dad04903663ed27d5cfab208206cc86e43c3878610f27c1cfd31f0641ca7e9c19d03323f4a803d00721aa40fc0d98fa8a00f578c83681a11f013dce84c90d5035240fa7a6cffb200e06cc7b94f3d9e9a3cb40d98f3ca6af0e3c9ab52898caa4a22b1fc52d23b13dfe0d08f7ea64f07dc993543780fa50dab1ec5bb0d0158ee125837ca81f0ebca0755918ade1c440fb9590ac6f128cb1b563990be20bc46d5637886a147ab1ac6350b864444b19d4bd0d0158c61e18630ac5f08cc1b0562d8de218d42e184a307a610d42bf887f0a3d58ae32b8680ac531764b13c7170b5558961e183dcac47019c4218486ac431bdc2ec93452c3f0f042c9561d8e0a13dc395561b82aa04721fcc05907f200d243ac875113d45ce0a7812ca2d308d4172506ba2e641ac2649168ac33128c28f4d5d81da0b92688cd6d1a2214946ae56178566483415d561589b2584e90b84f2a64f1c0c32885bb0b3a4c9c394459f8cb60fb441c859eac2300b4255560f86c20c92994c6e72651215e42b84d0a28f16548a381e8a65f4ac42cf4a07940e1294293932f11a5583621185faac17192c352560983ee0cdc14a96078fce1feaa60c6c129814d561229354ac0b16cc3404095a606031404a837eac07064c7ea5601a9ce04bc0a48322abff14a4849538d85da057c25288e727194b9e29d92e6abfb182c92055fb8c7a1bac2c05381886a4e049ad55f9a88a0c820eac1e103a957de1799314a55f1d8495692aeabeb192caf9c24704f15146a2884e6abe3528498a81eaabdf1e3438a8782a56707dc95995ed8b6e2712af5c2430c9618c28eac52f02be1dc43b7860b0c121ad48ea55e988460ff2982c43526095346a688680910718d42da88832bd14d069a09240a5c7126497154b18e2207dc95995e8916752c495688b2abd316d44e254c585d60e14a624d2d8b8634b2af3c3470e0e1ca2309c6630c2552b62f694aca78f1d749e355c18c6e5702a4fc13f293d20e62968838a61b1c1498653b38eaa4eca783c75d1e0d3c7e02c8f1e814f1044053481d881a20729b5c6ed26d5525e09b9496a8bf1814a2f53af8e264eba437c52f10dd49f6378927c9c3b185c70e4e7b8cae39eaaf2c66d2bc953ce32994f287ab106c1ea55c7827e571aae2c4252b894b6602a92d884d304fc1345409882a5022aa2c2112a8944963259124a91b1034a4654a38276528aa4ec217293952a610d94a8a763148c9d853a98a5e4ea298bc703262d0f6e11883daab9b11a4960556984625732924c42d249155361179568a8630844a1851118c6a4442a94c6172a9952560a99494948b196c52254cf8c92533aa34c41f28d102de06480b6a85f08b4a1752f38e12) (ReplayFast.packedGroup 6 0x2cba434c3a510d155862b996ecaa9b1d5cb3552878eba4a1a9eec6f127b95176385945ca82b1bc4a0a52658de249929fac64127e9530e0e7954c88f30d0423c52598eba4962992c6e52649511e01e9560a3ab16dc8ea9316a87714ec8f252af868e2cba2ffc4a327821d842ff8601115a21ac8e252118e365a923f2c7e505313c6e29d871d1e113c4632292ae9e131e0490887849d87020cb2b4e4da8de587a256ce4d0942128c2568c5e9cab1e3c6464e4d8dce5c14761943b0e0e1d641769397095a393446492d70ebe30b431985ff18625a2458d4e4d8dce5c14761943b0e0e1d641769397095a2124429887b115a59cc25b872b0e4e17fc20a834b069216cca2396fd1c9a3c6c2ac85551caa56847884e4d8aae156c2af8f092b423932a23cc61164213849578a769d871b9c383875905da5c149cb96f3095a13dcb94856f1d861e3c6308c63299e15149a74ec38dce5c141768707095a5bcc27b97290bfe1d7c465888f0c0a15bc3ac93970eb61c846328c6118c619b438d92af14ee530c1ad8b21068e0e1ca23839926e2151c76154c3872a530ab94c759115a232496b8c2cae3f1e3c63257058dce1c1ca5f8c74adfb014402684ceadeb01dc022804300ea0d8418f56978bae1642b2bc07b093958c6328867e895b5bcc9f784acabdb4d6ca7295ec895b58c424f96f32d2e31c437387070a7631d4b7e88cb119220bc958887b095a31bc32885bb0b361c9c1f284f52d3d12b6b7996970e0e0bb4b828c6d0c6e1b9c9b883992dea29e4256943b0e4e595c59144ad893e13d425694e1188256c46175631ade65a5c638871d0eb61b9c38382ed0eb214ec63a93970c6e31b4b7e88cb1192223c45693a10c0a31bc336937107325bd4a238a7907060e1c59194c3a986090cb1853ef8f1e4fbab7ec75f25ae18dc61a543b8e0e0d1c1c3943b0e555bce1b7969718ed5a6e25194bead2f128c3738707297d541e221847d0ad152fe1ce950693ab0bb44ea54b99902170c64753ef8a765332944c63925114dce16883b28c1f0b4415a436f873e1c1c9f792410bfa5bf4273860f05da0dbc37396f326e65c7c1c3970714f22aec6388b230486192c1688c2f04f252fc96b81d72d3631b21b7c36f2de65c7c53a51d5a97247521b7c39f27de49c4273836f0dc61b943748c8d190e31fcb4b8b2c86df0e7c38382ed18b630ac1b78c50ae4f0b44ae553efade61b8c4698797073e1c1c17693ef06de5c1c61553efa5ae30ba8e7d1cf24ba4fbab79cc750e0e316c37396f29257192c335892aae4b19a423a57238ca619fab90c25f29b159fe32f9040a79719a49e554c389c2530ca5f53efa7de148228bc6432cfd0dbe32193c925ae512c28b88c3237a47841b7571f87124dcab8bc7590cc208fc45255e78dd2579a3ebc8650fad537637294dc8d7f5c5c29586beae3b048c6a6571ba8a6590421d8476a3ab1b9431f8580a3a34ea428e486990d247448ea57158a6a3532307c60f0706316c9b9c7072e2904569b98114ae2b1b8c919460f87061b9cb8a839f0e0e0bb430784a318e95c662988c5eae2f197c2958772ae2b1c1c919545d8cbe14c43b9534181b61e82919c2ed073e51743b0923326815c4e12182b4ae23186c31186a0abfb1c7c33885aa84e309ac138863086df57f41b745ad8cca16b2b87c56f28ee2712b66d2b1138915c61d596cc85df15c41778880a9bf091ca6f570d816a14dc7eb5405868e5012b85d29d25f314a497c8850ae13091c16d511190f61b9c2b69110a68351749a057078946512a919c8c30c16478491957018b7607dc73d5111a22222b2b78d22d26b521e6af6887925fd4a7638384f70a524a72b2ec0232e01541e176875702be5bc4b2e9506adf3041409856e18c961a82403c80706cd4abe1c492aea8bf1994b70460d8a521832a25d44b0bfe1814a2f875ead9b5be429a88532d995c1631b87530dce1d7c9cb88cb1192217c43d9110ac9719b438d964aad131becb4450d98dce4362b81c6370ebd5c06036811c8c270e9c2b78612adff08cc90d53978ada4e5c9ad484f89ee213ab7ec3a9296d5a2627b86e72d11474e8ed83c123a55bee130940cadf314d49d75347886619fc9a38454a61b10dc98653c19192230c456928327814cbe9978854a85308eca1456e18c925b82b7bc6532b81184e0fb8612aa0f541c1b751118dce170c88856f5847a0e2497a92ad06cd41062199040a5ff1b9c97f56f38a5e1832473c22b041522ee0fb859c8c1b0e7417687590946057cb7885210c22183447388baa8971d4c45588ad11a62324a2556f1873a0bb40af964caddf1c0494956ed8aea5bae2f88f26ad13220442288b52d115ba61d69240adcf1984297925aadcb22b4b71c86b0a315b862eb86a0adbf198c2199266acfb10dcb3e56dd89465b02b6dc62504f95b6632491daadaf232442484b8a897512c3af5343a7f24d0ca7056d58c9609f2b69d2c313950c6e10f831aada31c1427b84a110a621ec265934723cd4bd61c492f4a61b0fb498653e3a3c24f8ab67c3a111655b3646a8898ad971c7436f52af847a4abab64c04500860c9a25ec34107a61b9c410884927ba49940eb8725063e043c25e54bb87f61c7c33794baa5f74bec3b756c787025b163688788ad871e5c96b47cf8cca1f3ab28c71f278d577e417885f0ada18fcb2888daa4b7)))) (q (q (q (ReplayFast.packedGroup 6 0x5c5caef484184b2217c18d92650b661be441d864b1501174eb1f885f06365054932821d07a620bc31e875304b219e42b686f92e5e5cf4b06882f114a110c2238659083203542e988410915583621a8c72a7db19841d693ed114a49c4291853508623214b068c66ae2f0e3cb8b8be8ae5f20bc219972f2cfd5cf6308972eae7708ec1ae5693ad2658fa466d1c50f322332b3ec23f2cf95ce69b68c36abe3470ca73812f2a020204af8831eae6f1b8437c831b04b258fc360878f251e47e42918c7327de5cdc67992cf19455cde31e96d318b15cd697b89caac9b5934290460d8e261832b99c4a307a612eab68c7d31005584e36386c12c2613a2997d32f09a1171e31a83d30b8e4cb2b49c8d30f2e4d6c18d56898e1a2e0aa6ac70b29a959663298770ac7f1be464848398e1e20e212cc6f904b232423ebd2bf2c7d096612c87d6a49b03b424e47d78df2316233dc5292535096637c825918e5171e92695b084b31be4645831b2d261be412c91d9186d096618d86f926b60bf43708529186e232442488cb105e217c251863d0ea60f4c33d941524ca503425d84b7038e171c2e282590282076c3eb8500ac63057c91755dd8b6a58c2a74c8cb26b55396251863d29d90c6e37c86fb063631f29a1c70d2d6d0c6e18d86fb18a50b3616687ed10260e3280fc6e10d8e4d0a18dd733063533b638096b6996f0574917431b8df61b04aee8cb706364f7ca72431ba03e1b84aee831b196e4d3c37d878f18f618dc636875f11864a0c46488530cda1b1c3608b7d1db24a7462194e918c1330e21182310bf532deaee853b0a461b0418d866d203e1bec65b8d472da223249968cc2996f577429e853b0a460c6c336901f0df61b8425185eb19da53b43218cb68bd71b8436085eb2da21804b44560da7f21a5c9a953d18cde53a29c7d46f03ca5832917d637245e4cb2994c62527b14c363488630852f0a5c76c4c798a5a3b6405a886d106e4f4218dc31b18f21bec98688c3237a1db45be530d8df6407c9968c3098f3577418d901f0df61b843638c790e06197498686670ce631ec62185bb2652318429d938f2d3e13d4a23538f8c6e0f949c7859aa61b1c0c37086c70d8231b4986878f2e6a31ec27a84f70c6e16ec630875f0a7613a4b2c88caa61b1e0494785230a76310c9868c60ae6b1e3ca238c7a9a7b4c7c996431b8df62af4b9a97330df60c6ca0d8d3c8637407c37d86c10cea1e0c3c78c79063631eab9ad7330df65cd4a72d4e517c55cd61d78c80ae671bec63687012d6e407aaeec6fb190155662568be4a9cb12b45be54478e0618dc2dd94ea8b3b18dc2ce938fa9ca1d7a95fd2bf271d1dae32f852b0ed522a629395dd115141f621b9558a03f1bec63f4d3d979a12b46114d319a5e34f42db8d349a5b34b4698494b98ae314c2e18c58863718dc370875f29ca1c0c32885bb0b360f942ce86fb0b2e1be433c85f10c6e15bc3a986e10d8e1b043af924b11962324461885f111e21ec33f87290e4e036c20584f509f60c6c1978333065a41f44408547095e13a4a80901e8637084c02786fb05fa511cafd894b06355cb637b972ca8bb46f4a2e57318bca1a9ab97c259088d5cb633387150b195cae8ec887f28295ca63398470ae0b194c29a870b0ed54b0e23892b788421002355c6430d6a1aac96192948b1b19242f2957b1cde163434f92b70e8d02b632580acac8f0264b2356fd81d20b92b38c09302cd594e29b921caaff10b4abf56519fea066484955598cbe281aa83c525259d4f763c88e6ea7831dc474088d2a6fb477c44c429b844e074414d8204a5fb11dc21c958a88b720dc22d4eb784223ada93fc12f02521c640835227a2a6404c259914c822b050407a8114a1b313d42599506897b07dc6444133992a31dc099852d18ba12f459782e918761b8c3a9870709464f0496b44bd987604cc21986e32cd62fb425e90d904964c4c0ae852d26fa147286cc2f3072210cc32186e30ea62b1c0e18a85244e15b42b786b91902322437d937d137226d493f851f0a4a0574b288c6a897b30ec37188cb25ad070e1dc940282673134371966b17da1c1c61d92d711962324461885f2562212443d92830266323c25e839105e6070c1a08c5d2cca320437d92fd26f62a1408790d918d6594c5638c77049658dc0ae93128387323c37181c2a55f14a496744bd8dc61c1c95781c38e521cac44a85b31912070cb3841338dc630ec96b88c910f631343a9966b17da1c1cb7e85b302664abc597872b05d2070c63593f919124fa463b84a318b904ce37192d7119221ec465885f0c86313425e83410e56106c0998c6b038713dc62e4133989a1b8c96b88c910f6190c465885f097a0d049ee85b30cf220bc4db89b30e424fe46448c77262e170421a8c810c92476caac83cd06c256f4223813301aa070a9eec5b30df6320462e85b72e0912f61c885b310f6212462e93dd0df632042db84bd2e0b3224b0e9671a7f231aa9eecc5d05e60e44190832303ae043c9ee8c810c92476c1e6967118ed5bf63718c3b25ae232443d966b17da579c59786e318764b5c461928318760e4463b82f318ba58dc0ae837aaca71b8c32b88bb057e3224b29924aade71294292927eaa9b553446156edabf63a749ad56a585a209ea44bc8972a795a26464875eacd70dbc2568c5cacaf10d4452561f870e) (ReplayFast.packedGroup 6 0x132c52783f085df096418d82ef05e2170c64642f184b2119400b831b0dc213dc3828727117a217c9328c3885df19dc3c7867705820964232801709ee128418d86c123f2148c99d928f194a0bbc17842c184b2119400b84f706360cac2cb82c118e90d26b7884ce865731bc63a831b0c7a1b8412c80170e0a119427b85b729d50b06b9b82c085e317ac66a42ef8cb65692160c5eb1989071e874820a802f005c23282590bf6005c241867727de119412c831b0f8e5994ba0831b04b2119400b84830cee4fbc3e3966516e5005e33b848327de071c23282590636005c9ad88c9118621ec94182c117021c1caf68c83203e311c76c8c708583005c370831b04b2119431e935b1196217c1e881c705fa170c32b966520e6492cafd82c105de17ac61942ef807a1674a2384fb0f6d09062e185b71905005e33b848327de071c232825906360bf43708c8d135e2e144d586350b86195c3838c750eae128c40696350d0253441e788a3113e0d2441091110fc60bbc2c082f1065a0cac14a8e7b0482005a406cc8d05063c94afb815d08ca096418d962d1871120e62f8c6906361b0433b880d08ca1b843c791f90a465394241480d98d2119412c831b18ca599461647e99fa241bc0cc90d68f8f1f1c5c046fb8df62f7a0e3c1c70fd22ae49f786768fd319dc0e393ef16f21b0412c867708ca1fa493684ad17bd071e3f481c708ca19dc12c86c1101a2bc45d9926d095a305a406c67708ca096418d92e70a762c049a78afd0b6e5cbc56947e9838e119433b82590f1e5c7c5c08ac12cf21f1e2568be68df712b45bc425584aa2eda0e3c4650cee09640e38ac50bf659e463445fb97d612b45c24255895a306a0e3c1c706360964232966508ca19dc12c831b16e61bec2568c5f2cf22f820e3c2590636170c31a84650ada0bf437084a326b6232c464885f111e16040e382550b86212443d872f0ca21674027968284ab19dc241846504b209542568b7515462de42fd8b7e890714ec29e8c3e84ab19dc360825527be2f7c5f285fb17b5095636386c1157e2ad49e88ab8838f223c3a98655086e492c33f88a504aa086424191fd038d1ede0278eb68df72ae455993ef2cca2b0228fc7590a3d15fe3c787b687a30f442e4857e8df312940af852088cb11945ee8c5102be0c6c62d86f90a5a4e0461546f998a21fa43e38c3d0cee1b04947878f0a7a316c12c831b0df61be437086c7189e2adc62b894b0bf63154381865126b6511c46584f525624a44b4f47c78636316c31e87530cee15b43f4880d047e313c9f78c570cae1f1c615480d88ca2f723f4c52918b609649698c2a837306e429047c7886a2294a744777a55a233a28fc52d02be10dcb3e880d10da4f9c35e852088cb096433b84650fd22ddc383851f260e2adc32b87770636170c3e38c5b07221bec37c86e10d824d6c83995ed2496232453a8c55057a21ecafb938f0e520d04b2247e98cee119436093d90c4a151c3c4451f8f8e315a232c6770d920e4498386c1251e02543e38c5b10e21fa4afb815d02c630ac628831b086a4e049ad85231192230c43d92830a3e1ad42528c4f0d8219dc3c0864f269e096418d86e10d8e584c1f28d3509ea13b4094807b037e119269ad4dd29ae34d23f4c2dd18ae30f453a82bf0fd121c633b9307156d1f1e1c88677260e1bec36486c127de1e3c94795f1012a2adc6278b77187a048cb7441b990e21f1c0dc574bad9a21b2ba4c38915095d1e21183fea7cb192c9f241c7843209540e381daad0718f4340867f01b657ec10c857f07a200f4b9796228e5f13ecb41872eae5f5cbc932467784b219dc099c133170d5ace07082a32d655d162568b728bd730ac2f5825916e65d062568bd88bd717ac61c56e9816a3e4a839c5c30cae0afc92545eb8cee30ec18d8c2b185e17ac9b8852326b6230c94196e927c117ae6178c2b063618f437083af0bd65d048398c28ae831b1c360853f27a117ae6178c2b0cda096461685290bd55bc61f29210add305749eb46cb8b6e1b2a9f6c3a32de119de9f68259063614bc33b97412dd231d233bd3ed0a5e19dc63a5741a7da14bc55d467784b24fb429797430cee14dc29a85230e025d0432c8c5f188217ec637574387562deaba0d24111a61e5c9968c2eae7f13dcb9b56e98e025ba2b9bc3d3265a21349b554d78b6e535ab32d6652e5f3a7499656f187522d8a3b6d1bd0ed95ba6b7886612dd119de9f6852f18a117ee33b86fb0df21b1c360967b29c20fec9fc85050a1216c4b09822b003655bc2fd92e3017211cab8bc52f0a6a3452b52c3e52d2719a4238426784ce034c132563f843657ea57bc1f715ed583642f9264a7db5a4c9f6963f11a64974b0691d918715a4eb068c74ac7f58349f98b84ac1b0c6cb7893ed04b21c049a593f316f5407e29c901e858b49149f942c3858a0b0caaf55df87320eb4a0d8ab6a7db316c12c870106361b8431e93c924670eac5bb4a11942207fa12cd7370df2096464948418a5a5cd22e9c3892465096637c8c5904b2232c37c963f265a30da12cc6f9186e5a4cb1f825906361be42e9884110be50540eb83d3105e18f43a9856d18922a0432f84330c96145c22395df0472027cb528ac29083217c18d92650b6658fc31e875304b215b437c866909262104540864b2b960b4456195df0c224fb2aefc6610ada)) (q (ReplayFast.packedGroup 6 0x183c4878a4982a62572487ca4906b1183e30f86290aea014c307890e9493185c314953f0c3e021c16c95cb2de209e2054c3151492054c9568359008615e42b981eb015226e404340a99dae39ac08c8e6901525632524c3151e323bd44aed6811bed243e4ae8a4903ee243a5a3cb47140a0bf418b83151a763bd46fb8f270f261d043908f19082605042598503822e38442814d3bab4a323a5a3cc8f2b4a55c418a8ed71dea39ac69d86290c2e1e4c3a08f19168e0624ba0558dae7636825a3ced70db61b14193942d1bee12cc5a355719a76323c18a817903161e4c39087412b4a3bd478c8e372a4a37da6aec2331ab95266a4c8ddca8673c9c77b857d1cd94a8ea878e529a770c542b98f271dee55c473641338266324a25ec4bd158d0c562b98575046e50cc39f8d3b20a6168c98c960d254610b41ac83152b1a0c5c0c486290c2e09fc1728f131dee368c756844115195d6615a83b8862b34ec829960d046e168c951943306b20c5439f87432eb158b6b168ea4acfb37e4a928e38ac1f549471255ed8c521b6cb3e4d3ba8661cfc3a18d3b2a4e57b4366861f0c4e1b642ba805500a60164524847509de27bc9558a22abdb50cc39f85750af208dc1048e912bda583cac6c57328661cfc3a185772b1a5d6686d8c5cac1f34eca1985ed046e486c16a8ac6abdb15d425ec4bd170d34eea1985ed0e7e1d0c2ba8579046e082430f85730c2e15dc3528dad09360f7caf6960f2ec2486cbb1975b1a7607dcbac4d3b8ae615dca1985ed0e7e187c1ef82370c2e1a9424d85750af208243a18dad2bda583cbb0921b21b634eabadc5730aee50cc2f6873f0c3e0f7c11b86170d4a126c2ba857904121d0c6d695ed2c1e5d8490d975aaec73a1c73e96811bc15d862ba805512ba2924487950b03ee288c7438e03098e39fab07d4330e7e187c11b86170d4a18a474a960f136a4b8ab07d4330e7e187c36c86170d4a36b4af686cd0d8a380428685452c1d5d7e30f86290c2e0b5415a80e30d49549e2b98575085a549a98dc14d2ade4c6abaecbed07362e1abadd0db15d95d6686d8baca86715d411b857328655d5e2179752aeab08dc9f35753846a2042ba8c5730af2554aba7ce671b121104731574d84ba39aaba3d61f17d95d066d0827f2e77098454254fb9b223b2c2208ed087c315cc2bb83e0a1b753ec6fc4ebd9b0e38fc12e8e3a9cd315e42bb807321b537f66fa8ebd060639a26d7cdfd1b5e066470f48219042232488055b9965e26d430f86270db6185cb0f838b17da56e45425737844e4272b8fc21b043e3972451c43711455bc602286290c2e09f40f280e7010d5b2672e857d1d3527262b98579008a08b44e481eaad3f15d42bb84dd08015a1672d857d1cf95a0eadb8380ad0312cc62e4d439a7616dc6a1567dab6e0dfaa87d50f1c75599e314861704f60b4416b909c96bf15cc2ba8b5eac8b00f410d8db6a76b10bc9da4b5f96b216d45af563585d60e1c184562d9bc612cc74d561583b22a12756ce6d1d5a09746d156139cda3b141818df8ac1f0ae4791560d8ae615d4b03c07f00fa17d2af8c575191157b62ba85772e8d57a60b7837eab4b15cc2ba95a5190157462b98c80ab4b16d464455a38cfa3ab2ab8c57d19015566adc83b684db15cc2bc826d2aa708b40f54857894a215aaa5ce532a9638faa5cc5731e4e52e464948979c8e365471680d1027a225aaa6d4b501564942a74c749085e4a02a72c4490185538e0819552a9af137423854c18d9a15cc2ba86c50be208ac3a49447885e17d29f3c42d10214f5630e86250d414ede00b96c927a94e6e29d8784a72f10d421b8c28a71f03a47e952cd88564b329c0cabb057e29e29a6c6152ba126064c089ad245e25d2983c4292b454ab618a8358a523190c37185bb29c64b5a927c5ed0bde021a925cfed08a6469291cc6e3288d47f68d891a9089e3fd28f7c3ed17c94726336871b2cf5117e334861b08be1a7a8ddc421085611c2888c5db2d0941ce322973a9ebf08f4322954d276d3d5e022957093cb3d5c7af8229040913ce02a805909e5278e4f289e30069407e174834729a539ee0f392809c9b1b44b0a42c18dee17641604d358986131c8494c1793022614043473b80b21cea14cc33f2c0e0a625d9c6f5283d2c06b3391ee852b197414a4afd873e4142128c0bd26460942578c1931fad2b4e93892551171293eb0688d69297107c20047738e1614d43b944cf8e1e133a476c7090ee522f6251934c914b0afc94448a38a5a147244ec0d5298121c62b6863d2376233a408c5750ae617da3b6c76d118520369968e9d28291f9e46587e390be4fd235ac39f29e519de31b87608c1716c42d583c72bd10a561cd89d503ee23b414a45fd846207aa2f5c017064e0c8c117937e89f741d40cc8fd4899f196c91c44cb894a149c38591c88973023c01a44838d7a1ad41d18811249d119635e86af0c1617f440343f1802e01140218324879f005ca5a811928b2477218dc01700ee011402180752c1d0bc62d88cc30b550bbeaac8b7e85831c6c33692111c9a16aa12cc6570c6e1d7c46587e7057e22749cd924a802f0bf4370831b04b2005c2328705094213dc160875705de18f49ad939711962324461885f1092214c43d928307a212dc25c872b0e4e0f3c07b813f0b6e0bc2195c78f23f10bc6b4084a10a52) (ReplayFast.packedGroup 6 0x3bda000ceef042a013c1a787ff10061f640fc8001038a4a84731953908160114116920b1dd91e9e19993751c19172617f8deb02fa3b2a1f4c1811d950d460c18d94830f0fa41998215009e0d341a887dd1cc654dc0e2830305fe07e46f58ecb0fb21f7c3f585c901a2061c6ca45c98e4215cc2ba87a7080e1f9c77a85bf0b922f123f3c5730aea17c4ba9867905963a6a1f4c333042a013c36686db0da615d436287ff10061f043ec87e703fe00040088125097e06740cc81911de6370471695d31dde0364950840707d11f761998215009e15cc2bc834d06a20bf45b081ef29fe3a6c1298ef501ae0b1c3f787dd0fce07fc00085bf06512d6677b89b7846a1a642fa49b3827a04421f4c3e9115b3c7c776489184c250c23f3c215066607e2307c5750af20a0c149820d1cf9160e63681d914f1145653d85b50b7249aa25ec0cb01ae36e2232c99127ea238a1b3c6cd0d8a53043a343458b6e16d464542638fce06440c98daa815302a41cc8263158e0d145c386290db626d41ce968317d90d1630f8629062b014c02b82ba84c72e1c1d380a981522e1a07dc6990a2902a609984bd158e183c07d89b906ce22444da857519121c442b98c81192a1bac31e8753136e26e439c826d057a0e0c05486cd0db615ac36288cf1196232442f87e1111e1194647869d0d320b4416982d50e96238454289b30b722d641928b2f062a56dc1748e271cbe160c7338ddf04c622b41a280f5096203543d24b5982aa522ca3d873b2d0a37641999298936702a436d85730d8a3b047358e8d062a0ccc192947b1c3511962ba8c892b4a55321b3c57519121c442b98c81192a1bac31e87530c1e0af407d83830ad62fb417688cf11962324461888f115a47842328367047a2a141688c8f2b4a1a02448c9b30c2e01a439c975f0d9a1b1405487470e921b6436d86d3295a38040aa95b71122063478a49b3815215cc2ba892f0be252e2497c6cd0ae615d436294e90e8d1ce62ba8579044e0822307c739125e2d6430783b4925f24bc307c60f01f60e44597492f8b6602a4307873901f612f436685730d8a2cbc49889b3190204cc67b874b125e309a67bc5b301521b342b986c5190204ccb64948b0e95309ea45817d2a1d26ce05486db0d8a24c4192492f81ae08842d980a90d9a15cc2ba86c51912320409989b3136e569449885b90e964c04a4581431bb11f9e6ff81a51b61183e64a87e70c1e34ea3f3c0fb070615cc49783930fcd183e613860f01521b3430f86170d8a1d1c35094b8984f24bc07d83930b660e0c2b987e799022a143f388ce96bf010c2bc8577012603f401a4b598c3e18a415983431dd124c630f86290aea24c2497c2fd01f60e5c39c861f0c5215d44978931a3ee4b12497c6290c2e4b2a403c23d100d24b6283812e8e7312f45634515ac1a45a21a1c5750af20476115820881f712f4af8811d01f63b2218acb2f2c2a320207dc0a91d620c5407d83430a2a57b21a1c0a906863ac418a892f2bd90d0e36d8eb10aea1b14190832323ee33da07dc0a90db61b141a18e0b01f651ec19140fb81f62cba1a1c0fb01523ac436d85730aea15e4362804d066604e473a8209041a0abc8fa91f7041e08ac6de8e9906423b5c066892d16b22d7c2dc930081f702a475883150aea15e41a180fb1cea082410682af23ea47dc0408dbd1d3239846f293211c16069471487391b22097404494d881f702a4758834705fa15cc2bc83331c1603ec0948081029207b4a9d40fb85fa02a475886cd0ae615e436280fb020654ec71494ff03da3b5c04285991d9a5a7c3a58d6d02be309a18ac05500ae0c5208ec0a90ae64ab4ab8802300da3694498811d1bc955c695695b9192955363288680a55b02a436d86c518ba15cc640832103ae32544068c3aa533380c70d85991c1d3c8636d83f10d8a553267bd47b062912f61418575097a15d42bc8283041a0ee473c43159c160ccc73a40a9862a02a467b86cd0d8a522c94c87451a87020c042836099ef292418a8d4311c202a436686d90ae6522c94c84e301060214203842506c21e4469d8e8d1cd63c647808f0f009e00f4956957109d23c84261844d19ed55c62a98e53028a5682956c61f0c4e151c2384f05810602141ac4e119c223bea734c40f081a3c62708cf0f0b323a12487c90f1e4d350e0eb80a9079a574464a863d0dd6569c9ad441b882a106c7784d339cc6556c73e4b4782b61d041b04a498aea15e4a814a0b87fe3bb24aecd951b3a12cc6c040a9968e02a4307c791026502a630780a9168e0c54366861f0c2e1b1435087452c5e054c86d85730aea350c699460f968e0c5430f86170c1e155434f460f82b6187c30b87410c1d243e74885991e0902a65a383150c3e185c79380a90e82056c307d62f0ac21a8a054c3151dea3c6430780a90106243c956895c921f183c054808306b20c5478c8ef5168e243c505831712b9282e18a85750af2082474686290c2e09e416884bc921f0c5476b860f0152020c36d85730af207ac7359205150a09840c48da08c1f0c543148617045e08cc7358eab0c1e3b5c13c825b1509183e18a8ef51e32062c4ae40a9862a3bd478c8413007e2d1c2ba857904123a3402780a904a6183c4878a4906b24ab417e83131bee39ac0a084b31d6e282c063808694930c54524490f8aea15e410483151d1a))) (q (q (ReplayFast.packedGroup 6 0x37c07180eb0f3d037e2b985750c1e3bba006ce7d016e383409a8151009e00ec0068e9b01a61e8420387ed0ae615d41408ef3035206747168e4702da3b2c12f82c90cf23bdc98c85672a71003605b8e0d001a061c6e0400d816e3834006834f1dbd003673e80b71c1a04d40a8804f0fb600ec19a81f9038a069c0da8e631c5a3bcc022800d2ba603ec3d040b78f6605340ff8edf0512037c74d80b702f636543f58dc1054e02f4014812882f71ecc14480df1d361de42038079016e08cc0a683592c5e015473e804f0fb6043c01d86db0ae615e4a178e63240a0714108888d03f6493c77a85991dda108420f8ef11dde05040bd87a08fd71ecc14480df1d361de4203814d2c5e39f4027803b019204bc2858ef102821faa3bcc0b704664c6a05bc5750aee01fc07080ed01ca37047778d95016e11242278a0a81bf053473e804f0076187c31485750aee0af41098779056a04bc09480290fde230403f80b901be038c1ff8e471dde3bb409e951691830534314861f057a1de415a812f025200a43f78e7d04260a2402787ed007615cc2ba892d1c8e04f43d0840719ee29a4460492d829a18a430f82bd0ef20ad40948029017e04bc3f78e7d0426013c01d86cd0a7224b477892690282119c3d084171ddd24b629c861f0c4e158ca6b47ef8d9a031c06d80d7017e3bbc723846908ce158c93447798ef2031c06980cd1b2a50d46e047799cfa084c144814d009e1fb401d87790fde29a43d08141125a3bc2534c2bd029a01542b98575080e33dc77a823726321cfc0438679008a010475682c88fdf07fc76f8e7d009e00ec2b985750fde1e842038cf71183559c77a47ef8c520504778955d07624c4c1ad4779829a01f41b08e7d03fe3b7c0a6803b0c3e1de477a8cf702fa05047788741025e0ee426d91e48ef31cfc77b4289829a39f4027803b0ae615d414182891d36084c1458dc1025200a405e807f018e037c0718e471dde04f43d0860f882e54e477887432acd0a2614181ff1dbe0a2430787791ded183e119943d1cfa00ec366861f0aea1e04add88c11a762d1c1718ef51de2031c0a0817c85130a0c1dc41ff829a39f41cc81ff0506183c1448dc11d3603843f780a904660a0c1cc8fd306b24d5c9f647ef846658bc44382e283ff39f43f681ff1d36084c3f78eef01b63bdc16588038ae615d433c867d1dea1cfc2f847ef9dee39f40ff8e9b0426013c01d8575222a3bd467b88030f42035c3f74803827a1fbe2b38e4683ff0e640a6861f046607fc05495ef06c107fe0ff8ef68fd705443d041ff84660e640a68e7d009e1f6c01d8575118234ec77a8359168e085c77881410f42031c0bd8eef0d3a35743f593571dda16640ff839f17c91fae20f956f025105ee36d85730af21b1406c80d51c8e3654a17817a883703543d041518426085c74d81511de90a06140841b0f3f37040cc8e468503106c72380d703221e8471695d31dde555c14045c9897e15d42bb84c509923bc495b8eec883715342a88ef11dde105c9a0434f8c3e189c36d86170466061c6e0805301c250ac15380bd264648a400c8e2d03523bcc29e9558830f06640d98e471de6154c77b417d809e085c3d041518ae615d477b873f2a8500362bc8573045e07ac30f8575080e003477a88c12a4e4c6496e8eef1eae0a02006c41b2a6a103c076873b1dd900060008283001a0ccc19787a71c1a3b7c00d802302960ec409783b92bda0e4c9f782dc801b1fac77b800d02a23bd41a086cd0d8a0d3c0be85650e9505f673183410db615cc2ba86c5179e2f240c3834505ae29a40ec8b0b02fa0c821a7c00d1cc6071407480010506085416d82530b920d3cb6881da830f398c1a086db0d8a37ac1928303161505460748001050608d477b869905c500360008283042a013c2b98579045a50bc5b08d9505fa0d3c401800d1ded03ee06a8eee801b00e407482e30d321a74777953901aa4a82000cef70002050c0a38e470aca3bc2000cdb91dea1fbc07d85730aea3764706800d018e061c723815116fa2dfc2db85b500021a745c0400d8fde35b410a804f0ae615e46ef9751285e094c6ca80390f421e7c76787d903f200340504ddf809e398ca9b81c526213766a3d80fa8fdf1fbc07d4db981f615cc2ba9543046a1f7434c873d0bea168cb068ef1085a051c00087ef866651ec70640019dde0d0436d85730af21b143f782fd0002036406a8e471b2a50bc0c083209adb15cc2ba84071dee26dc77a95390ac2106a3ffc4671de606cc6e040fb86821b342b985750d8a2d643ff83331c1a03ec2038cf71a763bd4ba992810e921a6cb4f8eef0503102c77640fb9dee0a04723834116b21ffc1978edf1bd6398c18186db0d8a0c9409f9521042a013c2b9857515362c9459382a71b82032c9508eb71006094c1a980fb0b6e3bd269dc5730aea101c67b89b71de933de203841b081e309eb4f8eec85030d045ac87ff1bd6398c181813f042a1e9c07887eb05012d6636d86c504da0c8c5b047ff9bd604fc10a8e63038a0c0c0fc87d90ffe0d323f7c21516c2398c0e281f90fb21ffc3f78e470b922d646f5813f06992d665b087ef02fe391a3f7ceef01b2050c73181c52a6e085402785730aea07e43ec879f080e2d64a9c45c985fa2d8473183030b911fae3ee8ef50e4a3bc42b28ef68fbb1c842b985752a86) (ReplayFast.packedGroup 6 0x4c4c973893081f7023c71680f5001a3ad407b82fd021e1b6c3628325027e044470487c916b23a6c06b81bc81ef023c71680f5001a3ad406f813f007615dc07b81110f761fc407d8e4703f23a6c06b81970322064c7798e0d1b8211a4a3495cd01c602fc7768283005201441658129242e4a8433c85a31cd107e6006810f16b2023c71680f51d6a04fc07b81110f7a20143dd87d301be15d41a987dd0e723bdc77a8d330d3a170ca8d40fb8ace3bda07cc08b01a6028207bc08f1c5a003475a80df027e043c01d86cd0db21b6c36985730aea15e42bb86c506060c047318ecb008a2d640f694ff1b4a07bc91082751d36021477a82531cfa3654069804f28b61eb4194948119ee3bb4a888f14811f023c0b78e46811f023c06880cb1b2a370402080532ba6538c779819d1c19037e2b98575041e088c10f8ef51d361a6c21685f4811f003475a813f037a003475a8d7d0ad61f2c3e687f1011e398c07b82fd01bd03de0068eb5021e2d6474d821f027e00ec2b985750af215dca7f81ef244207b477a82531cfa0214a4082c71dda0a2c1ff84671b81037e0068eb5021e15ac6be808f1cc62d6474d821f0f9620043e48e09027e00ec088811706a60d3400280f301f203dc38386e70652383445584f919ee02c645b8726811f1f2c40087c923f6382409f803b04360c0cae3811106a60d34002801101f203dc38386e70652076c0ef88810c8221dc1e8400d801a3bda00ac63f10610036006808f1c8e04f40588015007615d488a8ef51d36088406b80df0c5215cc30b857502ee05e46ca827d01f6145453e418188920fba0bdc1791d9505d604480a082a309ec1cb408f82de02c2006c0b1001a38242b9857902a23654020808f285e05d47318ecb060a05ac723813d022203c4079925100aa38320a8c015001a3b3c0fc817b1b8202240a880a082f707e40c0801501620034704805302f6024c0fd8e47027a044407880f324a238340ffc075025107eea9386cd0db61b140ab85630ace480c3a292a483f3060400a80ed0162003470486cd0db2017c06880c90222391c6e080f101e6055cae980931c1a02fc096856308ce13a20c3c2a72645060617e8a051cc60c147658179016105461298150816306040588e47001a38b407a80151c1204440a085631de106060588e4705fa28147318305030a3b2a058ce2d0162365400a800d1d9e54f412980fb1d36054611980ed05ca1a7477b40b19c5a054405840df809e037a0a8c1511d3606041f480f5001a382408882fd060a2814731418182ae00540738041001a47ec0a081351de23834215921325b239f41178e6303023b2c12d954482a3005402080f5001a382411981510222050409a8ef11c1a10ac96c41518af215cca178e63060a0fa2058ce471c5a02c40c98dc081bf292473e40b19c8e38b400a93a7032e3bca00ac03b149239f402780b701be3a6c10980151c8e04f40c3828305163704aa08151002a292473e80df1d36084c02780b10076365407d889682a3037c74d8a491cfa00ec02780b704260054723813d1dde02c40c3828b1b820a0c0a88329107a4c0c224848a830f3bbc0a880b1260105464018ef6802b037c74d800d016e3b3c1a880fb28b6005207dc5730af2094c12e94591cc5037e00691fb149239f405b8ecf01be37040a88d950112061c72380a104a65d4407d8e62830f037c6e0819f1dbe0d3c0c98e0d263a38b20a8c0df1b8205440ba8e2d0302064c72341518af215cca178e63001a3824765830502ee060c7168e4701ea26ca06fc00d016e3824029817b1cc60544723813d01be0104046925101e2063476583050221037e01d8a491cfa00348fd80b702f6398c10880b1009e0544723813d1b2a037c765818704a605e444b41879cc60844070823305b650ac17282831dbe377c19a8e0d029a58bc44383ab015105ee0298233001a3b3c2b98579008a28140f5942f05fa094c6ca946d28b604d471694e31c19054600691fb149239f473181831b2a03ee0c28ecb01bf0984aa240b79dde035406c8d950306391a058c40701bd0036524800c802b05bc716400d821e00ec73e804f016e383409a815101f61e840068eef01aa061c6ca400d801a0a0c73e80b71c1a04d40a8803b009e03ec3d080c70c2e00540bd8d9501a603440648e9b1c8e3704119815700a658bc17180870d3a01a200ac283018e2094215841f085a3bc47768ef5098e166405883f529ca3702006ce7d016e383409a81510076013c07d87a1021e00346ca8187002a3bba0c3c6db0ae615e406d80d91d36391c119942f0302055c9024015801a365405b80fb1c1a39f43ed882502f610ac20f842d1de23bb477a84c7293a166400a83f282f7010473e80b71c1a04d40a8803b009e1f0c07d87a1021e1b3436c86db0da615d4362817b1de2542c78f8eed28f20cd476f834f1d36035c0668e471b82014c046816b2a8d05ee73e80b71c1a04d40a8803b009e1f0c07d87a102f617242a58ef282f703cc09a8125066a3b7c1a78e9b01ae158c72340fb9c1a15d42bb840701be03ec0bd8ef5081e3bb41ff84630ffd05ee11b874327cd03ee20386cd0db61b4c2ba86c502f63bc2006ce7d016e383409a8151009e00ec36686db0da615d436280fb001a020c0ad81571de2391c06887a101be05ee206950b115903ee03f80c70f42)) (q (ReplayFast.packedGroup 6 0x3622046c0d100c2361403080d1069e032c6bf9533011a06546c9408d854e57340cb8d9e80c30d3c06c80c700c20a8c04681771c6212ec0ca8ee080c30d3c39c80cb074603e42318dc300020d3c0fd8dd10af215cca178db30afa018c03086cd0aea1b146da8599029207f46b885d10e8a222c34e91fb1aba094caea41fd846615e42b9942f0db61b143908dd50d3a2234a2241499b96374436685730aea1b143a58dbb0e4a35c207cc0cb0746118c6e18001069e07ec6e885790ae650bc6d9857d0082031c2ba842b01f236ac39c8db50b3228d49648dbb06662f1207cc42b01f2000406583a308c6370c1df834f03f637442bc8573285e36cc2be804100c6031c366857500aa053c96480871b76089c6da85991a0a052424e854b065620a46e680a90a620fca0a4c1c500c601843ef87d510e607f4aad83470ba103e61d184630c3e189c23d854b00820e8c2bc834f0ae650bc0658db308c612f402a84491b8600040fd8dd10afa018c06386db0d8a372c07c85151b6a089c52480871b76052423c8da68a2b00041df857d281220948fd881b2ab60f6417e84b3239a369a07cc041074615e41a78573285e032c6d98463097a03e42248dc3000207ec6e8857d0c521b6c2ba84910a2a29244468db51b7a0dfca048599104a2f948fd955b070a575228ac0cb0746372c000834f03f637442bc8573285e36cc2be86db0d8a36ec23c8514897b11240658dc3091e032c6d58001069e07ec6e8857d0ae615d425e8dcb2a16131c6a885990e7236d225ec0cb1b5600042be834f00c2031c2b985750e7236d4a048599105228d43ef92c928c636ea231c6cd0db2001425c8463097a155427644bd81960d3c1d1800103f637442bc8573285e36cc2be841f09725a7c6e58dd1000212f425985158312369a25ec5730aea124c2ad8d2f1d7e34b2233c46709710e8e0bb808d069e0e8c90644b98aea15dc68143a3811a0d3c0fd846909720e8c0cb8e36874715e41a78573285e0234224846908ce12e4063819701f60004366861f0c521b6c2ba8e231c4238bca0481c5097616644148789070238ac5f287df01520e8ca4e44bb854e02f225cc34f018e12e471a41fb885a07ea25cc195017a0a9c772434f81ae036436c86db097a0d3c7508053011a010492884b9023e05dc0c4810c8973381c07c93a71c4a065c753448b81a251aca099582887f102c95043f5881e4a821f7ce092ae50fa62b985791ce250bc470418781c2061a1f0ca4905950f4607a87a486a71b342b985750d8a346468b950d1a3a16d43a287911a350d462b985750b8616ec51a434f81ae03446c6434d828a04dc70a42cb80a2013c73f42c982863aea163c20f213a2382151c0d92a9d0a2678c95551e0109d62ba8b5104ea0d142e18b5a850315cc2ba89b684eb15d45ae8b5083ff187c2b986170aea17c4ba986a483f715cc2ba869b250100061f0800083f3128425d41db9e4e568c789417d8666251a0bdc5531e2503de07b8f0d089e3bfa087c9e7021e130c2628e0e821f3bf42648e1481f30154081817c81ef11442298efa8023331c0af8bfa800300046f5947b002103c636686d901bf015402c84ee802338340008deb02fe004472340b780a64ee2047cbe518320fb46024011800237ac0c881991c5a3704006c05316bd00162ba857712950006000800d1d6a043c10f821b1d362d647314001811e003475a813f0002383407980111b2a037c08880b70009037e0068eb50ae615e417e83030602398c765827503dd00460008e0d01e601340478eef001a3ad409f810f007635f430f85730c2e15e406a800502220bf418183011cc62d6491094ff03de3a6c73e8ef52a721a8c12983330cfa21f45e387f317aa10fc146828510e10016079804d1dde003475a813f007615d42bb87b50f761f0495084072a72102c7768401097e049419983431cf900060478eef001a3ad409f803b00aa037c07b87bb000200146e0804b0f4247ec07c8e63060609a40888e2d01e200440ed817d1b2a09840bd417d8af215dc02084b881f3023c777800101be003475a813f000a370407b87bb021e1b6c36280f905fa0c8c08880f502f238b207cc00d021e2d6474d804b1d6a04fc01d85730af24884a7f81ef1cfa3bd4129920e800b023c777800101ee1eec06f8055001a3ad409f803b0ae615e40fc8e9b000a398c02294e31c5a03d408882fd06024884a7f81ef1d9639f477a825304ea05f46ca8ecf01f1001607b87bb03f23a6c0478eef0002037c02a800d1d6a04fc01d830304d2044471680050022538c3d0804123f6365412e81da83f301540068eb5027e043c5ac8e63060609a40888e2d01e207fca714001801a3ad409f80c701b6033c06a80d91d3637046ca8e470002023473e82a3017903de04780b701ed03ee11382a3213903de01d808f1dde037c0068eb5027e4a840278e7d001a3ad42b980f72442398c181891481ef043c36d85750d8a47dc19240df880e105c2058c271de1023e0068eb5027e043c01d86db0aea1b1406f808f1c5a03d407b82fd064a04445ac87bb0f7a3a6c3f8880501f6370402580cd2542101c1a9872123ee39f40d2828b1c1a1f9c67b8ef481f7038c0478e2d01ea003475a80f705fa043c36d86c5064a2d6406f86290aea527c8fb8e7d0666383407d8e470f4e509401480bd0ace) (q (ReplayFast.packedGroup 6 0xc0480544c9808601148868305202d0d7e1af89ac86170c2c273447b8dd61de223cc66522210d7e1af847a88c71924231435f86be24d2233c1fd11c5118e02280472d2d0e7e00d88f886bf0d7c38686ed003623e44c6891307520e7a1f8c3932c9d0e7e174970686df005c4e8435f86be005c38686ed0036010c02288f912be0ea4a5b91dd11a60e0c95a435f85da0e7c38686ed2e0e263219dc2e90ba10c6e376864325ee4762185d22d2e050b0e32983ab2b8107f61e9830a8037006c0fe82c308c626fc23d8479126a267c4af89ad0d6a48b499689748587006c0fe847b08f2238c49a831b135a0b0c38685d286371bb44d641fd88f6006c23c807500e60114023807700f2244c37a831b067626442ea86f70b2616542ec89ad133e0b9430a861d133207f41cc8466867726b447181d90ada11ec23c838b119e232c46488c310be1fd48e589350dea1d5438682e9110212c4187431b9226006c19d8991063625d219dc045008e132218dc9bf133e26b42b6847b0dea11e43aa85c7265a5cbc4bd88c90b6616d44cc93f9126a261c38693f08617440474e91ca858737ec4af42438e2e176c3a2401b88f6006c4d6824308f22694161830b126608f497a88cb1276217c2b687552e7e5cbc97f967f128a16cc4a893f9127d0c2e161801b048626b418d891103b2203449d42c388f226941b787a7135a269423c8701003615b43aa8243122600de880838b068e0ba4b56401b848611e44d689a50dc61c043aa8075008e01dc3de88c910f6006c1af803713f62534491834707160c2c395403780361ef446191bd119221ec3fc87b308f226b44d286e3008a011c01b85930b221b0436386150c920b0c48987bd119221ec23c89ad134a1b8c380833b0f3e1caa19dc9ad04860e2c03b807500360d7c3de88c908f2269437187010eaa011c49a830b8fea0d1c17494d3061612cc75942c38e02250c4ff891b140616ac1a382e92dde07cc3958523067613d408f84c509da27c201bc7bd119221ec4d689a50dc611e438085b30e521e7c489801b8f7a232443d88cb111e26b4121864508f226943718701008a011c03b807905fa005c18d87c3291e164c32485b30bf21ca4393834109ea0fc436886dd006e259c4b6896309ee194c33f896908fe006c4b24037828e00dc1b7894311be255427c865305861a023e1c9fb129a12b44b547bd935a090c32289a50dc61ef23d9c9ad048619144d286e326ba26b41218645134a1b8c3d987bd8ec20e0cb7a89ad0486440448947b388f226b44d282430e021d5446487bd0f6626423dec8c910f6232c9588479135a269493886e30e021ca445c832f12691ece2b78045008e16cc2dd85910b26192400b8955140624a41c5901e8cef19242c8424391c626fc4cf824308f226b44d286e30082011402386530c6e1ecc13d953f057a0e0c33b88cb111e1a042d985c30b2226423d9c47b135a269432689912cca25d23d3c31b12bd1e7e1a389348ef3149c9d6463f886a281a18dc2f30635006e03a801b07f64cd2307c6490b2917462b692e08b93097c884456b8c864c122a9c1ad034a412a29fcfb703523df228ac5430aae1e0225ad09b2842410a23cc479136a11ec3c68765096a1bb4973898d126a257c3068986896b006c00c878d0eca059c03a81290086011c973895912de2874516815f0c1a048c81784b51ff113be358886a89931bdc9b7447988f2269225ec3ed246111e623c847b12be12b449a447988f211ee03c807500ee01cc60b4479935a26d423d81792832092c33a83af2d8e0e04364839308f111ee4da83af04960df40ae847a88f31e3c23c44878c7a191447844798dda148c23c853d12f65b4c4c6447b9302263223cc045008e18cc2ca8a9888cf47cc1594463871e37b21d1c645100d0d4e37892de869f090c17242a39a7a479a0fec63724e5060602b80530c5e188c15d417b8a6a14dc4ed41498a5e14dc4ee40f9ab3e113c24340cda952519413440b7958e02361d28aac80c714fca70405f8e225c3a006c00d2332113c8ca400d88a611448c9400580c2001400681831bfd00360028189000a05dc002806100be00041e686d90db615cc2bc810d001a018c6ee8db101e6033c0668e4b1c7e50bc0fd87391c764a8c71e818d1c8a0c1408894652ab5018e0c18004801b01042bc8577016d001603180050aaa03540308e4b0aca3c4a002c06301aa018436686d9000a13bc2768539097205ec725400580c200142ae855b1cad0016002806301920354030861f0c4e392c7098dc90a923c3423880c703524bbc718400580c6032406a80010aea15dc002958b080a384c6e48f0b1e1e11b478684c5035238c40068df109660d4a031c0611b0e018c6cc808d1b36033c07c8d7e811b158c04640f980c6366407c80611b0e05242b28da2829300041e68d9f1b061b3436c85750aee367427684c52b1636840d48d85001a25741a940f980c215246c3408d800a107ca8540639b06023407c80611b0e15642648001077e017c03180c7079a25746ce84fd035206cc42d8d851afe208c0c092ee81f301846c385491b3d0236030817f1b0d018606880cb00c254cc6bf808d1b0603e40c88d8481f3574c0ce8d9e811b0344030834f2a6607ec6d080cb1afe03ec6c584671b32166407c805329c6023207cc0010ae615d40228a330afa) (ReplayFast.packedGroup 6 0x20360069212900f00349054035801a00d2043c00d010d201633087c290073d9c12e91129003199cb4c47ff813610f23f9c75b2d951b5e00686d705f60be412393ca8b270a0c96085928417082c9c4822b0e991bce2b686f305d222aa36ac6d90d9e1b543639200840f19d433682068fe34a2c0d8819f209d17fe3a985fe8fdf196c42b443f80a210fa3f6c75711791fae1d393cc882b1054a3747e785e64eda3f0c3951e411f7e3a990728fbb1b7472647b7807a1eda3edc6ed10811f3e301973c879f00bc1e747c38e1622a23dec6ed2da51ece37697348f5b1bb4b4d40c188fe0302046c3ad0119182e311860a8907198424147ab8de25cca3d3c65b10711e7e29493908b3b1b8c2ce4779802e480a004c13500111dde07a8cd8808f10ec02344bb81c212ea3b6c2112b351bf638e939a8d6b005c9bd4699802e4d9a346c01729690c8600b8320864f005c1934323802e0c8a340c0170df919de3ac938c8c8f005c99246418e224aca2e8c0172c0116ae38f93d08a2f1d4c28b4593875a5c322c6c6490f9d044637494c681471c04a28401d96a60002007c6392b61002607981108007110400487ad0146000c007801c887f036421f429388820a4a272c4e521ca43f40db8fba89cb13948c7819f1fe913960d181a11fb1136e3b692d689630034314968289031c7cb3d40b3886612040598458890f4214227908a88df067c0cd8f8e88cf016402990f31f6e113c8774457a3b221fc9324415801a19ac8fb87170bb624aca7e91b9002e16321f8c1c501990f66237846b0c610c9600b832487a3136c9c5439f829a04a409784e5020d0e6e0008d9308823b821c2c5df1b2d0dbe006957e86bf0efc20483d8861f104401f80d902861e82183c45d29ed0b7e37186ed1a4d0a5637186ef11890a4e068958284cf104420c919684cb1954447883708fe4d1a0ecc87b0ff21c1c1a395e7066e16ccb2540c18866195422a409d870a08f417581d90de6190446588c91186217c3f087f523c2472c13282672c6a0c3c1b68415043e04fc1e84079829a49fc00b835880ef229ca1e801724fd01d60a080d92a09011e12680bb013901160068087259208d43a340438ce258a4a7e9620808319242f2858e803f1bb497b9618803b00fc22084112655006e30a862504fd003600f800d003623e44af8043003a01d403b8360803b010400f835f0036007403b8205008e01e44da88f9126a1c54176839b008a0d04a5889992caa19b439f93fc808b011c00d88f9001a010e49a89ad0082010c022831f07061ddc4ea4079803e0d7c00d89b5133e0ec44434047803e257a020c01f12be00340238041267a2642020c00d008a011c020948f1321010602088e280d35b0c45b4041808226b41c48069135a0e241cf89ad001a005c4c889a50c921b8c4cf87610cae0afc2d588ca80e714f41fe4069801a007c00b8045008e26442c986490bb20a544cf4041935a003402280470c66523c243401f86de0036006897480333fdc8c8829322810036233897b073e0fc4034800d08fe267a006c07300d2006c03b800d05be01e4233849d003203044898041060e19dc12e801f1e610c1e323823b00e601a400d8077001a0b7c331843300f2119c24e8913008601147519011220e3a7c183830506ba410445088cb0d061d8452543f1801a01a4479845711e9007e00d8043008200740228f3b1ea23d64181828b13c900362e8891300d212c452586ef0d020fc41cc80b5001a14ec50b950714510036039807900d2119c24e85d10032006c0608041003e011c9b883ff001a1104799844d1e5d0fc625880691496190c48988b312da01cc00d806900ee0b8c1f8468180d2244c039807908ce127400c801b018201d402180770cee02d47ba830306b23f3233bc06900e601e4233849d0032006c0608045016a3ef2258c9ad08af18e448987530dde1d7c23f86390cc610cc039807900d2119c24e85d10032006c060801d00ee232c4618837111e1a0c33f85b30962115c6e383e52dbe484414282071f8512c623f86390036007403b828705165b7c1028e8288cf0d7c4da801b11f2119c25882bf057a244c0208045135a238c31b82772d9e0e4c4af44c98c6e0e6c45944b180d2267a233c069133e11944d689130036269447c86370dde006c00e80770cae081449a83470e0e4c9ca6889990b665952232c7150f1a4a3a231c52925a50dce0fb8fc685ff07dc8a0406992260d7c4da807700ea01a41b1801b00e6007403c89ad0ea61bbc47c89a508ce16cc17f899108c6305c1038999126a1c0c021804705d20d1cb8781f7224e12c480642ff934a119c2d9857b0d02257c17f86990d1a1194020804506e50bfe23385b305fe24d4467931f2bcd119e33b89910d6a006c00e80770992119c4cc44c9803623e400e80770b2e081c26446b5803623e400e80770e36081c4cc84c9926a0d1c26446818c7a006c47c88b300360e8447c4677808a011c33b4467840a1d42034c9ad06be26d402385d5132225d43c580690c9601d4039807700f2119c60b446591c6208423244c983ee1eaa17fc2ff0991174e8a48f5d04c2442a14ac01b11f2238c15f801b11f226644af8935047e0a522e8c35f1369133e0fb84ce801b00347ee8fdf089a3f6a2d5c88f008a011cb5085930c6658122c8c01723b90bfe021804505fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x363474c8eab131a3972133c40b04cd16f62e285cd0b7a35c225ac9ff0969372601781669b8f087c10990ca821b04344104dc18b8654726ddcf9b033240ba6dcc1a11ef53666339843988ee11cc21c84009b2700fc06c8d9893e301346c944b5896a27c47ca81b1204d36d6814819720c536ce0c8819b033a42e26d8d06d032e40aa5e7c13d179d36ae2bc86de9b3700b42004d99882236da6cbc3c707f93656027887c9b270144027905a9b0742a4869819120c91fc63f88fd921ca066483f42bb96a20aea4f5cfa513d640ea6bfc0d501923fb26bec03b2a5d35b684f8fb3034a411a6aed035033642da6a8c13f027a04d481f41759ed205d47f64d3d9a6e02840448fe08b93014c2e440afaada02ba4ffc9f113fe067c0cd8f7a9a7734ec8d9840f234934ee20c840b235534ce1168233063d34be69780d101b23d62697cf4501aa433a68ecd1d1a5e03540678f2c9a5f3d2c0648fb29a3b034406c80cb1e61346668c8d1d033206447d14d1da072064c7c94d19a14a3eec0d2904e99ef434c7e5819920c933660cc819d1f91309eab68166982f3fb40cc908c97ab2af47b8819d1eed2f3e0a181371ff92f260f5832481cf10940734bc79f4e40f40d990d08cef1c4c33b4bc5837e07040434abf9896321c3d38c7494fb29e453b8a7d0f4e29ca534cabb15722afc3d38ab481cf039c5344bb1857e2b0a5b8d0e52176064c7ec4b65a0de42bc0d28fd096bf430487a819121190936126900f05692d762fc91c9010d2d6e61c96ed1861107602c841d010d2d4e0cc903296a3074c8fb8326968f1c7c8fb4b1980963e22588d0fd209e06cc7dd4b0da12a06647fb4b0b834206648484abd834206647ff4a99933a16ec4d44a69aada570a1fac05107e9292e157946e946737d40cb8dda861f38241874a2d8dee476a514c33312a52876208959484df09bcb204221943a28a41108213225128a650e911d042e450a50ec2150446087c88f4a17a256084c8a2438d86020e32505d48506bd281e0a19644844f089c10248c58e162312501c3ad07562a921a5c34b067204ec39549ffa05a426c0cc8f9893f70e9c55649f193e206ac0ca81a71ef927c625a819303223e122a9c53f0aa606440cb8f8e8a7f27c42a9853e93e33e5481381b3214527ae0d990cc902b3cfc2278f2a802727ac259800b002620524f3c213043e41521e2c3c50dbd200e7b58441233d1e568fe8451089a3fa2001c4110005174e2e987951005259611f8964853307dc29983ed053127960fb812320b127560fb859c93a3129498596f2937f14f43c348a78e261fee25294be88b71e2c453436f87624aea075c15701d60dba19fc4a50a52146a021c52f0086128c74093eb11a6230c3b89283280d010e29784a326be1da41cc83ab074a0eb4b5b94d527d61c2446588c310be4a0c92989cb02ba010c0468ac3156a2ae455f93d7238e4fe454d8a570b6617649fa8abc80872d8c5c18b7516f22dfc9b291c727f2010c5828a610b664fd45be4299816a198c19f82990ff6184422d400d80a600324dbc1cd03d126d6313861f08e926ce01d9530935b1624adf9474854b072c15284290b1246e4ab58270935719c4b1445538326154a104c4a10e264eaa0e9c1d3041126967b0844122dd267e17582ed1619266638687090e162ec24c8d0b3216a11047a145c981c2021a24ac4951e76036479b449581aa0344802405f85d2017a0e7c1cf03dd123e24a848f010d096e7b285c904b609847ad45c98b923d4a4c6c2610afa29ea4c5d0a9218219f486343158c3a185418a43378e1a0cda4c3c5b311bd260681b81991f4125ee5b282e9162125d658b82e916d525ce5b882e916310ab615684610c6125be8879159060640624b6c2f503d525ae3f6886a92d311fc3eb459b80f60d62260c705110a21ec9f4859b09821c9a4b3c3470e0e1caa4b2c65724cd258e8dc85d723ed257e84684411e812566118823706492556b3d8a428baf175cb6c4951862607a2122c2452b512536119822f04ed252e01c80d3254122861bf94a10db60bec45049458c121814b724815ab0a110440a49438ae61bdc36f493f88ae4d2493e493b844658fa49ac22d06410da635e836891db19644764933828e557a498c43529de4b5a3a8c235044e1d420f3c38f2bee091c17993db0c9a079c86e492d857e58aa494c7572cad248e2f2869e922b26ac48a898a92371c6428393dc922b25cc425897e9227446c88b85992209230638a8748909b1bb4460884d2e052446117835891f30fb429991a8892f192c3c88497115220ea47aca4524aa4702462c535024649dc46248f38e221eb207fc0ff2c3523c617493a291c71794ab148df86821d32462c53523d5220e37888829183128cb3946bf894a1c2c35f484b8dda128cb39884b105e00e401f8643281922f65ec8387163501de117814d00ed22e6aa283050fa61eec00448b784260ccc180949e88ab1c3c1f6865b0a4a10dc252922b08a9003600692cc915f0034adb48ad801a57b2454c00d249d1cee006873a914f0034b9648a1801a4f2a44bc00d2d1d0fe600683f8911b003497142f7801a0bda445c00d23d121fe00693c690e7003477c4871801a496242dc00d1e0d215e0068e1c9083003478a483d801a3baa41cc00d24ad20c60068e18905300344574825801a49d2410c00d24a1) (ReplayFast.packedGroup 6 0x11492387870ce6383470387b10a2635c48dd843b017a0a9c0b985591c5909ce13990a5209e06a487e42cf81c64c8a139cd930322065c849422d96aa333a022c5570a8603a42ac81732a0209cc02285430aae03a40aa8559269e19e470387b102e6540471640458a86155c33c80e9045a0b3c0b88044859f155c2a1822d01d219e4975861f0eb6062c312861525da0b7413f82cf0e6a5252167d2eb25da51fc16e861f0e2a1d6c0c581730c4a4d3c18c80ff1cf61d1a116c55501d2150c2ab92eb0c3e1d6c38a817f02e654043128e2d0e6e03fc9898f0881d34e2c24485570a864d3c33c822d01d212240bb82cf0aae150c139c2ef1b6903960d0819d1f25011697680e505ba09cc0224489859e03a424485550aae150c9a7867902ee381c71644fb8a5a14a461f44898a86155c92380e928c20b3c1e2c1771a310e363ca924b23f9011638a92ed25d6011431283198d920dfc78442cf830603a2156cb0b1f7108b63c385551ae20a9c16e947f28220b3a074c22d01d2155c2a1934f09ea19e46fd91ed1e121bfc15642ef9c8e4b94914422d8aaa08b2156c2ad1c3648e417742ad98b22e0c6488c730f5a2fa2133c2ad1e5108b69c580e90aae150c9a786791c0e155c2ac822d063203a42a1934f1c02383413392b7005a02f48f68d991c59099eac78e1d1b7604f4713803924761b3436086730f0e16f49a7875b08e2186c70a8f2923b60abc133431981d2155c2a1934f0cf2381c2ab8559045a03a470692ef1c5908b69c585570a864d3c07486791c0e155c2ac8b0c82a3034c06a915081d31c540a880170a86155c975861f0eb608b41e28f090c4a0bcc1bf81090b221a641aa87430c2a0c6407493c3006612aa074c3c50e86150c2ab92eb0c2a1d6c38a861f02a20c6400b822d1e121894179837f25da491c04a859103ae0e349a784210cf209f4a3f924d01d2305c9758615145a4bb4923934f0f2a122427d8dc70882257c0ce8f6c89f73d3c22090ea891332745c48ac9192e220c64f43198e86109c9a896a30632163a1e2c5430aae054411686b506e10e363ad957686e31c54784422d8aae05442a192ed07220ec49dd42079cc644e20a8c5430aae1c5478485430aae4bac31283710cf24bb416e861502a24d3c923842127761224a08817904fe08b41038715078a094c0c3855501d234741b28889179e401c27d81bd0f92204c7c1838d17a913ee68e8b1921ce3eac79e8f4d060226cc10a89ea878b515c6e240e981d20b8c16e816d29050dc61e285b306e2150c2ab815109124bac3128615269e491c976817904fa4c0c53e8a69057e2f1c66c8f7f20c50f161b885430aae0544244924725da4c0c2aa8b0c86e305bc0a8c5430aae4bb49dd855902a2063c33c82dd07260ec20a8c5570a86491c0a887370ab24bb42aa898b1c3a38b40cb819302563fd20a8c5430aae491c9dd855902a24e2c7238db482a315642aa855702a21d0c72e41518ab215542ab8543031e4bac30f86250c2a4eec38a875b0e8e4e2c0a88b5f0aae150c9a7891525d61854923842125da19e41b88d6d1cd10dc6312861504f608c410389f113ce13ea0a8c3c528ae0dc40a84e69818634626e2cdc52d4536d629f85531b2740e40ce90c49adb03bcb0380c50056451a4f3cbcf1ada279c85790bd043e364a022c5110a1e011227dcdb5212d138e27d90de88eb138cab58474833741940cd914a9b1b1df46c64b0d9c3a2c3467b867d182d034663a927d18fd032e06580d11e69398e19990889b8f3f840cc908085330e9c14c4daf83a208122ffc6ed0bfd35b68758f4f21a642946e38a1c84c7098c6d74b539ada398c0c98b529cc73e7c0c88f8a9cbb4e2c7164045808a01bc171477f8efe18c2726cfed218206948464e47854e48a2717c0e5008938b670e898b03222d7c6c1867d2129389671290a5209e069c8724e279eba3dbc33e8f689c4b389485d819b207138960ca93369b77404c812867d204134be6548c97194e1e9c6554a5394a636ec0c981911f0d305e60b90f493cf34bc0c889e71e8228748404e2181c2011270ed0ff21a522de07988b69c272c3c58f8b05095a2caa585cb0b1c263e424b6c32312da0c7a70dc5fb18b5043636d86d902190bde17b832285df0bbc62a4e199bca546258cc04d1631385621396249c2706747f94e01810a3802707c07100da144a706c07f00f6144a703c42f0bf2380604085129bf751fca088512840f072c1034db59b6a06740c890a69be308d42e449b5a44626d20a1c143244937b630b862904fd37ae8fb947c9bbf185c314827c9aa3186c9c948ab8c2a5b6a058c6e9115602c2665c5c30b76332a5e7cbcf1aa1108621084029b2f1d6cb2a92111b2e48626e8c6350dca536ca6e4bb197622a02613d56f184d27ee1ce89fa9b932c141c58a60866b419c8ac83352245370655a82bf14e5301e8798fb308a643b222acbe51836301c22a8c209b5700ac6e44d2f807600fc01c8f3884cf08844f882671b6d017602e94711b5516f66978dd084cf16f413391a30812466a58cc051163135466a88ffb0272400a669cdc119a631f2167c0e10b920b3c05e80c3005a025c6edc4012e51376633c85750be2552a697c0d71a5d374669780db01a63d2a6e5c43d1b3300b4b244d8d86ea1b7a6b8c473084236624ffd2a31d7a29ea4c6c00104ee)) (q (ReplayFast.packedGroup 6 0x16dc4ce4eada8663ab453d4c7b8c3e185c63d86a09b7301c4037881098f75d543524a178cce3c023bfd4a3290a5232235c46b0cd211a4ada86a4841b1a1c98641d18c3a0744106419f98f6285a0cacdb9033e06547d143778eba0ddc3bf41ed915609dc6a8923d03d92d7e5af8f071f52069481f4f07832606447c04f018d4e524c352473b8e7613b277fc319250d25ae2b6896a87eb085c1fa4bd38e0e2f4a77ecef702653bbe7778b1a93770ea455b433599222cb41a38b84865f0cbc19a9071066644b213ad5612c2609d2106c20d04090e1630e89ba866319a49a686a4841b0e14106432f866a0cc419790569df74cccb37820c9df313b477a86dd10fd3bde380968897a71c0c5e9496fa2f225bca8c4bb19762322a77ac6c10d8e13b2603cc3d18563174628926318b50ffe01683fe9317262c6034ef397b63124b358b7490c32184b4884132335295e52b8a849de32fa41a38b629ddf30dc1a38b7287ef105c1fb4b17962e3122776c4170a01166e03e859a9d6f3adc43544bd8e1e12f24b5c96b13953bae62683ed19113ba664181f71581259e374896692474e0463848c78c92248a355c8c70d564a4a2c0c6350b010cee389833b2dc53b8625284a3189d3b7e58f8c59068e2dda678cc4108fe30ba52bca610752295a15fc2bf156d14c6298852b0a4e33c2298ccfd0a623522765cec90a56149c61f4ec9ae32310275ec8490f5539560ae94a08c7739545c28c8719222a0c56285bb0c7524a62b7865d12513aee5918b7b068e31ca5dac70b176924c60ae89309d6f1c4c19d4eb58dc65c0a5dac70d17691bee62786fb18cd352e5d78d15095a352a558cb7b18a212b463944cf8e1e0fb429296f313a221b427b92b11562133c5b64eb3886e10d45f74dd18b863742751c473084636d212acd5b04aa347a445c0171d45178ea08888a840308042f196269d57329c2568b8c9d4f5d1461547278dc61c9a751c8bf0e912ed63808bb49d431bb43718c0c9d3f1c2c3878c88802b0f4c335864b05a224ac35285b308fa005274ece1b19213a6ea2e88c29d071c04a5b4e7f8dee1d12058c2eb016121d643a963c878f0f1c3ff41d985d207621b4c3692cd118ee45d88750c75130644a832d098139f643a867e9cf71e1c5f24e758da21d22735d1df11d939a621b92352de51fb646a88d32d7a1fb2731d18520ea13148c342658c7209924c3c9872b21233e46792c70ec1397625094769c5b092cb84462b8cd60b44b0546218c4218ac2384e27806655d26dac61b0c461a7a22fc45f2e4936166c28db521c5371e6dd909b036a409a669cdc71c6931ee10a821f2241032606580c91f75042e08596108483334c63d82411915388611781e89c3b1b6cba8832684a358ec1284d5d9aba428487081a720910bde35a8d9905ed1d2e36286cd0e95385605b8e149c2f17a42f38086839b0734aa94695884a5892345c4610d2a1a2cada4d859b6a361270acfd72172069483d4e07a31a423c0d390c29bf70e945ec4dc78322385a6e2d593005a5662578cdc5032a2bc26e2d0b9033e3e826dacdb51b6640dc0d1902c9b7706a40d790429b7342947dd81ab21c936d60ca819120f5357683c8d5c9b5f2af47bb49eb9fae41ec0cc90e292eb27ac4ba46478b86191a6c9c6ef0585362617493b29b0b428c0d3904a9ae326643b74b418dda1bac3778b408fc719143f14d6d845236ba6b0c6e327fd344630e82b499ff1c04a5987288dcb1b943944cf994ea33ce53d83d314e122fe1ab88be99b322a43a24ccf8cc218fa665cb23071629e2662cfb70362412a64fc61b0c461a9264ecc8b17020d1c5944a5f8606097452f4c9b8c3e185c0ff869e983b199cb054bd582b64a925e7d089212a16648304bc7a35246dc2cc913e96bf40ac7cb8199213110ae217842b0d4d2d560008d9f1ca237d471a8f0d163311042454b1796ea0d1c58e4b118dd21b9c5a24b0d98ae31ec1e98c34801b26b400686a49617014c1314771919a3a0430488d30ee12b26029805908e529f616982d5010d29be16b82d9010d28b664d83d319f127c666283d31ac122fe1aa80868ec7497c3b188c3250646f445f49eb85da0bac58449e797ea29bc60e81fd162d1ece31e87b2936b233c91688ec8fc718f453d409d919602743f143f19b1e36146c08d8907e2362a14fcea9053d26b60298e2085570aac914499f854259524c5c451089a3ec2154c637252d0a7614e82a90c6126060d68fac92e725cc4c081a703563e4a4c0cfa3036240e24b9cfd920fe069485d4951904a598a496c92d1f3a0664818492d832606447c4453f8aa614fc4c0819d1b7124568dc83952441039658880e52ca11b5e36d86d68007035400145938892164a07cc40b01f1238e7c18faa8fdf1d5c3f742efa7120bba2a9c15d0aa5220e4cf89728c7718ec496441580ae10522cfc70f0b3d0f3e1c883ce90e326d439a4813846226b20eec21103b91ec63c888e28f2b08bc4a844b18db612c21bac37510e11cbe373872e822b00ec08a40f981aa03e23c3c651252102de05b808d2eb91cd6313861f08ed163e84290910b32417a2c0d65f0b0108b6665822c89133444244852b0a4e33ca244ccff0a62352a21dc5770aea189c30f92c28633185430e82b285df51bc10682f5064103a661885b51865011633c85570a864d3c07481552a02) (ReplayFast.packedGroup 6 0x1b6c2b986170af205cc1bf818904fa17f419094551cc23a646c8825d19f10c3e0238555061d10ee07c83e0861f0c3c0ed86cd0c3e185c35280470a0e150c28a843b1bfe02a2187c2cb008e000436d85730e860c8c1878e188597062c023855505950d367658e5085970d3402386cd0d8a0b2c2ab874689173ae474b867d1d810b2e1a680470e7a0c3c0bc82ca861f187c2b986170aea2d6411886a5288d09a602580011cae3c4c7368df91c723b1410d830f04d10b2e16580470e7a10bc36686c50a220d9e2a189ad06cd0e6e36d8325000215cca8c8ecb1bf90d9e72b8f2303423752165c34d008e1cf430f86170d4a08641a68367008e15d42bb8507256e0b2c0c6839a87c318a430b827b00020f342b98eac869b011c2aa834c8737000401f8e571e2637e471c8da3027a28721a6c0470e861d0430f86170d3e01740ad8001079a1b342b985750aee1b14283850f0a86145495b843b01523c8c29881db149226b4487838d28663412025c04b01f60b2a08ace4f1bba387c796891d02290c4e72582e39e5a000a02ec001079a1b3436c86d30ae61b14117831300b90b260008df51e2e38d46cf84b3091503a60748e3482770004a2d8d371c6103e600083cd0c2e15e411793c2811b018472580db1c7d011e04680470d8a1b3407c408d827605cc046413b811a011c36685730c2e15d4362854502ee156c0bc8745147207ec11b93191b5a126c25c95af2636043c09d8281800215cc4e189f507a6284a09dc6cd0d8a1d142bc85731bbe17f44578e431db5023602386cd0d8a03e4023855b008e02340a986cd0ae615d43628745147208dc98c849b111a4c6c585408d808e1b34362808d01f3156c3a440e980023c5ca928df4811b011c366861f0c5215cc2ba86c5011a0d5c1aa93130a8a156c97587451472334c0fd93191d2a2232046cdf30002011c390803f0d9a15cc30b85750af21b1450285450ab61d1451c81fb046e4c646d6849b09724c6c1f08005021e540c1a696871e39011e0238173011902ee00083cd29f63b446c88dbd01f23b32023c6c50d9a011c3a4878d01521d2c3c890532c1a168c2d982810db218a436d85730c2e15d42bc808d01d20c840eb85fd04623d5c2fa87e104fa0af4171868d104220f42a380bb23c651ec0878c630cb231946308b5b2c66301a074c08d008e1d2c14094ff01d237b43e540e98312023614086db008e1d2c0008573064653fc70c404781d205cc14080e92a5a16f46f687210c521b6c2ba857906fe370c3c6873f0a8e1f2c08c950328f604ec47080a90d9a1b642ba8577000a13b470182c9021e016420288210892011c1da8861011a0e6a3e5c6290db60dfc8e694550f95370e2de80e92a5a15d42bc950328f604ec70180f7000a104c4c1c001007e1e846db8ecf1c96387cacb8d868f97391471481911c1516f60c480e887d338ec1088e3c81ef39b41088e9081d30a0400083cd0d9a1b6436985730d8a03a42de8ebf0f1a02a41f4822f00ba0d5c0c7854724f213b407b83b50f46125600083cd1dca547cb8b40f78db21b3427688ad00a6016456480f7021e276a1f4cebf0f1a02a414083e9082612546f987210db60c9c6f6854728aa104c456804900ae0164564814911c237bc78b45bd81d21cfc79741179c1200041e6946d12ba045a1f4c4130e4200047698ed11b22004c6f340e982ee370c75f878d0f22000414084130e4218a436d837f0b7a37a419380e91c9e3774a928e1e81d337cc000803f0ae615d403081bd2a322c3452487cb285a0fa419480e913060f4c4c94e438db60c9c314861704f251526f4c61f0c5215cc2ba8579285e540c6f44dc382ee1c8439f8dc29bc7258448b83871361370e000967d1e3916f60008ed31bce5494714434d80023c1c752960f1bc50d0e71e82151c85086678a971f0432397a164c413000200fc799428183160a0209dc34d027505160a282c91c9d0a060bc818d1b8616f43a58f3b082612547988df30f1a02a42a383431e72013c738828108463cf420987211e6e37bc29a8f169ce31d2c1a18413000200fc7908db69b87104c39080011c9e392c7388ddc809701440258dc29e7b08541088e5e9e7715cc2bc94ff072a17f2799d6871e6e393a209c0010822104c7854de9a58a334e05483b3011a37a22dec001079a3cc439f95391be61e340548721007e151c0bc818d0b7a09b424a8a4911c23ce40278cd31c9e3cb496a4df39be6552224ac7210002018424a8e4f1c9639c60098d868b7b06340bc8001079a54e4390803f0aea15e42de95031ce23ce40278cd31c9e37747968f3299a715d42bc95031e72013c3908df31e6e12fc29a94e719a53ce639080011b163a1c74280131bc13cde000803f0f425a1c7678f0b1c660a4c6ce4f3382824b52798c18b031a3cbe0008f1d08261c840008f1d1e2637e40098da29e5b00041e694989dc729d48228bdc9c5734a46738d390f4e347a6f4c72100023b8c6f495251c553cae11883209e433c1c78a4145828e05147214e5199a6394278ad71f1d2d37360218c4081ef03dc29b8dcc9bff14c4791486191c2380c430413b9c9e04ec6ff4861800a00041e69539007e588c785944110c1380e027804d1c0537be000803f00ce219496a84b31bea20746f74e679d0a084473342e3ac1a0b8a783c2190426396a780c9951352))) (q (q (ReplayFast.packedGroup 6 0x62400185570c3e185c0c680070ae615e4a1786db064e0034bab869f001a2f5413a40078006155c30b861f2922001600685750ae60904b7540038db6000c2af818502fe060c0df88ad000a001c19195290a29001e006962e800b18a430b827d07d1000e009800302e6062c05584130002001400381450096094ca948119107a03ec023803f1c96361c71e80d50882365201fc0ab0006062c0b98013000a001c0258145082600fa025c6db2ea20c843e5403f80c20004a948119107a03ec0238983009e04544bb4007801a054cb17400588260034ba98423009603340a2947b000a1ce44c18343130600fc00685750ae617c433c8579037a001c3e485fd1d9e094c09d403f9b1e08546c540138006062c05586290c2e09f404681730826003430f85730aea15e43e580130d4600fc0eb952d03d6051410789830482264cb7689ae807f185c30f86a30c5209f400685730aea263411a830f0482097c6d040138c52185c13e800d0d9a187c31386d90db615cc2ba85790be217f4352878f0642151c0549567084613a423895010699000e0558003115a017400083cd0db6004c1918b592a5251546f28ed329f6379c2598b30802702ac00188ad031e01746f984130002033407c8547007e1e3c08b82532a524f9404482fd2e6e57247258e4f1b0e37747968e531a3a54ac00989b30b96029a08bc00d1c3a0d6a044d3e52b920edc05b8ee5034236fa01fcdf308260034000803f0d9a187c36c85750af215dc3c98789263a061c458800509da380c39a8405021e318c7089443022e022470e85f28113094ca9482fd0111045e42e87a11dda170415640f98c3e185c34f80f7801a00041e690db03b65582066c00d1a865d4a044c117019a36040448da6819b3b3c08b80a11b010176314861704fa1b6c2b9857903de18a430b827d0c3e017435180f91c8608d202ec00d0db615cc2bc85fd064e5452003c001079a01841b3974f140e544a001c05d04da05e46f980ab001a000436d85730aea15e407b85472a8607fc19282190f1e02a40038397096222c402380cd000609ea066c00d000215cc0278e8d1ce6396c2d38e86800701846f98413000200fc03387a11466219476780cd000612cc78582931c65000e6f9841316aa000c29a84fc819b00041e68d9d12ba36841ea8d8e800f37cc209800104a60b44b3383f1058e001c2468312800f013c0038e731cb637840668e22843309b436d83250aea15cc00695430d9a187c2bc87930f1222c410c825305ba4f7c1cb4219808e37cc00083f10626018490f813a83ff15d42b9805d001a02ac0bc80f72a86151c1368df30826000452488e103fe0864134827b9c960b8c6c34269891a013c74481a31cf10866119800d0d9a1b6436d86d30d8a50f4a15884083ff00341ca835a81ef09b4006861f0db6185c07b832503fe1a7c13a41ff84da00340ff842304d103de1368df301ed04566c584411d0901760bc8df30156104c00680010c3e15cc30b857500ba151c13d82c9022a1a8c58682411bb23c646fb84b3059504560468df30826003436d85730aea16cc2f88f3b0f1e0c9410c80a9072e12c41cc8115091a0144a1c899a822b1b6c19289fd02290b262098df300ba09ec0068001079a187c2b986170aea15e43ca82c90d4627fc165962d12ba0904ba6830e859700040ed8f0f1bee368458c8e3683b700342b9857503b50b260068001079a1b3430f86270db215cc2ba85f12ace108c3c784e908e239240548ecb1e1a367c22082c884f70234006861f0c5215cc30b8575072a09ec42b94ff122a083c35182411306013c74641db9a5a0b2a02ec00d0c3e15cc30b85750d4a076c2f8805d07c102ae0c6818902ee02ac086c6db0ae615e4a178327115a10eca2994550a6102ae0c6818902ee22b436d85730af202aca2985311c8651542fe80f9064502ae00680010c3e18a436d85730c2e15d40558279021a15f419194ff2a321a8c586824109163b5c1808df68afb00340a6822f06c114c67228e29032636f2246c001007e01846db443b8db615cc2bc942f064e003400080ab021a5a5470c40f7949200041e690db01ed0fa630f800d0ae6185c2ba86a503b617c421d43a380020f3486d8ce0846b003400083cd0ae615d4a7d82351dae08b61168ccc86cf0d9c1f481bd0f9a209c2468e6686cf000401f80671b6e210c2468e4a859700342b985751a61000e0008f0b0006367207bc0011e26368c07b800283b7003430f85730c2e15d435285f103b65424645426387120e8a12ec10f05010036006855d001a156412e41ef864607bca2a86db064654a400083cd1d32379c7308d9129f6297c758425d801a157c006817f03063cba11ac0011cc215f476b4047808e088c10b8e72808f3b0410a8e8c801b011c2ab800c81772d641cd400d85960d9c36d80bb06460034029805502e6098a05dc00d008e008cb0d825d16c20d9c1658de5001a097436686c506ce1d1c0fd804700a621c448c8575124e016428392ab123d003612e86cd0d8a0d9c3a3823503f6011c217892f0596185c30f86db0aea15dc2838511256e00344e48a6f1c5e0c8405d88ad28a90d9e023874104ba1b140ad86cd0a1e0d9a28ad4551db50976023855704b90c3e000857319f1097618786cd0d8a09743a3952d03120f8212ec30f0596011c3a180010c52) (ReplayFast.packedGroup 6 0x189e31384350f4614bc466465197f65b746584269981e057c29782688c632fc40af81fa8c4f10d429786ab1702302c0af91d08c23189c61d401f82be1bb417583870ec2007c461861127c518a661d8c950be6189e62e963117d9187e33093c08c0f1e6446c96588be717cc303860b8a5e30e42e0934b0e1a2dca2e0c5c1195a4d940ae81fa8c0f17cc29785f30c0e47643cc88d90c16185e646813b2cb1182e2fa85f28c0f316c2fac6ab27f517ce61d8c950be631743218523086a48bc996815d032e232c13990f9105e51ec86c90088be731749b68c948bc7005c179844710fe127c49845cb8ca64f022e0ccb1166232b46c98b8a879b1c4c1e64097812e0fca2dcc5b917b116f65f88caf2cd62e2a2dccea7186d161e2c3886a8b4f2f6478d8b730c1a30b22d1cb29163a25a454d458b97b611fc5f345878e2a1ac22bec53d0ad115e617487ec8aef2e7468481f715b915d65bd81f7157515ce36a94e7025e5be43a689430b1514c60918b848a2b4c8c07244f384720fca276c5db125513a6716843a882b1054b89437781c64bba000c00106ed134e0008efe89830004342420d8002083225cc0012d3912c6000868a853b000414e42678002099a24ac001294d0936000824c854b00041524077800201da07fc00101fd01e60008078873f00041cf430780020c1a1ecc00107b109c60008270891b00043f9448b8002591a244c001250d0266000809888eb0004b58446b800256ca22fc0012bd5111e000869882130004084443b800253da083c001020d108e00094aa86eb00041ba441380023ca2202c00109a50fde000921487e7000431843f180021b7a1f4c71911150f86322864315190f5629687bc879b15bc3cd87ea8787352c60943a9a75e000c6b243a5868e23c2196c003246e291206dc87b0c6e1bb4328963d0b3a48e444a85bb27d2084c02784f90cfe0cb406d43a398d22e147708beb02461c4c35894be873733bc5cc8ce111e630021b4c12309a20fb45f28d79095a34e21b3c3ed18f10d4662d96bf18950d364e281f70b66237c19b40db81b624ca1a5cbbd2e8649c21a2cc6d136a31ba1a1cce315ca348c5d2942915250c961df83f286271fb48f5430f87da4ae2007c433001e11fc416883308b10b8e321852f1ac10b2e735867a85931874312869e858f35e41f68d5a855319acb93411191863904088429f95760ea45bd42938002056433487b105250a6e3688e6e852727dc23584748513075c2c842698d6e14720cac19504d10a061d594f284f707dc2cf42798d7a004a13acabf18d103de000864b242a182c07b8033005610f2136c0010eb636320fccb7916f61e9c5bf41f5987e2dd46208c452e9619ea059c1230e260f4c2b684330c861d4c37684a10cb60fb4001801310aa21440fa885f105e20dc28b88470de650549328447016607e49b587cf0b7205044d9426b8b0e1a02134cd5f0a5235ba12eccbf1726329456a8cd5166a0ba414c41ff8dc65c0c464887b1196223c31b92390b3a1e1cb1e8895009e084c24281fe846b14bc355422d875e507494242278dc65c0c464887b0ea619442dd84c10b390866ab294e107325014593420980022de4631871b26e21a641cc81d9164108065cd94e1177907fe0a383f683f714bc15441ef8a3a0da421a8bfa83b733045ca8cd715ae5d2c19f41d1961207dc5a741cd98d631dc33d8c3a837b36bc7a641ab8002038414f41958a5e5c520c5d007055a1c940a2c1451f6a06840ce8f8c828b4ddc87b40b18ade16ec058413b87562e1208ccd191c8e3892054cd851b8e02a429a85370346264464c41179b0a02a46e38db3205904560d18dc6821f043c08a81af034606dc7ca4115821e2bc485181ab1f6d043e08781151302426a08ac19703423e62087caf121c504363648e7481f70e945ee40f98732065207bc2271df503c6291898a81d3117c23940cd95922542064d6f90ba102ee14d81d081571a6c2f140a9832e36ea053c09f0191026e32586d6811b1c045e9408981220f0a030c6e3162101763388200809709ac0e640478e0e0d2a01bc753006d00fe3ae88a0803b181c4a240138e1e4cba006c39d0ced001e04d8dca800b14944e840038a660822000c00100b2015400686cd0db2000c2798e0f04b9000e00680011b72016402a80710ae6151c2a18545193603c4001828105120d4400e8a3a800703c40068db900b201542b98575143228dc5208345051100060018001000e03b40fd861f0ab61b342a287810aaa003430b8005093220ecb7f95af2a12004a001c0010ab6185c01f85550a8a001c0fd8003107656bc30f86cd0f0202a402380bb115a02a408b93e5076e02dc24a4047800200fc003855d02ee043201fc0070002156c0fd861f000615542a28617107656bc25c849901da1b343c0855d001a05e401f9509091203a201fc61f0d9a1e0405482332636043c1d185371ca1001e30f80010ab61b342a287810152155400686290db6185c003803f09321a846d68c7b102256bc118804702e609e4190837f1d96515476a40478316001a01fc55b0009004e2448f22800f00042ad85450aaa003430f8617000612643508dad18f62044ad782310c3e1b343c0839b0151000e2aa855b01ed0006009861f0006155c00680010ae6185c2ba80072eae1a7c7938f131b460074220822c8027)) (q (ReplayFast.packedGroup 6 0xc63a400f95765b3c591400380be31c402f826900061e3416f8b7b2e06232c46492b1001e1c746288c2f18e62ac4b328be118da59e455d83a7117631bc33681d904b22c8c0f38a78801f1e3416f97031192214c6288c2f18e6317c38382a3044e13dc25081230b660d2463740038c6e017c134863100060b7c0e497031196232441b888f10a630bc00793850786082462096610a6616cc06083e507da48441d48bbc801f0824620847f04320dbc0074219ae06232c447882f0c6e10cc23f8abb114a171c9448445001e29e463682bd013e19b41c985c0841314f4a65856908fa003e639878718dd000e134805f0c621d6c38a846518a2000c33a92ed0a4615146208c2f16f6317c091847f265a423446582650ae5000e6288465185e310432a843308fe2aec05a8b7b18be14cc007845907a620d463688530582000c63741c985be32a46938ba51a2a089cb818d2311961c6c336934f2996148c1328ce280c72e6c6758adb19f612841d3959080bf09a4031805e81b7057c1d0904c80bf323462d84a30eae1d6c0e4853b0e3a18c42ad878d192230e437385fb170a59e456280db0ce6082431d8c870b7621e402f8c7f03ce2cb2104c3fb26a649a4239861b00f6104a0e4cc3918b607246488b852e1631a20ffd3851d39072661c846502221c543c691d910d6036c3b286752bde0e641d141118a5214b467a40db989625a4562406384d213bc104871d0f1a1d5c0318c8b27322e0462b84a30f8e30d42f1922f26da4cb41ad8c9d1652065c088406384d213bc104855b0a8e018c376970311864a0c46592b111921c743c6875b1db2036c5b98c370b7230a4b3c86732aca2acc1cc88bb186607649a994bb07f6096458d861b08e629c41c8846b26a9036e376970311864a0c76c88c90ff2232c447884d09461e343ab922f26da5a9c0d781a903922f6c5b18be92aca17cc1d880db17ca49bc1fd82af08e507269b6922f035e057421a86ed2e06230c9418ed9109a128c38e878d0eae59e42f181ff043224dc5518b75039219cc5bf94bb04b20be498a8a6084334db491781a9035e0574376970311921fe4465888f109a128c38e87570e0e17cc54d85a301b619cc10c8b270dba096498a8a5c83ff5c0c464871d170631245618b2b0ce6507c64294bb04b20be498a8a8080c730ac13484ef04121e342a3871d097e25fc5bb8c5903fe1c1c3718c552e064dc446488c307324a0c0ec8b1f0bc62f740af94bf1146127c0318c3c8413151c3c68209191618445c08c652e1630d2104c78d0412169a116c3910d69082637697031192214c1048b73185a4a7461b42098dda5c0c46192831db223243fc88cb111e21342518757245e4db4b5396770cf605740d781a917be08b45bc8c67187e17cc55c80db0ce62c841048c632bee1b3c12c8a7689df09a427785190a764b9c953856918ae11f461a8c470fae2b0228cc4ef170214643088c3519165c2c6324611a732346c9578cac8a332e042328c570a32328465d8ed910d6214c9d88003269e334228cc7150a321d9423287150eb64ec49a78569258215cc0724609a5063b6461444ef8c6213bc30485a70b7248bc9b6815f0a4614a49a7856918322f9423e87868b4f169c61546098c221bb433b97031196230c958888f25063b64614853d299647b43048529197a2e3456688bb1971182631b91c527c218240ae94190a7a4a3c2b482730da211f4a7393150d0619fc9048bb08cef19dc33ec4fb26d919de29e94cb0ad211f49b6852918ce1e1c63146118c6e169c6578ca717161b8c11384a50a5253b465594cb192d169e627846318b113be30884ef0dda169c38a85198c2e3c22277c7151e12148c23285190cea57bc1cc8c2b1dc22ddc6278bdd252a048c38984ef297d184623287650a3218443b286370ca24aec9a783990a4606e62519397185a2dcc6148ab3024631e405a87db07ca06e41c18e552bc919466168c2915660d9c61946118c221c543ad922f26da0574291857304e507d655a81f5188616cc73f4519985609ec9a78523086a3b8455b8c3d0a3211fc95f427b96ee2adc6278c3d04f63152318c53b0e3a4a9c9a785691d86107e934841f1a0649ecb5a462997e62fbc2678be48c2f148c9b64611ad5e4db21cdc5290a5a0e6a305c2e90799181e376801f160e183459945f58a5214b467045cb8dda128c3ab8be50b962da4a0f8b148b971e9cb458b1305d22d9a2cecbff172e229c670426984d2167463a42818502234c3cb85f52e050a06ba182812e0a594c1a58ba5171e2ebc5cd93f90b661764b978bba8b3b09a4638859d04d2172a2fac6ed18a1172e62886ed05862dea2e0cd51247916761348c76890b0ba44c3805e84d31214134859d187212142ce8c5b0a5e47643cc88d90c2d1676242859d0ce2182a2cec5c109f314bc2fa4485992a172c30841c9a5ae232443d88491196223c46186430b76167491c93e9112a1e1cad6963d0e5e072410a84f9090a0a1498845cb992a172c73287931876317425186ed265a4db446588c90a5214b442f8c6b189a1c642f18b2f0c0e3224313d41f170d181e9fc85b30bb2499464045e38722178a2f9c7072809172e2f9862904d3172c328843504d2128c73b86072d823092303c52f0c0e47622e5c6270c62128c2978dfb2d82172c5fb46318c6232b2338c52f26d9) (q (ReplayFast.packedGroup 6 0x33b41d581c283b300dc03c81d904020b8c6154201975232bc0f3c52f0589076601b807919da4d0c0e1c6711721043e4dd8b76811319242794037ae86000c03c81d905be31cc3808037007e043c6548ae509b62e9201fc393048e192c3ae82d108be4f94afa817726ca4c5401f86c927ca0b44335864b28c20224b89922121d2175c0e9410f8772070c8e3935705ce05cc1ad8ebb2896457c2579014806f0b7c38083c324e61d7c9e488c3237a3a0c920865f021e00dc628410f8a462aa45cd834b0a6a124c5d7810f040100de38082df07861d7c46191bd2482197c30293c924e6079c62085230e0229e46378535006e317c591926f07f6506c1578e0483cf0b7c1e1875f118646f47418aba83b301e406081d90b7a3164321852f0f4635820eccced09465b049a18b6c821f49bc1fd80cd8952080c066407980061e440ac81e700f20ed40ec864b03b602dc63b8c510dda0824087854509260d0c55d410f8f2215a4a78810f04162dec3c894f1185e2aec6368c6f047e0f4c2ba8dcf22620a4c620420997ea2dac26d8aae83b7082431541d998a21bb4093cb7b17c23c4453c410f92361ec42a0407983ce000c3c8815900f2043c2b483b50412049c29781d901f60ed48c741278932126c24987911cca049c15c891b07d229ac0ed82430bb6202477a874d029a55f2104c45f08c20ada093c1270baa01042f283dd0e9a00cc45f8e2083b72d041f0888318ba1d843ed84a3119234349d08ba0821f000c03c866b03ce1e4429185450c56231c093810f03b31e8c3b8410f8c5619ac463812701f630ac21a862b021e2f72093c3e118ba30ec104831a821f057c822851d2752299203cc1e700061e441dd81d90ad2124c24c80b700f20acc087852f231d043e3c883bb0ad2124c24c8079258202dc8c782b90e321d3c1ff841f024e09240b3810e80f3056412185db08f220243a68229040a01e40198ef507f907662918545016e07640ed82270a462f7455b8b7702be120c43741db8f22192ca78852318ba076c2a08c3b12361e4432594f1086a476418d821910da0e0c2d9869f0d86189400b96392c3e308a0edc5230f221ec429c883b0b6608645fe815f03b508668ec845710da35d457d96cd179907662a28791059602dc291821903b2089e1138523086a23320ecc5230f22076429c82f8843302dc29183e51822411454a41e780061e4410c85690926126c24c824d03ce19ac12c864b07264f9416895f328c2105212cc3450496096412185db10120174364874d279e4c6c15780e483fb30bc53c8b2303fa31b212ccc7707fe3b2414441e7849a086400187910772079c14d83c307721e442b484990936124c12c8c770dda09a4764891b07d209941a1c593188109a614f8268849b000c3c882190ad2126424d849306860d14b54824d0486176c02e86c90dc224ac3a693cf24364c6c1cc8ef5069a0eb42979330875b0ae41d68c3a869b3174b8b834d0996329a126c24b07fe09341cc834988b22664b5b82f9ae2e0d24615424d849619ac0ac93cf0d921b4417c8745023a1a6c347824d2c2d116662e82b907c90ffe0ac87192d6a107c0a6874d09aa117426043e5a6da30ea1a2c6490baa589424443438f220ee40f382b30537090c40486c901764ef20f3c1c30536079a159c7910ad2124c15983430a5e0ee49b68a03231d0d0e3c8852f03b10ace3c88569092611f41598c3b158e1f5c62642b383b214b4674421980061e44291854504320acc335862b118e0d0c144cc7718a230bc6378a7918da5d0c47681fd068a235c591838310be4d940b9828928290ace10c85450a46000c3c883ff05660b2e12185db1012005c35382cb0e990ace1dc820b056631dc37683e487ff0ee400187910136079c48d854087cb0a7c13483c38c8a190c5444269a79249cc134436fac862222159cd2b174a2b94691829f226d08662a280030f22086415983438486176c40486c90d4e0a849e742b380061e4410c866b0a46056415983c318760d0c2a0836f07321dc21a1c5230a720d0a1e1c61705650eb618d864304134764436882f150a082464042b380061e4410c866b0a460564159854106de0e64615834d18b90dbe125941b279e1b2436e82f9021a1b0c1cf811d1e0a249428683ff2c2d0d363219261248a22645cb42b380061e44291853905660e64615834918b90ace125866b02b24f3c36486d105f60be43a28825023a08341594349a48a35c210cc54500061e4410c82430bb653c440480170d4e1d3432582cbac8655f210cc3b90a46000c3c882190a82246c0f381d926da30ec50182278c3e2aca0f3c64b048e0e4c0e19427021a530c0bb827e83b3076465981e71595076662e81d924c62b620ecc3ad03b2315210cc3b90a8a148c00187911cca1ec429c809b039208641c882ca84331bb4251936d0432089c1a1c9992695089e5ca83a7044d0b2ea7c936527b205cc1c295530b2107260e48c2a8137026c0e141c9839231746678c4e83932bb455383ab039109a63868bbc84cb2b3c57a8a5b03fa2a7a12cc3431a55089e5ca8cd7090a2cda10ccad7154a2b446c48a9c84130f4cb7d972a83cf2e2c6558c9728522a1a0ecc661086a15bc47688d711aa234c95887f924ba1f7c94a8a650d7a0d320e4caed15ce0b2c57140c195622f8202fcaad154612b4561400380be) (ReplayFast.packedGroup 6 0x18c01b80030f1e15a400881db0cce4fbc0778003006e4fbc3c781db002215a403181ef0a46001c1cc83b10c56023c18d82010c0619147aa8a6c811f046404786fa823304649b68a6282330e245b1408f8dda1c4c047860d10a23acc9874007800600dc9f7878f03b600442b4806303de199c3ad857f0da204643258c1d072a18ac23585d1096a05cc0038271064d0466291811907060c6c10086090c8a230ca0b8a8a8233148c36881f503fe174436880170356187408c86a7063247dc11590fa82330b54169811902e64bbc15d41ab8d3e1a9410181ab096907fe00b86490d3e1a942f38a7d0356046c191839f0fe1023e251860d02464ebc04784d083eb07d4319864904020e0c0ff86fa84031bb418d87610c12230a0ffc5d105de07fc10086a70406357427b8b82840705cc6d585fd064d080691481271b5612d20ffc6ed0c1a048c4fd862917ca4164b8584cf0aed07d6352846b2c8658bc09784b502f205cc04c82f683df199c06080efa70a0e441798095013a1df40648447079603bc0e1c64b07ed03be9c2809d0efa111c07781b985e60e441e784ab0066049c35383850bfa4c4c0b98590824f590caa9962f064103be3be844707961924000c0011a3102761c8935727ae4f640b983852d561ad203cc6491c2e1a7a031c03700061e3c2b485230022005c0ed866727de1d6c38a888708b623043a2834106aa0d5c1cf85b319b24b740318d2f189e31441cc871500f24e1404e8b970f4e2e9a04ec67b10d6214c3fc84a50e26048c19c86b109a20bb48f7859c80f30ec41c882f3088e0f3c04a84ab006607ac2c881731a31018e00b87150e8a521c2d988c106aa0e648eb806300f24e1404e8bdf208a29da04ec6ed013a18348228a60813b2f943d38c03127e2fba03cc399002e475c1d8839105e6111c1e78095095600cc0f5859102e606249898a5316a603bc11c82bd013a01e40938c99052e2b32093c93f18c1027604e8b89052e2a9204ec93f16f901e609186510e8a521c49f8441102a07d2031c6ed0fc61d4c0319385024d018e1d8839105e6111c1e78095095600cc0f5859102e606249898a53047227c4516806315de32d43098bae80c70fb4196892d21923d245c78a6704c23d1a008c003006e1e3c9f78063002201e49a7854518b6533c95d934f0a461c6c333809d0732324463481b917264cec5e541b982464a74428885924ba1ff48ec85f3166902765e08cc71ad635346b18713109d01e60ed878f27de0d6c03c854518ea027476f85f522e902760ff8111013901e60ed878f27de15a42918c5b18ea07fc04e401180c6000c01b81db0f1e56ec44385450022176c40494f10e9a1a9c325859b05423f4a008d5bb0a8a1e3c9f78c5b18ea221c1cc95bb0a461c5404e938500f20e8c405886b03de4764008409d813a2edc5cf8bd106ce2aaa04ec4a30eae09748ec886b165a2ecc6434079876218aca2a4063800600dc0ed878f27de01e403181b9038617d438d934f25761514a67809c83b71e3c249857c838706e4031878f27de070c2fa8edf253d070e3c793ef0a8a2ddc29181db052a1d4c17481c304064e141008ca719562b2c25283cc8403148c1004203841616e20e1c75b03864e1413d41db852a2cfc9678b30838702cc53581db04f506e6031878f27de06e49a78569065647fc249849b0dfe070c33e8b728387199c3ad81c3270a13ec9b686508387070c1cd822683870ec41c18a6b0c960b4422f82671bd65c4a0dcc52303724db45b941b98a7a151429186670f1e4fbc0e1938504061c6c95d94cf01ee0e643f1936d0371080e9c286170ca1070e333878f27de08fc059831b0406533c10481c2847f199c3c793ef257615fc37f81c38386089e2ff831b05da25ea0e1c4a3117a29ac94a864b0f5a21ac0e1869e84330e1c5b1406398a23aec1ad82950f1e4fbc060938500c64d3c2b4832b23fe124c24c86c10da21bfc1cc92c1200e047c8e1812f02624c540408031005e0f0c66583dd03d21d8430788c904ca1fe443d8219175e58745df421998de07dc19e40638f1e4fbc06093851d760d6c14a85230a8a14f410c8b7b00c630ba10cd3850cce1d6c32592dd048e0fdc1c9869f0826234477383cb02622d7c0bb826d04d609fa031cebb19961d9c4648b2310a61fd43a982e90612018ca67858280c7018c1d48c5e84174eb42b5815f1811070e2d985ca80f3000c01b878f27de1c5423295bb110e116c2918545168201e404ecc2b18a22d0404e92cf167d02766288b410cce02749c281c304034eb462741c3871629d407b827a813b190c5a083b1016618ac9d68761152230244f9809d1a2d01e603c88870e2a199c1008203270a070c32842098e261c4465c4203876222f431587e30c0e1f6c5f7420180f2076630b95ba81670ec43158a6a80f32dec6178887073256ec29187150cce01e49c280b30387176c07b874d06de1a9a059cc6f0166070c2508c5e81672d244908b3901662d320e1c7110ade1d4c174848511362b6c1328af50866192c12383932c7101e61cc83b112ea18ac53589e720a2098c54b4037806e325401b8c5b006e2e1401b81c303b214bc1d584a300f24d940ae937d0a3507661d5852f09461c3497d88990af22cd20e1c03718e901e6251870d00f239dc97d407990de2fea01bc079026601e401b81d92466))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2433183ed0246004a01bc2050f22082436186c70e32141c06f93ef006d0816283879104121b0c3a68249002e0812124c5070f2208243a681570d4e4f5424c849309361544406880907fd08fe3218b410ec108262f682090bde2f14104850700c508f65128a2713f2293c4764209923616cc28381db0a460822113ca3d141228bc22b89d28417275c5068a3108ae28fa104c995131e261422b8978840b055c444420384761fba100cfc706663e4a0ffc3390e4613320fdd0df2c0642c48e184e2820f041c90b41f98a0e0112039cd990a7601ca0fac875117507be1f385bf2871076e02a8e5883a7232442488cb105e217c25186430dda0f4ca0a92650f5656f4a0684b7043a106444e41cf820e04c200ec01d0625031631c9660812f4d6404b80c4839315bc3878e5d148902c638180b080bf017c55b41b9898e13148b541ab8dc653aa0c6cbe1071229e20a2d74917d904762178db5237502ce3348476800300b4000811d008a3804ac78543271602cc13980e5023205cc0bc809305ee3272059c543269e3804ac78e0d0aaa4e2c19591ff022a1b4405991ed022d02ce1d882a70a7e05cc0bc83230166238a08ec02d0002150c700958f271609cc072811902e605e404982f702663aec76f8bb52d6d04668ba90d7033a41ba08bc51504e504562158a168153042c0548c7682231c2cb7340a98a6a317a016c02d0006141c08880450aaa150c2ab84f5271602a408a81171a42353c6608cb704e5045ea1f81232bfe332469586ed2e0609cc4648177022d04561618281022a1bb429786ab194d02a60548b95175a2ee45e180ff8a524db2054c65301fe1bb4b818273118605748de81fb0151045e424895f096d045632982c30d5e2312088c02d0006141c2a1855709ea4e2c5c0811108ca04546324111822e04446a493431ab1045e6928d3f09f232b2088c123022214d484941158246424c294853319f904466b48cdb25f21e7a07fcb8b174a18fc5d140a9ae0a2eba016c02d101211e42ed87170f2200042a185550a0e143c28894f10d4e192c3a88a7d2d6608149a68e26807f05749bc402f8cd210e2016c0630a86144428785070aaa1e44054802f14fa29bc01f8669087203846f880bd1b6a00b495b9692807f56ec1dc938b01fe05e4a7c803f0082231c99495da807f03bc144803f069103feadd9229077212d201fc45903924db4501402f80c615543c886a70e6e056428885070e6612542f7802f2e6253244548743193e02a42a195bb0a1e00fc24b83312d26514c05c8f1f07720bcc0e780ff020205e408885d314ad04461dc896f1996042c12d918b19e60722085c52f0a5231aa080cd85022a045a01fd7310d4e53242d98c9f070a56ec077810b007e0404269837d14d24c0c1d389ea807f03bc1cc83b9007e0d2414440b787da0012054c0630a8656ec288850f0a0e15543c880a914fa04446da80b70cd25a4c23b840101c24bc205bc507076602dc8c780ef81de0ae2088d5bb0766056434387370e6637c43488495091612d2054c0630a8656ec288850f0a0e15543c881590d4e0e1464f97310bde1cdc3a18733115212541da802f251a02a4b498401016e366408b40a9870a0ed435394c9020202b4a6485b302160cbc535896d02e60624054410b83f22dd2080c179031a02a2077c09d1d9102a605482b91b0900be08e81d3006600bc2558422813b14bc15c409598ee0c6c61d408f870e2c8a031c003006e4fbc3c781db0022005c0008063269e090c2a28e9d0e360272031c0010022000c01b81db0f1e4fbc031847d0a8a1264add832b08061b4437f808f1a52347c6738d390a4a2d0a047c08f02024e141c88095019203bc0a284f719ea32fc3eb8af282030954088810b09ee040422a84ad173d042e2518cdd17ae343c8ec930906d1023e6a68d010a66023a031c0010022000c01b81db0f1e4fbc2b4852300c634a45d58d1f19ce34e40918713289a0c3cb7940638a46018c0478e9d270a0e44179809501920bbc077944902162edc67a8d5715e602d41b9410b8a4613dc08095ab1a162b7c09181f720b9040627b89cb000a21ac1f68853253a2f42077cd0f058e31e4581408f97823534b8e8d011ace023ca26865b07da4e1457b8012811f2f046b584ad1841018e00b87150e8a16cc13a40018022005c001803703b61e3c9f780010e364d3c95d82430a4615140318c51011e027604e8446811f03bc04783b080c74d3c291871b002e163412192bb00c60bcc1d881010b66267c353410181821bb42dc86fb08ae2f8c4538b7c80c71c6c00b858d2576481c04e83b10c56018c1e484ab07fa00bc08080851a862f22031c017240e4aec38d866700c616c204ec71b002e1634333938501ee06e2031c6d50762042c1578d18800f005cafc40018022000c01b81db0f1e4fbc0008545093256ec19584030da21bfc0038119189e17d4031809c8233348c68a88f919c5027662c92d30b71001e04e806307360464003936d1d562fca08cc39b25a24db45fc87ad172102760608063a70a0e4404a85d101c9001e9b68cbc80030044001803703b61e3c9f785690a46018c0038c5102324e141c882f3012a02742e8877d088e0f2c000864b0c9206e208cc0ef04f6023e315808e81df2e2c5d492d31745023e37d84a5011e3a2c11e8a74811f3a849678bf0800f) (ReplayFast.packedGroup 6 0x3de02c80532346114c7f540f380a60164073c47312f9032e7b98db1033a064485640b98e3e19bc93793f92cf608ac21785090172123c0438e0508e2038430d949081734fe4217926f04561c7c337967b0a0e14249fb848f010e11c423993070c3602e42d5946f0d8e1652008c557002102be5908b79068e319a053cb0f165a22f40af80f681431084a43874480cb42ac0d4906680b731f4592834716f900f65d8804c803b1bd4251870d05d2007201cc10709be4e2a005c10326e900260048fd502f200247ea818500aa3462004c00b1f76060c0058fbb02fe3cd401c8fd100ae3f1c02a8f9300da3de40328fbf007a2444013807107be3de402a8f9305fa00243dd883f00ae3f1c0328fbf00723f44188813500163eec1c180591fd201bc02d857b27b616247fb82170b32103c4a585cf009a19e4b7e403d80aa3e4c02b8fc71e6a01947df800b1f7601647f4806b004a01bc7f08409077e00f417e8017001202843dd825304be207c0f5804d0af60f5c17284410bae1754b6c92491fd900f602a8f9300ae3f1c0328fbf007a3692050c0591fd23f8420480551f2604d479a803900121ed43dd87bf10461ebc40f886502ea158c7f884c709661dfc27f832523aa0d7a032c261117100f67f080551f2604d4079800b1f7601647f4857b007a12cc2ac8ff0807b282c089400b80b23fa402b8fc7004a01bc0dd80a1007a3efc0f48da504a615ec0578f35019659747bc80a71fc20efc073821700ca3fdc2208fed001605c2073c0591fd23f84204825300aa3e4c09b805b10fa525c22084b302e23fb2057c05503760f12053c02700e20f7201ec0551f2604dc02c8fe900ae3f1c036806f007a08440538fe1015e06247bc88b902a2094c3dd80e7087e3fb2057c0571f8e028402a8f931e6a098445c965d1ef1029e02b8fc7042200f402a8f93026e01647f4805b0812029c79a80cb04c21e8445c8ecf1ef254f40b98fa2814f029c0c48f78814f015c7e380551f2601b4035806f00e202ba050c0571f8e01547c9806d00d601bc03880a11ef2029c06580d7009a066c7df80af9172094c057419b804209ba053c2fd00aa3e4c0508f7900121eec40f87af1c1200ec09b81bb070600e47e880591fd2015c7e3806d00d6009c037807100b60fd47fb80a71f7e0c440e287a128ea3f841df81d30af64f6c1af83d703363fb405784411e69074e02b8fc70426013401c8fd100b23fa4012806f03d650bc1298f3502ea002caec87431fe1071602c8fe9004e1024a3a8fe0814f0bf402a8f9301423de400487bb0fa600ec09b80591fd2015c7e3806d00de016c10881c51122077c21f92a11e6a15ec7f684092b8a3f82050c2fd00aa3e4c09b80391fa201647f480571f8e009c03883171f7e02840c48f3504c21edc20483dd1fc102860c480ca8073015c02a82011271002e216820f081a002c10982111fa201347df80ed26363e4c26380390966515c7f04039885a03b498d8f9301e60c72005c40d1f7604f4053803900b608543d091fb001612cc7f094571f7e0c0caad857b2991002e02d80a71f7604f401c87a110363b3c95087bb2b8e1e946be8fbf00160bf411880a104a6204c0f88fe10af60d7a0cdc4b302e315547f84151860a002203bcdb52d2501d614f8c76809b01d48328eaf009a434c2ae85490ab205bc0c1817f030a45448aa915321523d74809914902a2022c0a081710f761efc3d7886528b656142e9914d00ee0f048a7958304123ebc40e41719d5e59d43bb8305228a01dc88540c7a4f201540a7806280eb01d402690d280eb05bc854854903524552026c1d920ca06ec6c18cf7033a45540cd81712ba645440fe8093018e01340e9807522ae08146db407583b241940dd8d8319ee06748aa8173202603cc0bc91492ba6454410e854322a6489c03a82fd060a442ca3a80332ad108760dd81d919ee360c832819d22aa024c06381d307de51ca104c44128ae4532102c21d042e442c525912082e300ec01c901302e23d720fec417081610448a9914f229a11b426b861883b306ec0ec805500c507661e881d8818f031c06c80bf08d245420ecc14f22aa065c93c90a883a704dc09e906528f6404a0bacd7f02ea35fc69e40a5a2e23d8c8b380a51fa107462488ea2837306e483541cd890e3e3a07fc2fb02c64c5207bd22f163d02ee32b85bb1cfa22ea009c49b25b9003e009800f006e02ec0ec8b1a81772cdc07f8b4a8027003c00981d90175037e8ec886b10925cac18287aa81770054add85230e2a15fc2328037013a02ec61487b3186102ee3338715117a0e2c1d78a7101ee194204ec5452b750056add86670e2a1e44737854b118d004e61d801305d22e1a009c00f086a128c3768753006e004c1c19747071631ac0e68a8510da21ac325824710be20bcb2d88db1912320438b95e08027212c01b872106361d9c04e87b10a5228840e98d54801f1bb401b879118ee1c542bf84650732004c0078c2d141e2d246758c130c8610cc22d82eb1166351c1318aef002a2a5a007c3990dda1d4c250898f185e2f84591845b0c86023c1759051047e003c46488c32cb64784a628bbd09da299a009c7150afe0ebc2328667006e1e4400985db10120b0405d81fd0c9603dc24c8d968027317cadd85230dda1d4c250801316f631bc3058aba80272a7c0e88b39169e)) (q (ReplayFast.packedGroup 6 0x3c4067801912f9009602c80550a76573a00cc1250032472402b80551272009408386fd019e03a402489e113ca276a024c05300aa012405a808902463e12074c05900aa241c48088ff07da048c83b4025927247241d780e9148224240fb8023004200940138103019e278a074c3af11f601bc49c91c900ae01c407485f915320bfc4ce4113935226744ea89b081d324e48e48465133a044c4be4019934203a41cc91c9026e01bc03885f900ae014c54c8018826f0e6402987150f0619cc1d381351281044e0fb810281d30e6407481070226242c9dd81370a76240209bc39901d2041c089890b0e2a242406788ff2392241c25f8045026e1e9c48141378b6616d43a286f71209044e1cc80e9020e242406788ff2392241c02c805300aa01bc03887210b7617e437e890107da3f9c0d89086820f060418a847481d303a447d83a112c103a61cc875b00d6015c029806f0562060418a8675069e0fca004c0f10012014c02a87f102de25ca044c94703ee2852024c05900ae014c083400981e2016402980090a4611cc1c680490a4656ec4f7803702f5012602980590a4611cc1c6804927de05244f7404980b2014c1c6847313b227a4036802700e2276c28984f70ad226f41ee91ad0306200a004c0e912fa01240448a5501e2014c0048059071a1df405a812524da243207bca47121a07dc4ad408981d20124078805300b202244f7838d0a9203da044c08901d203c4089897c824b014c004806d00d6016402a806f00e2309c726844f2112069485f41138cce231c02c847900a600240898961016a1d9447d411380a600244ce8995016a1bac47d862b11ca3d7c4c7410380a6002402c80572272113c89e4089809226e49f7808881ef014c02c90f10012015460b8199089e4222044c0f101d201bc03891c9142e1d6c3a980530012016402b8021004e015421e80891436276c6168a0f142a1b8c219864325ae232c461966d250608e428e820d034a2f3a044d1c900b2015404489bd139a0fb484480f3824624f2044c021004e10f48e4805900aa02244ee8a2707da422409189488113199c8e4875b25a64b3c94d89e914861ab4375886d0cb6145c0448a3a81d3012456489b101d214f40798a5081d303c4024805300b203a42d985e50416033e29e8ac8809303c40298009073201b402c805500de044c0248ac92e4a10c431780cf149a28bca0588d324ba14e450f94f502ba06940af897126260d8c19a906e819f0e6433480cf0732502c4bc9245131d033e51589cf248a4aa43b786ff12a9012608980f100a600241cc805700aa25f490e88d711aa234c43d80f7024a040c02480cf089e423489e833312b5033e02c805700aa081c4ad40498e021e5c42f865f0eaa03c402980090732016402b805500de01c409b80cf0b6617dc3938665090204e422784171e0644e41038215129e237431e80488273016402b8055234a423489e84c702f9033e32f875500b2015c02a8d3b0b5a265c51a856d0c7a24ec024908d145244f2024c0530012016402b804900aa033c227844b211244e4103835d02720a4450841378dc64ac43aa80f100a6002402c805700de01c42cb85f7028e04dc0b891a5089606440ba88ce832303c402980090c5602d4482417580b2015c012806f0fc607ac53d966d04ae244a0b8c44f0b3244f209bc1372871051e2db86cb026f113c8d941258732487446a887b0cbe26a402c80570e0204943718cff0b6616b4780412580b2015c51e86e5262e16cc2d68a4681ef26c407894cf133a044c07b89a88207044c4d440f78c920e6490e88d30f2e235443d88d72562044c0788053001201ac03786e30206049407b8283026e0b6c2d9804d05162b4a092c65f19fe16cc09b40f781e24bcc1cc81ef0e121924a67857b00a6002402a81370b6623d4a1c872715a6113c1f58147211a03dc199817122320f6c8ce812510320d7c99683d6824b1f043ec9489024905c6aad94670ed904de035805900ae01bc35387d11b6a0a7416d41038732487446a887b022603c4029800900da016403781370b6613841b1810302a345c4227916c82070e6490e88d510f61c94081413781e218ac371870900a6002402a872928722b4c227908d066623dc0788053026b02d40044113873203c402c805700a611e409a8473071a044c4f088d3178e1e5c2f289df26b627b209ac05908f20e640788053026a03a42d985e5044e04dc4e689c7138219649e04137847a49149b692a9140104d601b87690a81044e954921d13c1041e7e09133089e44d2081c93912ce245a07bd5e7127103ce29185391462288c96989d681e3151c07991c9133a014c02c847301e625f4036806b00de1e3c038878d16ba044c0788103020e3f940cc855f08cd03c6036806b00de03cc3c780710f1a2d74029805908e625f408981b300a60164239897d0a66014c02c847301e625f4036806b00de1e3c038878d16ba03dc2268fe7022604d40ed8565033a03c209aca190b76286a07bc05900ae014c07b8fc30b323f8a089c05900ae014c02a858f0226114c2268f8a822701640298055210611447c440f381e626242ab81da81e7263c079805900a6015429281cd137214ac21b805900a601548e084a511a649742908553034a15947f7410780ae014c2cc8fc5089e44ea081c05900a6469c7f9844f235d) (ReplayFast.packedGroup 6 0x2f63538db500ee03a405980e12d6602f44048d9a825b16cc2ed802f02ce04466f886591d8e327cb5240b79a9a30b468f927d1aa500c62ac802d006e31a42ac802d0aaa150c287851109ea1e4401b944d006202dc6288cc71a02358c32f86f107a60d4c25b85b3108a1a9c8de80e9053e1dca05bc0370f2213d4288850f0a8615642aa802d00621c2c0b881110d4e16cc2ed8e2b02ce053c05b8d068223156428785110f2200dc0748110806351342ea88c72e620f7432782ab006223140968553178204ec3e141718ab200b42a195bb006e06520b3cd671ae649f466a416180e615a20a7c457185a33543d38ca4822300046348c3918b60444562414b8f22199c03992ea827b0e5ca2a803a825f2dec0918c5e8187030c334841280bb005c02e411f8eb22592083c11f037103ee31681068013157c00440d9abbe03ea013c165004d035685d918f035a3f62033c6dd0da21cec3ee4051825204bc2548105091900ee028806302ce152401d817520e901462ac90df007641d40ce8543230d00ee039918701aa437c0cb90b1238612fc0a580d521be01cc0b091830ad2036426e918100a2102ca3d901b007604f40a78067105605c20a7c0d521be01cc0b085690a0a053c8c3820f2d76065c2e490b1009a4c7410f915c82e35674ac0917f077a578a0a5c14b02c3155406a80628297052c06a8073230e460c2b4844d09ba46020a5c44901aa01cc8c3806322e6155401891832aea11348c040f58aaa018a06ac17f203615648c2855d2306105ca1284bf02de42c407a831d2d72060c7b3808b01aa01cc8c390b1035a3f540d7917b0aba460ca12855901ea0f048c0844d02961f1426c817102c214bc0c092a706f605f20c0d42325ce31320b8c073230e06bc8bd855d23060f048c0844d06ca057c0be8c40829701cc8c3855d2306509425f8559230a105c1e09181089a01440a0803b0296205c3dc92db0652561cb3a850102e20f7417e87212a4505f6a1292a7076905c68ae821b02e105ee33c800282e305c488941758352461a0b8d15d1dba085410f8223225e4524152918882cf05bc8584149828200ec20b841a8073005c01c4147a03a40040d38ffe82730a64091853307da09e209bc3a1086e14b40af851f0d721ab435986bb2c99049e29486f8820714e405c94e081e7528417995f7024d037e33c82dd009a028615f8a74803b14bc00e4005800a020e3c7801080e7152409c405d8206020c0794005826e119409b867525d61c543c1800517ca0174973875b01421bdc4d585d9268a17840e782af0e8a01cc2a68d1881434bac29181470dc2005c05080de828f178406792eb0273150c031400597d6001433a813725d6148c9738c1326da302206fcc01162a306c6048c151826037c32187da800b19d409b92eb0a46001437080a197d64b3c5f0400597b612fc38a859701421d6c0e783ed21120fb4387871502462dac3d385b30e8a13d4002413797d22fac060846325ce2f7a09ac52f18e104965bb8bdd2cd63162071c0e304cd03ae0af82eb070e1614a7a4055870a03ac9ea40358cd60bcc00b824b0eba192c0e182d127ca57cc9aa803500aa51841f88b47056902e629c80b882270b7402640b987f602e2083c6250c3a038c20940118abe155c00140098012004203cc00900f1000e004800280c70024031402d801200b204dc0090135000600480008207002444540eb801203aa07bc0091df102ae00480aa81e7002466c40f1801222fa074c00914f9039e0048a6e819f00245e2409d8012125a044c0091151021e004889680e30024446406f80121f9a036c00910fd01ae004887280b300241ba40578012216a02ac0091071014e004883080930024414403580122092013c009006900960048086804706747d640218cce0fca00cc6352bb900368da8d3523510026044800d0012157402980550a7d0036044815d001a00641d58938803301540068059004213ac4c48019131d00862aa800880331c2c9b0400d93724724006800900de01c43c7878d0a9e159c2b085f900de01b41b0805300aa062c4d4400d937200640068021001224e447d89a1239201ac038849d08ca044a010c3af020d003600c80210706008c8e489b1133a26844b08939122e15bc02484c911f64b9c4c4800d131d008e00b91c90045008600c91c90042005c011c0230ea626744d08961127201241768985095a26a423280250e2a07e43a2897d131216cc0e4402380120064035807112b625c450484ad149a119424e402180323c6c0048de300de01b41ac805300aa00844ab8947008a398c2a881fa8043015c02a9075225e0ccc8ae4019819e4fbc333800909261d6c03580230042009c037843d02ce13a40e1801900ae014c1d782b08033027400c40cf8012014c02a80890aba14fa044c545001100668e480890032291c4f68a1f01ee167a00cd1c9019e273461688e9137a006447e86450405033e32180e701d2033c47f89db125221b433d40cf8ade190c3ab865b0a5a39a40678613128d03a63ab805300aa278450a8953120e048c33180b51b5239a2073c0e711fe08ec47540e780a614b409a80cf92024b4c4854089945e289c47789dd138e0f0c4a489030ea608ec309401981e630b2004c009003226844dc89b100b2014c4bc898f0d56498c29180e680931bb44c240198012))) (q (q (ReplayFast.packedGroup 6 0x172037c675247d01b6083906b20da130c834406b80d63e5c85681a1213101ae0358fa9032e3f3a035c193035a435202ec2f30bd5015eaa082d128a501567748b80809714e41fd80b9297613aca52806280830104025805505e600d41c2837f0d4e05cc19189592b1d015601a804b070a0bcc1bf86a700821d0c03b404b80aa021402b82f3006a01741bf86250592231c02583212b12058202ec17300a9015e17980170eba1c641f8805700da129c02e94cd254e1ffc202820d0e89017638c806f02360174285806a810b015417980bd008205cc1bf8e2d1c1a4fbc1bd405d8e320ee416a805c80d703a41dc405585e60c8c05e804102b600bc1b0404182c200d62ae806b0ab6015401a80f10aaa0bcc3ae803b06f603240bb817301ca0c8c05484b11b8a01047b6804d001a097c53b40818a6231a2035c03500aa01aa03dc17f0bd501ae249854080ab1e3c07a804f0cce03c417985eb02d2046c1bf94a1010257dc30e805527aa021479580ce809f01cc1954035a7de013c04c91bf0eba00d422f83b8806b02fc02782f301320dfc8df806b01e2188c03d86b501fa00d41dc407ba24a0d82027c06b01e20bcc05f804f00f60c84003962f046e5c4203dc0bf009e1554179809906fe01ac93c8093237e0ee440082f3002e1a544b182b5017a01c2027c75d013210ec179837f237e01ac078855510020ee493c83f30126013c068807b000d02fe3ae80990d261a7434482f3237e01ac071807101a25d6204cc24b07720262042c085085a109435093c30e620c8204cc06b00e24e7417980f502d21de4117832281030bcc07680bd1c5901ae040824b00d603ec04c80f902ae05343f84099a6c6020606982f306fe01ac04080f10aaa1d74003807b023602643358323029a024c15a83070a8a13aa049d5d30126564c27540998cd649bcafe83770d360ad203dc2f306fe46fc00b875d0542072c8fb945f0e3e07ac084803480d701ec2aa82f3002e1d74344869d0d2e1a4c07c8153064e124c08b91bf06fe02641dc80bf056a072c8fb806b2789045e0a68081048e093c1258d6d27864e942d0854f09d503c6078811186ae03e608d86b481e301c41aa85550bde1d343c586b502e64d9206bc2371e55034e1dc91be81a308a41128320817b08cc49a40b781f22dc204ec0e72c150236067816080ff1e44015874c80b714b42978c4c809f185468840278306009a019cb170a5a3aea013c2472daa0044a6f804f004e016c0198027009e141c054405b89ea141c2ac800118b6034461c404f848e537c13b805b29860dfc0b7804e80b7091cb6a8003048e5b540088027048e0434af4404f848e5b5400140278066010412380270da20de41bf804f00b61ad41cc86ff04fa18cc13b81d72daa537c3c9804d00fe05a43c990fd011a04cc87e92430a5e31cc3238c6c811b04d4647407f8f2600ec10f82fd06ca094c06b82cd048e1b441bc83990dfe01fc921813280ff234c3cb807f18fe30c49ca8c7c80ff235c42f82fd0c8e269c64889a302861714afd405b8082013c35a8247004e1b441bf80332daa51ec3c981690231013e13b94df2442091c01386d106fe5b54455804f0462330c9da816f00c5013e02d8033048e5b543c9804d0076010413b94df2442009c368837f0dfe075c4558253009e09049d291c30152408c8499175116e44fa027c79322ee01fc027405b848e009c368939e804f0104019827703ae091cb6a88ab29be009c046922105e217c43c99177066a5bb402d408dabee05cc0464027848e5b5445594df04ee1d742d9809d05e216a491081cb002e57dc22381090792009a04ec2472daa537c120408d848e5b54a6f82771156010435a922105e217c401981d704a6027405b8b2b011a013e59582210f2601348bb8f6f22824094099833500b63274069804f027e51b432986e30b0205246e840b78f2601fc8bb409d84ee537c45582472daa010435a922105e2090203fc03b06024092020c94d2b1e4dfc0314033848e0274368837f02de091c04e871511560104368837f0e3a470c3ba8867006650dc08b4033848e0274368837f006601de0b986b48067027412386d106fe1c748e1871b0e2a219cb6a8d5129be01dc991807f00fa00cc0f6409d9156020c3c0407fa6464c0c167807f1bb501de2f88241055901967a68abd1ee206740de404980ca456a020d6c526d100c6ac7831e80431d6c010402b829600ac3c8806302ae070404488890aba1a9a015c79100c6055c0e0808906aa01c416486a700ba1b4401b9425002e090c020809d0a8203bc0b78185262648145a883b50056508c70a402b8f2219ac3159617006200acaa940418f22018c0ab81c10112124c020807300ed01060318037284a02f403980b700c6055c0e080890f22124c3538049080e19a40208db5013a1c84059816f054e051c7038f0502820bf428140bd816e018c0ab81c101121e4424986a70466107404e8073266102de2328037015102760bf806280831a9c34f864b271d00c6020822f0baa1e440ac957b118e03b424c8695087603c413889b6805f156401685432b76155427a8791006e05c40178d6f1a8a337c6af84a3252a49f44358d7710a61ec4a678d13097a35ea017c1710ab200b42aa85430a1e144427a8791006e00c43d8809d016e513405e85b30bb604b401781111a71) (ReplayFast.packedGroup 6 0x8405e40f981f202f203fc07f017900be01780bc8187030c05e4195859202f207bc0f7017900de01b80bc801f003c05e407980f202f208ac115017902ce05980bc8203040405e409b813602f20c9c6790b15064631580bc8317130405e4181a6e602f20bec331017905d61c280bc82e35b5405e416d993e02f2073c0e7017905a621580bc82cf582c05e41658f6202f2044c0890179056e9f280bc82b30cac05e4015802a02f20abd3ef0179054e22f80bc80e301c405e414fab7602f20a6d4910179052e41d80bc8293056405e4147a3f202f20a2c5e90179050e2f380bc8283177c05e413f8bba02f209cc791017904d633480bc825f199c05e412d8c9602f2095c5ef017904a62f680bc823b0b6405e411785a202f2089c4930179044616b80bc82130b4c05e41038d3e02f2068c6a7017902be19a80af01a22cac3718eef255e0cd2068c3350dde4abc777405780ae0342069c15f01a50406334811c804706d401140fb814201b207cc79102c103de0e880f6806b00d400d40f387220442037c3af00dd03c6041943a81d7020c94740df81064b9a069c80f06d6180c58040678252019a04ac0951929033629480ea81631d6405840bd98ae034c63880cd18ca323437680bd0c1a2e0200fc15f003e0e1c17586030c020db495e9618819b0334069cc8d170231c49a18c8e819b000c6458b81095a02f60098be680cb238c803830100c902e6a278c90813327ec04c8aa2816f0abcb1d40a18106028205acc4b20fa31d2056c9a522c90146028801a815702242ac807e814f00bc031402b8e8600aa050c00d251d025e16c80ac80fb029c591406d8762006a02ac4930c55000e00d850700a2000a01ec00d27bd006e04180cd003500ce60683d51809006e041801b00e647fa00dc0830dfa044c05c801b0ab203c42724027846e4dfa00dc0830226006c37e800302de025a00dd4230005004e02a8013001a020c936801b01064a3c16e8637017a01346e083d50141006e02a8033008a018c05c8083001a0e4c0e08781004e060c00d40338026015431b800d010649b4947943b0dfa14ec02880350cda13d4283803301be02f401e83d52472311202ac013001a020c936928f00da50ec37e853b0cda0e645608c4718e202d432786250c2a10dc2968c8300aa15bc03e8a7f0726071c07c8fc480fb08ec3ef87e480db020c036800d24da4a3c05b8c6480db020c039934e80270034041801300e61e12009c01300c6020c0068013251e49b4a118035284a312c04096e9158900d6028806280270034041926d251e004ca1d853b00a2040c019c0ff0726485c07c80e480270114646400d8e3a020c0068063008a004c0008c8c802702ac38e80830efa0034031938b075e1c6c38a804100020d6c19a80cb200e061c167932300fa0452006c0d301561c74a12877d0106004c38d871501e6124c24c8563080600340198391006900ce1ad803300d903ce0b781c101a602ac1d780830da24c54079838505c20b22069c16f01561c74a1283af0efa1dec04180130da21d6c069812f0a5243140d28ff509721874079c18506fd034e8498529262a02f205bcb811582320c0848c468157020c9c280730e3a02ac8e1808302264c0c3f8816d270d02ae08980830e3a1b44a0780fb012f02dca12897280830e44020401381e61c743688013075e500c53b40138e3a2ae438e808302021df4009875b0ef61c6c0798a7701a6192c04b81c32206045c0968431015604aa096cfc7227244fc2298c3e815704b41c680ab18c602d47f485991fed04b667781f7173104ae041871b0e3a1bfc02696e1185a16cc095828d05160a146eb8dd3025a2edc0fb8d56825b190c3d4888516f22714631412b9d263f1c89c913f1d1e0a1c147845319ea33bc3218892822f239c8f8971081a71c7438a871b01e604043be8a7701a631a45bc8c6318ce31943718637008a07d49938003057a02bc1c7802681a71c7455c40138e3a2ae43ad871d0e36020c080877b0efa1c540798a77002631a45bc8c6318ce275463240138c96004c20980d28203020c079871d0da2044c08080fb022e296499f8a8e822f020c38a871d26ae0d6c05791628227020c4df410195720e9c5bc40fb82024c0c1c040f382261c6c38a871d16f2318c6338ab9010608ec1d3970118ca199c07d8391008200d40e081bf00ba01e498980f3070903ee6338b79015e2c8417483a501f619042d982bd2af23182089c3af0106033603992e480970334025410983ee197409c409d8cce0272083cdc91709040e7928112804706cc011410184964d6207dc65d0e22582207cd461055622aa07bc4910165014607b853b00a103de04192e7076103c6095930302010336081926f07f614e40664007800e09da076c145192903a60b29314807b0b7401e40599dd631aa00bc01726ae0164afb40e389e22dea00cc5b524ca52f400c40dd8eaa46f49c1888081a7124c41d92fd1c0902f616e89230099001e05e800681a3514c315960b0cd20372063c3b906fa0944312862f08ed02e62a480b880a3020c8f286250e3a15640df818502de0dfc07b86c900a102fe0f182450d92526a05cc543000502661d08b62803719d49e9801a8127157c2ab80628017002c0634005800a2ab2042c2f503aa07841908229000d01de6278c3f0f7a317a02ec39102d2)) (q (ReplayFast.packedGroup 6 0x6c31b94af118646f4030804b00db5c1462f4061807231dc00d86370dda31bcba192728073005423f847d003618dca5788c325062324376875326da58dc251815d00723134030806d1912042cb538bed010e189c597406d809602a2030c13300730054338801b98ea316c00d8c950a5e194c00a91d90f3223648f58b8480371da4009801a804f14bc63a401b992a006c0138061002a2e140028399010631a40408c750e2600e429484350ff632442c3812680c30a0c0364027802a1c74041853b000603ac9a78c4b004e2f9423f80050ade18e46258c91017610cc2dd8b6f023e227c0624015987230ac03085b9185e2dcc376806f187601845ec860d002a30b2030c06f00c230ea037cc3900de30bc03b88d31d0230aa03bc06f27e62dca037c52f185d008e0118762809b0134a2a80af06b601bc03b816300c600240399217023101de1bd82fb00eb018c039921701950136a2a816f016e58ec153855f28a602bc1ad82831ec642bc0cf804d01165c82037d45500c3004c0074051831601fa027c1bf0382001c00f80530112158c08880d08093575c03c404787725724006404587a6110a01cc52902be129438282ed0ff6048c1ce91cf0fee21440ff40358066005c0098e1a806700cc00980c08067005c0138033187a057c31b84ad295e230c941833f173100ce00b80270dc618dc29683d500ee2ddc38287fa804f005c3ad803302be020c00d80df01e2014429d817b073219b401384f50072018401a8637267201141ea8b1e808b48e459d403582be01140238ce71a1600d459e40478a5a4efa022caeb15fe2a8401ac4a3016100ce00b8c51095a2dea013c0e5260609ca00bc013192218dc00b871d01be03ac0138c730c6e00cc6728add0dda036c651403387aa04dc57440278066307a00bcc7318ce14a4648973918b1003e041800f00e600d2007c01702fe009c00b81bf02ae020c00d8549009e15740b78185029e1b442f583b12c5e5094007819128aa0122013c01702ae020c0978549009e15740b78185029e1b440b380d10bd650940139455001e012201ec141027e009200bc073002d008e1c3807c802f055c04180632716005c01180fd2ce20392011c08300c6005c0ab938b029e006c29f815507620a9c0b48512802f055c041806327164d3c0a7801b002e14fc1d882a71c02155408a401782ae020c031938b02b21b449a7814f003605e47008e0d2b1e0c8c0079007030e4bbc0898114801b005c0064021a2b645640da9066803f06fc044807e803b391c15380e10142031a00bc01f00463e140d09042801b051c4f54007801a57dc1c98007002604b402e8085002e0102003c00d2bee0bcc1238393237e0ee402e801d02b6001c0f2817302f6563c116401d801a05dcafb400d848e0e4c00e8097025a03fc1298045004204bc00680af06b600f402380fb0106055c0ac8fd1026241bc3f481a5037e1544857809d02060f1c0b5842902a2029201ec0210eba030c75483d90079011e08b806e808b04cc0228c9118b202f46394045808a30e402281330e0204ec63a852f25f6316a022c1330e02018400e8393008e027c96b88c3237a190c04d8075021e011203ac6430e020114b5b8074808b1c049e48e830089027e03092d7119221ec465882f0c861d740a9815b0862027c05787290b66065c23e8444808f04cc3808c2b2d6e30ba00ec0130266007414a86370ca6028c05f8399238e05741d58047177d02feb7b8b828147007414a830b07325d0c8e3815d0ca6007431b80478a5e1e7200ec01d17ae068c3868cdd1ad6194c297925b1a8100760d1819d0dd202bc05180af034e068c0ce80bf008e2e4c00e8c2a817f170c2d980ff1782358c17483ab0c9a139c628819b11aa15c407487f91a9a0cdc38f81f30b5e02fc1fc40478b9a170c38086e90ca6094c29796ef24b623543fa87f910f61cac5d582e90756500419b80470be613f40908863063a1f540ee830c8147066405183ab1781069e0d1819d0dd202bc09d80a30b76321a0d1c013192906765968b2b0026067475a88c3237a139c597419d80262cbc1d58b0483371b2436891d28333194c2978cfe828f11bc66240cd831a52bc37684a32dad001e1ca8006808b011429b852f15b50116570852d15f100d60068013028d007e01181a3036e3df2007c0af001e00562838034801f006c1cc8083015e11940078013002a314463a8be116f6317c0479050802b02bc1a0804511821b840098015170a316c634860d17d50056057801306e2148c1a0804511821bdc37083990c6e005400f8b1f16421834587401f85d2033400f8bdf17c62f6c389896a819b30f46278bdd086e033200acb77160a08643ed8b74801f02bc2328769002a06640cd800f0eae30f46278ee1163e2ddc6298eb72de5066e0cc8757015e1c540ac8523002a020c1a08465033606749cb8ee118fe0cec634419d8a462eacad58b7d17263b64b95886b06063af20cdcb57166a2d1493e92e908ad0666057876918a2003c63a40af9d7602bc0cc8ebb0336004c0ab419b9dbe0cd4709801f1de106660998edf066a3aec05ecefd2d6d015e02b80bc802719e400940ab815602f2053c0a7017900ae01580bc813b027405e4041808202f204bc0970179013e02780bc800719e4001405580aa02f20cbc2a90179004633c80108043) (q (ReplayFast.packedGroup 6 0x33c00f937f009225b2004c003000e002400a809300160e0c00084f5005e156402e8e9d013e030432180cd007e48ba003c003000a044408e8001000e046c01280710012005404980730b4a0404282842701060062003c02300060014088800b070600240ad811d0026024c0038161031e014c0ae800f01ce142404380c1001a0264402805e801f000c00583830012001c0c7809302c214140074007800601cc002811100160e0c004815b023a004c096809302de001c04c801124520352008c003019e06fc09a814b01ee11ac4038620800b008c00180090126002c1c1800101a205d40b8800505e6006c008802b005e0432008c00b014600040528e9c800b000c0058383012605d4068816d0002035c00880050292033c01780168023000c04980d10002002c1c180d7001205d40b885b3002205a400180010126033c02084f51d3a002c05180b90e02014400a401b808a002a008c0930002002c1c1807b02c10026001818300120244311861b00160e0c00080a700c606240a68d3304de00c2004c0030126000400d80110006024c00d803700160e0c000805501920024089805700e602ca004d4610306002200dc0930002021c047805d1d3a0304b5b809e801b024c000805d0df5002e0058001012601740608087001a010c04f400d8002024c005803b07223a72005c0030016018401b809d0129002e0018037013a006c005800d01a6317c6288afd16f5006e000801b17d621a463a401b800604e4008c0f300820704055400d800600dc00a809d000a003400d816507c600446288c4f08f6314a008c00100862f84636839107a6004200dcdcd18790036001800b006e003462886bf189d003602187671d36317a005c00101b20eac0218b7a80030004005801300fa2c3c03688691645002e000800b165a01b45918043163d002e000806d165a332c00a81e7020d0026039800c800f000c009809a8003000c0008007005e01fa003c00300460bf4057835b000200240688195000e06140b7800b06fa02848b1400b800605bc0c281c1037e01cc02a805b003a00e40848b6505f6019cb7c40078006000401182fd001206540688073015e0d6c003800b0036026c09e401b80060bf41ad80af00e60004011800901a20654003800b22c6012c09e400b80ea01ac0658029020a12ec1c0400780060bf400480230002034403980af06b605e40b9801b000e002c0328047009a061c010401b85fa002401180af06b6000409e800301a2065c04d801a8047157407a401b8132458a000c01b0002008c3908087003600040118701004e31d4625876b11a649741a840278036000401187210b66009c06082fd0e421c043748007005a29e2013c01b0002008c38086e90e4216cc17e8027012e001c539802da202232443d80af0e51009e93180148047009c0168c9118921bbc32f8c730a56008c0038a810c8a0e2c77b86a8804731cc64882fd00462fa2016c003006e31a461f801524c6317a013c00300ee00dc04040018006006c25f808300f2005404985b305fa00040df81c1011200f4a438275011646a43778643259e016401a80850d51000600d84bf01260004054806e8037005401385b300361bbc01680330996020415180608067009c00d802d0b6631441518c728037000c08980930066001409580cf00360582019c003004e01bc63a8527094a1c2c049811305fa02bc6488e9d170a1ba400382e91506037400186e90b6621dc45a93f50e5a31fc27a8143028a0232013c06918d2000c29c803705fa01a400a809300de044c09a835b015e04ec9838027015a45840278032804f009c0374069805a01a400a402d800604ac01640698b6601a40438b8303ce31ca034c2fd015e1bbc04780690e5100b60018005019e00b2054c0b518d1029629780a50086128c9af80b8814b14bc06c8ee2810b197c32c8cfa80bb000c179804107220174042404b832e0262007c00f0095011e00780468147003c0764059801e0162050c00f2aa1027e0078124812b003c04a409d801e02a204dc00f0301025e0078ef2811f003c77e408b801e3a7a043c00f02650216007837a8107003c0774081801e324a03cc00f0a8101de0078c6a80df003c64a406d801e2cba030c00f18b9016e00783b880ab0ed4007c003001d014632181aa806b31d401a808f000e2f82027c003001e001c02a83b680970054213807302ee04040778018808b063463a4039830a57a200fc1c1003d00d66658c74806704d4a29971b02f9006e001802e803346847b684412361005e02880f88027000c0038139009e029a008c07322f90016094850f00fd000e0088013002a006c001800508ca005c37d84630181001600d8011002600140198715010601cc78440058022004c00a800517ba2f844b48bda800700440418013002a006c00192a701e2005c01a866d032639ea008c011002a006c628823518b9004600a801b00224db402d8015003618dca5788cb105e00e40088435008a230c941963702ba128c9b688c90dda1d4c054852f2d4e32040998b8717da5a349b28c89283e2cba008c01b0c6e52bc46191bd18ee01b400d8637002a52bc465888f007231dcb9185b30096018463780190f0e31b463986f700221b0a030c88f003618dc63b97230b664fe429b8c408097230c8de80e2807300e463b8cf108fa) (ReplayFast.packedGroup 1 0x24c0118001000606fc0048160800300040058383000a008c03980931a6600242d24003800600040058383000a008c0398007012600240b085a50382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32009 : (runProg 6 (evenMask 217) (s32009,get4 s32009 0) p32009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h110 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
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
  have good : Claims4 f s32009 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3583,Z7065,(R u1 Z6 1)⟩,⟨Z950,(R Z4572 u106 106),Z950,Z950⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z6178,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3784,(R Z7271 u64 64),(R u68 Z171 68)⟩,⟨Z1128,(R (R Z5124 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2034,(R (R Z5642 u32 32) u96 96),Z2034,Z2034⟩,⟨(R Z2881 u64 64),Z6424,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,Z7490,(R u65 Z422 65)⟩,⟨Z1300,(R Z5308 u126 126),Z1300,Z1300⟩,⟨(R Z2267 u48 48),(R (R Z5730 u109 109) u126 126),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3000 57),Z6646,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7753 u64 64),(R u78 Z692 78)⟩,⟨Z1499,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1499,Z1499⟩,⟨Z2582,Z5958,Z2582,Z2582⟩,⟨Z3258,Z6906,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7162 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4619,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R (R Z5564 u109 109) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6238,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3827,Z7302,(R Z249 u14 14)⟩,⟨Z1160,(R Z5206 u126 126),Z1160,Z1160⟩,⟨(R u57 Z2086 57),(R Z5659 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2907,Z6470,Z2907,Z2907⟩⟩,⟨⟨(R u15 Z505 15),(R Z4283 u109 109),(R Z7577 u64 64),(R u15 Z505 15)⟩,⟨Z1336,(R (R Z5343 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2321,(R Z5760 u106 106),Z2321,Z2321⟩,⟨Z3052,Z6702,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4456 u32 32) u96 96),(R Z7816 u64 64),(R u15 Z714 15)⟩,⟨(R u15 Z1567 15),(R Z5463 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2646,Z6022,Z2646,Z2646⟩,⟨Z3352,Z6929,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3694,Z7192,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),Z4696,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1937,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1937,Z1937⟩,⟨(R u53 Z2760 53),Z6305,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,Z3868,(R Z7387 u64 64),Z330⟩,⟨Z1192,(R (R Z5243 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2191,(R Z5679 u102 102),Z2191,Z2191⟩,⟨(R u121 Z2930 121),Z6526,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4328 u91 91),(R Z7632 u64 64),(R u4 Z561 4)⟩,⟨Z1394,(R Z5376 u106 106),Z1394,Z1394⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z5786 u106 106) u126 126),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3097,(R Z6763 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z4476 u102 102) u106 106),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u65 Z1689 65),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,Z6070,Z2675,Z2675⟩,⟨Z3422,Z6962,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3729,(R Z7226 u64 64),(R u4 Z153 4)⟩,⟨Z1093,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1093,Z1093⟩,⟨Z2007,(R (R Z5619 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u53 Z2821 53),Z6362,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4126,Z7456,(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),Z5267,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,(R Z5708 u106 106),Z2230,Z2230⟩,⟨Z2946,Z6578,Z2946,Z2946⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4372 u32 32) u96 96),Z7702,(R Z624 u14 14)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5412,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 Z2497 112),(R Z5823 u109 109),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R Z3180 u64 64),Z6836,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z895,Z4536,Z895,Z895⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5513 u32 32) u96 96) u109 109),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2700,Z6118,Z2700,Z2700⟩,⟨Z3531,(R Z7015 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R Z7081 u64 64),(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R (R Z4584 u106 106) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5542 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6188,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3791,(R Z7277 u64 64),(R u1 Z176 1)⟩,⟨Z1134,(R (R Z5130 u102 102) u109 109),Z1134,Z1134⟩,⟨Z2053,(R (R Z5646 u32 32) u96 96),Z2053,Z2053⟩,⟨Z2893,Z6438,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z430 65),Z4240,Z7509,(R u65 Z430 65)⟩,⟨Z1310,(R (R Z5319 u91 91) u109 109),Z1310,Z1310⟩,⟨(R u112 Z2275 112),Z5744,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3010 57),Z6653,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4436 u32 32) u96 96),(R Z7768 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1509,(R (R Z5443 u91 91) u102 102),Z1509,Z1509⟩,⟨Z2602,Z5974,Z2602,Z2602⟩,⟨Z3263,Z6910,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7176,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4634 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6254,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3833,(R Z7342 u64 64),(R u78 Z256 78)⟩,⟨Z1164,(R (R Z5214 u91 91) u109 109),Z1164,Z1164⟩,⟨(R u121 Z2125 121),(R (R (R Z5664 u102 102) u106 106) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,Z6484,Z2911,Z2911⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4298,Z7586,(R (R Z540 u79 79) u91 91)⟩,⟨Z1340,(R (R Z5348 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u15 Z2414 15),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3074 u64 64),(R Z6712 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4460 u32 32) u96 96),(R Z7831 u64 64),(R u15 Z718 15)⟩,⟨Z1571,(R (R Z5470 u91 91) u106 106),Z1571,Z1571⟩,⟨Z2660,Z6033,Z2660,Z2660⟩,⟨Z3359,Z6935,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7197,Z88⟩,⟨(R u117 Z1059 117),Z4708,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,(R (R Z5605 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2780 117),Z6322,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,Z7404,(R u4 Z335 4)⟩,⟨Z1205,(R Z5247 u102 102),Z1205,Z1205⟩,⟨Z2207,(R (R Z5686 u102 102) u109 109),Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z6534,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4340 u91 91) u109 109),(R Z7651 u64 64),(R u68 Z574 68)⟩,⟨Z1403,(R Z5382 u109 109),Z1403,Z1403⟩,⟨(R u112 (R u110 Z2484 110) 112),(R Z5792 u109 109),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3101,Z6786,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z825 1),(R Z4490 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R Z5496 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z6078,Z2680,Z2680⟩,⟨Z3470,Z6979,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3735,Z7241,(R u68 Z159 68)⟩,⟨Z1102,(R Z5099 u91 91),Z1102,Z1102⟩,⟨Z2012,(R (R (R Z5623 u32 32) u96 96) u126 126),Z2012,Z2012⟩,⟨(R u117 Z2835 117),Z6390,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4144 u102 102),Z7462,(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R Z5274 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,(R Z5716 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2950 57),Z6594,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4386,Z7713,(R u78 Z679 78)⟩,⟨Z1470,(R Z5422 u91 91),Z1470,Z1470⟩,⟨(R u112 Z2505 112),(R Z5834 u109 109),(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3211,(R Z6873 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z911,Z4544,Z911,Z911⟩,⟨Z1773,(R (R Z5518 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2705,Z6134,Z2705,Z2705⟩,⟨Z3543,(R Z7021 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,Z7112,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4599,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5550 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6208,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3801,Z7290,(R u65 Z208 65)⟩,⟨Z1141,(R Z5148 u106 106),Z1141,Z1141⟩,⟨Z2062,(R (R (R Z5650 u32 32) u96 96) u126 126),Z2062,Z2062⟩,⟨Z2898,(R Z6446 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z461 u14 14),(R Z4254 u91 91),Z7528,(R Z461 u14 14)⟩,⟨Z1316,(R Z5328 u102 102),Z1316,Z1316⟩,⟨(R u112 Z2287 112),Z5751,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 Z3014 57),(R Z6669 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4446 u32 32) u96 96),(R Z7796 u64 64),(R u15 Z706 15)⟩,⟨(R u78 Z1532 78),(R (R Z5451 u91 91) u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2609,Z5990,Z2609,Z2609⟩,⟨(R u112 Z3307 112),Z6915,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7181,(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4648 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6270,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3841,(R Z7361 u64 64),(R u15 Z289 15)⟩,⟨Z1176,Z5232,Z1176,Z1176⟩,⟨Z2145,(R (R (R Z5670 u102 102) u106 106) u126 126),Z2145,Z2145⟩,⟨(R u57 Z2918 57),Z6494,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4312,Z7597,(R (R Z545 u79 79) u91 91)⟩,⟨Z1347,(R (R Z5353 u102 102) u106 106),Z1347,Z1347⟩,⟨Z2418,(R Z5776 u106 106),Z2418,Z2418⟩,⟨Z3085,Z6725,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4464 u32 32) u96 96) u126 126),(R Z7841 u64 64),(R u15 Z722 15)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5476 u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2665,Z6042,Z2665,Z2665⟩,⟨Z3380,Z6939,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,Z7202,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z4728,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1986,Z1986⟩,⟨(R u53 Z2807 53),Z6338,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,Z7431,(R u4 Z345 4)⟩,⟨Z1212,(R Z5253 u102 102),Z1212,Z1212⟩,⟨Z2215,(R Z5698 u102 102),Z2215,Z2215⟩,⟨(R u121 Z2938 121),Z6546,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4350 u91 91),(R Z7677 u64 64),(R u68 Z583 68)⟩,⟨(R Z1419 u32 32),Z5403,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 Z2489 112),Z5802,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3105,Z6800,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4506 u102 102) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R (R Z5501 u91 91) u126 126),Z1726,Z1726⟩,⟨Z2690,Z6094,Z2690,Z2690⟩,⟨Z3489,(R Z6991 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,Z7248,(R u68 Z163 68)⟩,⟨Z1115,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1115,Z1115⟩,⟨Z2024,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2024,Z2024⟩,⟨(R u117 Z2845 117),Z6402,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,Z4166,(R Z7473 u64 64),Z387⟩,⟨(R u57 Z1251 57),Z5281,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2240,Z5721,Z2240,Z2240⟩,⟨(R u57 Z2954 57),Z6610,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4416 u126 126),(R Z7722 u64 64),(R u78 Z683 78)⟩,⟨Z1474,(R Z5430 u91 91),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5854,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3235 u64 64),Z6884,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z916,(R Z4554 u106 106),Z916,Z916⟩,⟨Z1788,(R (R Z5522 u102 102) u106 106),Z1788,Z1788⟩,⟨Z2713,Z6146,Z2713,Z2713⟩,⟨Z3548,(R Z7030 u64 64),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7128,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4608,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z5556,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z6224,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3808,Z7296,(R u65 Z218 65)⟩,⟨Z1155,Z5179,Z1155,Z1155⟩,⟨(R u112 Z2073 112),(R Z5654 u102 102),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2903,Z6454,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z472 78),Z4272,(R Z7556 u64 64),(R u78 Z472 78)⟩,⟨Z1329,Z5339,Z1329,Z1329⟩,⟨(R Z2316 u46 46),(R Z5756 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3028 121),Z6682,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4450 u32 32) u96 96),Z7805,(R u15 Z710 15)⟩,⟨Z1553,(R Z5455 u91 91),Z1553,Z1553⟩,⟨Z2623,Z6002,Z2623,Z2623⟩,⟨Z3337,Z6923,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,(R Z7187 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z4683,Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),(R Z6290 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z317,Z3860,Z7367,Z317⟩,⟨Z1180,(R (R Z5238 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2159 u46 46),(R Z5675 u102 102),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2926 57),Z6510,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7617 u64 64),(R u4 Z554 4)⟩,⟨Z1364,(R Z5365 u109 109),Z1364,Z1364⟩,⟨(R u112 Z2432 112),(R (R Z5781 u106 106) u126 126),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3093,Z6740,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4468 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5480 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2669,Z6054,Z2669,Z2669⟩,⟨Z3415,Z6944,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3724,Z7218,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,Z5064,Z1082,Z1082⟩,⟨Z2001,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2001,Z2001⟩,⟨(R u53 Z2817 53),(R Z6348 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,Z7445,(R u4 Z352 4)⟩,⟨Z1224,(R Z5258 u106 106),Z1224,Z1224⟩,⟨Z2221,(R Z5702 u102 102),Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z6564,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4362 u91 91) u126 126),Z7688,(R u68 Z590 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5407,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R u110 Z2493 110) 112),Z5813,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6823,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,(R Z4516 u106 106),Z882,Z882⟩,⟨Z1736,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1736,Z1736⟩,⟨Z2694,(R Z6100 u64 64),Z2694,Z2694⟩,⟨Z3498,(R Z7008 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,Z7260,(R u68 Z167 68)⟩,⟨Z1124,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1124,Z1124⟩,⟨Z2028,(R (R Z5638 u32 32) u96 96),Z2028,Z2028⟩,⟨Z2859,Z6414,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4202 u32 32) u96 96),(R Z7482 u64 64),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R Z5291 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z5726 u109 109),Z2256,Z2256⟩,⟨(R u121 Z2976 121),(R Z6628 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z4424 u32 32) u96 96) u102 102),Z7733,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1495,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5866 u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3247,(R Z6900 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z938,(R (R Z4560 u106 106) u109 109),Z938,Z938⟩,⟨Z1805,(R Z5529 u102 102),Z1805,Z1805⟩,⟨Z2717,(R Z6166 u64 64),Z2717,Z2717⟩,⟨Z3575,Z7037,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z7071,(R u1 Z8 1)⟩,⟨Z956,(R Z4574 u106 106),Z956,Z956⟩,⟨Z1816,Z5536,Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z6182,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3786,Z7272,(R u68 Z172 68)⟩,⟨Z1129,(R (R (R Z5125 u32 32) u96 96) u126 126),Z1129,Z1129⟩,⟨Z2040,(R (R Z5643 u32 32) u96 96),Z2040,Z2040⟩,⟨(R Z2883 u64 64),Z6425,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4224 u109 109),Z7492,(R u65 Z424 65)⟩,⟨Z1302,(R Z5310 u126 126),Z1302,Z1302⟩,⟨(R Z2268 u48 48),(R Z5731 u109 109),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 Z3001 57),(R Z6649 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z7758 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1500,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1500,Z1500⟩,⟨Z2585,Z5962,Z2585,Z2585⟩,⟨Z3259,Z6907,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7171 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4620,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z5576,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6242,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3828,Z7304,(R Z250 u14 14)⟩,⟨Z1161,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1161,Z1161⟩,⟨(R u57 Z2089 57),(R Z5660 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,Z6471,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z512 15),Z4290,Z7578,(R u15 Z512 15)⟩,⟨Z1337,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1337,Z1337⟩,⟨Z2401,(R (R Z5763 u106 106) u109 109),Z2401,Z2401⟩,⟨Z3068,(R Z6706 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4457 u32 32) u96 96),Z7821,(R u15 Z715 15)⟩,⟨Z1568,(R (R Z5464 u91 91) u106 106),Z1568,Z1568⟩,⟨Z2649,(R Z6026 u64 64),Z2649,Z2649⟩,⟨Z3353,(R Z6931 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,Z7193,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),Z4700,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u46 46),(R (R Z5602 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2761 53),Z6306,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3873,Z7389,(R Z332 u79 79)⟩,⟨Z1195,(R (R Z5244 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2194,(R (R Z5681 u102 102) u109 109),Z2194,Z2194⟩,⟨(R u121 Z2931 121),(R Z6529 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4330 u91 91) u106 106),Z7641,(R u4 Z563 4)⟩,⟨Z1396,(R Z5379 u106 106),Z1396,Z1396⟩,⟨(R u112 (R u110 Z2481 110) 112),(R Z5787 u106 106),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3098,Z6770,Z3098,Z3098⟩⟩,⟨⟨Z811,(R Z4480 u102 102),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5487 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,Z6074,Z2677,Z2677⟩,⟨Z3424,Z6965,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3730,Z7235,(R u4 Z154 4)⟩,⟨Z1097,(R (R Z5090 u91 91) u102 102),Z1097,Z1097⟩,⟨Z2008,(R (R Z5620 u32 32) u96 96),Z2008,Z2008⟩,⟨(R u53 Z2822 53),Z6370,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4138 u32 32) u96 96),Z7458,(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),(R Z5268 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2233,(R (R Z5709 u106 106) u109 109),Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z6582,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4374 u102 102),(R Z7704 u64 64),(R u78 Z631 78)⟩,⟨(R Z1446 u96 96),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2498 112),(R (R Z5826 u109 109) u126 126),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6838 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z897,Z4538,Z897,Z897⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5515 u32 32) u96 96),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2701,Z6122,Z2701,Z2701⟩,⟨Z3536,Z7016,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R Z7094 u64 64),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R Z4586 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5547 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6194,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3794,Z7280,(R u1 Z180 1)⟩,⟨Z1135,(R Z5135 u102 102),Z1135,Z1135⟩,⟨(R Z2055 u48 48),(R (R Z5647 u32 32) u96 96),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2895,Z6440,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),Z4244,(R Z7511 u64 64),(R u65 Z431 65)⟩,⟨Z1311,(R Z5324 u91 91),Z1311,Z1311⟩,⟨Z2276,(R Z5745 u126 126),Z2276,Z2276⟩,⟨(R u57 Z3011 57),Z6654,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z4437 u32 32) u96 96) u109 109),Z7773,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1518,(R (R (R Z5444 u91 91) u102 102) u106 106),Z1518,Z1518⟩,⟨Z2606,Z5978,Z2606,Z2606⟩,⟨Z3295,Z6911,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7177,(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4640 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z6258,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3835,Z7343,(R u78 Z262 78)⟩,⟨Z1165,(R (R Z5220 u91 91) u126 126),Z1165,Z1165⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5667 u102 102) u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2914 57),Z6486,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4303,(R Z7587 u64 64),(R Z541 u79 79)⟩,⟨Z1342,(R (R Z5349 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2415,(R (R Z5767 u106 106) u109 109),Z2415,Z2415⟩,⟨(R Z3075 u64 64),Z6714,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4461 u32 32) u96 96) u126 126),(R Z7832 u64 64),(R u15 Z719 15)⟩,⟨(R u15 Z1572 15),(R (R (R Z5471 u91 91) u106 106) u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2661,Z6034,Z2661,Z2661⟩,⟨Z3373,Z6936,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,Z7199,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4714 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1981,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1981,Z1981⟩,⟨(R u117 Z2783 117),Z6326,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,Z7412,(R u4 Z339 4)⟩,⟨(R Z1207 u32 32),(R (R Z5248 u102 102) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2210,(R Z5693 u102 102),Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z6538,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4345 u91 91),(R Z7659 u64 64),(R u68 Z577 68)⟩,⟨Z1404,Z5389,Z1404,Z1404⟩,⟨(R u112 Z2485 112),(R Z5793 u109 109),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3102,Z6787,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z840 65),(R Z4494 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5497 u91 91) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,Z6082,Z2681,Z2681⟩,⟨Z3471,(R Z6981 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,Z7243,(R u68 Z160 68)⟩,⟨Z1103,(R (R Z5102 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2018,(R (R Z5624 u32 32) u96 96),Z2018,Z2018⟩,⟨(R u117 Z2836 117),Z6394,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4148,(R Z7467 u64 64),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R (R Z5275 u106 106) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R Z5717 u109 109),Z2237,Z2237⟩,⟨(R u57 Z2951 57),(R Z6600 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4398,Z7715,(R u78 Z680 78)⟩,⟨Z1471,(R (R Z5423 u91 91) u109 109),Z1471,Z1471⟩,⟨Z2507,(R (R Z5835 u109 109) u126 126),Z2507,Z2507⟩,⟨(R Z3232 u64 64),(R Z6877 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z913,(R Z4546 u126 126),Z913,Z913⟩,⟨Z1777,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1777,Z1777⟩,⟨Z2706,Z6138,Z2706,Z2706⟩,⟨Z3545,Z7025,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3599,(R Z7117 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z4600,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5551 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z6210,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R Z7291 u64 64),(R u65 Z212 65)⟩,⟨Z1146,(R (R Z5149 u106 106) u109 109),Z1146,Z1146⟩,⟨(R u112 Z2064 112),(R (R Z5651 u32 32) u96 96),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2899,(R Z6447 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4262 u32 32) u96 96),(R Z7530 u64 64),(R Z462 u14 14)⟩,⟨Z1325,Z5329,Z1325,Z1325⟩,⟨(R Z2292 u106 106),(R Z5752 u126 126),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3015 57),(R Z6670 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4447 u32 32) u96 96),Z7797,(R u15 Z707 15)⟩,⟨(R u78 Z1534 78),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2610,Z5994,Z2610,Z2610⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z6916 u64 64),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3680,Z7182,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z4674,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z6274,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z290 15),Z3854,Z7362,(R u15 Z290 15)⟩,⟨Z1177,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1177,Z1177⟩,⟨Z2151,(R (R Z5671 u102 102) u106 106),Z2151,Z2151⟩,⟨(R u57 Z2920 57),Z6501,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4314 u91 91),Z7598,Z546⟩,⟨Z1349,(R Z5354 u102 102),Z1349,Z1349⟩,⟨(R u15 Z2419 15),(R Z5778 u106 106),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3086,Z6728,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4465 u32 32) u96 96),(R Z7842 u64 64),(R u15 Z723 15)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5477 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2666,Z6046,Z2666,Z2666⟩,⟨Z3384,Z6940,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,Z7208,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R Z4730 u126 126),Z1076,Z1076⟩,⟨Z1995,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1995,Z1995⟩,⟨(R u53 Z2808 53),Z6342,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,(R Z7433 u64 64),(R u4 Z346 4)⟩,⟨Z1215,(R Z5254 u102 102),Z1215,Z1215⟩,⟨Z2216,(R Z5699 u102 102),Z2216,Z2216⟩,⟨(R u121 Z2939 121),Z6550,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4352 u91 91),(R Z7681 u64 64),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),Z5404,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2490 112),(R Z5805 u126 126),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6803,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4508 u102 102) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R Z5502 u91 91),Z1729,Z1729⟩,⟨Z2691,(R Z6097 u64 64),Z2691,Z2691⟩,⟨Z3493,Z6998,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,Z7254,(R u68 Z164 68)⟩,⟨Z1116,(R (R Z5116 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2025,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2025,Z2025⟩,⟨(R u117 Z2846 117),Z6406,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4174,Z7476,(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5283 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z5722,Z2241,Z2241⟩,⟨(R u57 Z2955 57),Z6618,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z4421 u32 32) u96 96) u102 102),Z7724,(R u110 (R u78 Z685 78) 110)⟩,⟨Z1475,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5855 u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3237,Z6886,Z3237,Z3237⟩⟩,⟨⟨Z917,(R Z4555 u106 106),Z917,Z917⟩,⟨Z1789,(R Z5523 u102 102),Z1789,Z1789⟩,⟨Z2714,Z6150,Z2714,Z2714⟩,⟨Z3550,Z7034,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7136 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4612,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z5557 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z6226,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3809,Z7298,(R u65 Z219 65)⟩,⟨Z1156,(R (R Z5195 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u112 Z2076 112),(R (R Z5655 u102 102) u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2904,Z6462,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z478 78),(R Z4274 u106 106),(R Z7566 u64 64),(R u78 Z478 78)⟩,⟨Z1330,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1330,Z1330⟩,⟨(R Z2318 u46 46),(R Z5757 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3036 121),(R Z6685 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4451 u32 32) u96 96),Z7806,(R u15 Z711 15)⟩,⟨Z1564,(R (R Z5456 u91 91) u109 109),Z1564,Z1564⟩,⟨Z2634,Z6006,Z2634,Z2634⟩,⟨Z3339,Z6924,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,Z7189,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),Z4684,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z6294,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z323,Z3861,(R Z7369 u64 64),Z323⟩,⟨Z1181,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1181,Z1181⟩,⟨(R Z2161 u46 46),(R Z5676 u102 102),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2927 57),Z6514,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4322 u91 91) u102 102),Z7620,(R u4 Z555 4)⟩,⟨Z1365,Z5368,Z1365,Z1365⟩,⟨(R u112 Z2433 112),(R Z5782 u106 106),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3094,Z6742,Z3094,Z3094⟩⟩,⟨⟨Z758,(R Z4470 u102 102),Z758,Z758⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5482 u91 91) u109 109),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2671,Z6058,Z2671,Z2671⟩,⟨Z3417,(R Z6945 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3725,Z7220,(R u4 Z145 4)⟩,⟨Z1087,(R Z5065 u109 109),Z1087,Z1087⟩,⟨Z2003,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z6350,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,Z7447,(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R Z5260 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2222,(R Z5704 u102 102),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z6566 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4364 u91 91) u126 126),Z7694,(R u68 Z592 68)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5408,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z5814 u126 126),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6826,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,Z4520,Z885,Z885⟩,⟨Z1738,(R (R Z5510 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2697,Z6106,Z2697,Z2697⟩,⟨Z3500,Z7009,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,Z7262,(R u68 Z168 68)⟩,⟨Z1125,(R (R Z5121 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2029,(R (R Z5639 u32 32) u96 96),Z2029,Z2029⟩,⟨Z2865,Z6416,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4204 u32 32) u96 96),Z7486,(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5302,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z5727 u109 109),Z2258,Z2258⟩,⟨(R u121 Z2981 121),Z6630,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4426 u32 32) u96 96),(R Z7740 u64 64),(R u78 Z689 78)⟩,⟨Z1496,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1496,Z1496⟩,⟨Z2560,(R Z5868 u126 126),Z2560,Z2560⟩,⟨Z3255,Z6901,Z3255,Z3255⟩⟩,⟨⟨Z940,(R Z4566 u106 106),Z940,Z940⟩,⟨Z1808,(R (R Z5530 u102 102) u126 126),Z1808,Z1808⟩,⟨Z2718,(R Z6168 u64 64),Z2718,Z2718⟩,⟨Z3577,Z7038,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,Z7076,(R u1 Z9 1)⟩,⟨(R Z964 u91 91),(R Z4579 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,Z5539,Z1817,Z1817⟩,⟨(R u53 Z2726 53),Z6184,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3787,Z7275,(R u68 Z173 68)⟩,⟨Z1130,(R (R Z5126 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2046,(R (R Z5644 u32 32) u96 96),Z2046,Z2046⟩,⟨Z2891,Z6426,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z427 65),Z4232,(R Z7500 u64 64),(R u65 Z427 65)⟩,⟨Z1305,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1305,Z1305⟩,⟨(R u112 Z2273 112),Z5738,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3002 57),(R Z6650 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7762 u64 64),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1505,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1505,Z1505⟩,⟨Z2600,Z5966,Z2600,Z2600⟩,⟨Z3260,Z6908,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7172 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4628 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z5582 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6246,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,Z3829,(R Z7306 u64 64),Z251⟩,⟨Z1162,(R (R Z5210 u91 91) u102 102),Z1162,Z1162⟩,⟨(R u57 Z2095 57),(R (R Z5661 u102 102) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2909,Z6474,Z2909,Z2909⟩⟩,⟨⟨Z517,Z4291,Z7579,Z517⟩,⟨Z1338,(R (R Z5346 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2412,(R (R Z5764 u106 106) u109 109),Z2412,Z2412⟩,⟨Z3072,(R Z6708 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4458 u32 32) u96 96),(R Z7822 u64 64),(R u15 Z716 15)⟩,⟨(R u15 Z1569 15),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2658,(R Z6028 u64 64),Z2658,Z2658⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3707,Z7194,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4702 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),(R (R Z5603 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2762 53),Z6310,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3874,(R Z7396 u64 64),(R Z333 u79 79)⟩,⟨Z1198,(R (R (R Z5245 u32 32) u96 96) u126 126),Z1198,Z1198⟩,⟨Z2196,(R (R Z5682 u102 102) u109 109),Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R Z6530 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4334 u91 91),(R Z7642 u64 64),(R u4 Z564 4)⟩,⟨Z1397,(R (R Z5380 u106 106) u126 126),Z1397,Z1397⟩,⟨(R u112 (R u110 Z2482 110) 112),(R (R Z5788 u106 106) u126 126),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3099,Z6781,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4482 u102 102) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5494 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2678,Z6076,Z2678,Z2678⟩,⟨Z3445,Z6968,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3732,(R Z7237 u64 64),(R u4 Z157 4)⟩,⟨Z1098,(R (R Z5092 u91 91) u106 106),Z1098,Z1098⟩,⟨Z2009,(R (R Z5621 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u117 Z2833 117),Z6372,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4140 u32 32) u96 96),(R Z7460 u64 64),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),(R (R Z5269 u106 106) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2234,(R Z5714 u106 106),Z2234,Z2234⟩,⟨(R u57 Z2948 57),Z6590,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4378,Z7709,(R u78 Z633 78)⟩,⟨Z1447,(R (R Z5419 u91 91) u102 102),Z1447,Z1447⟩,⟨(R u112 Z2499 112),(R Z5829 u109 109),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R Z3183 u46 46),Z6845,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z901,Z4540,Z901,Z901⟩,⟨Z1765,(R (R Z5516 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2703,Z6126,Z2703,Z2703⟩,⟨Z3538,Z7019,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,Z7096,(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z4588 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5548 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6202,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3797,(R Z7282 u64 64),(R u65 Z202 65)⟩,⟨Z1136,(R Z5137 u102 102),Z1136,Z1136⟩,⟨(R Z2056 u48 48),(R (R (R Z5648 u32 32) u96 96) u126 126),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2896,Z6442,Z2896,Z2896⟩⟩,⟨⟨Z436,(R Z4248 u126 126),(R Z7521 u64 64),Z436⟩,⟨Z1312,(R Z5326 u91 91),Z1312,Z1312⟩,⟨Z2278,Z5746,Z2278,Z2278⟩,⟨(R u57 Z3012 57),Z6662,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z4438 u32 32) u96 96) u109 109),Z7788,(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5445 u91 91) u102 102),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2607,Z5982,Z2607,Z2607⟩,⟨(R u112 Z3296 112),Z6912,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z7179,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z4642 u109 109) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z6262,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3837,Z7350,(R u78 Z268 78)⟩,⟨Z1169,(R (R Z5222 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2138,(R (R Z5668 u102 102) u106 106),Z2138,Z2138⟩,⟨(R u57 Z2916 57),(R Z6490 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4309,Z7588,(R Z543 u91 91)⟩,⟨Z1343,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1343,Z1343⟩,⟨(R u15 Z2416 15),(R Z5774 u106 106),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3076,Z6716,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z720 15),(R (R (R Z4462 u32 32) u96 96) u126 126),(R Z7836 u64 64),(R u15 Z720 15)⟩,⟨(R u15 Z1573 15),(R (R Z5472 u91 91) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2662,Z6036,Z2662,Z2662⟩,⟨Z3375,Z6937,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,Z7200,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4724 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1982,(R (R Z5607 u32 32) u96 96),Z1982,Z1982⟩,⟨(R u117 Z2786 117),Z6329,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,Z7420,(R u4 Z340 4)⟩,⟨(R Z1208 u32 32),(R Z5249 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2212,(R Z5694 u102 102),Z2212,Z2212⟩,⟨(R u121 Z2936 121),Z6542,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4346 u91 91),(R Z7666 u64 64),(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),(R Z5391 u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2487 112),(R (R Z5794 u109 109) u126 126),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3103,Z6790,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z843 65),(R Z4496 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5498 u91 91),Z1712,Z1712⟩,⟨Z2683,Z6090,Z2683,Z2683⟩,⟨Z3472,Z6986,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,Z7245,(R u68 Z161 68)⟩,⟨Z1113,(R Z5103 u102 102),Z1113,Z1113⟩,⟨Z2021,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2021,Z2021⟩,⟨(R u117 Z2843 117),(R Z6398 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4150 u106 106),Z7468,(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R Z5276 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z5719,Z2238,Z2238⟩,⟨(R u57 Z2952 57),Z6602,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4406,(R Z7717 u64 64),(R u78 Z681 78)⟩,⟨Z1472,(R Z5428 u91 91),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5836 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3233 u64 64),(R Z6882 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z914,(R Z4548 u126 126),Z914,Z914⟩,⟨Z1782,(R (R Z5520 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2709,Z6140,Z2709,Z2709⟩,⟨Z3546,(R Z7026 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7119,(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z4604,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z5553,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z6214,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3805,(R Z7292 u64 64),(R u65 Z213 65)⟩,⟨Z1151,(R Z5156 u106 106),Z1151,Z1151⟩,⟨(R u112 Z2065 112),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2901,(R Z6448 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z464,(R (R Z4263 u32 32) u96 96),(R Z7538 u64 64),Z464⟩,⟨Z1326,Z5331,Z1326,Z1326⟩,⟨Z2306,(R (R Z5753 u106 106) u109 109),Z2306,Z2306⟩,⟨(R u121 Z3026 121),(R Z6672 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4448 u32 32) u96 96),Z7800,(R u15 Z708 15)⟩,⟨(R u78 Z1543 78),(R (R Z5453 u91 91) u102 102),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2611,Z5998,Z2611,Z2611⟩,⟨Z3317,Z6917,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,Z7183,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z4676,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z6282,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3858,Z7364,(R u15 Z301 15)⟩,⟨Z1178,(R (R Z5236 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2156,(R (R Z5672 u102 102) u109 109),Z2156,Z2156⟩,⟨(R u57 Z2921 57),Z6502,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4318 u32 32) u91 91) u96 96),Z7599,(R u4 Z548 4)⟩,⟨Z1358,(R (R Z5361 u102 102) u126 126),Z1358,Z1358⟩,⟨(R u15 Z2420 15),(R Z5779 u106 106),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3088,(R Z6730 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4466 u32 32) u96 96),(R Z7847 u64 64),(R u15 Z724 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5478 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2667,Z6050,Z2667,Z2667⟩,⟨Z3412,Z6941,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,Z7216,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1077,(R Z4732 u126 126),Z1077,Z1077⟩,⟨Z1998,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1998,Z1998⟩,⟨(R u53 Z2809 53),(R Z6345 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,Z7441,(R u4 Z347 4)⟩,⟨Z1218,(R (R Z5256 u102 102) u126 126),Z1218,Z1218⟩,⟨Z2219,(R (R Z5700 u102 102) u126 126),Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z6558,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4354 u91 91),(R Z7686 u64 64),(R u68 Z587 68)⟩,⟨Z1435,Z5405,Z1435,Z1435⟩,⟨(R u112 (R u110 Z2491 110) 112),Z5806,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z859,(R Z4510 u102 102),Z859,Z859⟩,⟨Z1734,(R (R Z5504 u91 91) u126 126),Z1734,Z1734⟩,⟨Z2692,(R Z6098 u64 64),Z2692,Z2692⟩,⟨Z3495,(R Z7000 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R Z7256 u64 64),(R u68 Z165 68)⟩,⟨Z1119,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1119,Z1119⟩,⟨Z2026,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z2026,Z2026⟩,⟨(R u117 Z2847 117),Z6410,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4182 u126 126),(R Z7478 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5286 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z5723 u126 126),Z2242,Z2242⟩,⟨(R u57 Z2956 57),Z6622,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4422 u32 32) u96 96) u102 102),(R Z7731 u64 64),(R u78 Z686 78)⟩,⟨Z1485,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5856,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3244,Z6895,Z3244,Z3244⟩⟩,⟨⟨Z926,(R Z4556 u106 106),Z926,Z926⟩,⟨Z1790,(R (R Z5524 u102 102) u109 109),Z1790,Z1790⟩,⟨Z2715,Z6158,Z2715,Z2715⟩,⟨Z3566,(R Z7035 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7142,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z4614 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z5560 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R Z6232 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z3823,Z7299,Z225⟩,⟨Z1157,(R Z5196 u102 102),Z1157,Z1157⟩,⟨(R Z2079 u102 102),(R Z5657 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2905,Z6468,Z2905,Z2905⟩⟩,⟨⟨(R Z490 u106 106),(R Z4275 u106 106),Z7567,(R Z490 u106 106)⟩,⟨Z1334,(R (R Z5341 u32 32) u96 96),Z1334,Z1334⟩,⟨(R Z2319 u46 46),(R Z5758 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3037 121),(R Z6686 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4452 u32 32) u96 96),(R Z7807 u64 64),(R u15 Z712 15)⟩,⟨(R u15 Z1565 15),(R Z5461 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2635,Z6010,Z2635,Z2635⟩,⟨Z3341,Z6925,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,Z7190,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4688 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R (R Z5598 u32 32) u96 96) u106 106),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2758 53),Z6298,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3862,(R Z7376 u64 64),(R Z328 u79 79)⟩,⟨Z1182,(R (R Z5241 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2162 u46 46),(R Z5677 u102 102),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2928 57),Z6522,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4324 u91 91) u102 102),(R Z7622 u64 64),(R u4 Z557 4)⟩,⟨Z1366,(R Z5371 u126 126),Z1366,Z1366⟩,⟨(R u112 Z2435 112),(R Z5783 u106 106),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3095,Z6749,Z3095,Z3095⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4472 u102 102),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1659,(R (R Z5483 u91 91) u109 109),Z1659,Z1659⟩,⟨Z2672,Z6062,Z2672,Z2672⟩,⟨Z3418,Z6953,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3726,Z7222,(R u4 Z147 4)⟩,⟨Z1088,(R (R Z5075 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2004,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2004,Z2004⟩,⟨(R u53 Z2819 53),Z6354,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3914 u91 91),Z7450,(R u68 Z361 68)⟩,⟨(R Z1230 u96 96),Z5265,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2224,(R (R Z5705 u102 102) u126 126),Z2224,Z2224⟩,⟨(R u121 Z2944 121),(R Z6568 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,(R Z4368 u91 91),(R Z7696 u64 64),Z599⟩,⟨(R (R Z1443 u91 91) u96 96),Z5409,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z5815,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z887,(R Z4524 u109 109),Z887,Z887⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2698,Z6110,Z2698,Z2698⟩,⟨Z3501,Z7010,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,Z7263,(R u68 Z169 68)⟩,⟨Z1126,(R (R Z5122 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2030,(R (R Z5640 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2878,Z6418,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4208 u102 102),(R Z7487 u64 64),(R u65 Z418 65)⟩,⟨Z1288,Z5303,Z1288,Z1288⟩,⟨(R Z2264 u48 48),(R Z5728 u109 109),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6634,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4428 u32 32) u96 96),Z7745,(R u78 Z690 78)⟩,⟨Z1497,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1497,Z1497⟩,⟨Z2576,Z5923,Z2576,Z2576⟩,⟨Z3256,Z6902,Z3256,Z3256⟩⟩,⟨⟨Z941,(R Z4567 u106 106),Z941,Z941⟩,⟨Z1813,(R Z5531 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z6170,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3579,Z7042,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3589,Z7079,(R u1 Z10 1)⟩,⟨Z966,(R (R Z4582 u106 106) u126 126),Z966,Z966⟩,⟨Z1818,(R Z5540 u126 126),Z1818,Z1818⟩,⟨(R u53 Z2727 53),Z6186,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3789,Z7276,(R u68 Z174 68)⟩,⟨Z1132,(R (R Z5128 u102 102) u106 106),Z1132,Z1132⟩,⟨(R Z2052 u48 48),(R (R (R Z5645 u32 32) u96 96) u126 126),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2892,Z6430,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z428 65),Z4236,Z7506,(R u65 Z428 65)⟩,⟨Z1308,(R (R Z5315 u91 91) u102 102),Z1308,Z1308⟩,⟨(R u112 Z2274 112),(R Z5741 u126 126),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3003 57),(R Z6652 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4434 u32 32) u96 96),(R Z7767 u64 64),(R u78 Z695 78)⟩,⟨Z1507,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1507,Z1507⟩,⟨Z2601,Z5970,Z2601,Z2601⟩,⟨Z3261,Z6909,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7173,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4632 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z5585,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6250,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3830,Z7340,(R Z254 u14 14)⟩,⟨Z1163,(R (R Z5212 u91 91) u106 106),Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R (R Z5663 u102 102) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z6482,Z2910,Z2910⟩⟩,⟨⟨Z523,Z4296,Z7580,Z523⟩,⟨Z1339,(R (R Z5347 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2413,(R (R Z5765 u106 106) u109 109),Z2413,Z2413⟩,⟨(R Z3073 u64 64),(R Z6710 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4459 u32 32) u96 96),Z7830,(R u15 Z717 15)⟩,⟨(R u15 Z1570 15),(R (R Z5468 u91 91) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2659,Z6030,Z2659,Z2659⟩,⟨Z3357,Z6934,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3708,Z7196,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4704 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1949 u46 46),(R (R Z5604 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2763 53),Z6318,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,Z3875,(R Z7397 u64 64),Z334⟩,⟨(R Z1203 u32 32),(R (R Z5246 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R (R (R Z5685 u102 102) u109 109) u126 126),Z2198,Z2198⟩,⟨(R u121 Z2933 121),(R Z6532 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4336 u91 91),Z7649,(R u4 Z566 4)⟩,⟨Z1398,(R Z5381 u106 106),Z1398,Z1398⟩,⟨(R u112 (R u110 Z2483 110) 112),(R Z5790 u109 109),(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,⟨Z3100,Z6783,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4484 u102 102) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5495 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,Z6077,Z2679,Z2679⟩,⟨Z3467,(R Z6970 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,Z7238,(R u4 Z158 4)⟩,⟨Z1101,(R (R Z5094 u91 91) u109 109),Z1101,Z1101⟩,⟨Z2010,(R (R Z5622 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u117 Z2834 117),Z6378,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4142 u102 102),Z7461,(R u68 Z373 68)⟩,⟨Z1235,(R Z5272 u106 106),Z1235,Z1235⟩,⟨Z2235,(R (R Z5715 u106 106) u126 126),Z2235,Z2235⟩,⟨(R u57 Z2949 57),Z6592,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4382 u106 106),(R Z7711 u64 64),(R (R Z651 u79 79) u109 109)⟩,⟨Z1469,(R Z5420 u91 91),Z1469,Z1469⟩,⟨(R u112 Z2500 112),(R (R Z5830 u109 109) u126 126),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6847 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z908,Z4543,Z908,Z908⟩,⟨Z1771,(R (R Z5517 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2704,Z6130,Z2704,Z2704⟩,⟨Z3540,Z7020,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,Z7098,(R u1 Z14 1)⟩,⟨Z970,(R Z4592 u109 109),Z970,Z970⟩,⟨(R u4 Z1828 4),(R (R Z5549 u106 106) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z6206,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3799,Z7284,(R u65 Z206 65)⟩,⟨Z1139,Z5139,Z1139,Z1139⟩,⟨(R u112 Z2061 112),(R (R Z5649 u32 32) u96 96),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2897,(R Z6445 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z440,Z4252,Z7522,Z440⟩,⟨Z1313,(R (R Z5327 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u112 Z2285 112),(R Z5750 u126 126),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 Z3013 57),Z6666,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z7795 u64 64),(R u78 Z699 78)⟩,⟨Z1531,(R (R (R Z5446 u91 91) u102 102) u109 109),Z1531,Z1531⟩,⟨Z2608,Z5986,Z2608,Z2608⟩,⟨(R u112 Z3298 112),Z6914,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z7180,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z4644 u109 109) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6266,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3839,(R Z7352 u64 64),(R Z277 u102 102)⟩,⟨Z1172,(R Z5227 u109 109),Z1172,Z1172⟩,⟨Z2140,(R (R Z5669 u102 102) u106 106),Z2140,Z2140⟩,⟨(R u57 Z2917 57),(R Z6492 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4310,(R Z7596 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨Z1346,(R (R Z5351 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u15 Z2417 15),(R Z5775 u106 106),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3078 u64 64),Z6724,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R (R (R Z4463 u32 32) u96 96) u126 126),Z7840,(R u15 Z721 15)⟩,⟨Z1594,(R (R Z5473 u91 91) u109 109),Z1594,Z1594⟩,⟨Z2663,Z6038,Z2663,Z2663⟩,⟨Z3376,Z6938,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R Z7201 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z4727,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1984,Z1984⟩,⟨Z2806,Z6330,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),Z3880,Z7428,(R u4 Z341 4)⟩,⟨Z1209,(R (R Z5250 u102 102) u109 109),Z1209,Z1209⟩,⟨Z2213,(R Z5695 u102 102),Z2213,Z2213⟩,⟨(R u121 Z2937 121),Z6544,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4348 u91 91),(R Z7672 u64 64),(R u68 Z581 68)⟩,⟨Z1418,(R Z5392 u109 109),Z1418,Z1418⟩,⟨(R u112 Z2488 112),(R Z5795 u109 109),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3104,(R Z6792 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z845 65),(R Z4504 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,(R Z5500 u91 91),Z1720,Z1720⟩,⟨Z2689,Z6092,Z2689,Z2689⟩,⟨Z3488,Z6989,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R Z7247 u64 64),(R u68 Z162 68)⟩,⟨Z1114,(R Z5107 u109 109),Z1114,Z1114⟩,⟨Z2023,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2023,Z2023⟩,⟨(R u117 Z2844 117),(R Z6400 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z384,(R Z4160 u109 109),Z7471,Z384⟩,⟨(R u57 Z1250 57),(R Z5277 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2239,Z5720,Z2239,Z2239⟩,⟨(R u57 Z2953 57),Z6606,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4414 u126 126),Z7720,(R u110 (R u78 Z682 78) 110)⟩,⟨Z1473,(R (R Z5429 u91 91) u126 126),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5837 u109 109) u126 126),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3234 u64 64),(R Z6883 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z915,Z4552,Z915,Z915⟩,⟨Z1787,(R Z5521 u102 102),Z1787,Z1787⟩,⟨Z2710,Z6142,Z2710,Z2710⟩,⟨Z3547,Z7028,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7127 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4606,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z5555,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6222,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3806,Z7295,(R u65 Z214 65)⟩,⟨Z1153,(R Z5157 u109 109),Z1153,Z1153⟩,⟨Z2066,(R (R Z5653 u102 102) u106 106),Z2066,Z2066⟩,⟨Z2902,Z6450,Z2902,Z2902⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4264 u32 32) u96 96),(R Z7551 u64 64),(R Z466 u14 14)⟩,⟨Z1328,(R Z5332 u109 109),Z1328,Z1328⟩,⟨Z2308,(R Z5755 u106 106),Z2308,Z2308⟩,⟨(R u121 Z3027 121),Z6678,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4449 u32 32) u96 96),Z7801,(R u15 Z709 15)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5454 u91 91) u106 106),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2613,Z6000,Z2613,Z2613⟩,⟨Z3331,Z6921,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7185,Z35⟩,⟨(R u68 Z1016 68),Z4680,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),Z6286,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,Z3859,Z7365,Z304⟩,⟨Z1179,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1179,Z1179⟩,⟨(R Z2157 u46 46),(R Z5674 u102 102),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2922 57),Z6508,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z7604 u64 64),(R u4 Z551 4)⟩,⟨Z1363,(R Z5362 u102 102),Z1363,Z1363⟩,⟨(R u15 Z2421 15),(R Z5780 u106 106),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3092,Z6733,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4467 u32 32) u96 96),(R Z7852 u64 64),(R u15 Z725 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5479 u91 91) u126 126),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2668,Z6052,Z2668,Z2668⟩,⟨Z3413,Z6943,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,Z7217,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,(R (R Z5060 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2000,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2000,Z2000⟩,⟨(R u53 Z2810 53),(R Z6346 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R Z7443 u64 64),(R u4 Z351 4)⟩,⟨Z1221,(R Z5257 u102 102),Z1221,Z1221⟩,⟨Z2220,(R Z5701 u102 102),Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z6562,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4356 u91 91),(R Z7687 u64 64),(R u68 Z589 68)⟩,⟨Z1436,(R Z5406 u126 126),Z1436,Z1436⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z5809 u126 126),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6812,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z864,(R Z4512 u102 102),Z864,Z864⟩,⟨Z1735,(R (R Z5506 u91 91) u126 126),Z1735,Z1735⟩,⟨Z2693,(R Z6099 u64 64),Z2693,Z2693⟩,⟨Z3496,Z7006,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,Z7258,(R u68 Z166 68)⟩,⟨Z1123,(R (R Z5118 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2027,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2027,Z2027⟩,⟨(R u117 Z2848 117),Z6412,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4196 u91 91),Z7480,(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),(R (R Z5290 u109 109) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,Z5724,Z2245,Z2245⟩,⟨(R u121 Z2974 121),(R Z6626 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4423 u32 32) u96 96) u102 102),(R Z7732 u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1487,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5862 u126 126),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3246,Z6898,Z3246,Z3246⟩⟩,⟨⟨Z935,(R (R Z4558 u106 106) u109 109),Z935,Z935⟩,⟨Z1799,(R Z5528 u102 102),Z1799,Z1799⟩,⟨Z2716,Z6162,Z2716,Z2716⟩,⟨Z3574,(R Z7036 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7143,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z4616 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z5563 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6234,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3826,Z7301,Z228⟩,⟨Z1158,(R Z5200 u109 109),Z1158,Z1158⟩,⟨Z2083,(R Z5658 u102 102),Z2083,Z2083⟩,⟨Z2906,Z6469,Z2906,Z2906⟩⟩,⟨⟨Z493,Z4280,Z7576,Z493⟩,⟨Z1335,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1335,Z1335⟩,⟨(R Z2320 u46 46),(R (R Z5759 u106 106) u126 126),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z3039 121),(R Z6688 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4454 u32 32) u96 96),(R Z7811 u64 64),(R u15 Z713 15)⟩,⟨Z1566,(R (R Z5462 u91 91) u126 126),Z1566,Z1566⟩,⟨Z2639,Z6018,Z2639,Z2639⟩,⟨Z3351,Z6926,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3692,Z7191,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z4692,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1928,(R (R Z5599 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u53 Z2759 53),Z6302,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3866,(R Z7382 u64 64),(R Z329 u79 79)⟩,⟨Z1186,(R (R Z5242 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2189,(R (R Z5678 u102 102) u126 126),Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z6524,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4326 u91 91),(R Z7631 u64 64),(R u4 Z560 4)⟩,⟨Z1367,(R Z5373 u106 106),Z1367,Z1367⟩,⟨Z2444,(R Z5785 u106 106),Z2444,Z2444⟩,⟨Z3096,Z6757,Z3096,Z3096⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z4474 u102 102) u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u1 Z1663 1),(R (R Z5485 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z6066,Z2674,Z2674⟩,⟨Z3420,(R Z6958 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3727,Z7224,(R u4 Z152 4)⟩,⟨Z1090,(R Z5076 u102 102),Z1090,Z1090⟩,⟨Z2005,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2005,Z2005⟩,⟨(R u53 Z2820 53),Z6358,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3915 u91 91),(R Z7452 u64 64),(R u68 Z365 68)⟩,⟨Z1231,(R Z5266 u126 126),Z1231,Z1231⟩,⟨Z2225,(R (R Z5707 u102 102) u126 126),Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z6570,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4370 u32 32) u96 96),Z7700,(R u15 Z615 15)⟩,⟨(R Z1444 u91 91),Z5411,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z5816 u126 126),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6833,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z888,Z4532,Z888,Z888⟩,⟨(R Z1762 u106 106),(R (R Z5512 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2699,Z6114,Z2699,Z2699⟩,⟨Z3505,Z7013,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3782,(R Z7264 u64 64),(R u68 Z170 68)⟩,⟨Z1127,(R (R Z5123 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2033,(R (R (R Z5641 u32 32) u96 96) u126 126),Z2033,Z2033⟩,⟨(R Z2880 u64 64),Z6422,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4212,(R Z7488 u64 64),(R u65 Z421 65)⟩,⟨Z1299,(R Z5305 u126 126),Z1299,Z1299⟩,⟨Z2266,(R Z5729 u109 109),Z2266,Z2266⟩,⟨Z2999,Z6642,Z2999,Z2999⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7747 u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1498,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1498,Z1498⟩,⟨Z2581,Z5954,Z2581,Z2581⟩,⟨Z3257,Z6905,Z3257,Z3257⟩⟩,⟨⟨Z942,(R Z4570 u106 106),Z942,Z942⟩,⟨Z1814,(R Z5532 u106 106),Z1814,Z1814⟩,⟨(R u53 Z2722 53),Z6174,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3581,Z7050,Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32009 ok32009)
