import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s24392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 94569274638376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956079) (lf 6272532573176966791180) (lf 69823350956079) (lf 69823350956079)) (lf 1876163)) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739076749) (lf 12885884992) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302198343) (lf 9445831922122285285390) (lf 5302198343) (lf 5302198343)) (lf 16980484331)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 7600842279266732589100) (lf 11879702673) (lf 11879702673)) (lf 100949364644899552838074382) (lf 1135041812513980596)) (node (node (lf 10330573011789929414664) (lf 7600833256674315042832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16577388723) (lf 1098956382189281294) (lf 16577388723) (lf 16577388723)) (lf 2023623) (lf 70926889590849))) (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 109962706092076) (lf 11879653543) (lf 11879653543)) (node (lf 106115691405471) (lf 8707601870102859120652) (lf 106115691405471) (lf 106115691405471)) (lf 7852564549)) (node (node (lf 13624270987) (lf 3244399) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 138552290541646) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874249) (lf 7674611236765148987428) (lf 57729796874249) (lf 57729796874249)) (lf 16040714415)) (node (node (lf 79724190736521) (lf 918828892922937388) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319406406334308386) (lf 9371873825534146887724) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1513254010118275088) (lf 113643749955258445950943320)) (node (node (lf 86441664369572064459407374) (lf 9371864802941729341456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953395353) (lf 9445363544462503018504) (lf 12953395353) (lf 12953395353)) (lf 14564270233) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 139649654702126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551768223) (lf 8781587004781436207116) (lf 140200551768223) (lf 140200551768223)) (lf 7047274535)) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904807) (lf 774706005379743774) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772262603) (lf 8560081975002093977638) (lf 15772262603) (lf 15772262603)) (lf 17248690353)) (node (node (lf 12013756563) (lf 9371630615761105649680) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 9298023799943902789678) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 696403) (lf 2072701)) (node (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 12550824107) (lf 8560027915313891016712) (lf 12550824107) (lf 12550824107)) (lf 1126020867216195738) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 11068262641749675245580) (lf 116560447045686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 565315) (lf 8707628892800135020558) (lf 565315) (lf 565315)) (lf 7315742763)) (node (node (lf 87420906365063) (lf 774708756306296856) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189365777) (lf 9298113863140357341214) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 9003056036550084984874) (lf 130306960629957) (lf 130306960629957)) (lf 2007157)) (node (node (lf 954862087250813060) (lf 6346391609265000529936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2007221) (lf 9371846814931498893376) (lf 2007221) (lf 2007221)) (lf 9003002018649834406036) (lf 115457138711704186634747998)) (node (node (lf 125905692565637) (lf 9371864807339775852568) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980025517) (lf 9445525674049088651272) (lf 16980025517) (lf 16980025517)) (lf 14765719760) (lf 3162407)))) (node (node (node (node (lf 90119) (lf 3309875) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216705591) (lf 8707502790911056789516) (lf 69823216705591) (lf 69823216705591)) (lf 1990891)) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189349415) (lf 113263120072776) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893181639) (lf 9002893894868871446548) (lf 13893181639) (lf 13893181639)) (lf 16980484301)) (node (node (lf 44531361898509) (lf 1597560) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460905) (lf 7379508371979579588652) (lf 12953460905) (lf 12953460905)) (lf 1071971074416656582) (lf 1135041811574325428)) (node (node (lf 1269787) (lf 6641611572038928285712) (lf 1269787) (lf 1269787)) (node (lf 16577388711) (lf 1071972720797663268) (lf 16577388711) (lf 16577388711)) (lf 1777753) (lf 2105599))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 11543707692) (lf 15637749925) (lf 15637749925)) (node (lf 106115691307167) (lf 7010528436916257636364) (lf 106115691307167) (lf 106115691307167)) (lf 16443580645)) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 61027123585039) (lf 139652204838996) (lf 61027123585039) (lf 61027123585039)) (node (lf 99135754527527676485861384) (lf 8560081973902582349860) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040960209)) (node (node (lf 114910844559501) (lf 954870336271843392) (lf 114910844559501) (lf 114910844559501)) (node (lf 102816619602099) (lf 1135001672419835948) (lf 102816619602099) (lf 102816619602099)) (lf 14027448521) (lf 13872528070710259417176)) (node (node (lf 104464276177038) (lf 95667712540696) (lf 104464276177038) (lf 104464276177038)) (node (lf 105565331456152) (lf 7010402333927667777544) (lf 105565331456152) (lf 105565331456152)) (lf 680011) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 109963242962996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9371810785588483047582) (lf 9002677718788222386190) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040911015)) (node (node (lf 918828891648401546) (lf 3539325) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131404458746027) (lf 7084333437505344225310) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928551710789) (lf 8560172046994641551398) (lf 59928551710789) (lf 59928551710789)) (lf 1153052362329948336)) (node (node (lf 46732801155093) (lf 95667175669776) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 7822284277342989189172) (lf 64324987412501) (lf 64324987412501)) (lf 1728659) (lf 14020102025499227619420)) (node (node (lf 29140078370853) (lf 7084306412609045069848) (lf 29140078370853) (lf 29140078370853)) (node (lf 16845856939) (lf 7010510420318724866056) (lf 16845856939) (lf 16845856939)) (lf 8389369933) (lf 3408159))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 105565599039546) (lf 130304007577771) (lf 130304007577771)) (node (lf 1613893) (lf 8707718964792682594318) (lf 1613893) (lf 1613893)) (lf 16040943819)) (node (node (lf 113810124972175) (lf 13087604776) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605737) (lf 6641611585233067819048) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898132676) (lf 9445831940813982957616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727597867061)) (node (node (lf 10268893331) (lf 711647914015047696) (lf 10268893331) (lf 10268893331)) (node (lf 12148056213) (lf 9298086860234290741312) (lf 12148056213) (lf 12148056213)) (lf 729159) (lf 115457101795695841518534718)) (node (node (lf 8412490009117514285188) (lf 95668115193886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138551351525548) (lf 7674728314962298044424) (lf 138551351525548) (lf 138551351525548)) (lf 843877) (lf 3326247)))) (node (node (node (node (lf 548875) (lf 3359031) (lf 548875) (lf 548875)) (node (lf 57727649128487) (lf 11275272232) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638307647519) (lf 7231790286609372577804) (lf 34638307647519) (lf 34638307647519)) (lf 1876069)) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 139651399532616) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259987013) (lf 9445831925420820168724) (lf 57729259987013) (lf 57729259987013)) (lf 1957999)) (node (node (lf 5435957263) (lf 16913031292) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (lf 1712209) (lf 8523800631)) (node (node (lf 10671579275) (lf 7379562399781945344016) (lf 10671579275) (lf 10671579275)) (node (lf 12282405033) (lf 1153035862406750288) (lf 12282405033) (lf 12282405033)) (lf 8120901705) (lf 17249050817))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 102266258800686) (lf 1400875) (lf 1400875)) (node (lf 105015911309471) (lf 8781415867995595816972) (lf 105015911309471) (lf 105015911309471)) (lf 15906676933)) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 6641584558137745408030) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769540) (lf 8560226089090658467876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17248936113)) (node (node (lf 936845489248256140) (lf 1135017070347386952) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 133603213615283) (lf 7822230230848925761582) (lf 133603213615283) (lf 133603213615283)) (lf 14027432137) (lf 8523833451)) (node (node (lf 4362330129) (lf 105563317338136) (lf 4362330129) (lf 4362330129)) (node (lf 11584834533905444192282) (lf 6051198663690790535176) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 104576584825608356753915930) (lf 3326221))) (node (node (node (lf 13221666949) (lf 3440975) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 12080578612) (lf 59926672416811) (lf 59926672416811)) (node (lf 8657575999) (lf 7674584203072756809742) (lf 8657575999) (lf 8657575999)) (lf 66527500509225)) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 7822230222052832739358) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 7010555475006696325162) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852679219)) (node (node (lf 117110136283283) (lf 105562780467216) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387172460461588500) (lf 9371900851529957670964) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 102762089264516544363790356) (lf 16980599021)) (node (node (lf 88255274414894044227608610) (lf 7600833261072361553944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953542829) (lf 6494019600652427411464) (lf 12953542829) (lf 12953542829)) (lf 16980353237) (lf 3522847))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234445) (lf 116560715481146) (lf 11611234445) (lf 11611234445)) (node (lf 97926681115943859833552900) (lf 8560172033800502018062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1941613)) (node (node (lf 96217938911367) (lf 13087719478) (lf 96217938911367) (lf 96217938911367)) (node (lf 91880723694654925561987088) (lf 7527136365566029725736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854109071898083468) (lf 9445831951809099235396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329169461)) (node (node (lf 10671546515) (lf 7379454313390888255504) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680295) (lf 1144019866925072448) (lf 34638307680295) (lf 34638307680295)) (lf 581655) (lf 1153061709118619838)) (node (node (lf 88858040197222780681601030) (lf 105563719991326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244535) (lf 9002947931467330224136) (lf 35738356244535) (lf 35738356244535)) (lf 876647) (lf 3260715)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 96111964126363120197550110) (lf 6493992581253686394892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7047258149)) (node (node (lf 10403029131) (lf 3309933) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 138552156323916) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874309) (lf 8560036937906308562980) (lf 57729796874309) (lf 57729796874309)) (lf 17114718443)) (node (node (lf 5435957261) (lf 864783491727163427) (lf 5435957261) (lf 5435957261)) (node (lf 63225878454323) (lf 918828890037256236) (lf 63225878454323) (lf 63225878454323)) (lf 44535388905489) (lf 17114783927)) (node (node (lf 837756402512576650) (lf 9298023783451228373008) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12282306713) (lf 7231754255613330292744) (lf 12282306713) (lf 12282306713)) (lf 14564368585) (lf 3219847))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 113261375242286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551866527) (lf 7674728317161321299980) (lf 140200551866527) (lf 140200551866527)) (lf 15369543845)) (node (node (lf 95117487743115) (lf 3539321) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221927) (lf 7379472335485979164702) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443753096) (lf 8781695104366632828964) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17248919761)) (node (node (lf 3422724115) (lf 83572547584016) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 7379562416274619760686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1712329) (lf 16980598971)) (node (node (lf 319523) (lf 116558433779736) (lf 319523) (lf 319523)) (node (lf 12819325107) (lf 9445399573259522048008) (lf 12819325107) (lf 12819325107)) (lf 1810587) (lf 3178773))) (node (node (node (lf 2617319431) (lf 3211601) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 12953575601) (lf 7674593210272011567118) (lf 12953575601) (lf 12953575601)) (lf 15638012073)) (node (node (lf 81604190059559036492267526) (lf 13087408144) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715618958) (lf 7600923336363444011038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 8560226092389193351210) (lf 130305886871749) (lf 130305886871749)) (lf 16846348531)) (node (node (lf 117110136283269) (lf 116557896908816) (lf 117110136283269) (lf 117110136283269)) (node (lf 16443154611) (lf 1144016568390189114) (lf 16443154611) (lf 16443154611)) (lf 134705007206549) (lf 16980484317)) (node (node (lf 99517413531813) (lf 9371720692151699734552) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980074669) (lf 7010555456314998652936) (lf 16980074669) (lf 16980074669)) (lf 778271) (lf 3227941))) (node (node (node (lf 84122371432581) (lf 3359067) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686285) (lf 109964048269376) (lf 11879686285) (lf 11879686285)) (node (lf 8412634141899923931268) (lf 9002947934765865107470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13429788191944845590604)) (node (node (lf 7600770206283894702214) (lf 13423370312) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526737) (lf 9298023796645367906344) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465414) (lf 8781713156148537688168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104664576181)) (node (node (lf 1253401) (lf 6641602564839673528336) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503480342) (lf 936823495659749384) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 2023641) (lf 2105473)) (node (node (lf 88859811120685952352403462) (lf 116558836432926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211759) (lf 8781713103371979554824) (lf 35738356211759) (lf 35738356211759)) (lf 106994141370981130044981282) (lf 3457327))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 95668786282536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956063) (lf 6493893502061884063756) (lf 69823350956063) (lf 69823350956063)) (lf 1925351)) (node (node (lf 6198790635083801870468) (lf 3195235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218125) (lf 138551351017536) (lf 15906218125) (lf 15906218125)) (node (lf 6912811079) (lf 9002803822876323872788) (lf 6912811079) (lf 6912811079)) (lf 15906726061)) (node (node (lf 9346855575561) (lf 983075) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686313) (lf 9371729710346070769708) (lf 11879686313) (lf 11879686313)) (lf 114912858267791) (lf 1135041812513849524)) (node (node (lf 10268893333) (lf 774698308798349328) (lf 10268893333) (lf 10268893333)) (node (lf 12819292327) (lf 1098959680724262932) (lf 12819292327) (lf 12819292327)) (lf 1630359) (lf 17249067261))) (node (node (node (lf 1597575) (lf 3326271) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 112161729380396) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200686117051) (lf 8781388846397831544844) (lf 140200686117051) (lf 140200686117051)) (lf 7852564517)) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 139651802185806) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485877828) (lf 8707628904894762926116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 140203773255855)) (node (node (lf 97316511015053) (lf 954870335063883822) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031301390908245950482) (lf 954857687056285740) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 14027448525) (lf 13872528070710259515496)) (node (node (lf 87421510402190) (lf 86871619387416) (lf 87421510402190) (lf 87421510402190)) (node (lf 105565331554472) (lf 6051171642093026263048) (lf 105565331554472) (lf 105565331554472)) (lf 778333) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 100067638165556) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7084410014100092207262) (lf 8781695091172493295628) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7449927719)) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218744414351) (lf 9297933719155262193694) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197963) (lf 8560145025396877279270) (lf 13893197963) (lf 13893197963)) (lf 1153052362330144976)) (node (node (lf 7748434236364146507923) (lf 86871082516496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9371810776238875213870) (lf 1482805) (lf 1482805)) (lf 1745107) (lf 70926889558125)) (node (node (lf 1400995) (lf 6420178589958019465240) (lf 1400995) (lf 1400995)) (node (lf 12550824091) (lf 8781388844198808289288) (lf 12550824091) (lf 12550824091)) (lf 1810525) (lf 3473689))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 12214796342) (lf 97318390292645) (lf 97318390292645)) (node (lf 1614019) (lf 8781415869095107444750) (lf 1614019) (lf 1614019)) (lf 7449960491)) (node (node (lf 96216999387271) (lf 878296495538143256) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622121) (lf 1134993975838441502) (lf 35737416622121) (lf 35737416622121)) (node (lf 121509793800333) (lf 8781713122063677227050) (lf 121509793800333) (lf 121509793800333)) (lf 68727597867123)) (node (node (lf 2080579607) (lf 7084261372214724771856) (lf 2080579607) (lf 2080579607)) (node (lf 12148056213) (lf 7600977398250670227520) (lf 12148056213) (lf 12148056213)) (lf 9002984002601856041108) (lf 115457138711704186634616894)) (node (node (lf 125906229436549) (lf 9371900836136794882072) (lf 125906229436549) (lf 125906229436549)) (node (lf 105565599989932) (lf 7674647250169005228040) (lf 105565599989932) (lf 105565599989932)) (lf 17181671640) (lf 3211559)))) (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 112161460944936) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576082975) (lf 8781289767206029213708) (lf 34638576082975) (lf 34638576082975)) (lf 1925283)) (node (node (lf 7379454317793767399558) (lf 3342691) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994347) (lf 116561655005256) (lf 34637904994347) (lf 34637904994347)) (node (lf 13490512007) (lf 9002947938064399990804) (lf 13490512007) (lf 13490512007)) (lf 15906480301)) (node (node (lf 1140973577) (lf 16912449571) (lf 1140973577) (lf 1140973577)) (node (lf 11879653521) (lf 7527082324569524437036) (lf 11879653521) (lf 11879653521)) (lf 936862535504150670) (lf 2023543)) (node (node (lf 3959676955) (lf 7084333429808762830864) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841255) (lf 1098975073886953520) (lf 105015642841255) (lf 105015642841255)) (lf 5973385289) (lf 17249067201))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 138550008840236) (lf 15637815465) (lf 15637815465)) (node (lf 140200686117039) (lf 7674611223571009454092) (lf 140200686117039) (lf 140200686117039)) (lf 15638241477)) (node (node (lf 42334217707533) (lf 3277173) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 16912449656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 8707655926492527198244) (lf 128106595147973) (lf 128106595147973)) (lf 16040960177)) (node (node (lf 792713258540826760) (lf 1135014321366990912) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 100617462112403) (lf 1144008871808794668) (lf 100617462112403) (lf 100617462112403)) (lf 1712335) (lf 13872528070710125199448)) (node (node (lf 855771350710796430) (lf 98966247473176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105565197238424) (lf 7674485120582419595272) (lf 105565197238424) (lf 105565197238424)) (lf 1007699) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 1581121) (lf 6125057700878335901710) (lf 1581121) (lf 1581121)) (lf 16577781927)) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384971407) (lf 7379481342685233922078) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 8560226090190170095654) (lf 59928820162629) (lf 59928820162629)) (lf 1153052362061512880)) (node (node (lf 10182981059645083369476) (lf 98965710602256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64324987297813) (lf 864790092555223092) (lf 64324987297813) (lf 64324987297813)) (lf 1744981) (lf 14020102025499227553884)) (node (node (lf 55528894308389) (lf 6641602569237720039448) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911276715) (lf 7674593206973476683784) (lf 105015911276715) (lf 105015911276715)) (lf 1810645) (lf 3440927))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234469) (lf 109963645616186) (lf 11611234469) (lf 11611234469)) (node (lf 46734412161093) (lf 9002866869972572291086) (lf 46734412161093) (lf 46734412161093)) (lf 16040943787)) (node (node (lf 113811198713999) (lf 13087653934) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941055115281) (lf 7084333443002902364200) (lf 26941055115281) (lf 26941055115281)) (node (lf 8117504253868195217548) (lf 8781695112063214223410) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 66528306045013)) (node (node (lf 10671562903) (lf 6346436645261274316816) (lf 10671562903) (lf 10671562903)) (node (lf 16443154597) (lf 954868682172563520) (lf 16443154597) (lf 16443154597)) (lf 974937) (lf 141304358887615)) (node (node (lf 8412526037914533249156) (lf 98966650126366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 138550948823212) (lf 8560226073697495678984) (lf 138550948823212) (lf 138550948823212)) (lf 876645) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 138549740404776) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672815) (lf 8707529812508821061644) (lf 69823216672815) (lf 69823216672815)) (lf 7315726437)) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 113263388508236) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 6272640672762163413028) (lf 40136939708425) (lf 40136939708425)) (lf 69826438094895)) (node (node (lf 1140957193) (lf 17046986878) (lf 1140957193) (lf 1140957193)) (node (lf 32439284441139) (lf 9371756731943835041836) (lf 32439284441139) (lf 32439284441139)) (lf 44535523156041) (lf 17114783987)) (node (node (lf 12550660251) (lf 7527136352371890192400) (lf 12550660251) (lf 12550660251)) (node (lf 12282405017) (lf 5239505895649074839560) (lf 12282405017) (lf 12282405017)) (lf 5973286937) (lf 2105537))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 105564793733166) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551866551) (lf 7010555458514021908492) (lf 140200551866551) (lf 140200551866551)) (lf 15906676901)) (node (node (lf 9887797121270329483274) (lf 3424633) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 131403519221931) (lf 7084306415907579953182) (lf 131403519221931) (lf 131403519221931)) (node (lf 7969930299079227113608) (lf 8707800041680603316260) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040730801)) (node (node (lf 936845489248256136) (lf 1135023667417153620) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 102816619585683) (lf 7084369475098456277038) (lf 102816619585683) (lf 102816619585683)) (lf 1712333) (lf 8523833403)) (node (node (lf 4362280977) (lf 109961363914776) (lf 4362280977) (lf 4362280977)) (node (lf 11585104751532957909034) (lf 6493920521460625080328) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1810643) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 138550545711156) (lf 24741897609229) (lf 24741897609229)) (node (lf 1441222253865320496) (lf 8560027918612425900046) (lf 1441222253865320496) (lf 1441222253865320496)) (lf 13282196222757368004648)) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458745999) (lf 9297969747952281223198) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 8707655929791062081578) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577896691)) (node (node (lf 99516071190661) (lf 109960827043856) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 9371810780636921724982) (lf 1482931) (lf 1482931)) (lf 102762974726248130400632852) (lf 17249050869)) (node (node (lf 88255274378863047984037892) (lf 7822194189957278826520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123835) (lf 7010528434717234380808) (lf 16980123835) (lf 16980123835)) (lf 16980353229) (lf 3277089))) (node (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218155) (lf 12483231802) (lf 15906218155) (lf 15906218155)) (node (lf 117111747322053) (lf 8560226076996030562318) (lf 117111747322053) (lf 117111747322053)) (lf 68726792478797)) (node (node (lf 113810124955783) (lf 13087752250) (lf 113810124955783) (lf 113810124955783)) (node (lf 11215908654132681343016) (lf 7600923341861002149928) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695823) (lf 8707908152260916215888) (lf 1695823) (lf 1695823)) (lf 112434676557187077582389332)) (node (node (lf 12282159251) (lf 7600815242275805528080) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 954875279242330188) (lf 30239992635415) (lf 30239992635415)) (lf 103367511432038938879508502) (lf 1153061709118554302)) (node (node (lf 88859811120685952419553314) (lf 109961766567966) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244527) (lf 9445669789237164769288) (lf 35738356244527) (lf 35738356244527)) (lf 942183) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 100067101294636) (lf 57727649128457) (lf 57727649128457)) (node (lf 96114251527134608856891438) (lf 7010501415318493364236) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 7852630117)) (node (node (lf 11476770955) (lf 3342701) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 139651667968076) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120437257) (lf 8781397866791225835556) (lf 44535120437257) (lf 44535120437257)) (lf 17114718439)) (node (node (lf 3288473609) (lf 864783498371137576) (lf 3288473609) (lf 3288473609)) (node (lf 32439284424723) (lf 9298077842039919706156) (lf 32439284424723) (lf 32439284424723)) (lf 12396576851988690042896) (lf 1144050111280365750)) (node (node (lf 1302559) (lf 9371810759746200797200) (lf 1302559) (lf 1302559)) (node (lf 12953493673) (lf 7674476113383164837896) (lf 12953493673) (lf 12953493673)) (lf 14564368537) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 116559910174766) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 105015642808479) (lf 9445615748240659480588) (lf 105015642808479) (lf 105015642808479)) (lf 9003074085041038983332)) (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155279) (lf 7527046288075924013086) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 8781713118765142343716) (lf 1663051) (lf 1663051)) (lf 17248919729)) (node (node (lf 10403094675) (lf 6346364587667236257808) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 7600923345159537033262) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 14027399313) (lf 17114816755)) (node (node (lf 352291) (lf 10201530392) (lf 352291) (lf 352291)) (node (lf 12819325099) (lf 6125057697579801018376) (lf 12819325099) (lf 12819325099)) (lf 1728667) (lf 3227925))) (node (node (node (lf 2617368583) (lf 3244369) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 109963377180726) (lf 59926672416805) (lf 59926672416805)) (node (lf 17248559295) (lf 8560036925811680657422) (lf 17248559295) (lf 17248559295)) (lf 1049465172316979368)) (node (node (lf 81605370723237347941498886) (lf 864780748316999696) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 9371810767442782191646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 8781587021274110623786) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243)) (node (node (lf 810731505810817156) (lf 9664659472) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170917) (lf 7822320312737077985344) (lf 12148170917) (lf 12148170917)) (lf 134704470204565) (lf 9445872513900345131228)) (node (node (lf 125905692598437) (lf 864774699392434200) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953493677) (lf 7674638242969750470664) (lf 12953493677) (lf 12953493677)) (lf 17248788689) (lf 3260709))) (node (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906250925) (lf 112163071557696) (lf 15906250925) (lf 15906250925)) (node (lf 8412670170696942895236) (lf 8707908115977032499214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13429788191944845590572)) (node (node (lf 7600842263877932630150) (lf 13691805772) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 9371810772940340330536) (lf 11879702701) (lf 11879702701)) (node (lf 100948774286038799349235726) (lf 9003083092232709718120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104664461525)) (node (node (lf 1677910037) (lf 6862963493724590800912) (lf 1677910037) (lf 1677910037)) (node (lf 12819292339) (lf 1098953083654397960) (lf 12819292339) (lf 12819292339)) (lf 1777815) (lf 70927023841401)) (node (node (lf 100617059377319) (lf 10604183582) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356211743) (lf 9445831918823750402056) (lf 35738356211743) (lf 35738356211743)) (lf 1892581) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 98967321215016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576148527) (lf 7674485122781442850828) (lf 34638576148527) (lf 34638576148527)) (lf 1990887)) (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707655931444491223180) (lf 139650862661696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6912860231) (lf 9002866873271107174420) (lf 6912860231) (lf 6912860231)) (lf 139104127639725)) (node (node (lf 1140973581) (lf 1335416) (lf 1140973581) (lf 1140973581)) (node (lf 12953460909) (lf 6862999537914772619308) (lf 12953460909) (lf 12953460909)) (lf 113813078204559) (lf 1103514964915290292)) (node (node (lf 14563877013) (lf 9297933711458680799248) (lf 14563877013) (lf 14563877013)) (node (lf 16577454263) (lf 950363985986175012) (lf 16577454263) (lf 16577454263)) (lf 2023575) (lf 17249067261))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 113261241024556) (lf 15637749927) (lf 15637749927)) (node (lf 106115691372703) (lf 7674593209172499939340) (lf 106115691372703) (lf 106115691372703)) (lf 6778560549)) (node (node (lf 13624500363) (lf 3342703) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585063) (lf 14228062292) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135164195684672269221896) (lf 8781415881189735350308) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040960233)) (node (node (lf 114908697059469) (lf 1135014320159031342) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319405306755432466) (lf 9298113870836938735660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 14027448525) (lf 13872528070710259515480)) (node (node (lf 104464276209814) (lf 92369177608216) (lf 104464276209814) (lf 104464276209814)) (node (lf 105565331554456) (lf 6124958618387998687240) (lf 105565331554456) (lf 105565331554456)) (lf 761931) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 102266661453876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9371810785588751548590) (lf 9445795892225754628108) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15638257863)) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384971431) (lf 9371720695450234617886) (lf 131403384971431) (lf 131403384971431)) (node (lf 8634004080183119200394) (lf 8707718977986822127654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1153052362330144944)) (node (node (lf 1220629) (lf 92368640737296) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 9371846805035894243374) (lf 29140480991253) (lf 29140480991253)) (lf 1728707) (lf 114852675792889672658419804)) (node (node (lf 1466531) (lf 7600770210677578252312) (lf 1466531) (lf 1466531)) (node (lf 16845856947) (lf 6272640657369000624136) (lf 16845856947) (lf 16845856947)) (lf 6241820749) (lf 3490073))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 11879686315) (lf 138550679928886) (lf 11879686315) (lf 11879686315)) (node (lf 1630403) (lf 7010555459613533536270) (lf 1630403) (lf 1630403)) (lf 15906726059)) (node (node (lf 113809185431687) (lf 1135014318682636312) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941189333009) (lf 7527046293573482151976) (lf 26941189333009) (lf 26941189333009)) (node (lf 130305886822541) (lf 7231979457584931782704) (lf 130305886822541) (lf 130305886822541)) (lf 66528306159701)) (node (node (lf 3691192343) (lf 7379409277394614468624) (lf 3691192343) (lf 3691192343)) (node (lf 16443154597) (lf 7822347334334842257472) (lf 16443154597) (lf 16443154597)) (lf 9003002017000365523092) (lf 115457138711704186097745982)) (node (node (lf 6641602578041397330052) (lf 92369580261406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1135012671697354924) (lf 7674701293364533772296) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 17181671632) (lf 3227943)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 113260972589096) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705583) (lf 6051198665889813790732) (lf 69823216705583) (lf 69823216705583)) (lf 1990851)) (node (node (lf 7379454317793767399556) (lf 3178857) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189349391) (lf 13422755912) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893165191) (lf 8781695095570539806740) (lf 13893165191) (lf 13893165191)) (lf 139104127590573)) (node (node (lf 44531361898505) (lf 16912769148) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460881) (lf 7600869300864496861228) (lf 12953460881) (lf 12953460881)) (lf 1071971074416656526) (lf 8523817079)) (node (node (lf 3959644171) (lf 6862999522521609830416) (lf 3959644171) (lf 3959644171)) (node (lf 9076653868811560468630) (lf 1098986069003329604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120901717) (lf 17249067201))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 15637749897) (lf 139649520484396) (lf 15637749897) (lf 15637749897)) (node (lf 140200686117023) (lf 8560054939110678544396) (lf 140200686117023) (lf 140200686117023)) (lf 15638241445)) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524510375) (lf 17046683768) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 7674701308757696561188) (lf 114912455598217) (lf 114912455598217)) (lf 16040927441)) (node (node (lf 936828446616682632) (lf 1144021520621748288) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133602945179827) (lf 9372080991117006307372) (lf 133602945179827) (lf 133602945179827)) (lf 14027448465) (lf 8523849851)) (node (node (lf 2080579601) (lf 100065759117336) (lf 2080579601) (lf 2080579601)) (node (lf 1531963) (lf 8559928836122088685576) (lf 1531963) (lf 1531963)) (lf 679963) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 113261777895476) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362592305) (lf 6272631653468280750094) (lf 4362592305) (lf 4362592305)) (lf 15503777959)) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 9371729702649489375262) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 8707908129171172032550) (lf 59928820162573) (lf 59928820162573)) (lf 1153051262549885104)) (node (node (lf 99516071190675) (lf 100065222246416) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387172460461703204) (lf 9298023803242437673012) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 64327135043605) (lf 14020088513050675347548)) (node (node (lf 55528088969221) (lf 7379472332187444281368) (lf 55528088969221) (lf 55528088969221)) (node (lf 9224227823600260169882) (lf 8560036922513145774088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1810637) (lf 3473695))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 112162668904506) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681079912863791333380) (lf 9445588727742406836238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846250155)) (node (node (lf 96217938911371) (lf 13087703092) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605713) (lf 6862999535715749363752) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 8560226103384309628990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66528305913909)) (node (node (lf 10268893319) (lf 6420223621556246741008) (lf 10268893319) (lf 10268893319)) (node (lf 16443154581) (lf 9298113881832055013440) (lf 16443154581) (lf 16443154581)) (lf 974931) (lf 1153061709118619886)) (node (node (lf 8412526040113556504708) (lf 100066161770526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 138551351476396) (lf 8707800026287440527368) (lf 138551351476396) (lf 138551351476396)) (lf 942181) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 139649252048936) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672799) (lf 9002677717688710758412) (lf 69823216672799) (lf 69823216672799)) (lf 7852597349)) (node (node (lf 2885804043) (lf 3195245) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 6494001601647080685604) (lf 57729796874311) (lf 57729796874311)) (lf 13503584176538450182190)) (node (node (lf 44531361882121) (lf 17047249022) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225610018867) (lf 900814491527741484) (lf 63225610018867) (lf 63225610018867)) (lf 44535523155985) (lf 16577880247)) (node (node (lf 12550627475) (lf 7600923328666862616592) (lf 12550627475) (lf 12550627475)) (node (lf 12953510057) (lf 5460866824533992112136) (lf 12953510057) (lf 12953510057)) (lf 8120901657) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 109962840309806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105015911243935) (lf 8707655913298387664908) (lf 105015911243935) (lf 105015911243935)) (lf 16443547845)) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015240155303) (lf 6641602572536254922782) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 8781587017975575740452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17248919785)) (node (node (lf 936845489248239752) (lf 1144030866671910996) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 133603213631667) (lf 7822239238048180518958) (lf 133603213631667) (lf 133603213631667)) (lf 14027432081) (lf 17114833147)) (node (node (lf 158333969612816) (lf 112160387203096) (lf 158333969612816) (lf 158333969612816)) (node (lf 11585104751532957909018) (lf 7674512142180183867400) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1810635) (lf 3293455))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 139650057355316) (lf 59926403964965) (lf 59926403964965)) (node (lf 1581247) (lf 8707601871202370748430) (lf 1581247) (lf 1581247)) (lf 13282128667113555558440)) (node (node (lf 43433863553039) (lf 3506559) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 9371756724247253647390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 8707718980185845383210) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846332147)) (node (node (lf 117108257235077) (lf 112159850332176) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170917) (lf 9371900852629469298742) (lf 12148170917) (lf 12148170917)) (lf 102762974708232082422267924) (lf 17249050861)) (node (node (lf 88255274414891845003001860) (lf 774702706844860440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12550840493) (lf 7674611221371986198536) (lf 12550840493) (lf 12550840493)) (lf 778319) (lf 3178789))) (node (node (node (lf 84122371432583) (lf 3490135) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125901) (lf 138550948364346) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172896167502018) (lf 8707800029585975410702) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 59930564993069)) (node (node (lf 113811198828687) (lf 12886237248) (lf 113811198828687) (lf 113811198828687)) (node (lf 11215841098488869093392) (lf 7822284270745919422504) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 61028331806735) (lf 8781695128555888640080) (lf 61028331806735) (lf 61028331806735)) (lf 112434676543674628493180980)) (node (node (lf 10671546503) (lf 9371702673355143708688) (lf 10671546503) (lf 10671546503)) (node (lf 65424633258023) (lf 936823494854443016) (lf 65424633258023) (lf 65424633258023)) (lf 1777875) (lf 1153061708850118846)) (node (node (lf 88859811084653856798556166) (lf 112160789856286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244511) (lf 8707908112678497615880) (lf 35738356244511) (lf 35738356244511)) (lf 942187) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 102266124582956) (lf 97318121824421) (lf 97318121824421)) (node (lf 96114251527134608856825886) (lf 7674584201973245181964) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 7315693637)) (node (node (lf 13624254603) (lf 3162479) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743823) (lf 116562057658446) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729259970569) (lf 6494019616045590200356) (lf 57729259970569) (lf 57729259970569)) (lf 17114718415)) (node (node (lf 5435957257) (lf 864783491928686632) (lf 5435957257) (lf 5435957257)) (node (lf 63225878470707) (lf 927836089292013612) (lf 63225878470707) (lf 63225878470707)) (lf 1513254010252525584) (lf 70926621139049)) (node (node (lf 4228112411) (lf 900799098364952592) (lf 4228112411) (lf 4228112411)) (node (lf 12953493657) (lf 8559919828922833928200) (lf 12953493657) (lf 12953493657)) (lf 1777865) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 11677925422) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200551833775) (lf 8560226075896518934540) (lf 140200551833775) (lf 140200551833775)) (lf 1892455)) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458762415) (lf 7600833264370896437278) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302231115) (lf 8560054953404329705510) (lf 5302231115) (lf 5302231115)) (lf 17248886993)) (node (node (lf 12013707411) (lf 7084234350616960499728) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 7822284274044454305838) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14027399313) (lf 17114816747)) (node (node (lf 417827) (lf 138548666662936) (lf 417827) (lf 417827)) (node (lf 12819325083) (lf 6493992579054663139336) (lf 12819325083) (lf 12819325083)) (lf 1663131) (lf 3375385))) (node (node (node (lf 4765048839) (lf 3260753) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 112162400469046) (lf 59926672416781) (lf 59926672416781)) (node (lf 1581233) (lf 7674611224670521081870) (lf 1581233) (lf 1581233)) (lf 1925227)) (node (node (lf 87420906365067) (lf 10939990040) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 9371846796239801221150) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 8707908131370195288106) (lf 130305886871693) (lf 130305886871693)) (lf 16846315699)) (node (node (lf 954862087250813074) (lf 138548129792016) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482917) (lf 900825486644019264) (lf 1482917) (lf 1482917)) (lf 9003002018649834406084) (lf 2089087)) (node (node (lf 125905424130181) (lf 7822320290746845429784) (lf 125905424130181) (lf 125905424130181)) (node (lf 16980123829) (lf 8560081958509419560968) (lf 16980123829) (lf 16980123829)) (lf 17248755921) (lf 3309861))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611185293) (lf 113262583201856) (lf 11611185293) (lf 11611185293)) (node (lf 8412670172895966150788) (lf 8781695092272004923406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13429720636300764741676)) (node (node (lf 7600842271574581174410) (lf 13826023502) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702697) (lf 6641611587432091074604) (lf 11879702697) (lf 11879702697)) (lf 100949364644900102929465358) (lf 139104664461493)) (node (node (lf 1677910025) (lf 7379472327789397770256) (lf 1677910025) (lf 1677910025)) (node (lf 12282388647) (lf 1098955282677653516) (lf 12282388647) (lf 12282388647)) (lf 1728711) (lf 70927023841345)) (node (node (lf 6715398561535624495238) (lf 138549069316126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956087) (lf 6051171644292049518604) (lf 69823350956087) (lf 69823350956087)) (lf 1925349) (lf 3211569))))) (node (node (node (node (node (lf 548869) (lf 3277107) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (node (lf 34638576148511) (lf 8559928838321111941132) (lf 34638576148511) (lf 34638576148511)) (lf 1892547)) (node (node (lf 7379454313395251101828) (lf 3260771) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 5302181895) (lf 9445588731040941719572) (lf 5302181895) (lf 5302181895)) (lf 16980484325)) (node (node (lf 26939175854093) (lf 983107) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 7084360466799689891884) (lf 11879686289) (lf 11879686289)) (lf 131405532717199) (lf 9298262528114529304756)) (node (node (lf 972861642219094152) (lf 9371720687753653223440) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282290327) (lf 950373881590972452) (lf 12282290327) (lf 12282290327)) (lf 1108004269683425430) (lf 141304359002305))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 116559775957036) (lf 11879653541) (lf 11879653541)) (node (lf 140200686117047) (lf 6494019602851450667020) (lf 140200686117047) (lf 140200686117047)) (lf 15906709733)) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 138552693194836) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877768) (lf 7010555471708161441828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 17248936173)) (node (node (lf 114908697059465) (lf 1135014320695902262) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031319406406267060242) (lf 9371900847131911159852) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 14027448521) (lf 13872496543863466164312)) (node (node (lf 104464276209806) (lf 94568200896536) (lf 104464276209806) (lf 104464276209806)) (node (lf 100067639099544) (lf 6493893499862860808200) (lf 100067639099544) (lf 100067639099544)) (lf 1007709) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 105565196386356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9371810785588751548574) (lf 9445831921022773657612) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15638257831)) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 6715398556030482104350) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 7674728331454972461094) (lf 1679437) (lf 1679437)) (lf 1071986469257216176)) (node (node (lf 46730922074117) (lf 94567664025616) (lf 46730922074117) (lf 46730922074117)) (node (lf 64324987412517) (lf 927837188803641390) (lf 64324987412517) (lf 64324987412517)) (lf 1990867) (lf 14020102025499227619436)) (node (node (lf 1351717) (lf 9297870665461944008728) (lf 1351717) (lf 1351717)) (node (lf 12550758555) (lf 6494001586253917896712) (lf 12550758555) (lf 12550758555)) (lf 8389369941) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292621) (lf 139650191573046) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663171) (lf 9445525677347623534606) (lf 1663171) (lf 1663171)) (lf 16846282987)) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622097) (lf 9371720700947792756776) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629901) (lf 9445615768031868780592) (lf 130306960629901) (lf 130306960629901)) (lf 68727597867093)) (node (node (lf 3691241495) (lf 7526983229984559317008) (lf 3691241495) (lf 3691241495)) (node (lf 16443154581) (lf 927847084408291392) (lf 16443154581) (lf 16443154581)) (lf 778329) (lf 115457138711701987074490430)) (node (node (lf 8412526040113757855906) (lf 94568603549726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 138551351525556) (lf 8560145008904202862600) (lf 138551351525556) (lf 138551351525556)) (lf 17181638864) (lf 3260711)))) (node (node (node (node (lf 155659) (lf 3522869) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 116559507521576) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705567) (lf 6493920523659648335884) (lf 69823216705567) (lf 69823216705567)) (lf 8929278100447367282850)) (node (node (lf 1138699) (lf 3228009) (lf 1138699) (lf 1138699)) (node (lf 61026184060971) (lf 138551887888456) (lf 61026184060971) (lf 61026184060971)) (node (lf 1646665) (lf 9003056024455457079316) (lf 1646665) (lf 1646665)) (lf 9298226494919463764140)) (node (node (lf 3288473615) (lf 16912449603) (lf 3288473615) (lf 3288473615)) (node (lf 7084346957107568115856) (lf 810742498980167724) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1071971074416623758) (lf 8121147447)) (node (node (lf 10671579283) (lf 7084360451406527102992) (lf 10671579283) (lf 10671579283)) (node (lf 12953510069) (lf 1098992666072997968) (lf 12953510069) (lf 12953510069)) (lf 5973385241) (lf 2105597))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 98967723868206) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015911309487) (lf 8707628891700623392780) (lf 105015911309487) (lf 105015911309487)) (lf 16443613413)) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155307) (lf 139654889193596) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107668906181) (lf 8781505953182282924068) (lf 128107668906181) (lf 128107668906181)) (lf 16040927409)) (node (node (lf 7674638247921714299016) (lf 954873085252239432) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816485367955) (lf 6862999539014284247086) (lf 102816485367955) (lf 102816485367955)) (lf 14027448465) (lf 8389615675)) (node (node (lf 4362330137) (lf 102264782405656) (lf 4362330137) (lf 4362330137)) (node (lf 34638576115755) (lf 8781289765007005958152) (lf 34638576115755) (lf 34638576115755)) (lf 1007643) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 116560312827956) (lf 26941055131661) (lf 26941055131661)) (node (lf 70922862583857) (lf 7010501416418004992014) (lf 70922862583857) (lf 70922862583857)) (lf 1908841)) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 6715425577628246376478) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 8781695105466144456742) (lf 59928551661581) (lf 59928551661581)) (lf 1990771)) (node (node (lf 117108257235091) (lf 102264245534736) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387172460461703188) (lf 9371810779537410097204) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 102762974726248130400632900) (lf 14020102025498824900700)) (node (node (lf 88253503491431971867082756) (lf 7527046284777389129752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953542837) (lf 8781397851398063046664) (lf 12953542837) (lf 12953542837)) (lf 2072797) (lf 3490079))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 113262180548666) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115941660810297348) (lf 7674728318260832927758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15772246187)) (node (node (lf 113810124955787) (lf 12215148598) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 7379562412976084877352) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132620) (lf 9002947964452679057476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727329300565)) (node (node (lf 12282175639) (lf 7084306408210998558736) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 1135012667536113728) (lf 1499191) (lf 1499191)) (lf 974919) (lf 9445881521099734106302)) (node (node (lf 30239724216359) (lf 102265185058846) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 8781587002582412951560) (lf 1564735) (lf 1564735)) (lf 827459) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 95669054717996) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216607263) (lf 6272631652368769122316) (lf 69823216607263) (lf 69823216607263)) (lf 7047258181)) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 34637770743847) (lf 13691191372) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259986953) (lf 7674593222366639472676) (lf 57729259986953) (lf 57729259986953)) (lf 13503516619794991923246)) (node (node (lf 3288473613) (lf 954870333990141982) (lf 3288473613) (lf 3288473613)) (node (lf 32439150206995) (lf 9298059827641410191404) (lf 32439150206995) (lf 32439150206995)) (lf 44535523123217) (lf 17114783975)) (node (node (lf 12550627467) (lf 864770301345923088) (lf 12550627467) (lf 12550627467)) (node (lf 12953510041) (lf 6493884492663606050824) (lf 12953510041) (lf 12953510041)) (lf 1777877) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 112161863598126) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551866543) (lf 9445525676248111906828) (lf 140200551866543) (lf 140200551866543)) (lf 16443547813)) (node (node (lf 9887797121270329483268) (lf 3506553) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318524477583) (lf 7084324430306089467934) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769480) (lf 8707908128071660404772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906709681)) (node (node (lf 1204243) (lf 1144052856904466556) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 9371765740242601426990) (lf 133603213598867) (lf 133603213598867)) (lf 14027432081) (lf 16980599027)) (node (node (lf 303139) (lf 113259898847256) (lf 303139) (lf 303139)) (node (lf 11585104751532957843482) (lf 9002677715489687502856) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2056413) (lf 3457297))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 102266795671606) (lf 59926403964941) (lf 59926403964941)) (node (lf 12953575601) (lf 8781388847497343172622) (lf 12953575601) (lf 12953575601)) (lf 15638241449)) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 9371765731446508404766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 8560172049193664806954) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443662515)) (node (node (lf 117110136316053) (lf 113259361976336) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170901) (lf 9372080996614564446262) (lf 12148170901) (lf 12148170901)) (lf 121510330671253) (lf 16980549869)) (node (node (lf 88255274414894044026257412) (lf 9297933715856727310360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980074677) (lf 8560054936911655288840) (lf 16980074677) (lf 16980074677)) (lf 1040479) (lf 3195173))) (node (node (node (lf 110511187370119) (lf 3539287) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686309) (lf 139650460008506) (lf 11879686309) (lf 11879686309)) (node (lf 7822338331541218279556) (lf 8781587005880947834894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68726792233005)) (node (node (lf 6420178585566483398790) (lf 13087801408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215908654132681342992) (lf 864783495485456424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 61028197556295) (lf 9445831958406169002064) (lf 61028197556295) (lf 61028197556295)) (lf 139104664576213)) (node (node (lf 12282224791) (lf 6420241635954756255760) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 950373879711924232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1777863) (lf 1148555360443678910)) (node (node (lf 88859811120682653817520134) (lf 113260301500446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956091) (lf 8781695088973470040072) (lf 69823350956091) (lf 69823350956091)) (lf 876611) (lf 3391789)))) (node (node (node (node (lf 1138823) (lf 3211583) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 105564659515436) (lf 11342766245) (lf 11342766245)) (node (lf 106115691405495) (lf 8560027917512914272268) (lf 106115691405495) (lf 106115691405495)) (lf 7315693605)) (node (node (lf 11476787339) (lf 3211631) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585067) (lf 13825409102) (lf 61027123585067) (lf 61027123585067)) (node (lf 48933703852041) (lf 7010528450110397169700) (lf 48933703852041) (lf 48933703852041)) (lf 17114718383)) (node (node (lf 82209907429028706310520840) (lf 918828887084204067) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 92484965266054652776169490) (lf 9298086849239174463532) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1513254010252492816) (lf 70926621122665)) (node (node (lf 4228112399) (lf 9298059812248247402512) (lf 4228112399) (lf 4228112399)) (node (lf 12148088985) (lf 8707493781512778776584) (lf 12148088985) (lf 12148088985)) (lf 1777817) (lf 3285391))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 138550143057966) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551833759) (lf 8707800028486463782924) (lf 140200551833759) (lf 140200551833759)) (lf 7449944167)) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221903) (lf 7822194193255813709854) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893214411) (lf 7010555472807673069606) (lf 13893214411) (lf 13893214411)) (lf 17248886961)) (node (node (lf 12013723795) (lf 9297843639466133225488) (lf 12013723795) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 864786794020339758) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1712273) (lf 17114816699)) (node (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 16845889723) (lf 7674584199774221926408) (lf 16845889723) (lf 16845889723)) (lf 2056347) (lf 3408153))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 113261912113206) (lf 59926403915789) (lf 59926403915789)) (node (lf 2105537) (lf 8560054940210190172174) (lf 2105537) (lf 2105537)) (lf 7449976939)) (node (node (lf 113809185431691) (lf 13087473688) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416622125) (lf 954849990474891294) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 8781695107665167712298) (lf 130306155323533) (lf 130306155323533)) (lf 9224480056519836713138)) (node (node (lf 954862087049461892) (lf 139647641436176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482901) (lf 9298059838636526469184) (lf 1482901) (lf 1482901)) (lf 8117540287063797563540) (lf 70927023726655)) (node (node (lf 99517413499013) (lf 9371846792941266337816) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980123821) (lf 9002803816279254106120) (lf 16980123821) (lf 16980123821)) (lf 140752254075088) (lf 3326245))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218149) (lf 116561118134336) (lf 15906218149) (lf 15906218149)) (node (lf 1630279) (lf 9003056021156922195982) (lf 1630279) (lf 1630279)) (lf 110016824868412175078228012)) (node (node (lf 7600842271574581174406) (lf 14228414548) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12953460911) (lf 7527055302971760164908) (lf 12953460911) (lf 12953460911)) (lf 100949364644900102929432590) (lf 1135041812513980628)) (node (node (lf 1677893641) (lf 7527046280379342618640) (lf 1677893641) (lf 1677893641)) (node (lf 12282388631) (lf 950349690858405902) (lf 12282388631) (lf 12282388631)) (lf 2023635) (lf 70927023808577)) (node (node (lf 8486322024707362447522) (lf 139648580960286) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356146207) (lf 6124958620587021942796) (lf 35738356146207) (lf 35738356146207)) (lf 1990885) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p24392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78c5ed81bf03da17f430886330c7218dc5f68be917e21184368888b17aa22a404d824701860eec0808be505ea0dc43ff81f315cb1e743f248a9837e07b431c8be90c662fb40f18bdb173613b42678ae512fd222e6b186610fea17e43d2888a8ceb0d0c0f18bdb037e092c33a88a917a919d6125822917d6087c5e586411aae1bcc5f18207068606fc6b0867517de35a40f685fd0c2218cc31c8637048e2fb45f48bf10cbe118436885f90776220c5f2879906e21f8c0f94d6986863584125822917d6087c5e586411aae1bcc5f1820703c62f6c0df804b03ba013c5cd8bb504ba0d2409c8bed17e219943ab824707762f941b8870103e61b3c3f38d47064d19d61a18d610496087c5e58d570de62f8c10381bf0cd6091416582c917562f9402d837103e21f843f187950f3220cc44687971006220c33a81ed0062012c029804f17362fa45da809108c204e400a467584522fac10f8bcb0c821bcc5f182070c2218cc31c863717da2fa45f884610da2194c2fc83270dda19d400284709ac3092c0f18bdb037e006404d81ed173618cc12e8bec9aaf078c6ab821f1a31355e14381e317b606fc6ab8be5043e2f2c14a829317de2eac335809f077609223e9c8a30fa5355e0f18bdb0522087c5e546f3868606fc3798bb5009e35840f685ff1aae33fa6b3c2511acb0f045ea4d57827a0d0c6ab4d638cc208da6b0c6f3176a081c1a181e3037e09ac5ea821f0452356c5e58d1917d60dbc140864119fe1fb43f786cf0dae1e643ce8bf10fc6221430a81f5001a17e41c5c66104fe2fb2140c24b03c60a045ed428b97aa2f6c68c828b07162f926adcbd50496081c0f18d5b17b535763f088bb0ff5355e1cc815a8de71bcc5ea826b068606fc6ab85fd0bfe0f0419f8025048d355e1a181bf03da006400d83c1067e18241234d3f80962e6c00c81e317b606fc12e8bed1a470f0469f46f38686078c5ed81bf1aba1bcc454c24f04a22e6c5f6804b0c6607b2379c3431aae0dbc6ae822917d608c40f1821f1a322f2c1038bdb037e1bcc2ff86330c720774691833d17da2fa426380250cc2133c11b8b9b0fd6031c3ca81010ff60bd2379c3431abe2fc430a864103c62f6c0df81ed003600c40258053067a2e6c5f486090d9e354c2a68d290fd6131c267879517da22a434787410eaa1bcc38f8bf29abf06fc31b86d703da006c19e4d5d8462081c1a181e30496076c10f8229179634645f5864104fe2fb43308613046e1fac3ca888d1126194c68387410dd22fc436b87009aaf08c410381e317b6355c1258d5b843e08a45e58d1917d619040f987e30f321fb4140cd53046e2e6c330828117d935663a987009aaf0d0c6aac231040e078c5ed81bf043e08a45e58d1917d619040f987e30f321fb46a98b9b009607b43198bed0cc2094411b4d538126093c11a41e384ee078a6a8c7e309e322f43f6421d843a06fc1568d4f03d217ec2fe84f09a9f005c00c82010c0609126a6c139063d352e049823d0cc619845f78d498d562fb26a3c79f100d35160f98d1f9a720c7a1adc1bf06b6347a6a1c46300a618e423c4d4188c6014c31c847a9a7f19941234d3d91761faa69dc1f3064234e63f188bd100513c6100801f048913b627885b509d934de44c8d3590fa1eba693c7eb0f2a349a698c8ad106d089e36b833e83c7089c0df8d2f17d234c40f18d3386ba079a0f1c04f176a012c5cd80310036006423081bf0bfa17fc308862d0c6618dc0f18beb17da2fc4267854d08e220cc41b87950f3a1f8444087ad1a662f540498257016934ce122828705660ac41568bef17562f2c32f863f00b606e42fc81f90da20dbc19e8be29a63089c0df835d03c934be0df80530c7207a2696c8ad0fb12bfe30f803d03ad24865858921068a2efc57f81ed03ce2f6c114821f123e2faa695c66f014a091a57fcaff176a089c0f381e50bfa18dc00c8bf1048e0d241e08be295ff013c11381e495cb027c16e864f124207b42fe8633048a0b2c363491f95fe2f2c32782dd04222b941ae8b0b0c820a1c48f8921003600c402581dd173625fc6948bd505961b1c36586650eaa1a3a694c0931a4e1e543f087eb03e608d41b78313075a0ce45f14d278f5602d257fcbcb12420b7457f8d191a4b0a4c14a8bab17de027c33582449a4718443198bed0cc208dc690c67d0fd622ec4494d1f8772347619c833b003617fc0f6497f97360b745d5812f020e25fa5e9c5cb0b2e178207fc1bb00b60a640fa40fd81fa007c07f4bd180b219040fa4bc9833e2582144c289178a2f441488bd285130a245e4828b178d0a2614b828917b1346e45988b51055210e45388429a332f2c5ed828917a9345e2ce853b0bc134562a185970b0d344e10882091781344625784ab0b0d1b662c385c10db2183c39e871a8973064401741f78c8207da25ac4b90aee12d24e2c4630ab618d423e49c3850e03444e146678cd2199c2e049c3938603544e24d0f9186218a269c4bd09a5343629384890a1d342e39f87729a1319ac12448598f9e21fc46a40a3878e028c1234835893611b42908835117a2162683c6610cf5341631f86630d2d1a3616882048d0b1a14346860e9a07064c0d24d0186260dda2d1c165029206022b3c5950e4902762a085670b46154a04cc099013a1702305c60b0bfa013c0f64cff827a0cf267ec1b703a5) (ReplayFast.packedGroup 6 0xdc40f9422783ba087c5e586150776089a30ac1dd040e087c5e5822917d6190440187990fc60b1c01d861517e20d941dd8b2e8c2b077410f8bcb10061e643f181b9040e08a45f5864103ea016c5d5809f001a0b1c403879f110e06fc30a86d10bf219741358244858f06e414381f303ea0dc402d8be5058e2eaa057c1dd040e00ec0f18bdb037e092c05785fd0c5a18cc31b8beb17da2fc412e825117362f5404d8245048e0a1c1d68d6707762f8c5f281bd0da2087c5e5864106e234ea057c24b037e02bc01884e0815f092c0f18bdb037e02bc5f6825d0e0d02be12581bf015e1c1e5cd804b09c11bce3ac8751013119d60878baa8297139423e40af84961bcc5da81dd040e00ec0f18bdb037e093c5ea86650cea2fc41b5875703da35843478d3f048a091c2638be3050e0eb41dd81bd02722f940a580af020e2eac16582c317de2f2c32183711a8902be3798bb506d600ec057414b837a0a1c004809117560b2c1618bef1796190c1b88d1f03f102be09c81bd015e052c3d5854b0f2a1c1c40086cf06491bce0df804f06d207b233ac24b03c62f6c1278bd5037e199433a84e186ba07b20a5c14b015e1eec45687ac89b3138426c85c08ceb078c5ed824f17aa092c01d81bf0032014c69f824717d22f8c1d6854d037a1b4409c867483bb06fc0ee824b1a6607740f18bdb0c662fb412e8b9b06330d7418c467582960c943dc86219176200230bc7a70f8d182e3b5844483d70b345d541df88c611f20eec35d03be2fc401d86f317d218840f5863317da0c645cd84ed099e2c2c1358bd503ba078218cc1bf009609f40f241e18cc206ec04984cf03c107ae0ef8bf10de62fa43108461037e079c0f5826b04fa09fc018804f17aa07745cd8bed176a06ec0498661099e153411c84710fd622ec419428b80c20802113c28703c62f6c0df829505262fbc5d5809f1a11077e113831504da18dc13781bf05162e6c5f6803b00a6077c5f484ed099e292a18ac637037e0c52113c637037e089c18ac36503cd0a2e1b281ea844f2f5413f8bed0cc207740dd836b04fa1bcc5cd8be90126133c30e81e19a4208e20eecbd503c62f6c68c828d03ba01845d541dd97aa078c5ed81bf050e346414782010c922fba01dc2270632092c01d8bf104fe0c5201dc343044e06fc01d81eb009e2ed40258b9b0062006c18c824b0de62fa46a981dd075a078c1a48be3067209ac13f828b17aa2fb430b8093099e349c11c403b8632247c18c824b044e18cc3d18bd503c62fb431b8bf10c2e078430885fb06861bcc5f484611aa606fc01d8093099e19f444988970f2a1e743f58837047211c41438d190a9615341008bb50042057a18cc2270686078c5ed81bf03ce0794319804b17da25fc33a42279ab6081c6a981dd075a0d0c0f18bdb037e087c1148bcb17d6190418c863703da006c018804b00a6089c5cd8be917c6182c5ea8d19075e093c5f28d2908aa133c1f2875717d9182e0df8d5303ba0eb41a1863703da006c1138be3009e2ed40258b9b00a600640f18bdb048e19945f6825d12410c665f883191a3a2f8a18cc22917d6185410f8bcb0c82356c1038d5303ba0d0c0f181bf06320c4c1a48bb5009e07b4319863917da2fa4230860b17aa346433081f30bf21f8c45e88828c170d0c305804f1aa607741d681bf048e026c6b088a89a3b356c6a981dd075a0d0c68e83431ab6354c0ee83ad072a0f8a68ec1bf1a39356e1038d5303ba0eb41a181e3037e092c1358bd51ab62f8c10f8229179634645f5864104fa09fc5cd8bed012619843098d5104720dbc3f5833b0f2a1b5c446889317e2194c3748d069ab709ac5ea824b1aa60774189827d04fe2e6c5f680930cc235426abc48f08f535465ea820703c6087c1148bcb1a322fac32081f31aa208e23d2c7a51135355645d87e09aa706e45e5821f03762f541a181bf1aa61e8c319826f03cd354e0de8be303762f540df824b1a7e07923d1c26b0ce907761a181e317b606fc0ee87a30496079c0f2863300962fb44bfc25d17351e8e1a181dd037e1e8c319827f03cd1e8e0ee831517e219d41358bd50c2e2fb430d83430de62fa43d1891f84fa2e6a3d1c093099e348411d46f3837e014c31c81ea8d1b186c230803b099e11c4378867e8ceb0c545f88bed0686078c5ed81bf1a5e079c0f28be90bf618b400b804b009e2fac5cd84ed176a133c4bf8349123e1b1c5f1837d0d19185e5f6834303c62f6c0df865d0cbe19845f78bd504d634bc0f28be90032012c1228b9b09da0b2c267897e862b2fb41a181bf0c6e079c0f580310096014c5cd8be90c2e198418a461797da1874267867d11321e8c3d780b501260c561358bd485030c9c00581f083bb077413581dd0cea08a45f5821f179619046ab86f317c6081c5ea8d5b05020c543f687990fc607d4006861717da184c445461784fe077633a822917d6087c5e586411aae1bcc5f182070686078c5ed81bf1ad2006400d80310096014c0ee804f17362fa45da84610c2e0d245f88d6b17aa35546a98d29062a1fbc26384cf0f3a2fb444287570bf219743474d6b82722fa430b84610c8224843328757048e1a3c1dd84c717ca0dc40f987e10fc61e543cc8833100611c4193854b0d9e1c12490cbe917362fb427684cf124135a633a822917d6087c5e586411aae1bcc5f182070686)) (q (ReplayFast.packedGroup 6 0x6dc3f7879d100a03e45e581dd03ae073c30f8619041207b45f641dd8fde1e7440280f917961fb43cc87e3112620cc3ea8231001a2efc01c80a917ca2ddc1a181dd17da0a14330861f19fa081c1068beb08ba07845f8834706961a345f18bb517d218ac1d183ab06fe0e040c2821f9a22161c322865a83c32f2c0068bbf0faa00e430f8cfd041a2fac1038343112618a41d183ab02de087c5f1838d068a1c545da81e10e0a156c5f4421f8c521b5c38087411a0d07761a1800d177e06dc0ee8bf10c5e087c67e85e903e60dbc1b88be3038a1b5c38083d90675087e0068bbf041208340f6cbdb03c71adc5f541dd801a2efc3118cfd041209ec5ed40f98faa08c40068bbf007202a45f281c101f22fac32381dd17c6078c0f68cfd040e0d0c006821f050a0df422e83a2843f191c0e0837d04f607fc10180610d4a0b5a0f6c343001a2efc308861f0c4618945f68bf117d21b5c23186850e01078e32381c1001a2efc0db81d70c22187c311862517da2fc45f486d708c61a0c30741dd81f22fac32381c10faa00345df8039036e0ebc0ee81d7039e17b430f86230c4a081c190832517da2fc45f4836f0272080c5da80170d1627120eec0f917d6191c4498833001a2efc1a18345068e2ed45f882250c52196c24781dd17d2012c2ad868b0e122fb43a086610c3e19ea0eec00d177e00e4230862503c211bc5f6854b03b31d5c38440f991261f540068bbf007206dc30c8cfd03ae081c10b8bdb04f6117407c8bec832f012c5f440f98cc20d0c33e81e1098e2fa40258be306fa0e8a057c0670405012e0068bbf068a0d1c5da8bf100a22712006c1dd043e0032008c239002217e201dc197032a00ba006c1dd040e02bc1138bd51796078c68c822917d6190401d805d0f2a1fec5ed804b001a0bca025c1dd040e02bc1138bd51796078c68c822917d6190401d805d0f2a224c446827f04fa2fb45cd861303c2195433e8be9091e131c6a1400d801a012c1bd835a8097078c5ed844d17c900ee0068355044e078c68c8bd5015e00ec5ed86610cc62fb45f780f915fa012c5f281d9160e113c3538bf283b300ec006835501f202bc0ee822917d60e5422f8b0f1abe2fcc38f8bf081f3089c1c58bd4801b2f2c0ee822917d6190411381e31a322f540dd820717c607643f687990fc607cc07f837117562f94006866317de0b4c316826c801b2f8c0ee8207044e078c68c81d90fd61e543fd80af17b6003417a8117123d003611381e31a3209b45e581dd040e089c5ea81bb03c634641148beb0c8207643f687990fc607cc1b88be501fe2eac0fa8055113e1fac3ca87fb001a02bc5ed82d317de0bcc17a86970896040427980f9086a0d741f141d9979607741148beb0c82089c0f18d1917aa02bc103803b03b207b41d683af17ca0d7422a83e28097089c5ea81bf0cc2198c5f68bef0c66012a0f6c1bb046e08d42fa8009001e07d469c832483b3089c5ea87510126247a025c1ed05a6012c135405d83761f843f581f5001208e2006c1d900ba2f8c00680250032089c0f18d1917962f540dd81dd040e06fc114835517d607b432085ff03e60dbc19e41d980ba2f8c006808f0032089c0f18d1917aa06ec05781bf0fc61e643f682390cc22fb4319835503d90176006808f0032089c0f18d1917aa06ec05781bf00ba1f8c3cc87ed047219845f6863309c1017604781d9001a09bc00c822703c634645e58bd5037602bc0ee820700762f6c0df81f303ea03fc1b7837100162eac5f280ed05a62fbc33182390fd61fb43f787950f321e743fd889f100a0bcc34a844b0eba111c1d6832506c61b440f6863717e100365e581dd06ca089c0f18d19011e00345f187510fde1e7440287ed0f32227c3f187eb0f2a22343fd826f17962f540dd80af03ba081c01d8bdb16f22dd40f981f501fe0dbc1b8837506e6002c02e8bab17ca03b411482d317d62fbc331869505e61d742258447075a0c942f686d10caa194c2c8877f0ae61c9443688cd115d1d461138bd5037602bc1c582388e0f1fbc57280fe83b32f2c1b281dc801b07740478025044e078c68c8bd5037602bc13f8bed0cc208e43f687990fc600341b78d50801b09fc5f681dd03b2089c0f18d1917962f540578207037e0ce419e83ad0d9e1b5c5f8861b06ca06ec0fa800d111509be137862d83ba076411381e31a3200ec51746158cc62fba1b2c64104522faa137c1e3044e3464136c0af00760d7457e426b973602bc01d81e317b62eac097810712f1089e135826d0cd60d7411383ad03ba08a45f580af037e091c00c809b115109b61ae81dd0452078c11383ad037e09b436386330cca07b400c824684db09bc383422783ba09b411481e3044e09bc3634227844e2f8c1aa861484db089c5f1835503ba087c5e580af00761d441b2826d07822c12136cbab0076078c5ed826d047e2e6c097810713190d961b2826d0c591d46335835503ba087c5e5803b03c62f6c0df809f05960914684826d07962e6c5f28291026a045c4c4470783c6077411486c68c5b2e6c01d81e317b62eac0978107052626221b2c0af0076078c5ed81bf1a4a2bf2113c22706c609ac30a436383ba087c5e581b900760d941b18bf1176a1b4409c83248c2b02bc01d8a18844f07741148beb043e2f2c32081b9040e078c5ed88030f321f8c1138be50522) (q (ReplayFast.packedGroup 6 0x841d68011038a06dc0f083c1077211745ea8be5045208ac1a58bf105222fb46b182958fde22b43ec81d3040e0e8a148c45d04f60a3e3ab83ec845700345df81b703ae1f5445d87eb1ac608dc11a8bed0cc6025413d8bef17560afc57e4229850e0a5c5e5822103f904fe00881c5001a2efc0db8353045208ac19d83390bfe183436786d7003604f45f88bb50c4600f41a581d70fb21f6c45688a3112e22ac22e83e307ce099413d874117aa2fb437a86610a96153433f813f17d10a361108202845708a41a98011001a2efc0db837b06fa2f945e5845d07c609e4132827b17362f545f6829701f3198404980f91a7a08e210fc22b07561c0438285d10b36087c2af426f8d5e1adc35f8bef17da2fcc321865f054a1d7c34a422986a600440eec24b08ba0f8a09fc4c708f900460e2800d177e06dc5bb8bdb0022081c104821717962fac1be86470406007c0108065027e0ce41a0834306ae0d642ff86090db62ed45f8826d007a188c0eb87dd0cb621f42478d1110722fa4230854d08dd04fe5ed800d177e00441048bcb040e0df40e2821717d6191c101806500ce00845bb828d0bfe1b6c1988587074e168432d401197b607140068bbf036e07741be813f075a09bc143829517aa09341148291040608941a981e1078a2fac147860d0d9e0cdc36b8bf1067e1f5445d87eb110207b4008809517de0b445d5433f801a2efc0db8b7703a2074c1a58031007e00e45da802f17d22e6c04c855702bd0a3e0068bbf049a0a1c0e281b719fe0a3c5da8bef007a0b440e98bab0faa025445d87eb04690a460068bbf0c0a19243238bef17d618641474229875a2ddc00b802100ce0194030829117561b6c36b83310b0e08a45f84295878204fa137c3ad06fa07140068bbf04de0a440fe8205044a19245f58bef0c323594147c1c5001a2efc0db824d051e198c11b87ef115a1f640e881d3068600f467f8bb485230df40e28021051b0d4c19e427f812a07b2137c3ad06fa07145bb8605066e1b6c36b8331040a2fc400b806700ca01842c38bab1aca08a60068bbf0c4606dc146824d012a08d43f788ad0fb207441a58bb5030a056a09fc1dd06fa071409f82290c0a09bc1024229838a0df4114413f83ba0df40e2827f027e09be010826e84ff07741be81c50c0a08a61a9833a827f2f6c0ee837d045207140068bbf036e080c1128beb0c3209fc5ea824d06a60cec19c86cf0dae050409f813d17e22ed401e834b039e1f543eb88bb117a1fac44087fd00222fbc16782d117ca06ac5d5809503da0bcc1fa83f1159d0046331863f002109fe0ee827f06fa0b140e283530676182412382730d8d09fe1be81c5004a09be1a98338845307141438229003e00941028605068108a614381c504de0814010806106822eac304828d045109be14386030c9209245f7828f17a907765ed81c51796077414382931a320a541488bab17de2f9404f866b079609220eecbcb17b607140068bbf036e2ddc0ee88bb0faa0d4c13781e103a600c40008003007e00f401c8be9176a2e6c231813d02b6057c0c281830aae09fc2ff86dd0db602642c3802f0916018c23c84db0b820f0c0cc833906f606a213fc13d038a00345df81b719fe0cfc1b783ad078207c45ea87e309e208d20f0c353001a2efc3118bf10dae0782137c1c5001a2efc1258259049a096c5cd8bd517da026c69141e1801a2efc308861f17da1d5c380414b8c5e00345df8031007e00f401c8be9176a2e6c231855b029507765e58bdb03ba0d4c0f0426b97da2fbc32f867a83bb1fac3f081c5001a2efc0db836f03ba07c42f886430012016c5f78bab04d608e45ea866b0596027c1e0824884d707140068bbf049609641268b9b17aa026c1e082cb048107865e58bdb038a00345df81e1067209ac0068bbf075a06dc6b282278fd61f8411b82350be200240fa41e18fd62f2c5ed81c5001a2efc0db8025003600b40a0813f027a2ed401e81e1044e0cec2ff86090d9e1b5c5f88623069607543ec87db115a228c44b88ab04da09bc123827317da09fc37a87410e862fcc22f83e684ff00345df86230a9615345f4847d04fb131c33e426f801a2efc0db834b0fd61f845ed8bd500ba08dc11c86430012024c04a8bef03e22e6c5d5826f001a2efc01e81b70696188c0ea87d9115a225c3eb88bd0ffa0a0c5f682f31a0e112c1f8874317ca2fcc169860a84df2bf41698be5080e069455a426d801a2efc125824d048e2f52113c00d177e089c135c24d1ac9089e1d6800d177e06dc11b8d6483c300345df87eb0fc22f2c5ed81b70be207cc0fa800900b62eac0f083ad1aca07b60db824d0469078632e800d177e04f45da813f028200945ed81c506761b7436d86d717e20d2c0f08bed044e08bc5748aed03da2f543318bef05a62f9420381a51561078632e866103c208a61248bd4844f00345df834b0cba089c1248bd50cc61a945f74227801a2efc0db865d03da2f54331824d17de08d41698be507e2101c204822708be1dc40d28ad4844f2d3c3b8875507cd07b6139824683c3198432f8bd505962fba0eec00d177e06dc1b7837d179608240f940f9812600345df803917ca06dc3ea80f9047208d42f58661075a0ebc67e81d717da2f8c103834304f607145ed821704122fac5e5864706fa080c010833881f31f540068bbf0072) (ReplayFast.packedGroup 6 0xd841d14137801a2efc3118bf10c3e2fb43128be900ba07342f785eb050e06dc028855b138a131c2728b9b012608e43f9887d0f5e02c40a08bdb056a0aec5e58bab00b600541b3813702bd050602e800d177e082408381eb179501760088be3001a2efc0db805d17960ad416082cf059a2f6c5ea8bef17560934331821f0fde1fd445688250fb2226c0e78343068a0d1c5da8bf101fe1844312861f02772fa45f6855b03b103fe0088be3001a2efc0e7834717e20d145da81b703a600c401f814b17d22fb413e89c480bb0a1c0088be3001a2efc0db819717aa03fc5f6861f0cc2095402e8343068a0d1c5da8bf102760c4c00088ad0fde08e4001800903a60a340f84001836e1f643f281d3000207c209dc00d177e095430f81b716ee358c11387ef117622b43ea87e503a600c4000803f007207d40f88be9173618f4320836f08c618d42ad89c509c62fac23d816109b6057c25784ab030600ac09d86d881ff065c5ea8287001a2efc0db80ff075a05041268bdb05760af45d58bef012a198c32187070479050607f83bf077a0eb40cb8bd5050e00445f1800d177e06dc02e8227068a0d1c45d8bb517e21f5411a814b03a503fe0088be3001a2efc07f805d06860d1c5f8875708aa0f9a02ec19717aa00345df81cf02821f545d588bb05a601745f740ff832e2f540088be3001a2efc0db824b049a2f6c15d82bd08ae2eac5f786630c8603fc3f087e3117622f43ea888305320a6c5f886230da20754003c0070bf10a6e3ab83e8853300445f1800d177e0d0c1a383e5052f1d5c5f8419780222f8c0068bbf03860abc1648bdb17de190c16387e11176224c3ea819704b2096c5cd8bed07760a520cbcbef00222f8c0068bbf036e073c1a1834717e20eec22a81d117da187c32f867d03a6131c01f819683a309cc3ab83e4839f00345df81b7039e0744018803f007a00e430f862317d22ed45cd8bed17e213944e242958cca026c13a824685230b4433a426f8eae18bc3474235801a2efc5bb8234819b0af430a800d177e06dc14382bb047202545d540c98192006406640b5889602d211ac6250c3e2fa45f6805109b22712115c74107cd0176331805c84532fbc5d5821f8cc60a8404a82388283016c14c81b7045207d42f485f103a2050410f4229836e1f843f188bb117a1f543f681d10bd6087a07cc24b001a2efc0db827b04f22fb407c8b9a843f025414c823880bb0a6c321805c83c3172c2b0413f8be207e209ecbd30e0502d60cf8418802302d41be8bcb06f62f9409f8333066a0e041bf8329075a00440e2800d177e06dc5bb81e107820f141e1845d17aa0a5c09e822917da19846b187ef0fea22b441287d9113608ac5cd8279046a087c02483ed0196057c2e88098843f00345df81b716ee2ed401e8aff0696074c5f8820d17d618a410f423584f2131c33f874107d908ae0068bbf036e2f945e582971ac61fb445e889f0fde22b43ec803903a608341378bea845311740068bbf036e2ddc13d822904562e6c01c82db046a1fbc45687d903a608ee10681e284570a940c24229801a2efc5da8291007a2fc41a5822a827b02d41bd8be5027e0f045ea801108ba0f0c1e28329001a2efc5bb824b066209545cd8bed054a06145da829117e20d2c09e80cb009a2fa42a683ed0eb21d542b28bf308a22d220c2c049019604f637983ec816b04fc0068bbf016a2fb409e82551ac904f605a8bed001a2efc09e833717e2188c09f83ad002206dc0c28b9b00720d4c1e0845d17aa19840498295047506160088279027a04fc00881c5001a2efc5bb8185006200fc01e8be9176a0d5c67f86dd06ae0f0c22e83ed02be17442e080990675061609e833717e200440e2800d177e2ddc19c822906860d2c19e8bb50dba1174024815f02b60fb40c285d10b8202642ae833b89b6032a114c00d177e04f419b8bf10c4604fc0db81d71aca1f5445d87eb016a2fb40068bbf027e0eb400881c5036e358c11483b917c90ce61e1813e828334f43ea40b5827e05041e180b4866f07141ac86d7067908a614e829704522eac0308bca82830f1409f40b5827a04fc00881c5001a2efc5bb8141098e13641528be91736189401f82db016a0cc60068bbf04a6359205ac3ad038a00345df81b7016a1eb43d588ad11761f643f581d303ae081c1a1833d0c0a0f041dc8bd517ca08d4143829703fe2f2a16dc08f012602445ea8bab04d2199415882448283004413d813f07820502146cd550fa9050609e813f002207140068bbf16ee2f540a0801700320a341298b9b06a60ee40268049067a2f945f48bb50bfe182436b82290d1e2fc43ac834b0a9a03242b2830116610a360a0801717aa04f409f8011038a00345df835307720cf45f285ff0c0a182436d8229051a1a3c5e587550d6e1aac5f9876f17d62fbc3af820d16060bf4573414197aa04f409f8011038a00345df8b770282007c1a983b9067a2f942ff86050c121b6c114828d0d1e1d643aa86f30d5617045f9876f17362fbc050875f04a60b6c581414197aa04fc1d68011001a2efc0db83b917ca1adc35d86ab17d62fcc5f780cb0ebe18fc331829f17361a5412988a5046e20943fa413d827e00345df8b77004a006c0a0813d04960f041e28bd504a609545cd8bed01960a9626e84e70b8104f60068bbf027a2ed401e813f065e)))) (q (q (ReplayFast.packedGroup 6 0x2fb432f861f00720eb414381b700aa0bdc3ff87fd115a22f43ec889503ae19ec1a1822a80ab00345df800700262f940088be3075e2f541618009011e04bc5ed8b9b04b22eac08380cd040e085c5f5864701f22fb430f809100720b140e18287036e0fd41fb80ff04060e8c02a834301b2075c69687b281ff2fb43238b9b16ee0e1c1c4813717d213b4267896701fe268209bc62b1a22196a07fc7770b7e06aa07ccbab17ca00445f183af17aa070c1d6866504e6028c123801f04060e1c0d58bc8819b00245ed800717ca00445f183af17aa004c1618bab011e2e6c083800d177e00e412c812f036e03340e9861f0c322fb45f58273044a25aa066c00917b6001c5f2801117c60ebc5ea801305862eac0478b9b020e00345df8259050e1f5c45e87fd05e9023e0038be500222f8c1d78bd500260b0c0e183ad00122f6c0068bbf052a023c5f6865d0c3e096c06687d9115a225c33e84c704e204cc06440cd80122f6c0068bbf000e2f940088be3075e2f540e183ad052a2fb412d861f011e18242fe82710136004c16182c5036e03340eb80310266030a066c00d177e00445f18343068e2fc46ac86c88027001c5f2801117c60ebc5ea81c3075a00245ed8287001a2efc0db8bcb06e208240098bab05962fbc32181f30fc222ec44987d5019a2e6c14a808f17da197430f825b01fd03360068bbf041200445f181b704b200e40e781d306860d141a386110c4a187c5da813b17e1004e0048bdb001a2efc5e5820900222f8c0038be506e20ebc5ea83ad050e06dc067805b05b207c433587e10fc622ec45e87d50f2e004c0e78317011e2e6c01c809103a617bc00a408f8386026c13882468027070c0068bbf04b209b404d8b9a8013001c5f2828700222f8c0068bbf036e023c5f883470c461b4400483ad075e2f5415882ad05662eac5e58bef00b60dc432181f90fc21f8c45d88bd0faa200c19180050272075c5da835f03b900260088be3011e2fc4368800d177e188c1a38287036e03345ea800917960ae415b80f917de2eac04a823d0fde22b43ec8805110a0c94002801303ae17e412a863f026d00260668bd500222f8c0478bf10da200345df8347000e2f9414381b706e20c8440388a30fce1fc409e8bab057e2fbc3318643001104f604a805b027e08f2066c01117c6023c5f886d1001a2efc1a3800717ca0a1c0db82b1055a0acc5d58bcb17de0dc402d8643064234e40fc408f801a2efc04780cd0c3e186409bc1e317d902d62f685e9036e1f9440281f303960c82047c5f1011e2fbc09e8d48811f00445f1800717ca03e45e583710be217dc32e8287001a2efc0db86630cbe2f545f681c3056209a40a58bab00b607e43f188bd0f2e02d41d68247011e005409c82ff176a0db40e840b5850e00345df81b701f22f2c2f8801117c6001c5f283710cc62f541588bab00b607e43f288ad10421f8c45e88030cbe2fb413485f5064202d41a1828e81f30ab415c861517a903360038be5050e00445f1800d177e06dc06680f906de0dc45e582ad05720adc1108bd517de2eac1d7863f012a2fac11e87ef0d6e22b45f682ff0fb209540c240f981f22fbc15c8bcb0c821abc5f540f98be6001c5f2828700222f8c0068bbf036e190c31f8bcb17d60ab415b822317aa2eac1d78095047a1fbc3f688ad117a201440f8321016a0d0c07c83a30d6e0e1c5f686bf04aa2fcc0d4819f08a22ada066c0cd17da04f409b8bee827b001c5f2828700222f8c0068bbf036e0acc15c82bf17aa2f2c5d5814106e2016c3f78ae503f104de0668bed000e2f94143801117c600345df81b7027a22f43f6814117aa0ac41568bab1796016c1b881f90fca22b44508136832f06dc18f800503ad05060db83af04aa358a09ec00717ca0a1c44f8137826e1d4c1b081410bfe04f20a0c36102472f4c38440cd800e2f94143801117c600345df81b70d6e2fac0668bd5075e048c5e582b9056e2fbc5d58095047a1fb445e889f000e2f9414386bb026f1a543af8bf28247001c5f2801117c61adc5f5814b04f603345ea83af050e00345df81b706e208340f987e10fc622ec45e87d50fda07546a5823d068a2e6c0478095176a2eac0248123018503360038be5050e00445f1800d177e06dc15882ad05662eac5e58bef00b60dc410686bb03ee2fcc3f2875f115a228434a405d86861c02004c1f9001208f2003c00d177e01740668bd5000e093412a8bdb17da0ad411d8bca819b01740068bbf055e0b045ed82091795001e02e800d177e06dc00388ad0fde03345ed820917960b3c1668228800f0174103828700222f8c0068bbf036e1f643f28885026e050415a82bb057a2f2c5d58bef00b6198c32181f908b20dbc0038bf1030a0e8c5f683430296075a003c1b7068e1b4400381d6830b00345df81b7032d050609b87d900ba081c0068bbf036e2f6c1048bcb07060b3c1668bef1756087c3fa8825113605045f6826b030a2fc4364845b032f0e8c1a1836715fe2ed20c2c01117c600345df81b7068e1d0c57f8bf3176a116c0c1c35f074505060088be3001a2efc0db8b7702822fc41a381d7007e00f401c8be9176a2e6c272845506be0a0c0c24141870600345df81b70296075c1a18455074504de402879b00ba081c0088be3001a2efc0db85ed0c46072c5f88137176a04e4191836f08aa) (q (ReplayFast.packedGroup 6 0x12a407cc86301b3230c41f40cd916a219205ac43102ee340a057c5d70e5a1df40098763011f230446188ce80ab218c46187be80971b843a4403f90fe1f3a01ec8cd104d004e3be80118e5a1d22007c16b1a0500360c881a480171934325858680131cfc003c7190ee100160e0864d015d00060088be3001a2efc0db8b7700122f6c00980010496093412d825917aa2fb45cd81c30cca0a5404d80a307920a940028bb5007a0d1409c8007001607543ea88bb10020c94368826f17e1002e5bb800917b600345df800104b62fb41268bd50496070c33280a304b22e6c14a83c9054a184431182970d1d001e0048bdb001a2efc000825b17da085c5f586a500122f6c0068bbf0002096c5f6821717d6092c5bb824d17aa070c33280a304b22e6c14a83c9054a189c35a8bf30d1e0f5c1e982e900222f8c04d8005176a0d140038be517de342c3af8b4e800b01240654001802600245ed828700222f8c0068bbf036e0154000800b179600145f58217039e1f5445d87eb1002012c192800f03da00fa025c00100122f6c0068bbf000a2fac10b81cf0fb222b444b87d7117a1ff43ea88bb113a20043f5800b1796004c0038be5050e00445f181b70bea17cc11b8bd5058a2fbc34a82f307fa35345da800100162f2c02a8101002600245ed8287001a2efc0db823717aa0b0c5d581071736012404d80c3018a09d42638bed0c3e19f201fcbd5058619d2018c87f0f8900160088be3000a2fc4368800d177e188c000800b1796089432381c100aa004c0048bdb00960894323801117c600345df81b716ee0dbc1c38389064204dc4038be9114600fc04740058002002c5e582250c8e004c0048bdb050e00445f1800d177e06dc5bb8361000a0e8c1b78387071204dc5f48625007e075c05a87d5001e04e445d8bb50fd6033406c81ed0d920b145ea40058002002c5e581c100aa00245ed800717ca117c5f98117021e2e6c5d582d100c22fbc36482030ebe0a0c1c487751625000602a800917b600045e581c1000a0dbc0188647044a012e10180610ce900c60068bbf00aa0404009800917b6001c5f28287036e2fac10b861900962fcc07c87ff0ff622b445d87d90fd6074c0188003007207b45cd8bd504e2026c061404b801a2efc5f5861900122f6c10b801117c60d1c5f88345176a0d0c02a81b70ea6117c07f8be9007e074c08b87d9173622b4025828307d900160008bcb00222f8c0068bbf068e2fc41a28bb50686004c0048bdb050e06dc002814b0eae18bc06c8beb042e18640e987d50fba22ec43e87eb100220e407f87010e122fa430486cf0a9611841938471001e131c0f6868f04e62f5207cc44f05e5036631787570296004c0048bdb000e2f94143800d177e191c11280cd0cb603fc3848bf30d4a123c5f4854b089e2fbc23086250ebe11bc20d883b104a208a002c001179600445f1800d177e0d1c5f8834300aa00245ed8005019a0a4436440cd8ea603e2002c00d177e2fb430f801117c60d1c5f88345176a004c0048bdb036e2fac10b804b115a1f64402888f03a600c4002803f064e2fa42f984630c6a156c6ab8654809700245f6800d177e00045e5801117c6001c5f282870fde05045ea82c50d8d00060088be3001a2efc1a38bf1002600245ed800717ca0a1c0db8371041203345f586190c8200040f988ad0fc21f8c44b88bb117a1f5440181d3000a00fc0a5832717d22fb42fa827d009503360088be3000e2f941b8800d177e0d1c5f88345176a0d0c02a810100122f6c1438b770c5203345f9844f01b22fb43ab87090e02156436a811717360a0c024809901850366104861f00020bcc45687fe819b00445f1800d177e0d1c5f8862900122f6c104800717ca0dc41a28bb50686004c14381b70ea6356407f86cf17d2189401f81d30faa22ec3f08801050101560048bdb000e2f942268054801700245ed800d177e08240088be3000e2f941b88013050e06dc0e787d511761f8440081f100160c7a05ac64700222f8c0068bbf036e2ddc1b7838707120c7c09b880717d2228c312808f8fb6075a02ac01300122f6c0038be5050e00445f1800d177e06dc02a8bab011e2f2c16882c317de2f5433182370fda22f43fe82f6811f0dc410482f10ffe22b405a800080ab00245ed800717ca0a1c0088be3001a2efc0db805517960dc4104805b05e235740f84055811e00245ed801117c600345df81b700aa2fcc06c88ad0fb203341a18345068e2ed45f8875301fe2fa4312803f03a6085c07c8bea81ff18d42ad870881f318a409140d980122f6c14387ff05ed0336009800917b600445f1800d177e06dc3ec8805039e085c5f580cd039e081c0088be3001a2efc35a8bed0c3e06141b7819680ab004c0048bdb000e2f94143800d177e01543fd88bb0fd6207413f8bd5058a2fbc3af819f083903365f886230da2075c0028324811f004c0048bdb000e2f94143801117c600345df845f17e6067c02a87fb11761fac40e841d08321d7c1b88bef17960b1413f8bd480ab00245ed828705ed004e0048bdb000e2f940088be3001a2efc1d78bd500260b141618bab011e2e6c0978259020e0334103821717d6191c07c805508be1b2202ac00717ca00445f183af17aa004c1628bef05860024047812f17b600345df8b9b04b22eac08380cd040e085c5f5864701f2) (ReplayFast.packedGroup 6 0x153a37ac54f052e1c82379c72f099d1b7e2cf86dd8b9a1b6e29985e08db311ec45b46d782ce09f436ac7110d8f11f4468433d917e0fbc19e455f8abe232235bc4890a111ad625e84ce8d5f013422746ab809a18d423745f1890217c2353c0e5005d1a960d580f181da03c401743358ca20cd2312c7110c4918e631c81de87971e141e54697887e069207fc46b0b8a03fc191469582b2154a33ac67511a51a362e381490de2154a342c05f01091a0e21c867e8d030214010815a8cff1cfc3b8467b91a2059423e432d84d21f320f3c715065a079a253c4af1086129a2f4c5970bd119d613484fc8ccf1cb43868562827b04f413a834a8c2b150425b84b508fe11a423c8d0f0a9d12a625480f981f2153a0b9c1730c290f0e1e1854e8a0f199c28384508ccb120427d465d808e113a326c30b0102196409a8133096a013404b80ca8c9709ac27c464788d60c8c26886458aae219a31ec4ff04d61592316c171005d18a638686258e5a159a311c1a30326111230ac32b0285113631a844c8c230a5c2a745ff8e1217fc381460b82e2050a26dc0f90949005600a84da8c0b1ccc2b345f78f0a17da2fcc785054915be2b787208bef1c64123456f8ade128a2fac69d0be71cd43b645f1897a13e22f7c051089917b631584708bd7010c02384588bd3172c2ef45b189a213e4230c2cf10890ce6230883486530ca419c43338b160cca160c7110581168e0d689b08ae7163c2d1420f841e344a192c21317a108f60e18d4e836f06dc57f41bd837a0c920fac1b903e906ee0dd823c88db118423645558a82155227dc5d509f5154e2a085528a9f15042a745678bae1d8a0d0c5d9034115962eb87648ac7175c3b045618bae1da2280c5d50a0113fe2ea84fe89f3175427c44fd8baa13f20eac1b703a9157e418881a8abb20c4407447b90fe11ea26cc8bd09b1156e45e87d68ab322f444a4557914e21222a8c8a70f6d11f645a847c8a9b22d4459454b916a2032262c8c30989152646188468a8f230c405453191861fda267c8cd099d13c6412889089cf209442f44e590fa1ed2271c87d0f51138645d889c89bb221c2fc44db911217e226cc8830bf1133e43c85b0898b21ec2d844af90e615ca255c8770ae511f6438857288f721d42b9447990de15ca23bc16b034911d62eb876686971c3c2b342378f1e08da145c5a10695087e0dd821e83830704145447188c611d2237c46308f5079e2a386de8147070c05141438a92050a0dfc1bf03cd07a60df81e883cb06fc0f2420583820812120c1c3048108060e0820083ff07040ff41fd838207f222dc5430ac911662a1855e88af150c2b1445188ce1312227c46308ed113623184788493070c12442438386090a122c1c304890dfe2ce837e8567109c15941d38e26074a131c1c31a550876131821c866714641994447897a134220fc0e7083b064c21a81a6883709d43924419887e06121bcc16506f10fd637d86f703950f2e39a8330878b0a043e443c388d212ca1e0c5b50bc10ef646383b990fe212a1d7c2db118d036624084d3094a0364423438b8a72179a1c0c2970e4d037606e80e1005d0dfe2e685310bc10dd6387872486e70ae43a4437191621c821b7cd1b08a50d9601e845286c710ec0d4435b8b2219443944359916a21021abc6870d02183a1a5c16b00fe061a1a3c78f068b173c13843418d22193c365433f8e5222bc19ec8cd0bae232c3b1433b8e66175c20487110ec50ce634e876d0ee6160438c844301d607da19bc78506410cd6387872886671944037846b09510cc621f800686531a74074876d0b0207da193c2cf107902fe05f802e864715042a843218b9e0b6218fc481094d0c5e2358ce4802b005443e87a085ef061c0b783a285e7168403f81350266025c065804d009212cc178c583030d0ba642187c285b721fc43442d98b3e178a169c06301f50b465fb8bc3041a2f3a167c8cd10990b36035806f13990b0620982c083f3173c2cf81f8859719442c8806f0902145c25342c98d3e1dca163c439001d0b165ec8cbf0416329a160c1ef06f10afe45387f88407150c10142bd8e4a0ae615c88c082b30a5c392415182b205440174009883e1e3400442b9918622c215bc6e90e910ace38c82b18f0e091a157c5410dce154a152c43300110a6e1af83aa830b16e40c242998f2608d214bcd0f11610a5603c8075005d0a463768724851f1c34057428d876a204c140c8c3103109fe2a0846b0a9d09f6396813c84f723344084275828222ba139c8cd10da15ca138c5390b3a177a136c831105d09ae4698269914e214a123c7350ee108ee374872484731c3c68042238f26088a11bc5cf046b14fc2f2422b8b0a0692114c53f17a5089e3c88206844b1e24111c53f0bcd088621c8d0284131e14103c5cf0bc5080e0ab856083f31e3c2f141f78a5e143a0f9c4211a0507862a181e083e320c43e841ed8b9a14d42f041eb86ee078e45a881483bb22d43e0403d807a232a0ecc42d0ee216fc0d241d78e7a1cec30741d38a8e1cec36f41d18a8615820e7c5430ab9023634f87748117022c00b808c839b1cbc3a441cb8d321a6c3074197884a06160bb81a48297064406e81a282832334465413f8bae1c441fe8762827b175c38884150ec504ee38883fd015d04de46188c0825f21943a488b51189048e189834e81ff))) (q (ReplayFast.packedGroup 6 0x84410d8bba8bdb17b410c820d178d17b62f68bbc8c2f00a400e80ca8c1706642e0455d80620e9a158c2b10af2089a131c86b0aba0d42051c2630cd6028c2e046058cd6090a2f6c213192917465288a730626298a2d4c02502bd169631981be8ae7172c2cb85e28ae3174434386fb0eb5148e386860489fb16a423e44f9812e031226dc04f00a61162261c0310b2e172c3c985e284eb1dec396872504ea158a25cc4c3005d12ae287850d0b0616f40d544958092013422c44918d26120425e864b0ac103760b880dc82eb09a425740dd81ba05c40d481a702ea12e223dc65509e21f7a072c48d01ca142a0c7c3c5076905c60c78171034911c633b817c8843063c305428d83161cbc1464239880e059c11c818b102e00fc0d042058842069a0bec72505721d3a091c53d0c99027625e84fc80631e4c018404782ea18b2018c39507360e843bb804713762a945288a630a82163c0b2809d0de22aac2e7822707a61794138857914e62a343db8313155a175c388840906ee205c018847b0ae612040368a9f0a5a256a04ecaa514a205242c7809d12b6111c3dd8a97151a1e8c43586170ae614fc2f282050b9e17fc091409d82ca2a9452881490b1e15041c58a8d00da06043de87bf0c2e0b3c687809d0aa61e8c2e185a5152e17942888523153e120425584fb0e22034c556817d13f5048e23584a10245081610285e4888f17343da428d8626101c1468238861316342c889dc840b173c2ff8c8a808f011c10283a1072a26e44d685410b1a1bb438783090f260e2c3b289b3136a1714235854f10c2219c687827b0282155c45887250e4e193c22389af08e2268c2ec816704e612044db87690a56173c36589bd0d3a1dec4df447183e605f42bd89bf044e1dec4de44478f261d944da870f0472268c0be89bf08121ccc3bd8561137a1a442e786cb0d8a1da42888671088e26da1a5c78d02f908be387870d14cd076621480e7035105f60be85e30af215ec0ec422d8db21ca2115c59d0a7612da0bec5b90b6e10b4115842d0ee1048e64485ed191d011e184820507420e6c1ca804714c2048c2da85b70b72173c2ff8aa70dd21e4c1c58a8b0eca2a540be847f09022a742958509045a1a744ac8aa90a321dec67b417d82ca1c3c3c9838b15161d9454a859502fa256429f85e70aee15e41168a9d0baa144c25e8b8f19ee11f43bd8851155213e4348876c845b142c28480e90d3a27e43ae8aa882fb1e4c1c58a8b0eca2a5428c817d153a14ac2f38cf70aee1dec284869d155105f6545806d0a32175425e817d10a213ec06780d501a628ec4fc8429034d05f608081650e1e165423e8b8b16f6045c0878b7d17020104342412382ca1e4c1c58a8b0eca2a542f285e305321da428885790af6256454e8481097a048c27d885103c606b44fc81f303b229c43b18aa88247033c06a80d3147627e421481a8808f1e4c3b2838b06121654102877707360e543768149008e296c543870f02ca17143d183810d2a21ac327855d0c2e06040be85b70b9e17fc5478c830ef6048c08d8a9114d6254c211853f0ee215e42f3417d8f260e2c3b28a870f46218416785e505321da428889531512042c08984bd0c8a13f43388688808f08140a486ed0f261d941c583090b2a1ddc1cd8395008e173c2f282990ed214440be822d00da06043df8d0f0f4612443878a5c845b16544a689570e1e175424b417d8ae2059452e894d08d61e8c03684da808f16542ff8c91170608bc24b816502fa299452e8bb70ef611ac5338c89045a011a117c70f0e3a2974647846b0cae11c4644420587420e6c1ca87930f7215042c6830907161d945258a43135629242e2846b0e1e059410285cf0bfe294c373854f10c2343c458834b0e4e1dec3278a55008e2e341398481092a1d845264205871629242f282990ed214444a58a4d00da17542408273107a1292023c44f1a8611c400b8047045e17ec31882050d3e1b123b2c5cd0ec91eee2ce853b0bcd129e2ea8481094d0e062c683810aa51ee61cd8a4e8f6f115415847b58a6a17921c5c59d071508e60b38238865b035c19681a089af171423584d68473101c11c47b38e1e1d9a3d7cd2d0f591eae33b874a8f531c3c3868b568f4f15ec2f144978a821244430886b1a1e09cc30b88b10302125c393455581d604ca249c47504ea1ca2248c541013a155424981810f7a185c13988b90921124e249849d04e622bc39347a38b8a154a322c5c509aa19142a947a199d2043c640479f8dda171434a479d88d60c8a3cdc3af00211e6615c80108f2f171c2e48b728f2b1ba420dc72d0836159a3c3c70d0e1e2d523bbc3a1073605723b7c0cd118a1d323b5c46b0ded1da629585e48ecf163437385c70d291d9629985e48ec7102411c47618a5633ba294c34b04ea0cea0f5c33b08120594189871103d62342244c4890a5212da344c6910d89174e20880d118d905862e9868909d105760b0801b02b91d7e37387248c8f162c32344ff8a561a84365432d865a13fa3aec72d0ef604f22efc5b50bbd1d6604d82448eab1a84292c5250a191d4e0a48b0a8ea3119c2e0473d88461cee34f8d0a89231244393471f8d3a1dd2351c42b0d461dd238ac58503551c2638687248323064407781a28e0f14e45e947058a662f4a381c0d30cc9135e2a7864509ad1bde2e284d30c8a) (q (ReplayFast.packedGroup 6 0xd461a887bf036208a44a547bf8f7e17241a886e90f8a20340d8822912bd203640683508f7f0d440d8822912b90d461a883c388960f9a1a8c351078606c40d789591516293c55389b90b2217242cf87bf044a2aa21e1c3510b1a17141e181af135626cc4de87bf0f7226fc387880713590f0e1a883c3104920c62cf822487871f0c0d8859f0786209c112882f8b1a299c39d8a90904f16344a9873b12990f0e3738807078520965478a530dda0564308870f14260e6453243c395220e643088a1486a30d441e1881b835e26e21e1c351103606c43e181af12720f0c4df482388d212d240dc1af13790d461a8881b0b9206c44ac8a4f0f761ba43e288218f122aa240dcaa706a317fc40d81b10f860d444a58a5507871e243dd43518f8606c41a885c50b420e2c29c878912be299c03f870f07850d463e181b102de0e641a8481f80fe0be43e8813486a31b9c2e2858d0b420e2c3c4895f142a01fc0c381450aa6098c1a88d0f145a22c41838723042e08645ef481b8b8a16840d8895d14a614ec3dd807f07861c343c48aae8faf1f5c40d41bd827206f240ec46b1035204625e8810903716342e2854e903330dc5f0810318cd15be2c8856e88871cd43c1869f08861dc240bc70f02f91eae2e487aa8dfb17240e6460f8dfa1be430746f58b1a1bd240ac78f0ed115be2a788671a1e210c458856e9027100c31448118a2a13ea381c519097a1c0a39dc70f0f7110de21b87890e75203e2cb81e08ff71ba43fd480d8f1215ca405c597092a1132403c7890549023638c843d011920163c487688f9313143e448038f1209c2400c6e1039d1ffe0a4812e8dd712f4375455f8b92157a3fec6e70e910ede39785c9076d1f5e13488668e37181c306871b0fad1fee3738b508d2b163434a46398bb2062c39784c880a7014c31c47f98d521db23fbc2e5174d1fd63868733081e0cfa380cd43039d1b4e36987010bf61c6a032c1fd03fe0194005444d8b2e078422685ae8fe306b44c247ed8b2a058c0c042af8b1a0aba3f5c5fd0c121c023eec9e308d6277a003c78d084e001a39ec5fd0c121bfa13ac69304e91a9e38c877482db17640b645a78f161cf22a5c7dd0e490d461a885a681bf037c3534351839223142a583508b4f19dc2d347958e1a1e523f4c41118d9174e07e85d288e31ba423842d7847e0b5a075c6a101d6143216ac23f05a9184632885c508d618423f3c4231a151f962a687088f47052437687a2876f157c11983b68abf1cbc3d543b78abe0eda291c40f0a451d16211867e89ab19dc05584d4899304dc68785c90b1a1b9c2a784c90dd518de31b8700899313243a247e184660eda3efc2b90e4512262ce84888e53165439442478f0a091a3eec2b90e891f6e387870d16a51f663ec86e90dce2d223eccb4d0dda2db23ebc4650a8a161a3e8c0b9017a00ba308c58d0c21180e197814284c7098c3d145a58bfa180c32d414382d2050a0dfc5a5037e18dc3ad47cf8e1a05623cfcc13181a096c60742f18aee0bc2315c4b7096618ac0ef469f8e6a1a7c3c1876c85231634148472b8a721782375c5410b8a1312372c8ff120200ba26ec8f111de00ba251c5910b9211ac37380f981f2128a0dec6eb0dca06f46a384dc87871634376879f0e4a051445881871a1e160c1e147238e4615ac39547c78e1a172437480ae8de711d4135809c8c231844395416d83161bca03bc16d00ee061a0acc5910b8a11ac37681588f830fdc3e047a7886a340a0d3c1a7035216e43d347c58e1a100c05747c38dce1634386840308351f0638685c50dce02ba3dfc6e905791ee62e487b788d61ce23dac59502921e7a3bbc9c7036224fa3b9c1a9034e15ec3b1c5b90bc10fc61fb83f114cd0d8e0bb83628ec31724373846b039a0ebc2a7475d927606c44e045ab8bae050413985ab0e2516f629685e10aee15ec28585bd03451d3e2e2879c8527084414942758e1a09d207fc58b01fd105620b84148b4706c42d147178efe1c5a1d9c72d07650c262ca83088d2f05dc34b468d8b1e1a322d7c5970b5d1d1e2cf82268e2f1ccc1fb87138e1a159a25cc50f0a1a123425c41d78e2e1c4c0eb81cb0ee51ce6373815982b2153a283c5c10142141a15ec70d057a00422d8c4bd0b611c760c981a2825f1bc409785528df7233c09b8010839f165c2e581ce85a31bec16882130432326a22cc4630c1a18042cd8459039e055c38046fb97ee333c1058cb88437237c0d688d8842b14f438e420f84361bec1078c99042a2f3236cc7190db11c9e39c85c082c3118c23381608e3b118c232807f0b4212ca37dc21b17ba32a41058cc08db305bc2c345af8b9611621d9c77d027d0ec61d985af0761169e3a385a70e9d1b4606a89608d971b2c58080d113011b2e06b80d312ed11be23784e88d132bdc57a86e715f11a1e5b8869316cd19ae1208243003219aa192c1b906491a1630182448cd717f40f4465781360902271c6d1037901ce03984e30fb9018603081fc8c9b2cec069898a8c97197c33e441588061054599464989ea3412322c7af0159190e1c184488c67190c0fa463183ea18b632a84f189e21fa20e0c649038113e601a8cfc85eb00e467e429380b6190414982f51aba07d20f6c59f03d9048634985648083010409084f88c531dec31444d78b16135a2f6c70f0ca21c9a10dc5ed042e) (ReplayFast.packedGroup 6 0x35433a85628a4b1e4c1c5432d89020cb2281c5790bc513be3c9876488331cbc3f042d3866216fc34b41f18bb2214442a847d03e21492006c59f02ee1c6421f8697083213bc00685bb0bc2161c28182d280cf019c10045eb8b9617ac22646238e7e1cd41f2446d8996126c23646158b3e179a28dc4f50a3513b634584ec836f09540db44e5836225744ad80778f0201da043c01f0032021a06dc0db09ca1fca0eac61903a918463be84828bdb1e4c3b4442d885a0ac2074c52d01d116f622a83a48b5b1d742ccc1b3035e2582010c021004a03ea124c7930bcd027e04f8248809717a44078779009515c6462854d104d090604f82408ad7062c0b384070341159e02f80850abb006407d45078a0e1c52101c59b040512363c6857281ef1424286848d01ed090e33682428a971f744f0453b82d6188c27740e981d216f42da85b90a16160c0d145258b5a068227bc47504d61402277c16b035104be378812f0ad602ba267c66f048913262ae83a4885716442f642c988560b22263c58b0e9d125e2c984968923144c24844bf8bae1b5a254c58b0951036628980d8867300dc19c44a581a603445a343fb87f60ffc59b44838e5a1d2a164c78b0591105e20b862888b715143a8442f8d1613ba1fac6b90ff10d4632c84b0867f12fc2924335897e1d52194c719084e1dd2191c719084e1c7a18fcbeb1962082c66541d390b206820e5c7350f0615c41fa81d303950be6428835905d10b5e0b4814d030d04ae054812a83a3074422d85991a85075e0eb8770855f05140c0427b9aaa07d2123c42f05ad08b6386833e817308dc05c4195829a0652095c12b026a033c28884fa841308242bc8246827b29540a48aa8817302e4541822d03da04f2116c0b914f604f42cf8229017214fc112827b0fb629fc2c6822d0f7229e2116c59f0b9201fc2c686e70fb6176452c8a8502ce09f430a88d10c9e08b213dc13d0b3e08942e48229017205bc1cc827b05f20abc53c42f980fe061c0a28a7f0ece1c3454242e98902144c25242af94fe281c542846b0ca21c3437a427b827a08a405c83930fb104f605c813d136106760c082e9063d04f605c8a830b2a02e42ec853f027a173413d82f90e5a1c341578629033a1b9c2e385410e72152c39284690ce222bc27484bb099d0be63df8a8484f714fc5e980b914fd04f629f8bd3017229fc373827b05f22a14396813d14b10be62ca87890716296453d873b14f109ee05c853f17a629fc373859502c6176413d8807150a1cb438682af0c52158c0ce87250d22171c2a088af116209cc26784c908fe12ec27b850916c50abe2ca82ae84f702e429f8bd314fe1654534872f04f62a14386840f0ace0abe468854d0ebd09ee29f8bd30e321e242f2838b14fe29ec2db8a790c720ca43b6884f14fa1a442f8422d8a9a1c820dec5c70ffd02e60d8807712ba06c403b81af104a26f41a881bd02ae2a9c2e2858d0a82054c0a2859f098e1764112853f155e1c34201839314ca059c05c807f0c5611fc2d5822d10c2193c411832281732a9c487890b06862a3c05c81e1873e284a0dec077035e26f42cf81b1104a131c487890b06a20d0c1cf8393142629941fd883104522abc55380b9108e2a3a05cc5c50b1a15040b3870f0bb2194430883350fea08b445788b1090609ec0a08d0f06ee1c4c3ce8731037901de0d781b106a21d8440988d10a9a01dc49c859f0f8625642e5839302ae0784395894d0dc2254c2c8837480ef1d8440988d103c6153446781371a1e1cb40d7835104521ecc36f8077028a054c0a682af152a1eac513839314c2059c05c82c1873e283a05cca61066a0b045458a3b05f202e203bc81311a21534386839f0726209c2cf881311a2078c2a688cf026e1cb4201870d14c223fc4808a95141e059c1bb82c10f560cd41888a3b144e2a2c68b853b00ee16e40a1881e8f671f0c4dc476183621d843db87b312be167c36e89550f1215cc1c588048f671edc0f6859f0ec20d44424814502ae20bc29d822510421ecc53340b983da167c29d807f0c5604d4179848b017213743d986e490931d843db81ed0b3e08a441788478f7614ec03f82f1045612cc315804d0d7e04d2420c0bd0c5520be1128aa9105e2a6a41fc58d0b8e1b9c1ba82b903990cd62c88334903714dc09a47b78ec206bc4df89ad0f7e1c3c0d781b1127226d42e48789044a15cc3dd858913721edc4d9476186a20e4c0d781b1137e24e440389af0f121efc11285730f7626d42c4881b0ec226ca301caa7151e11ac54c4195832a180a41dc789071520e629a8bd2826301d43e88130906f1b9c0e648358a6e04c2410cbd31042179a413c58d0ebd203654585131539201641389588faf11ac3eb85f08eef125406246db900a1a7429585b50b6e14242c0876c8be3144c2f8435186a21b6c3bb859f0dba292a157c5c7055d1dde36d81af13551b6e41c85cd0db6203441b819b035e1dda406c837101a20e42e688350db7167c36d48358e0a0dfc1848835036206bc4a04839906e0d440d88954906f0d440808837035e209241bc80d04521ba441c81ed035e26e441b89be9073203411483510dd22a6c54a88378b8e1f1241ac4030f29209654c895d03da26f2406c82503620d4422587890eca0e942cf880c9067171c0e648258896201c1f3480d844a25523dfc7890ec9))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec50087791452286c02a8747145228042e78271144219442f285110ae6289c2c6854114361c3c4d3816500e2129c40a8a2480ab1de42b98a2714561b9c1c584ef1442288c2158297103900360068779068a01541cb838f001a0acc51481bb14021de45168a19134e288438686510ae613bc513843d14461bb42e2838080ab28a40068779143e1dfc51685cf0796279c0d782d9134d0036514800d143e0e5c0ce8a1703820e3c0dd877900aa02341048ac3038a2c7c07f81aa838b287c17f86a10a5613fc36485270b4a189c277868e811b003450f819d142e0e5c0e080550ef21c641a586a3163e03fc12140558ef60e3c36b8209158a015404641c193aa275c3bd86d713b106760068a1f072e06ec5008779050e06744ea89d70ef62764213834b000e1a9c4e085b70d3a0a6413880fd0d9624ec045845d059a1fda0ceca29033a07040068a1f0ef20a240e281ab0e32109c3ba869d035a2602144c7790696109414481850ed10a26590877b163d07163bc8ac3157a1dec1918ac48383003450f838f0ef2082451481c115862af43bd852d158a0a242f241c1945601563bc87bb0ae60e3c0dd8a010ef60b1451080711432052434680550fd906760068a1f071e06ec5008779038215cc3dd820901fe2c3c5948b23162a2b040a4868d0b1e01c40b18055030103fe3bc800d143e0e3c10487bb088e15cc0dd8a0101fe06740e240ff96222c9458b8b1b029201c4328851301fd06763bc8573071e06ec500877b033a0b165938299051316dc003419d82c61eec2238a2100e219440ce8513144506762408595033a128c3a941c595862afc0e28abb1572171c289846b00e2194425441c1801a287c1c78a290412070406b86d0841302d41f541c189e60a1c1cb81bb14021de407e82090382109c00385b70512258403582e504e2022c22e8ba6851328040d6897b04e2102c045897d00e22ea2121c985035a2b0a104c779054a07060d58ac50ef62b0a0d5c08d0ef61fc2046c1ad130d00363bc8433054a003421f839b011a112c2d6839307c902363bc853f0c2a0e82006c1bb14021de4219808d142e0b8c38c844b0d4e1dc434e85b7001a0e6c1ff823501fa0c3c3658c64801b1c643b885b704e216fc353869d1402023450b82e304860a942258177046a06ac187800d0ace07041d5838d05120d5416682c507e625ea0ddc779037608241ca8391143e0e141bd839b0866188c198437b8bee0dea219c4330efa1dfc5944385837608241ca8399070a287c1d0ca290f0206bc4eb4385943e0e142fb81af13b10e1650f877f0ea1082610483a1073e0e141f6443396561e04596439b95821e0456143858c82082651482090ef20e142198b2d0efe0e6a219c7790f020e6e2718a1e870b0e142468030870b28a41048a1f0f0228aa104c779041215cc26442098736287c104837b94521dfc5164209841206ee3bc84e303760e7c50f8a290f021de44d38a2b0b9e08d40e5c1b3128d06ee514877903760e9450f8781064228aa0ddca1f03761de41cc837b070a140c3c0877f0866272c47088e313ae27641a385f50be627344e886910396274c37687d70eca273a219c573143e10cc593843f035e2afa219ca1f0c6214442198149035e1c943a7853f0d3d1d3e21f85f30d221a741a38533157a2ae43958aba88670fbc5888b13086610fc2f983470bea2c1455a869116122c340c5816306591c96596843f158518c62f285cf1455140e50f8779161e27543928b23029218c4595877d1652173c1a38b150a061792318c43f0c61140e2958533163a2c64349872a887b052451341bb942e06ec3bc84e3143e10f41cf850313aa08dc0d989828a07287c3bc877f0a06276411b869f8366261a281c5cf0a061a7a21ec77909c6287c2e7843d0efe1d3c56082d90ea306bc4ea474f88760c841d2443d889619041d2843b087a27640d78ac48c83173c3bc82d88377285c0dd83a1143e18b65158781145106ee31681bb0736287c3be878113aa2cac2208631835e2b02316c9d7165218b450f877f165a11040d78ac28c5b1de427141bb8ef206ec271c573006106ee50f83a50efa1e0421e8b2a81b7025415084f501b606ea192c2130c82127430e862d0649016e106864100b618c209cc13909c513c632084f08e971d5c3f5868e8d6f256c0558a968bbf252c374895c8a4f167429385df0d6d1cae39584c68e77039c1b14047808e161a095c481097a04ac269463d8d2618f226ac4bd09a91cde2c6841b8dce1c3420d4731886a003a0f3c73703cd1cae43082cf0be11c963bc85728e431e442f2415181e60542334c5910dce1daa20cc66908a10f161e284188e3f12f40b688608ca7194c64b8213063d194e0e38219063d13c60fa84f10ca51c563bf870d08e9124e20086930efe1c3424946758e1a1dfc33a428f8b8e1b9c14746d78f16023234ac74100ed13f63e682690f96176424080d709fa140233ac6ed0d29071636b8674838707140e183cc880f171434a418f880e15ac0c5818e8e2705ac0d146758cea2b4a37ac0a101f51b5e36b8ae30de22b7a36bc6e90dda2b8234bc10b020a2e5a33ac6e715a119be12b8c9c8cdb1f645b78b6b0de22d2a32ccba70226300a302c70d0521090e15282430c0a1db226fc4df019118e621182b085eb187c12f82f48b7705ac38e45638d26) (ReplayFast.packedGroup 6 0xb6446f42218af217ca0adc08311ce02d4141815b11ee1e4c2b983cf0991056e484828311ce0884231844b074a0b940c9844b07520d440ad82c7122a0074016802900460c2447889110dca0ff420d422191ce08842c284390f1219fa163c7810efe24da110c8e70442239c0c9815b12121c6c2c48597058e07cc681892b125224b41f781f8858f2424473871b0b2e16742c4819302b60a0c47e87a71a060fbc16383ef122a1e0400e802d0052008c20d86e4858f17544728933124e24943d48931126e15040b28693090211f446887148507239c0b58083058e167c14142c791ce0b1c041c08311e50a0e05a871a842b1a4c2008474840b1a0c2c2822083b3100414741618b9a0a641b3415b88ce15142e787268113171c198408583260812041c90901061e4c042857309de149447d89010106185428885730e8e167c1cb808911ce0d2c0ad408991fa12f447c8911068a0f92042c0830f2623f43068601011202143dd8447053214fc11b85730b72179c37f857b11f6058448b892f12660d2c0ec8197034a1cbc49a89230f0e0fbc248416191f20316231851308d633bc3738910810b237c10a801d004602141b3808311fa165447d87930ae60d9c00e8029018a118c016802311f21b9446c846b0a2601b45cc8105056502260418089061a086a044c21b02c2020c29287930ae60074011853f026a00c40444161803a020c3c985730a4a13bc01486070c02185c06283050a7e0a0c36680310cb5041e2b888368107242408388f702c21674231801d005a119401480230106137429c834705fe1c3c25889110dca193c2e3858d0e5e1e041aac6e706e10c8e2e5880282c30584041421588c6007423280230b3a0d4429c838c8107118c00e8465004616741a885390966020c68b85cd044a0eac47d41618a8a11942d082150db224541a3836712220d5447d415b82d61c6a083c8f711fa23e40b08481003a00a4011890911b20d9c28b80c511f612f40ad89150efe1ccc1fb87170e1a0d5446888d3092224441ac826911d61e3c16584fb11d2033c17e8321010a237c40c806d020e2e820adc3670f12056c19b832311bd056e47d890908c624443c083e50b5e073c17f836d02b50f96488890908c6183430089010dfe11ac3738cf082c3118c30686010a7e05843c485e91212240411b89110dfe1e043738cf719e220cc24c87de82c305841d5c909122a0d5411b891086ab1c5c46781370efe118c00e802d0052008c3e085c900222004372416182020074016802900460d5446f859311f6242448a81610efe0fdc488841b10721b921d0c3f7051d0e6e073871286cf118c00e846700520d9a1c7c537018213b21c6c08309650e1629f861486f71c3424843718e9204dc1b843678b9a14cc274836709d50d4623184650b3a14e41a843678d16030a166c2cd194e327c1278c1a86ab23ec0f688d8868b17242a0846b0b1605b4422886109a21d0c2a743318de204ea193c69301aa2eba17cc46b0b1e1cac2f8817f05f10c8e0d988d8862b059436a833a837b163c0de41618a66058217fc5cb08b10b962d78367039d088e2cd822283df07bc66242cd859a09641298cd0859b30cc1268c28858b09dc18a404f809e0da40f2415f82be005c2ae42b3890211ac25e82e9064e13ea139c77b0f2904ae2ea812a84932e44262412b8a2612042a085c508d611e413984af0a9220f4134812a83f31dec20d40ff945608dc07f41cb91a609a42f8419d844e15ec0f940ff94561e3c51581cb01fe173c0068321033a287c1a5822703f2048c2b9857b0b1207cc40a89a7144e28945168a1d02ca15042ea84810d8e0cea0cec947064206720fcc7110e1e2caa07fc0ff1435072e51582371456060c3a38a1f128e06c44f3418393ce09244a340ff945603fc51682b30f0a1cd450f8331030608dc2d641838bf20acc1c983e281ff28ac0e582cd058a07e40c1873b1442251c036800d0366287c3c8838f0ae603fc0ae8bb9072a022a0c1c2cd14420b144f381af143e1e442b9838f03050b362478122858b07e44d341e78df2079a0e5ca2b0b9e1e3c16c89a714560b1411b81cb0b310b1651581cb143e0e3c5158a1f0f22048c2b981838bae03fc4f3816314522864513870d0305072e0bc8a17001a072c50f8791084a02d42b9838f01fe0574643840d1439072e11b81ca85171e2436d422382ae115a0c2c59f0445060e3768496824728840c282c50a4a287c09181b1001a279c163800f145a0fbc1a38539145228ac5e98737144d048e292800d0246251c05c8a28824714944f38947016a0a2c1bf812303050b165108525144228a441d8a21058a0d1c51542c5943e0dfc5168707144628743e08a26852f05ac0d281a301ce11120c2c18514410a262c686e7102d06162ce8289143e00341c583470a721e245148bd30bc2269c5158a2d0b2a289c03b841b13ce0fbc1fe818514350a262928a20849306b44d342438a560922095c2e900d204aa104cb9b0cba30e20e2c711082612420e0c27310c220720ddc18b0f9215aa0d5c6e70fad06760d989a681f3162c2358513090203e20adc02d003a056c22641998d261402021c0430d01036623580d880a3014422740ff887a286202ac029005a066422d400d801a06ec3bc805508960ea416c85cf0c59015602a8a1e811b06b44ac4055801a)) (q (ReplayFast.packedGroup 6 0x19a0f9c79b0aa507161ea8a2a835316e40d14191888210aa079c19101e600ba0d3c74107b203fa0cec78904090216299842e8013021400489f902e31e4c22a842a801302143a3800882bf2a740e28a3a801305c43bc819d02be256455385d903360214552877b155214941ce828b0012169c3a281a91516293c2ff8a9d01fa298438582690b221ba406984811702059c257417182e2298455381a7155209f446982690353057c4ac808509de2a543c985250c2a0cb454541a782e229840ce815f12b2066c21185a70f161f9c51d869d0ba506765528aa7010a29c41cb839d14c20a345274171872e0212075c52f01d5057e0c28084811f023c291408589de2a540af87930a4a2a2c0b8819d010a07cc55380cf0af6179c288853f0a56256454e84bd0cca213c1e8854900ee289a0b8c15f0a4a2a2c1a58aa909de2a54538873302e228ec20681a9154e0adc0d341a989de2a540af852515160d2c5548a710e6605c451d840d0492256428c89b900da1e4c2e482cb153a14ac3b485b9154a065c3bd81a917e6109c52742cb89de2a540af852515160d2c5548a710e6605c451d840d0492256428c85d7097a03540e284910cca29842b6884f032e0624262424981d2069e552837b153905c60af852515161e4c2778a9508520f4c0d38a9d101a00c406780e7097a283c4ac866510a20d641658aa482bf27e40af823702e1057e4fc8aa702be29c41248170865b1c0c2958a9c84931e4c29f83a70bce2a9455485890e1a1dec2778a950b920f441e78a2708e2293a0afc9f902e227e40c58aa71372058c2778a950f260a6429f85250bce16d42db8aa5151615dc2bc815f15520a2c16487710eda2a744068a3b07de1a44196415f83161cbc2e485d9081e1c34314877b02be233c54e880d097a09221d3c78d079e00c41d343d3885203d40d343bd881a12420f5c18b0e66103c0af417182e225620d4c9b903d629820b8c1ad137103c60b880f1035102fe1fe8401166902ee05d80be86631cfc0c984390d06104c68542f380ee0ef43d542eb8b9e1c82166c5cb053109fe2cf842484b7018c2be85c106621bd2053c5b50b72029a127c46508ce142400e424d87ba049450c42418b8a09fa06dc66301b508ce2ea86ea83cb14bc285417b8a7a0bca092c12507ba08dc4f5894b035a1d1c4d5412588aa1d1c21683dd08ba04942e78791044e165c13881a70bca16240ae80e701ea1444261808b14aa29444d58a4f1492252c5268a050e1a1504038865105d6129c0bd8bb2824b117412683d307be0f7421685cf0f22089c0d385e50af6090426181a50b7e06fc5178a550466103464f8cd1059a079409284de8187093c061424d87a60f7452240c38836030c12f866e8187306412a8c268037009400d80c283cb096c0f24019803216a20f2c24d19a9011602281e482b712f40ad42218442081a1d3c2a5074d10ae23b85b905b1109e1ce84c301150df606a863c83af16e42db838306f9074e39f81d682bf14242858691019e074c2b040218042057a212c16b030d106e1278cab19a6094c61a43738b8e1cb43be870d0dce0dcc41340b184be02c2209c57f0a0d102e171845287cb073c2f7880e879b0f34200840315950f365a283ff15b90df61be83cc8757186410c8cfc865302d41d441798c6e1c02046c413011a16dc3c682d91376023439f84130b6e1e3416c89af13560d2c4d183e50e6a1ba414689ad084e1b5c14c828b135224e407e89c3081631ac24685fe811b0eac0468a470b6e0d2c4f58299035a252a046c4130696104c39f85b7011a27bc0d68299129d023639a84250bfe05e40ae84130f1a0f942db842b0dd202344fc8149099200c419485e504e2279435689f30ca2323a046c6e90b6e0a3414c808d029211540d68c850816106a215c4130b6e27ec0d6829912b5109624684128837252436b894c88271cd439f83e687cb1cd420983ab15060e54212841b07ca16dc3c6857314262aac54789bd00e205742ff8aa702921bb45db82990115109639a83ab150616dc3c6827088271cd420d83ab08262a0a20dc5b705b21cd41d5878d1505104e24684c887cb1cd452943c3835e26ea1d5c73f0e6a0f0a1c6c9fd036202e44ae436d87fa0d943124367886a1a921a8c4ad0cb90b96541825d955e1dfc55541298b6615d409485e084b315d42e04251821a132c172424f84a2096412e824f194509461288c21049a30ba128c25104b6305a1a4c4f9094211ea13fc58b04fd0cc62be85050b810b96172849b1a62216c28d42ff8dce207211dc5c7047501de2e4807681f3171407c42f58b2e17aa172c61d08d904e61a48138858f1dec33342b78b9e2052052c0a5099d0a0e38685aa8477163439c42238b2a08ea10dc781047505863c082b682b7171432340c58b96202a058c0390f5e0bd201cc039099a042405840838c3e13e203bc51509a900b6093895c805320e42e6837f08dd008e3bc8384803b020c0ad890911fa01dc0b088fb04460a0c47c801d0c1a00b401486010046086c3c9853f0bd21bfc06286e48507149403b422391f6244400e802d0052008c17f82230dca0e5c478870f02ce070429288f8838316342a085d509020702111c4630dc21ba437388ed044624020b0c16100ef23dc041815b121201dc488408381060a0c1e988f68507056c2e7878f035e) (q (ReplayFast.packedGroup 6 0x25bc0498201055a07fc30c805b022a31d412f8c04822b128408a865517fe223402c827a80b725bc57c8073020630fc612867700b62bc424786df00d507fe0ff8c51022a2ff20ffc07302063072049c09304a609546048073187d02c610c8213012602c40398c4d055a312a058cca1055a10a2049c09300e62ff412b8c548127307412b8cb280e7043427a84a1132a12244c840338d8201cc0198319025900ce039830100061b0435f86bb0d621e243c9878f0ef2024c0948bd3018e0b4405880330137026c05281ff047a00a406540b1943e02c467c82551971031e57c8af715f62bd434482c70b8e1bea058c23117a60b4410c8c57196a128404a8b3916b62d845ae8b5f053a07e204acd170b3a0fa40eb8064812701cc048c6c1025901ce00186c10d7e1ac43c487930f1e1de403982c5009e34bc40784b501060c641228c0b022a31da041c96f132e26644cd895913221c34396858b0b8e0dc2039c79300060c3c50f86c10d7e1aec35887890f1e1de40398083023a31da041c7790f1e1e4c3c486b10d761afc3608a1f061e07a4039c96f132e26644cd82d1058e1c3415688d10a9a01cc67c8cb904aa337a039c2190ca2209c65d899112b219dc25a8473132500ce66f82191949000e13b826504f20c1c17d824b0d821afc35d86b1000600cc66f8ca5043202c2019c083012a09140198cb519ea1244620403380ae00cc6118c43006a08642508073075500ce04a803305961ec43d284e7012233e465c861f099a198433e40918942124429084cd1975020e63e8c771816315c04981150921000e36086bf0d761ac40018091043e1fbc69680ad021a040c61f8c1d187a086404140ad85422522048c6c10d7e1aec358878901220cd40568bfd180e0864250896d12ea1a4c06340ad8066024c05687ad0f6234b43d284e7069231ec629861f099a192a1a4c3ab094231542668520866b30146288c7301261242048c6bf0d76024408a8bfd180e302410c86130c7e0d22048c6c102263012001c2010006024427a8335182e30b410c84a1018d0cd601982cb0f62139c28f851d0942133466e4091994233640488c2a8007318462f8c5d180213340014245821a040c62040b199c6318c6188cdb01623292100c2011856043460042018206045462e40c792e234344b9409181221242012c8db132a10e419a8025018d07fe2fd85fd048a08020fec99900de2d7a0f4c10b0222000200bc1ff03fa17ec00b81e8803f07f40ff801f0d0912b654b8a9b0ef62a6212ec25d0f021df455644a994f22a0453d84350fae29f2253c95d0ef6257a251ca81150629f453c8a7b086a118c3eb44999422284c3bd8a14892b1a544a1426792be1dfc4a84245803e0912128c9e908e225220dcca8315021dec542406b80d6272205bc1b90c7e197c31984f10fc6156426c86e30cf102ce13387588007184c12880b71132000c69a80b2892300d432283aa816f02dc69b864a81af28dc54980d713e911ee4a489570d26257a1fdc945134a01b450442cb8122040c056424984920fec165416185720582095c58b02550a2633b828888f30b8c23d8a0e881b11e44dc4409946629ec53c83a714f90fc620483f114ee0ff452b440994d22a142048a5887e7103424883f3080229da248ca3107ee2902246c1b314f506a60b581a88907055c17a40d18906193406880d71329120e4b18ad901aa2b2223ec8bf0abd11ee50881f9142511e64dd89bf03f226f223ac47112ae035c4a4447181a2034c51c446f93ea27cc23589f888db26c44f88a81035a02e44a8446788d629aa232ca9b08d62a42206ca3314d21034542446395021b9c21a445b92ba06c454144578b92120a1b4c06b12790d5637086fc83a307444f889430366268a0e8c5a301cb25440d7893881bf25744fe81ad137903064da89f5035a2552053c36b06d2074204fc70d0e5a0d52017c5b501ca037c01787d1026209940534085860e0e3c1bf868b0182021422b8d41050a1304073809e837b1cb40de4459875e0bfa025c72d101e012c37087e51189115e18380c1106902662a1809880d701ac4b78071132101ae036806b15dd113e396872f16b11136349851501aa1bca223c0b507490dc6373865106e111062c884fc807b0b7c01e432b829a0cac210433989960ce221fc303074510f618380c11035014632e805104fd0d5e30783570eb504c6098813286df0dbc1ba4023804602e20d4c1a905b10f2e1e583a48087010c17a41078b8e041a21cc24f09710946309864a806f00dc12840b1812202c201cc25f007110ce2e3843283f316340fc424d87be0932110c78504410eae01a83aa886b002453f40298a6a00a2083c781020d0a262e382888073024401c44338f0220da02dc61900b510be317874a885b0a84324442980d2194a213c5130cd110961b08202813302643bb441b85f60b520e5c6930396085220ac49509b60a121ecc4bd07b1104e2b9895887ff19c426842cb84920b2c56643d98a2619921e9cd4305090e9e34981cb02410e6e29f80e7046a16e42f3857b03450dee0d485e08567162c28982b282a7167c1cd853f0ec502162e68084829705ac0a580e9003a054a196c35f04fd0a562ea86b482a70a54017815304fd09262008248807b114c01e821485970ffc1fc8ad68493112c1fe8415158d019e2c3800b8016) (ReplayFast.packedGroup 6 0x2f5c1dd809b17a62f9c5e682a300d50016002803997a62a0400dc65100b10016686859d0456160c2c0857d00ce0b4400d871d0172001200dc687167d001656c8adb0d262b22001c7930f1e000c002801786ba0fb2005ca91151a2a3c0ec8a8a800b005c00186c10d7e1aec3c9878f000a006c187803907d22844509800b0d2a167425b89e50b061e9a01cc30f07d2107401d8039009100ee07f8a290d2a279a01cc03b021a00de4ad8029892a257200dc0170d821e243c7830100660c0400280030d821afc35d86b10f261e3c00d82d1197233d463e8cf907d20fb41d6834306be0d4c1b08c8d19d633ec09c88090c4234d43ea8039036e310c04d8cde8037006c1808005002e000c36086bf0d761ac43c487930f1e1de4096802918e633cc65884290136336412a82a1142d00a60148073142e03fc5148a2d02461cb4200849f045900a65e983e9075a040427a8057005200d40748773153a2a8c55083ef051d00a627a8a3d151a2a7c153849b067e00a43578cd6806b02e44ff89e913f207644fe401b8602001400b80030d821afc35d86b10f121e3c11585830afa16742c0806705a20c7c247812d17a6048c03984f50035001600b80030d821afc35887890f261e3c0028a01006a0c3c0058d0d096a11a401b804e80170fa41fd8a1114261cc4005404f97a60dfc5078a0b128a28445098a0d0b1a1b9c05586f6806f0dfc50589450a2a283201ac30100672f4c00fca031422285450981d9141d002e34a89e4800b005c00186c10d7e1ac43c9878f0432002c18780330942007c1688c57055a0ad40868005133e267434a877312c900ce3c9800300160c3c36086bf08520ad40198219195a31443b9810b033e25a4328896480671b043c98003061e0ab435f878f000b167400284b6803f1e4c001800b0432084c36086bf0d621e3c250801f023a254a00fc30f1a1a167425b801f18960ab4002c0050b3a17840eb83e8803f043427a89568017086400b86c10d7e1ac43c487930602007c1688b89196a002c2508035006632ba01ac3830c8614ec1d4401f8602086400186c10d7e00d42148b8718a2002c01b82a1055232846568383003d00de51a86511479002e2ce822b0b06002a01ac3010432084c00b80030d82128401a8bd3006d00d63c48793006a312c2ce859f07520e0c0198c4e806f0c0408086c10d620b743c4878f0ef213d428f885709c210b400d8123025a02a413085311052114c1f780338ee60f3200dcd0d14722a7454f8aa315420aa4147401780061b0435f86bb0f121e4c3c787790066006c162804f1a5e203c25a8017010600dc02e8af915ee2bec57a8aef0b22171c04f405d83fa01bc5ad8b6100ca2d7201bc0370d122bbc250849d19dd00de0378058802f34bc25a804f058a203c080830100b6005c035803718e60a841538cd9043a332a01bcd2f058a00dc63d8c7f18e2186c19c40379a5e0a8415382a9006e087433583bb198500de66e803719ad005e697821300b2194403884a1093a276c663859f05ee0e4c00b405996b62d845ae8b5f004b171c373858d0579006e01980030f26287c36086bf0d761ac43c4878f0ef2006c180805902522f4c02d802500d601cc15082a900ba336467683bb0cad01ce6298c7b0416095462d809b18bd0176180806b02520a84153802900b901ae59f8b4316822cf4032c5c70b1a027a02ec4f519ba32f401b809519ae1abc355833f19c22da45b386e716c900a604d8029199a00dc6644029809a02cc05285fd0052077a02dcaf715d62bec05c8693156603a45794025843200942148c510136025465082a1167e194459c4025842608645e984a1004a312c04d8095189a2ce45ad8b6116ba2d7c14f81f8804b128408084f50a3e21743e98025033606d2012c3e909ea084c10c8101004a16d42868a7c80b3024400d405780ae036a012c4a1004900d65bf8c4b00ca0e241c38066804b0eb402b84f501b600941548b391a1a2cea012c025014a0eec1e483c7170a1702012cc930c86327a00dc03300061e4c50f86c10d7e1aec35887890f1e1de4187805b006a009457c805918e633cc00d867715e101663c987790f1e1e2435886bb0d7e1b040018033006a009408e896e804b287c187805b00760094024ccf3196210a412a82ad19b100ee6298c7b0416095462d82ad18bd009608684f5004a26540268049091216bc04140358ef21e3c3c987890d621aec35f86c10006287c019830f050e18fc039891d12322be44b78115006a1864058803b18ea197c12a867718ba0ab462c805903ea0c9405b87e318de31e42ad84d90c6a0754367805c807712845778d0d15e614541bf8af0803725bc48d824f067e2bcc0698ab30dbe01ac25a859d096e01342c1848b07d2006c01d8366822b1e4c3bc878f0f121aec35f86c1000600cc039896f022a047462841158f261de43c787890d761afc360800300660c3c03980b183d225ba039ca1f043201cc6288c55023a024a039c219061e287c0398cb303d2024e4cb89991336194433b870d1322264c25a847308d208ec4ac405b80b6024c08a8157021a25bc0e480b082af301c12f8c7a822b33cc12f8c3c8163043427a89971332266c4c78995067e12244c9808313220da42e4859102ae012a049cc531962307c65b84f5021a13344ca833f1325016e143863f0162)))) (q (q (ReplayFast.packedGroup 6 0xf9c1f68d030b761cc405a819307760efc01083a30132096c1428d1503b61b4c1f240958d2a27d404a89f30b92164404f842513d5027e396870d02c2086a02ec59f17a617842dc8095065a09fc23b814507de017404dc06b149d025634a89f9051e01741fe814513da05bc0c340738b3e1b745578a990e1a01cc29c853f0a562a3c55081cb147e116c4fe832d0e620f9a039caaf071a167c2f085c317a62a9c196827f14a6051433a404788b627f201ec0010f121e4c3c78779008e26fc01e853f00e500f601e8095153617244df85950d2a27fc5e98aa90dce06cc4af80e9026a04cc0708aa30152109c5488d170b72026c05a822f0ece05f409e867707aa28b204dcaa9122a244c1f483e714ee1f44083822f07220a6c0b94095922a1a544ff89130a66024c09a813301c210f405d83ed07d20cbc1af8420812726fc039c1b312bd011e3bc878f0f261e24000803d0126025403985110a7214fc29586b90bba176c00c804703661c344a9895712aa072c25e8949013602d420e894d019e0ecc1358664813725542e4870d07ce026c4a740478a860074396870d11ba24e44da89b3136e072c17989a9134e027c3d3841d047e160c2c280ed082a011a04fc9b50b921c341f389af01370fdc05786e106be203a00cc019010501ce3868bd3010616541b98a950366000c074813301ce2a740678a3b097a10040e58693092601cc00540839372020c14780b507fa26b204ac6950f2601c45e9853f03a1024e01e86950a66173436e837f17a615ec038802901d204cc073843d019e002c1f481931a060fbc1df8629051e09644698a9d147612ec1348481033100a634a853317a601c436e857b000600a4048c1b3010726e41d089ae80532f4c00187a7036600a2038c37313f100f655789bd0b2a01c401e8a9903662574041853f0265020e0748aa1097a1c3407380cf147e10040e5869309262a3c039c4f70c9e11fc115403d8e1a14cc0d9895d01d204cc073843d154228fc07f8401007901c64fe80b908b501be0d9895c80d70a3c3e38a9480cf11642af40658dd2088c2e4879880c3172454a405d8b1a1b9c2e381f280b71a544f640598e5a181415c8036809f1eac4fa40018f2600040278a8080af29ec17f8a78809f000436087890f261e3c3bc804e80a702e44f8404f97a610d45418025150900162b880368003000435d87890f261e3c0028aab009e256c1858301060e0fa41f68a2900a600d41944053955a28f420089fb078628f450881ed07262a5c030844914c619dc0f7404f836227ec00b8035865a0f9c1f680b5087d001636087890f261e3c3bc800506160c041838bd307d20fb401a80b5065a0ea2002c0050d821e243c78bd3003306cc001400580021b0435887890f261e3c00c80050052167c13f85e10b720d7c23b83e707da10c421f4029937a26fc4d48401051e2f4c4dc40058ef21e3c3c987890d621b04000801905760bec07a83e903261cc449c89bd137e269c4db872d05e626d42e6800503490066027859f005203f45e985e10b6a03dc28482f106be0062014c2fb07da00a41c981b117a627fc4fe89ed13f20ff4147404f937a1a544d140058af61782000c00106061e4c3c783ed073e000418187930f1e1de43c486b10d7e1b0418582fd000a0fa40e8804f0ee61c741f7857b0b061b7425b8a83150a00e63968408806f171c3fe40338b2a29f42318274800b000417e830306161b043c487930f1e0fa41f6800512b6006c2dd801f836227ea00dc95b002f06cc4dd4005800a16ec01481b117a60e4c4ff89fd13f20924147400597a607443b983ef000606cc4de89bf051e26e2001c95f00662572000c01b0ef21e3c3c987890d621aec35f86c100062f4c000801f1422284c17d869507d210744f24001809e2f4c002801700720bec00083e9083a07442cf86dd019200dc0888119172500e601c800a809f015c28740398072194451e895b155a0c9c54f403997ee2fac5d6811108f5005e5e98d0d096a167425b837f0b0616042be805306f6005c17d83ed03a20d7c178403386e6256200bc30f00ce099416880170066094200bc0171759006e3c98a070ef21e3c3c987890d621aec35f86c10006001401c800100362eb40278bd30222020a027c00117ee2eb427a8d0d0222265200dc7930f1e00e417d80030d8200043bc87890d621aec35f800500b22f4c041804f067e006c5ae851716cd013e50f80c9009e1adc3288a7880b31e4c3c7803900061b0400087790f121ac435d86bf000a34341bf8a7d12a2145453d404f973e2e4c088809280731de43c787930f121ac435d86bf0d82000c002830f04f2099401c8bf717d62eb45ce8bd7021202b201cc7930ef21e3c3c486b10d761afc3608003000a0c3c13b80391a1a167425b85830b0215f4033801706f60342019c2a1054e2f1200bcba5041a2e8a002c307002e0c1c18083e9000a0164027803280b30c045fb8beb175a13d45e98059153a2a7c5518aa103b228e2027c30706020b740278bd3001619445558a3d155a28a4200872d00b22a7c024812117f22f0c469820d04aa0afc155405983ee015e28685770781002e0058a34809f34342ce822b0b0616042be806705a201245e9871d0069012651e8aad0d262a7a002c3e90092001402d8bd3018d012650f8bf517822eb412f8255173a) (q (ReplayFast.packedGroup 6 0x117c3c783e90f1201640008779155a29cc22783f7007a036c07180e904521cec0428a9f009228f454b83a70aca2a3446b808104da102c50840e380b200f400d40db9376031e0d789fa807b00543c7845f07260f9a00ac45f0f1e0fa4125878900b200043bc83f1002a08bc01e80db01c603a4114808501c21034063859502021cb4314828f045a234446988d7153a2a540f1826904da02b422982110526283c1ec80811515038e06d803d00b21e2400a878f08be0f9c04980978f121e3c02c8029012e006206dc03d00b21e2400a822f08be0fc43c783e70ef2167c05e80db0a7e1d8c14b40e194ce0a3c53040db8142031e53b810715510286314828f11ae2564136803f058100f600a878f08be0f9c3c4805900021de401e80650a7e026401cc039137d02660398bd300e1019622f81d0807b1e241f8803d0046031c4ff828f13f100f63c487790132167c0128629119e04dc34a86dd13de27e44fa85cb06aa080a00ac05908be1e241f8878f07d20f9c00080690ef2240c4838aad14e6113c531813f119e04dc01e806501d208a40428a9f154a1e5c54b8233106618440c486ef0ce60a5c00a89ba80cb1de402c8789155a04fc46b826d12b600fc508839f003500fe1778452807b04fc46a803f119e0a04484890513f6062c0d7856b076a26ec00f80cf0622167c29f83070bc204c42dc814d028500561fb871102ca0ecc46881e306ee0c7418d81dd119e1cb42a0858f046600f40c0818d090a121c0a3801480b3117c050845f0ef22a043c48a8500b226c406d8a4700ca06f407140db88be2a0407080db0869038e382843481c31e2454287790049036e04b845f0ef22a043c4870501b30014542405988be1e24542872d15021c3402c87410ef21b7c53d85c901b2291c1f386e9001e0cf400840d988be1e24542872d15021de405e80370869034e382809797a603640004037806e23142a683930fb6209a02cc45f0ef2034c4f8805901a6117c3c48a850e1a27c43a087790b3e025c52383ed07ce1ba436e8a7b0b92004445f88c5028215343148417058e09f41f78a330d22296420d81fb140e0d6c0128a790e0e10d204bc59f08be1e2454289f10ef21b7453d85c9017a118c04b801081b314e41af82f481a7117c54040d1949229344f58a5509021cc4007872d145e0fbc1be40cb836227e2063c1ed00fe120a05ec5cb084902ee2eb8314816f2aac059ca51137606f455640b1955a29cc20789fa815f02bc34b8658815f046c0878117172502b6387837881531a544fa401f803e256a053c95b14522a5c03b8a9e814b100c1fe89ec813327fc0d8895e80e7112c02cc0b903a1012e2ca87a2807306bc4ff402180de26f2000c79300422a0401087890f262a1404c807300421e4c3c78779014a0004196816b04fe0f9c02c8d030e3a1e9c0aa814f17a623dc47a83ef01e614e401c40018ef21e4c0108099014a019403988f711ea26c453d85c9000a08a44a8800107aa287c33b8457117e231c0a083b9058e18a403b869107de29f429584ab01de0544025400180421e4c03987790f1e1e240008099014a001411489510b960194053859714f626c447a88f70e5a1c341f48bd30a2214e429586b90d7a29e453e848100da12f42b18a33015205dc21d839106c603c450384150586083a054ca690b2a29641f881650a520a0c37087bd055e203a025c59500950296010879301431e3c541409980421e243c98a850f1e1e4c29980210ef22a0c5e980058e5a1c34002843480e7008400087890f261e3c3bc8073150a11b45418099045227c42e584250e1a0f9c1f68a4714f6254437485c9002222fc46282cf028215341638629082e09f434883ef1466296412382d5019e07ec503835b0e121c8c53c85690c9e12244088a7c81332a0c02c89f10e5a10d401b8097917e0e4c0a0827d14b101963868a471362019453d407380421e4c3bc86df08d9016652380590869018e01781050565013622c8010805f171406c402180021e243c9878f00422aac55680a10b3e00bc19686df07ce0fb45288a97016a003c2e48a6307760efc044813b154a1b841148bd30b9602640e785390d720f4a017c0a10b3e00843c78aab0f122ab43968905121200043c9877913f6100c0d8895b0a7e07b411485e1152e04d40998aa50f2e025c03980a5147a013405e87d1005e018c54f862b074e2a32026ca3d152e2ab44fd840307da28a4065817b07260b7c0268a8d08920c5a052c133026a2414484855501c62a7c3e880a480e705a416b818714a2051403940a58a822aac1f6817b07262a34531858b090212fa050c0210f1e2aac3c48aad0e5a00043c987791376028429f81af13f603a4114813502662a7c06780e7147a01242008121119e234c09b8269014a2a5c25e83a70f5614045468a2908fe167442040a584522a942c7854101d22a7c555837f087a2a341f48481016a00f453140a18042006a04ac52b153d01ce396812e80bb0ebc120403d8bae1c4433d83b2804300043c487930f1e1de401e859f0dba01cc34a802113fe2a6c196816b04fe0f9c1f68a551a0605142dd80b503261ba41dd83bf045e101c554854304522f4c2e585c1013214e429586b901421144142860902f100863bc878f0f261e24000803d00e6167c36e805d0a7214fc29586b90bb60254196816b04fe) (ReplayFast.packedGroup 6 0x400b83210002005c005825d0ae6040400f80010352033c30a8aa500762a5c29c852b151a014454f846b056601a408d803519cd002e0058a85002e167c0008207000215cc0058017007601ac0388043006d01c633681b900c729ec54184350b8a1e6c02b404380160f54021403794d22a0c0dc84350e6600da021c03b020200040648a1f14f62a0c0dc80ab08c600f633b8c47188a1cf4137400b800215cc005403993e627ac2c8809e8017005c2cf800100ea002c103803b15362a4428c8aa90b1a1714232825d155e1b9c17f856f1a1e19444588a1506ea0e64533400b802e167c00082070076010c0058039019601c403d40398002005c00583e70efe040421583ef0072028455340398efe0404147803914e9002e01d80170002010c03a800b00c600f455340638076010c031852b0b3e00042f340638b8a018c28a807900f706c44fe40798b1a1dfc147809f080602941c980d0801718542158731016a0fbc005852b0e1a1dfc03c872d051e057c0704079947e113455040758002005c29c861480e3171437387c10f8a27ba035c0010715018e550801313ed010e3bf8a99004a2a5200bc0171502005c4d880170002165402185cf00d615cc2f28071086a14ac036806314f901c61a38a7880d7005c01d8a7a80cb01b42358ba10cba30ea021c017000206e4541857301b1005e00b8065007600040d989b5137e26bc38b88cf11a215241ac80430b9e15cc13885e513720c244d985110a56171423589b709a6044c1744043937e04040008043137901960328a81000215cc032843500d62a0c54281b9004901ae1eb8101088e0742032c101036626ec032877f137d01960008573007607444da89bf13721c3404189bd0b9e0f5c13889ab02b226ca030ca99152e2a6c1b98a9480bb27c403889fe80b71e040dc4059811a001c264404f8ae60022023c1b901b22a02021c57300c900fe05b8aa4807700043b240198b8e018200ac4590865004e201828e800301643c787890026006455780e3007601643c4878f00322abc009801500021de405a841f045208bc5338a4115520fe42c686e70ece08ec1b7846905be0b8c5168a1507aa0e3c03e8081027a152a01dc0590f121e3c00c8aaf0026038c02c87890032257c3c78aaf002600543bc803b14aa1ba401f8731001e02d452083ef14ce0b9c1b7858d0b222aa43838a90807f1e24049403b80b21e243c78019155e004c00a877907aa28b404986df016a02f454d802394ce0a2455440198026016400c853f004600ec5e9869500e100ee01180190026005402c8779016a107c114803b004a293c05f827300d6162436e403b87aa00a61b98a61147602fc51383b305be0d92011c019002600543c7805908be1de401080b913f9008638680b5083e03a41148a65147e2a8455383fd042a234446b854d04da0a442298a5305be071200cc78f00b2008c010802300261e243c7805908be00040e8803b005200645e98539008500ee009845f0046025c0e84023802a1e3c22f80230076299405a8046807701643c7802312ba004c386801508be1de41fe803b14a6116c4fe86df0e622a6451f844d05ce2a84229852b10562f4c2a68291154d00ee02c83fd00261e3c011895d12222434386801508be0004034877907aa065407f82ed08a620b42a8845b13fa05ac36f87310b762a6451f80cf0156113408f8aa10a3203cc03d8a8e8047004c00a8059004602d401f804f0d2a27ac36f803a809f02d43bc840313d600944fc86df13ea172404f85910e0e27ca01fc393004500f634a89f88047167c009801500b200043bc8023004a00f436f81930e62003c2dd83ef077e017c04d85430b962f4c2e0852b0de900f60528495036227ac36e803b8f8e27d2011c59f0026005402c877907aa008c00780bd07de0282011c72d00b60ecc46786950dba00ec09b804e802700543c4878f00b21de45558013137600f429f802314c602d4063402393762ab41fe83b3035e235c5e989fb04da2a9420f8453016628f416f8022807b016400d801380b21e3c5558789155a00540008779007a01fc0f68229151a2a5c3cb8aa5007e298c1c98a510de20174009403f8e5a0ecc04488cf14a204dc1ea87ab145100f602c8015007a298c05a801e807b01644ad878f15561e2455680150ef2007c3988a3d05ce0db2011c3d5145100563c4878f00b2117c000877907d200545558a75155e1c5c39983f70e1a234446b854d03c609b401189bd035e1ca422989fd036625740748229010a2a845538a990a8200fc532873b147e11e41d3803c807f165405680bb04221204509803d81022a3a011c78f002a24444868aab08be0f9c3c48001007a008c03c807513fa052c06e81530656111201ec0590f121e3c00a8a7508be0f9c3bc803995562abc38b88d704da0fdc4ae803f03c1005622f878f07d21e2402c80010ef2005406d8039012229dc01e82290e76021455483f314822a6c21988c711920b6c13682ff08162a440408a14807b01643c4803d0126024601c80db002a117c3c783e90f12016400087790e5a024407482290e7602141f983730c522a7451d8a9511ae0e9c1368a8b08160204507409188be1e3c1f380d3007a036c3c4878f00b201960488002807300f43c480590072036c01e80650a7e01643bc809881c71a544ff40db802a))) (q (ReplayFast.packedGroup 6 0x400787bb0ae608dc1f38011016a00a411780131536295455481591521004e3dd8573046e00440148013002a118c03140158ae600b2009ca95149629ec0448a5c8023294c5478aaf15320b943e78aa6801f00ec4aa895f12a2252c00883e712ba17243e3809f07de165400789388023252c4af870d04ce00ec4aa8001064224e43da84128007002c01d8001000600441e783db002e256c54b8a7314521eec16685c90cee2a34552846b002627ec058818b002a061429f82991376179c2da81630aee008c54f81e501d6033c51e83c50341008e25e8513068900561668aa50a8217242278a2914e6157c1db88bf147a0a6414a85b501d62a7a009c0e9153e144c24085b107360122008c00300160004540895b002227ec0d7838513750046001803b152e002c4ad80010f7603a45468573153e2a941cd838500920be44dd4003801600ec00080030022112c1ee83cf07b6004c00a87bb059a006421a86e7004612b43bd800d0cee29dc548872f0ede0bfa011c44b086a001454d8a77145a019c54840058896001200ac9551286257c4a3894f0ef6023c2af401392ba27f45578a9914ea004c1c289bc80270b3455387bb151e1c340b1853f05320c342f385b5025615dc0f58aa0802300042b980150006002c0008011070a250c4af895100262562008c0150052000c02e80b900210056001800b000200542cf8207004325744fe82e5017100560018011046e27f4172807315050046001800b01ca250a001c0010ae600ec00880190006112c1e784350dce1d04005803b000200543dd80e9004212b43bd8a9115461f5c07c853f061a0d02010c6e70042009453b8a91039a0ebc40e4021804a2a6a00ac95f0ef60092001c011001600040018615085606a419683ef024e257c4ac828f12a1000e00880290e82002c01d80010042000c3dd8023008e00b453b8aa9002a2a42016c0e90f761c341b98a8b153a072c1cd8a3a8047002c0088741000603a401d802100520f5420f80b5004500a63a0805a804700a40118a2c805300a44d880331465000e00189508043018453d4011801600ec000802100220f741e78aaf12ba2a6453a87bb0e1a03a43998a8f15420e6c1de8a3e804300041908615035200b4196401180160044010802f000208dc2e7895f12b225444a789390b1a1c5c46788d11a1e0d6413882b712a6255c23584c702fe0ba2017c2e5002200840058001155e25745418a750f7603a41fb8733151e2a841d3839b147d008600583d715062abc4ae82e500410046005803b000200442e7823512a9004601d8a98801700042b9803b006a0064008800b000200bc2cf8009155a2a5c2f385410a22010452886f100ca1494546846b0b161bdc0264065952e044c0828525151a0acc026c243153d010639680010b3e179c01d8a9702020f3c1ed8a7302e227ec0c5852b153e029c14a8844805f00ec01a80190e8200440058009155a2a5c4dd872d005e29440ae85ff0de2052434680cd118a1d3433b8a29060a320c08b811b021e30545db8041189100be00580090b1e00ec0088a9702020f6c0648a290d6e1494546806d0a3211ac01780950411010e0808a290d6e032454b80090a4a019454640358022002c00fc01f0e8e2aaa00fc03b152e005c080800115560f7c2e782eb049a032451480091376057413886b702922a34036846b172a0d44608401787ba2aaa008c00b0002005c004806b0b3e179c01d803500221dec292852b15222a8c17f842710c20b3c08283d88023002c00b8747002217fc000800900d61b9c01d801e806b1d1c54d84ad00490046035800b0002005c00482d90b861d1c01d83cf002200d43bd8070806b00ec005801700020b642e1800900d60f3c008810107b603243738747006a010c026812280231b9c3a38a9b095a29b400888bf072e050419d8a5c80d7002c00b80010b3e179c28880090b1a0b642e1874700762a641ce85ff14a61bb403585250a562a3c3018aa1103a12f437b80f90fae219c055864f0d22155c006830507fe1b12035c03b0002007e22e8ce90f42046c08b8bfb0082311a00bc00b020200ec0008017003e1d041ee83df0b9e089c175815d019203fc00482710b12144409280ab0dda012c4d9846b0dee0adc4db404b824a1bb40a48263182a11740e387570f3d007e005800900d6002c00b801f00e226fc52a804b0062219c292849910860ccc54840718b8a0f3c1ed8aaf14ee28b4373872f0cee1d3446382db05fe1494548406b8016002400f80170002010c2ff8aaf0dce01a60ae89bf027a3242021c00b020200ec1ed8aaf019228b43738034803f002c004801f0ef61c3400b800b008601462ff85c50b1a294c4de815d0dda05241c0826308ba00c464182170931010e2c6877b020200ec1ed89bd019200340558525151e180c0368519005e08242958aa0803f002c00f8008807b066c06f401f802e1c34005801f004a00de52987b51379007e2e28101007600041ed80c9003e1cb43738749118e0b6c17f8123006b00ec00080ab0079007e08080c9137a03fc055852500ca2a3a00bc03b152a002c0808001002e1d041ee83df0b9e093407f815d04e21bb44da8a9b150e05242eb870d00da125c0b2816314ba27d40cb85bf072a282c0df808b03922ec200bc03b153600ec54a84ad004a2a62005c00b1502) (q (ReplayFast.packedGroup 6 0x27cc332884f0a8e0a046878137069e0d341d882410e9a05140e38231001219c4062828480230004009800b00060d2c006803b011a001c007828b0592005400c870f01fa00144f78a7514de28c423a81670dd21454208801d003e004200cc9eb14a6291452685d908ea172439784bd037615040274015811a0b241a5828b01fa001c53289ed1486295c52f86e908ea12f428a801d14b615cc2ff8009068a3202007ca4b153229b44fa828d14b900360098003011a002c003834b000a00041e88423143600344f3828b086e11d407e87e9142d002e00080030026002c1f3801506420f2a005c005000600040d3800b12ba254434a82051285002e00983ed0002000c152803b051610dc005800f01fa006423881b1148e29645418a7d14661c3c0b386e90a2a104400e8a79003f164424081f10e05007629c83230bfe31e200cc9f113fa27a44fb878105ce035421f8c66801f0674001400b94f62a6410280a8800b092c0098001001600141f183eb0e82256c2b9801e800b002c001828b000a000421b80190c721f9c4ad8a9f147a2aac348851501aa003a00cc0030002002c125801300760fb42e78331002f27ec4ad81b11501002e12580130006023400583e307d6001c3a385bd0561002e001828b000a092c009803b00020a9421b800b0696108c31c80fd002e250c4ae894d1292177c23a8677082231a42178c6a802f0004001800b0e8a15e41458437069603f43f386390846007401d824b0192004c04685730bc6179c2ff85b90d5a1acc35481c3015e074c1a88031008a18ea005c003086e0004152801705160014125801300760fb44a88a7d14b228cc2e78347001612f438780d5066229e433289f10b2212040b3841103e1005e001824b002600ec000844b07da0f8c2e78331002b0cdc0e8400580762a5c001828b007625540098a4b011a001453d834b000e0b244fa8a5d146e035c07e82e1082208e4536842308ba3192002c03b0006004c125800108960fb41f185cf06620012009c0030076000400a819b00260f741eb80168027000400980030a7e08942f285790b6e1dc422a8019000215cc001828b002620c43dd82250af214fc2f285b70eda1a440168015007606bc2514013800215cc00a8019000600ec145838b004210d40128027073a00ec00c801500060a2c000838b004215cc21a8025004e0f6c01e8013005226ec5398a9f151a008c0214029803200041c58003051600542b98021086a00ec0128027007a004c00583db0336060c37386770156135c0d689b2802717144a9801312ad009e2e2854115062a0453e8a690e3e015a012c3cf07aa2a0c4a88a8114f229f450f80ab084d00862728014802f173c39a80550516178c01285750af2009c01585f30832182a00ac001002e173c2f2853f0002005c103857507ae000c39a83e10b9e088405185790bca00ec064874107c203fc00187350b9e00041fa86b3002a1d6a00bc0010ae60064001803b05160e2c00b89f913fa27ec4fb89f308de17142c686e7097a144c17f842701f21f5c43088670c9e1a4416788430aae0f6417484d1020619c44a1853f0d85005e000838b00060a2c2b9801900760d2c10282d3002e08d441882250a7e16dc2dc85790af616243b681a30d22033c01680290042118c254402d937626f44dc89b7035626ca010c029005a00845528a9f05f22a32010c1650f021c3c0108a9d101a2a2c2ea84bd090213ec5c88174805b298452f82f914b500a65538aa105f22a3a00bc00306960004169838b051615cc00c8029002e2a0454189b114b210d42318a7d14f2059438781c08053000c1458001032206a4196805f01f60e7c04340178006000416982050ae600a44dd89af137a26e400b89ac8053000c000820505a615cc037801b03661e044ac894f107e2532012c7350b9e178c2bc85f308861a6c34c81e706ad00863c0823b020e119a00cc03b0032008411b8954804300ec0018337136a0f74246401980762a5c0018001153200644fa869514f60f3c53680210f762a1c4188299044a0a2c4da85b70af22a4c0b1800705921db452e8a3701ae1a4438784410ad5008601d8a990002000c00c89f50d2a29ec1ce80c0803315cc54a834b040a0b4c53d8a6d14ba005e3c0883e802b0dac0614013897a15041e783db129e251c011816d08f9004653583d11441003e03b84610139002e28c8515151100160d889f48007002c01d8001000600144ad823714a22a5c555800f04ba06e43dd82cd151a2a942ff81850a7e0c3423586f1137605740a48012801f0e142b9803e800b003c001800b000200143a3857302ba08dc000803b049a15cc00486ed05d6144411385890b9e09c43a083df01fe1d1c4aa80c91272254c025814904c617b412f815b12ad0016007800b000a129c166800f0016001425380010f76000c01d80090bfe004455784650ff6061429f830d02ba26fc09e801399121abc32e81348023003c004800b000a129c01d84ad00060004386877b070a0142002c0010ae6003c001800b0076000400485ff0022001455787fb070a01a2002c0090e1a00141c28037153100464af802512b9003e0058001001e004411b80010076002c001800f002200842b980290032014c00980b913fd004e3dd80b9007100464a18951092a06bc4ae83211271003e001800b0076) (ReplayFast.packedGroup 3 0x280010026000c41882cd00b1000600282370002000c009800507ce20c415283a4800b00244ad8003000a0024005800d001e004c046800706960a2c1648aab13f629cc53185d10e5e12940c7400d87a228a2005c0090002002c54083210035002e0008003002600241f38205002d0026002801300060234005834b000e003c006800912ba253c4a58943051a2532007c74107be03fa004c03b0026000c005834b011a001c006800f07d6000414582c901fa005400c8011001211d411c400986260c1404682c905160d2c4fe89f713d21724374872f097a145420280d5003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24392 : (runProg 6 (evenMask 217) (s24392,get4 s24392 0) p24392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 57] [40] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 57] [40] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6647 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s24392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R (R Z5073 u14 14) u78 78),Z985,Z985⟩,⟨Z1581,Z6888,Z1581,Z1581⟩,(R u113 Z2509 113)⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨Z1140,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1140,Z1140⟩,⟨(R u43 Z1789 43),Z7172,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2762 120)⟩,⟨⟨Z353,(R (R Z4168 u14 14) u78 78),Z353,Z353⟩,⟨(R u120 Z1237 120),Z5424,(R u120 Z1237 120),(R u120 Z1237 120)⟩,Z2022,(R Z2994 u124 124)⟩,⟨⟨(R Z589 u28 28),Z4806,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1390 92),Z6161,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u107 Z2238 107),Z3277⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1020 92),(R (R Z5093 u14 14) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1601,Z6942,Z1601,Z1601⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z233 65),Z3821,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,(R (R Z5176 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1856,Z7417,Z1856,Z1856⟩,(R u120 Z2823 120)⟩,⟨⟨Z380,Z4338,Z380,Z380⟩,⟨Z1276,Z5493,Z1276,Z1276⟩,(R (R Z2075 u48 48) u56 56),Z3073⟩,⟨⟨Z750,Z4882,Z750,Z750⟩,⟨(R u92 Z1456 92),Z6730,(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u107 Z2277 107),Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1089,(R (R Z5114 u14 14) u78 78),Z1089,Z1089⟩,⟨Z1618,Z7024,Z1618,Z1618⟩,(R u49 Z2579 49)⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨Z1185,(R Z5219 u124 124),Z1185,Z1185⟩,⟨(R u109 Z1924 109),Z7507,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2886 120)⟩,⟨⟨(R u65 Z449 65),Z4750,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1306,Z5549,Z1306,Z1306⟩,(R u45 (R u43 Z2103 43) 45),Z3158⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 Z1497 94),Z6788,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R (R u109 Z2328 109) u111 111),Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1116 u30 30),(R (R Z5132 u14 14) u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7103,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2688 49)⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,⟨Z1204,Z5301,Z1204,Z1204⟩,⟨Z1986,Z7625,Z1986,Z1986⟩,Z2946⟩,⟨⟨(R Z511 u78 78),Z4769,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 (R u92 Z1346 92) 94),Z5760,(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,Z2204,Z3232⟩,⟨⟨Z928,Z5035,Z928,Z928⟩,⟨(R u94 Z1563 94),Z6828,(R u94 Z1563 94),(R u94 Z1563 94)⟩,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R (R Z5079 u14 14) u78 78),Z990,Z990⟩,⟨Z1585,Z6897,Z1585,Z1585⟩,(R u113 Z2515 113)⟩,⟨⟨Z191,Z3773,Z191,Z191⟩,⟨Z1149,(R (R Z5158 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u107 Z1815 107),Z7276,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2774 120)⟩,⟨⟨Z357,(R (R (R Z4180 u14 14) u78 78) u124 124),Z357,Z357⟩,⟨(R u120 Z1245 120),Z5434,(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R Z2043 u111 111),(R Z2998 u124 124)⟩,⟨⟨Z618,Z4813,Z618,Z618⟩,⟨(R u92 Z1395 92),Z6338,(R u92 Z1395 92),(R u92 Z1395 92)⟩,Z2242,(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1030 92),(R (R (R Z5099 u14 14) u78 78) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1606,Z6963,Z1606,Z1606⟩,(R u113 Z2550 113)⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨Z1168,(R (R Z5182 u14 14) u78 78),Z1168,Z1168⟩,⟨Z1863,Z7429,Z1863,Z1863⟩,(R u120 Z2869 120)⟩,⟨⟨Z395,Z4568,Z395,Z395⟩,⟨Z1281,(R Z5506 u124 124),Z1281,Z1281⟩,(R u120 Z2081 120),(R Z3077 u28 28)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4907 u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R u92 Z1464 92) u124 124),Z6740,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,(R u45 Z2306 45),Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1094,(R (R Z5118 u14 14) u78 78),Z1094,Z1094⟩,⟨Z1623,Z7051,Z1623,Z1623⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1189,Z5225,Z1189,Z1189⟩,⟨Z1949,Z7547,Z1949,Z1949⟩,(R u120 Z2890 120)⟩,⟨⟨Z475,(R (R Z4754 u14 14) u78 78),Z475,Z475⟩,⟨Z1317,Z5611,Z1317,Z1317⟩,(R u109 (R u107 Z2141 107) 109),(R Z3181 u30 30)⟩,⟨⟨Z894,Z4942,Z894,Z894⟩,⟨(R u94 Z1501 94),Z6798,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u45 Z2337 45),Z3462⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z1125,(R (R Z5138 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1731,Z7148,Z1731,Z1731⟩,(R u113 Z2719 113)⟩,⟨⟨Z335,(R (R Z4128 u14 14) u78 78),Z335,Z335⟩,⟨Z1212,Z5327,Z1212,Z1212⟩,⟨Z1990,Z7687,Z1990,Z1990⟩,Z2959⟩,⟨⟨(R u107 Z542 107),(R Z4781 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 Z1350 94),Z5772,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u43 Z2212 43),Z3237⟩,⟨⟨Z932,(R (R Z5059 u14 14) u78 78),Z932,Z932⟩,⟨(R u94 (R Z1569 u78 78) 94),Z6863,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R u49 Z2490 49),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z996,(R (R (R Z5085 u14 14) u78 78) u124 124),Z996,Z996⟩,⟨Z1589,Z6910,Z1589,Z1589⟩,Z2522⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,(R (R Z5164 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1840,Z7292,Z1840,Z1840⟩,Z2787⟩,⟨⟨(R u16 Z362 16),(R (R Z4184 u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,Z2049,(R u43 Z3018 43)⟩,⟨⟨(R u109 Z659 109),Z4859,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1441 92),Z6669,(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u43 Z2250 43),(R u112 Z3306 112)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1042,(R (R Z5104 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1610,Z6968,Z1610,Z1610⟩,(R u113 Z2554 113)⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨Z1177,Z5195,Z1177,Z1177⟩,⟨Z1884,Z7474,Z1884,Z1884⟩,(R u120 Z2875 120)⟩,⟨⟨(R Z403 u80 80),Z4616,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1287,Z5515,Z1287,Z1287⟩,(R u112 Z2086 112),(R u45 Z3119 45)⟩,⟨⟨(R u16 Z785 16),(R (R Z4911 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1487 u30 30),Z6749,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 Z2312 45),Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1099,Z1099⟩,⟨(R u16 Z1635 16),Z7076,(R u16 Z1635 16),(R u16 Z1635 16)⟩,Z2648⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,⟨Z1193,Z5241,Z1193,Z1193⟩,⟨Z1964,Z7570,Z1964,Z1964⟩,(R u49 Z2902 49)⟩,⟨⟨Z495,(R (R Z4758 u14 14) u78 78),Z495,Z495⟩,⟨(R (R Z1333 u28 28) u30 30),Z5642,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,Z2177,(R u94 Z3193 94)⟩,⟨⟨Z905,Z4959,Z905,Z905⟩,⟨(R u94 Z1547 94),Z6806,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u109 Z2361 109),Z3467⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨(R u94 Z1129 94),(R (R Z5142 u14 14) u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1756,Z7153,Z1756,Z1756⟩,Z2734⟩,⟨⟨Z343,(R (R Z4144 u14 14) u78 78),Z343,Z343⟩,⟨Z1222,Z5374,Z1222,Z1222⟩,⟨Z1995,Z7832,Z1995,Z1995⟩,Z2965⟩,⟨⟨(R u107 Z551 107),Z4790,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1371,(R Z5787 u124 124),Z1371,Z1371⟩,(R u43 Z2223 43),(R Z3260 u111 111)⟩,⟨⟨Z957,(R (R Z5063 u14 14) u78 78),Z957,Z957⟩,⟨Z1573,Z6872,Z1573,Z1573⟩,(R u49 Z2495 49),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R (R Z5089 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1593,Z6934,Z1593,Z1593⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z225 65),Z3816,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1160,(R (R Z5170 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1849,Z7406,Z1849,Z1849⟩,(R u120 Z2815 120)⟩,⟨⟨(R u16 Z368 16),Z4273,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1261,(R Z5485 u124 124),Z1261,Z1261⟩,Z2062,(R u107 Z3044 107)⟩,⟨⟨(R Z665 u78 78),Z4866,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1447 92),Z6724,(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u107 Z2270 107),Z3320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,(R (R Z5108 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1614,Z7016,Z1614,Z1614⟩,(R u113 Z2558 113)⟩,⟨⟨Z276,Z3864,Z276,Z276⟩,⟨Z1181,Z5213,Z1181,Z1181⟩,⟨Z1889,Z7480,Z1889,Z1889⟩,(R u120 Z2880 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z4733 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,Z5542,Z1301,Z1301⟩,(R u120 (R u112 Z2092 112) 120),(R u109 Z3141 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4915 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 Z1493 94),Z6763,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u109 Z2317 109),Z3412⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R (R Z5128 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u92 Z1656 92),Z7089,(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u120 Z2673 120)⟩,⟨⟨Z321,(R (R Z3980 u14 14) u78 78),Z321,Z321⟩,⟨Z1199,Z5270,Z1199,Z1199⟩,⟨Z1975,Z7618,Z1975,Z1975⟩,(R u113 Z2930 113)⟩,⟨⟨Z505,(R (R Z4762 u14 14) u78 78),Z505,Z505⟩,⟨(R u92 Z1337 92),(R Z5751 u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,Z2200,(R u94 Z3204 94)⟩,⟨⟨Z920,Z4965,Z920,Z920⟩,⟨(R u94 Z1554 94),Z6821,(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3491⟩⟩,⟨⟨⟨Z178,Z3733,Z178,Z178⟩,⟨(R u94 Z1135 94),(R (R Z5148 u14 14) u78 78),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1780,Z7161,Z1780,Z1780⟩,(R Z2755 u56 56)⟩,⟨⟨Z348,(R (R Z4156 u14 14) u78 78),Z348,Z348⟩,⟨Z1230,Z5380,Z1230,Z1230⟩,⟨Z2017,Z7843,Z2017,Z2017⟩,Z2979⟩,⟨⟨Z565,Z4800,Z565,Z565⟩,⟨(R Z1385 u28 28),Z6007,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2229 107),Z3264⟩,⟨⟨Z962,(R (R Z5067 u14 14) u78 78),Z962,Z962⟩,⟨Z1577,Z6878,Z1577,Z1577⟩,(R u49 Z2505 49),Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,(R (R Z5074 u14 14) u78 78),Z986,Z986⟩,⟨Z1582,Z6889,Z1582,Z1582⟩,(R u113 Z2511 113)⟩,⟨⟨Z188,Z3767,Z188,Z188⟩,⟨(R u94 Z1141 94),(R (R Z5155 u14 14) u78 78),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u43 Z1792 43),Z7236,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u120 Z2764 120)⟩,⟨⟨Z354,(R (R (R Z4177 u14 14) u78 78) u124 124),Z354,Z354⟩,⟨(R u120 Z1240 120),Z5430,(R u120 Z1240 120),(R u120 Z1240 120)⟩,Z2029,(R Z2995 u124 124)⟩,⟨⟨(R u92 Z594 92),(R Z4810 u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1391 92),Z6227,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u107 Z2239 107),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3612,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,(R (R Z5094 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1602,Z6943,Z1602,Z1602⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1165,(R (R Z5177 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1858,Z7419,Z1858,Z1858⟩,Z2833⟩,⟨⟨Z382,Z4400,Z382,Z382⟩,⟨Z1278,(R Z5496 u124 124),Z1278,Z1278⟩,(R u112 Z2077 112),(R Z3074 u28 28)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4904 u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R u92 Z1461 92) u124 124),Z6733,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,(R u45 Z2297 45),Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1090,(R (R Z5115 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1619,Z7028,Z1619,Z1619⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z294 u78 78),Z3875,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1186,Z5220,Z1186,Z1186⟩,⟨(R u109 Z1931 109),Z7541,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2887 120)⟩,⟨⟨Z455,(R (R Z4751 u14 14) u78 78),Z455,Z455⟩,⟨Z1307,Z5550,Z1307,Z1307⟩,(R u109 (R u107 Z2129 107) 109),Z3169⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4923,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1498 94),Z6790,(R u94 Z1498 94),(R u94 Z1498 94)⟩,Z2329,Z3436⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1122,Z1122⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7104,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2694 49)⟩,⟨⟨Z332,Z4064,Z332,Z332⟩,⟨Z1206,(R Z5310 u124 124),Z1206,Z1206⟩,⟨Z1987,Z7627,Z1987,Z1987⟩,Z2947⟩,⟨⟨(R u43 Z519 43),Z4774,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1347 92),Z5761,(R u92 Z1347 92),(R u92 Z1347 92)⟩,Z2205,Z3234⟩,⟨⟨Z929,Z5046,Z929,Z929⟩,⟨(R u94 (R Z1566 u78 78) 94),Z6833,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,(R u112 (R (R Z2484 u80 80) u111 111) 112),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,(R (R Z5080 u14 14) u78 78),Z992,Z992⟩,⟨Z1586,Z6898,Z1586,Z1586⟩,(R u113 Z2517 113)⟩,⟨⟨Z192,Z3774,Z192,Z192⟩,⟨Z1150,(R (R Z5159 u14 14) u78 78),Z1150,Z1150⟩,⟨(R u107 Z1819 107),Z7281,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u16 Z358 16),(R (R Z4181 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u120 Z1246 120),Z5435,(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R Z2044 u111 111),Z2999⟩,⟨⟨(R u45 Z634 45),Z4816,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1397,Z6485,Z1397,Z1397⟩,(R u43 Z2244 43),(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1033 92),(R (R Z5100 u14 14) u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1607,Z6965,Z1607,Z1607⟩,(R u113 Z2551 113)⟩,⟨⟨Z263,Z3847,Z263,Z263⟩,⟨Z1170,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1170,Z1170⟩,⟨Z1866,Z7430,Z1866,Z1866⟩,(R u120 Z2870 120)⟩,⟨⟨(R Z400 u80 80),Z4584,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1283,(R Z5507 u124 124),Z1283,Z1283⟩,(R u120 (R u112 Z2083 112) 120),(R Z3078 u28 28)⟩,⟨⟨(R Z776 u111 111),(R (R Z4908 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R u92 Z1465 92) u124 124),Z6742,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,(R u45 Z2307 45),Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z5119 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1625,Z7068,Z1625,Z1625⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z298 u78 78),Z3880,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1190,Z5226,Z1190,Z1190⟩,⟨Z1955,Z7552,Z1955,Z1955⟩,(R u120 Z2891 120)⟩,⟨⟨(R Z484 u14 14),(R (R Z4755 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1327,(R Z5614 u124 124),Z1327,Z1327⟩,Z2155,(R Z3182 u30 30)⟩,⟨⟨Z898,Z4953,Z898,Z898⟩,⟨Z1503,Z6800,Z1503,Z1503⟩,(R u112 (R u109 Z2356 109) 112),Z3463⟩⟩,⟨⟨⟨Z158,Z3715,Z158,Z158⟩,⟨(R u94 Z1126 94),(R (R Z5139 u14 14) u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1742,Z7150,Z1742,Z1742⟩,(R u113 Z2720 113)⟩,⟨⟨Z336,(R (R Z4136 u14 14) u78 78),Z336,Z336⟩,⟨Z1213,Z5330,Z1213,Z1213⟩,⟨Z1991,Z7724,Z1991,Z1991⟩,Z2960⟩,⟨⟨(R u107 Z545 107),Z4784,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 Z1351 94),(R Z5776 u124 124),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u43 Z2213 43),Z3246⟩,⟨⟨Z933,(R (R Z5060 u14 14) u78 78),Z933,Z933⟩,⟨(R u94 (R Z1570 u78 78) 94),Z6869,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,(R u49 Z2491 49),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z999,(R (R Z5086 u14 14) u78 78),Z999,Z999⟩,⟨Z1590,Z6913,Z1590,Z1590⟩,(R u49 Z2523 49)⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1154,(R (R Z5165 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1841,Z7398,Z1841,Z1841⟩,Z2807⟩,⟨⟨(R u16 Z364 16),(R (R Z4186 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1255,Z5442,Z1255,Z1255⟩,Z2050,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z660 109),Z4860,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1442 92),Z6713,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u43 Z2251 43),(R u120 (R u112 Z3310 112) 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z5105 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1611,Z6974,Z1611,Z1611⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z271 u14 14),Z3860,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1178,Z5198,Z1178,Z1178⟩,⟨Z1885,Z7475,Z1885,Z1885⟩,(R u120 Z2876 120)⟩,⟨⟨(R Z404 u80 80),Z4688,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1292,Z5522,Z1292,Z1292⟩,(R u120 (R u112 Z2089 112) 120),(R u45 Z3121 45)⟩,⟨⟨(R u16 Z794 16),(R (R Z4912 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1488 u30 30),Z6752,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u109 Z2314 109),Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R (R Z5125 u14 14) u78 78),Z1101,Z1101⟩,⟨(R (R Z1647 u28 28) u30 30),Z7077,(R (R Z1647 u28 28) u30 30),(R (R Z1647 u28 28) u30 30)⟩,(R Z2650 u56 56)⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨Z1194,Z5245,Z1194,Z1194⟩,⟨Z1965,Z7574,Z1965,Z1965⟩,(R u113 Z2921 113)⟩,⟨⟨Z499,(R (R Z4759 u14 14) u78 78),Z499,Z499⟩,⟨(R u94 (R u92 Z1334 92) 94),Z5671,(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,Z2178,(R u94 Z3197 94)⟩,⟨⟨Z906,Z4960,Z906,Z906⟩,⟨(R u94 Z1549 94),Z6810,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u109 Z2363 109),Z3472⟩⟩,⟨⟨⟨Z164,Z3721,Z164,Z164⟩,⟨(R u94 Z1130 94),(R (R (R Z5145 u14 14) u78 78) u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1768,Z7158,Z1768,Z1768⟩,Z2742⟩,⟨⟨Z344,(R (R Z4148 u14 14) u78 78),Z344,Z344⟩,⟨(R Z1223 u56 56),Z5375,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1996,Z7833,Z1996,Z1996⟩,Z2967⟩,⟨⟨(R u107 Z554 107),Z4792,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1374,(R Z5825 u124 124),Z1374,Z1374⟩,(R u43 Z2225 43),(R Z3261 u111 111)⟩,⟨⟨Z958,(R (R Z5064 u14 14) u78 78),Z958,Z958⟩,⟨Z1574,Z6873,Z1574,Z1574⟩,(R u49 Z2496 49),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,(R (R Z5090 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1594,Z6938,Z1594,Z1594⟩,(R u49 Z2527 49)⟩,⟨⟨(R u65 Z226 65),Z3817,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R (R Z5171 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1850,Z7408,Z1850,Z1850⟩,(R u120 Z2818 120)⟩,⟨⟨(R u16 Z370 16),Z4274,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1266,Z5486,Z1266,Z1266⟩,(R Z2072 u56 56),(R Z3047 u124 124)⟩,⟨⟨Z724,Z4867,Z724,Z724⟩,⟨(R u92 Z1450 92),Z6725,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u107 Z2272 107),Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,(R (R Z5109 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1615,Z7021,Z1615,Z1615⟩,Z2574⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨Z1182,Z5214,Z1182,Z1182⟩,⟨Z1890,Z7483,Z1890,Z1890⟩,(R u120 Z2881 120)⟩,⟨⟨(R u65 Z437 65),Z4736,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,Z5544,Z1302,Z1302⟩,(R u112 Z2093 112),(R u109 Z3143 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 Z1494 94),Z6779,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u109 Z2324 109),Z3415⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R (R Z5129 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u92 Z1658 92),Z7090,(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R Z2678 u124 124)⟩,⟨⟨Z323,Z4010,Z323,Z323⟩,⟨Z1200,Z5276,Z1200,Z1200⟩,⟨Z1976,Z7620,Z1976,Z1976⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4765 u14 14) u78 78) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1338 94),Z5755,(R u94 Z1338 94),(R u94 Z1338 94)⟩,Z2201,Z3205⟩,⟨⟨Z922,(R Z5018 u124 124),Z922,Z922⟩,⟨(R u94 Z1556 94),Z6823,(R u94 Z1556 94),(R u94 Z1556 94)⟩,(R u112 Z2475 112),Z3493⟩⟩,⟨⟨⟨Z182,Z3735,Z182,Z182⟩,⟨(R u94 Z1136 94),(R (R Z5149 u14 14) u78 78),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1781,Z7163,Z1781,Z1781⟩,(R Z2756 u56 56)⟩,⟨⟨Z349,(R (R Z4160 u14 14) u78 78),Z349,Z349⟩,⟨(R u120 Z1231 120),Z5381,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2018,Z7846,Z2018,Z2018⟩,Z2989⟩,⟨⟨(R u16 Z566 16),Z4802,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u92 Z1387 92),Z6021,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u107 Z2230 107),Z3265⟩,⟨⟨Z967,(R (R (R Z5070 u14 14) u78 78) u124 124),Z967,Z967⟩,⟨Z1578,Z6883,Z1578,Z1578⟩,(R u113 Z2506 113),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z988,(R (R Z5075 u14 14) u78 78),Z988,Z988⟩,⟨Z1583,Z6895,Z1583,Z1583⟩,(R u113 Z2512 113)⟩,⟨⟨Z189,Z3769,Z189,Z189⟩,⟨Z1144,(R (R Z5156 u14 14) u78 78),Z1144,Z1144⟩,⟨(R u43 Z1801 43),Z7270,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2769⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u120 Z1242 120),Z5432,(R u120 Z1242 120),(R u120 Z1242 120)⟩,Z2035,(R Z2996 u124 124)⟩,⟨⟨(R u92 Z607 92),Z4811,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1393 92),Z6318,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u107 Z2240 107),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1024 92),(R (R Z5095 u14 14) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1604,Z6953,Z1604,Z1604⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z239 65),Z3825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1166,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1166,Z1166⟩,⟨Z1859,Z7420,Z1859,Z1859⟩,(R u120 Z2867 120)⟩,⟨⟨Z383,Z4416,Z383,Z383⟩,⟨Z1279,Z5497,Z1279,Z1279⟩,(R u120 Z2078 120),(R Z3075 u28 28)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4905 u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R u92 Z1462 92) u124 124),Z6734,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u45 Z2299 45),Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,(R (R Z5116 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1620,Z7033,Z1620,Z1620⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z295 u78 78),Z3876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1187,Z5221,Z1187,Z1187⟩,⟨Z1939,Z7542,Z1939,Z1939⟩,(R u120 Z2888 120)⟩,⟨⟨Z459,(R (R Z4752 u14 14) u78 78),Z459,Z459⟩,⟨Z1315,Z5558,Z1315,Z1315⟩,(R u109 (R u107 Z2139 107) 109),Z3179⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4930,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1499 94),Z6793,(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u45 Z2334 45),Z3437⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1123 94),(R (R Z5136 u14 14) u78 78),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7110,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2714 113)⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,⟨Z1207,Z5319,Z1207,Z1207⟩,⟨Z1988,Z7660,Z1988,Z1988⟩,Z2949⟩,⟨⟨(R u43 Z522 43),Z4775,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1348 92),Z5768,(R u92 Z1348 92),(R u92 Z1348 92)⟩,Z2206,Z3235⟩,⟨⟨Z930,(R (R Z5057 u14 14) u78 78),Z930,Z930⟩,⟨(R u94 Z1567 94),Z6857,(R u94 Z1567 94),(R u94 Z1567 94)⟩,(R u112 (R (R Z2485 u80 80) u111 111) 112),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,(R (R Z5081 u14 14) u78 78),Z993,Z993⟩,⟨Z1587,Z6902,Z1587,Z1587⟩,(R u113 Z2518 113)⟩,⟨⟨Z193,Z3793,Z193,Z193⟩,⟨Z1151,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1151,Z1151⟩,⟨(R u107 Z1828 107),Z7284,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2778⟩,⟨⟨Z360,(R (R Z4182 u14 14) u78 78),Z360,Z360⟩,⟨(R u120 Z1247 120),Z5436,(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R Z2046 u111 111),(R u43 Z3005 43)⟩,⟨⟨(R u45 Z638 45),Z4827,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1412,Z6647,Z1412,Z1412⟩,(R u43 Z2245 43),(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1035 92),(R (R Z5101 u14 14) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1608,Z6966,Z1608,Z1608⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1175,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1175,Z1175⟩,⟨Z1876,Z7462,Z1876,Z1876⟩,(R u120 Z2872 120)⟩,⟨⟨(R Z401 u80 80),Z4588,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1284,Z5508,Z1284,Z1284⟩,(R u112 Z2084 112),(R u45 Z3108 45)⟩,⟨⟨(R u16 Z782 16),(R (R Z4909 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1466,Z6743,Z1466,Z1466⟩,(R u45 Z2308 45),Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1096,(R (R Z5120 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u16 Z1633 16),Z7069,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1191,Z5234,Z1191,Z1191⟩,⟨Z1959,Z7557,Z1959,Z1959⟩,(R u120 Z2892 120)⟩,⟨⟨Z488,(R (R Z4756 u14 14) u78 78),Z488,Z488⟩,⟨(R (R Z1329 u28 28) u30 30),Z5615,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,Z2175,(R Z3183 u30 30)⟩,⟨⟨Z899,Z4957,Z899,Z899⟩,⟨Z1518,Z6801,Z1518,Z1518⟩,(R u112 (R u109 Z2357 109) 112),Z3464⟩⟩,⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z1127,(R (R Z5140 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1754,Z7151,Z1754,Z1754⟩,(R u113 Z2725 113)⟩,⟨⟨Z340,(R (R Z4140 u14 14) u78 78),Z340,Z340⟩,⟨Z1215,Z5341,Z1215,Z1215⟩,⟨Z1992,Z7803,Z1992,Z1992⟩,Z2962⟩,⟨⟨(R u107 Z547 107),Z4785,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 Z1352 94),Z5777,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u43 Z2217 43),(R Z3258 u111 111)⟩,⟨⟨Z934,(R (R Z5061 u14 14) u78 78),Z934,Z934⟩,⟨(R u94 (R Z1571 u78 78) 94),Z6870,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,(R u49 Z2492 49),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R (R Z5087 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1591,Z6915,Z1591,Z1591⟩,(R u49 Z2524 49)⟩,⟨⟨(R u1 Z206 1),Z3811,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1155,(R (R Z5166 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1843,Z7399,Z1843,Z1843⟩,(R Z2809 u56 56)⟩,⟨⟨Z366,(R (R Z4188 u14 14) u78 78),Z366,Z366⟩,⟨Z1258,(R Z5478 u124 124),Z1258,Z1258⟩,Z2053,(R u107 Z3041 107)⟩,⟨⟨(R u109 Z663 109),Z4861,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1444 92),Z6714,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u43 Z2252 43),Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,(R (R Z5106 u14 14) u78 78),Z1063,Z1063⟩,⟨Z1612,Z6978,Z1612,Z1612⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z272 u14 14),Z3861,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1179,Z5209,Z1179,Z1179⟩,⟨Z1886,Z7476,Z1886,Z1886⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z405 u80 80),Z4692,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1293,Z5526,Z1293,Z1293⟩,(R u112 Z2090 112),(R u109 Z3134 109)⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R Z4913 u14 14) u78 78),(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨(R Z1489 u30 30),Z6758,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2315 109),Z3388⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨Z1102,(R (R Z5126 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u94 (R u92 Z1652 92) 94),Z7078,(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,(R Z2651 u56 56)⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨Z1196,Z5246,Z1196,Z1196⟩,⟨Z1967,Z7608,Z1967,Z1967⟩,(R u113 Z2924 113)⟩,⟨⟨Z500,(R (R Z4760 u14 14) u78 78),Z500,Z500⟩,⟨(R u92 Z1335 92),Z5697,(R u92 Z1335 92),(R u92 Z1335 92)⟩,Z2179,(R u94 Z3199 94)⟩,⟨⟨Z907,(R Z4963 u124 124),Z907,Z907⟩,⟨(R u94 Z1550 94),Z6812,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3488⟩⟩,⟨⟨⟨Z172,Z3722,Z172,Z172⟩,⟨Z1131,(R (R Z5146 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1778,Z7159,Z1778,Z1778⟩,Z2744⟩,⟨⟨Z346,(R (R Z4150 u14 14) u78 78),Z346,Z346⟩,⟨(R Z1224 u56 56),Z5376,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2006,Z7834,Z2006,Z2006⟩,Z2971⟩,⟨⟨(R u107 Z556 107),Z4798,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1375,Z6005,Z1375,Z1375⟩,(R u107 Z2226 107),(R Z3262 u111 111)⟩,⟨⟨Z959,(R (R Z5065 u14 14) u78 78),Z959,Z959⟩,⟨Z1575,Z6874,Z1575,Z1575⟩,(R u49 Z2499 49),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,(R (R Z5091 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1596,Z6940,Z1596,Z1596⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z227 65),Z3818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1162,(R (R Z5172 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1853,Z7411,Z1853,Z1853⟩,(R u120 Z2821 120)⟩,⟨⟨(R u16 Z371 16),Z4275,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1267,(R Z5491 u124 124),Z1267,Z1267⟩,(R (R Z2073 u48 48) u56 56),Z3057⟩,⟨⟨(R u16 Z727 16),(R Z4873 u124 124),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u92 Z1451 92),Z6726,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u112 (R u107 Z2273 107) 112),Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1068,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1068,Z1068⟩,⟨Z1616,Z7022,Z1616,Z1616⟩,Z2575⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨Z1183,Z5215,Z1183,Z1183⟩,⟨(R u45 Z1892 45),Z7496,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2883 120)⟩,⟨⟨(R u65 Z440 65),Z4741,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,Z5545,Z1304,Z1304⟩,(R u120 Z2094 120),(R u109 Z3145 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4919 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 Z1495 94),Z6781,(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u109 Z2326 109),Z3432⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z5130 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u94 (R u92 Z1662 92) 94),Z7101,(R u94 (R u92 Z1662 92) 94),(R u94 (R u92 Z1662 92) 94)⟩,Z2681⟩,⟨⟨Z328,(R (R Z4050 u14 14) u78 78),Z328,Z328⟩,⟨Z1201,Z5284,Z1201,Z1201⟩,⟨Z1979,Z7623,Z1979,Z1979⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z4766 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 (R u92 Z1344 92) 94),(R Z5758 u124 124),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,Z2202,Z3211⟩,⟨⟨Z925,Z5023,Z925,Z925⟩,⟨(R u94 Z1558 94),Z6824,(R u94 Z1558 94),(R u94 Z1558 94)⟩,(R u112 Z2478 112),Z3495⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,⟨(R u94 Z1138 94),(R (R Z5150 u14 14) u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1782,Z7164,Z1782,Z1782⟩,(R Z2757 u56 56)⟩,⟨⟨Z350,(R (R Z4164 u14 14) u78 78),Z350,Z350⟩,⟨(R u120 Z1234 120),Z5418,(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z2020,Z2990⟩,⟨⟨(R u16 Z570 16),Z4804,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u92 Z1388 92),Z6093,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u107 Z2232 107),Z3268⟩,⟨⟨Z983,(R (R Z5071 u14 14) u78 78),Z983,Z983⟩,⟨Z1579,Z6886,Z1579,Z1579⟩,(R u113 Z2507 113),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3559,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,(R (R Z5078 u14 14) u78 78),Z989,Z989⟩,⟨Z1584,Z6896,Z1584,Z1584⟩,(R u113 Z2513 113)⟩,⟨⟨Z190,Z3771,Z190,Z190⟩,⟨Z1148,(R (R Z5157 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u43 Z1802 43),Z7271,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u120 Z2771 120)⟩,⟨⟨Z356,(R (R (R Z4179 u14 14) u78 78) u124 124),Z356,Z356⟩,⟨(R u120 Z1243 120),Z5433,(R u120 Z1243 120),(R u120 Z1243 120)⟩,Z2038,Z2997⟩,⟨⟨(R Z613 u80 80),Z4812,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1394 92),Z6326,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R (R u107 Z2241 107) u111 111),Z3294⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1026 92),(R (R Z5096 u14 14) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1605,Z6959,Z1605,Z1605⟩,(R u113 Z2549 113)⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨Z1167,(R (R Z5181 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1862,Z7426,Z1862,Z1862⟩,(R u120 Z2868 120)⟩,⟨⟨Z386,Z4508,Z386,Z386⟩,⟨Z1280,Z5498,Z1280,Z1280⟩,(R u112 Z2080 112),(R Z3076 u28 28)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4906 u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u92 Z1463 92) u124 124),Z6736,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,(R u45 Z2300 45),Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,(R (R Z5117 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1621,Z7036,Z1621,Z1621⟩,(R u113 Z2605 113)⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨Z1188,Z5223,Z1188,Z1188⟩,⟨Z1943,Z7546,Z1943,Z1943⟩,(R u120 Z2889 120)⟩,⟨⟨Z474,(R (R Z4753 u14 14) u78 78),Z474,Z474⟩,⟨Z1316,(R Z5569 u124 124),Z1316,Z1316⟩,(R u109 (R u107 Z2140 107) 109),(R Z3180 u30 30)⟩,⟨⟨Z883,Z4935,Z883,Z883⟩,⟨(R u94 Z1500 94),Z6794,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u45 Z2335 45),Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1124,(R (R Z5137 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7117,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2718 113)⟩,⟨⟨Z334,(R (R Z4124 u14 14) u78 78),Z334,Z334⟩,⟨Z1209,Z5326,Z1209,Z1209⟩,⟨Z1989,Z7672,Z1989,Z1989⟩,Z2958⟩,⟨⟨(R u43 Z531 43),Z4776,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1349 92),(R Z5771 u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u43 Z2211 43),Z3236⟩,⟨⟨Z931,(R (R Z5058 u14 14) u78 78),Z931,Z931⟩,⟨(R u94 (R Z1568 u78 78) 94),Z6858,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,(R u112 (R (R Z2486 u80 80) u111 111) 112),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z995,(R (R Z5082 u14 14) u78 78),Z995,Z995⟩,⟨Z1588,Z6905,Z1588,Z1588⟩,(R u113 Z2521 113)⟩,⟨⟨Z194,Z3795,Z194,Z194⟩,⟨Z1152,(R (R Z5163 u14 14) u78 78),Z1152,Z1152⟩,⟨Z1837,Z7285,Z1837,Z1837⟩,Z2785⟩,⟨⟨(R u16 Z361 16),(R (R Z4183 u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1248,(R Z5440 u124 124),Z1248,Z1248⟩,(R Z2047 u111 111),(R u43 Z3009 43)⟩,⟨⟨(R u109 Z657 109),Z4828,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1440 92),Z6665,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u43 Z2246 43),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,(R (R Z5102 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1609,Z6967,Z1609,Z1609⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z269 u14 14),Z3858,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1176,(R (R Z5192 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1877,Z7465,Z1877,Z1877⟩,(R u120 Z2873 120)⟩,⟨⟨Z402,Z4600,Z402,Z402⟩,⟨Z1286,Z5510,Z1286,Z1286⟩,(R u120 Z2085 120),(R u45 Z3115 45)⟩,⟨⟨(R u16 Z783 16),(R (R Z4910 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1477,Z6745,Z1477,Z1477⟩,(R u45 Z2311 45),Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,(R (R Z5121 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1634,Z7074,Z1634,Z1634⟩,Z2628⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1192,Z5235,Z1192,Z1192⟩,⟨Z1962,Z7558,Z1962,Z1962⟩,Z2893⟩,⟨⟨Z489,(R (R Z4757 u14 14) u78 78),Z489,Z489⟩,⟨(R (R Z1330 u28 28) u30 30),Z5616,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,Z2176,(R Z3184 u30 30)⟩,⟨⟨Z904,Z4958,Z904,Z904⟩,⟨(R u94 Z1546 94),Z6803,(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u112 (R u109 Z2358 109) 112),Z3465⟩⟩,⟨⟨⟨Z160,Z3718,Z160,Z160⟩,⟨Z1128,(R (R Z5141 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1755,Z7152,Z1755,Z1755⟩,(R u113 Z2726 113)⟩,⟨⟨Z341,(R (R Z4142 u14 14) u78 78),Z341,Z341⟩,⟨Z1218,Z5373,Z1218,Z1218⟩,⟨Z1993,Z7821,Z1993,Z1993⟩,Z2963⟩,⟨⟨(R u107 Z548 107),Z4789,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,(R Z5786 u124 124),Z1360,Z1360⟩,(R u43 Z2222 43),Z3259⟩,⟨⟨Z941,(R (R Z5062 u14 14) u78 78),Z941,Z941⟩,⟨Z1572,Z6871,Z1572,Z1572⟩,(R u49 Z2493 49),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R (R Z5088 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1592,Z6933,Z1592,Z1592⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1159,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1159,Z1159⟩,⟨Z1847,Z7405,Z1847,Z1847⟩,(R Z2810 u56 56)⟩,⟨⟨(R u16 Z367 16),Z4232,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1260,Z5479,Z1260,Z1260⟩,Z2056,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z664 109),(R Z4865 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1445 92),Z6719,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u112 (R u107 Z2269 107) 112),Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R (R Z5107 u14 14) u78 78),Z1064,Z1064⟩,⟨Z1613,Z6981,Z1613,Z1613⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z273 u14 14),Z3863,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1180,Z5212,Z1180,Z1180⟩,⟨Z1888,Z7479,Z1888,Z1888⟩,(R u120 Z2879 120)⟩,⟨⟨Z406,Z4732,Z406,Z406⟩,⟨Z1299,Z5531,Z1299,Z1299⟩,(R u120 Z2091 120),(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4914 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1490 u30 30),Z6762,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2316 109),Z3395⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,(R (R Z5127 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u94 Z1653 94),Z7079,(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R u120 Z2667 120)⟩,⟨⟨Z320,Z3886,Z320,Z320⟩,⟨Z1198,Z5257,Z1198,Z1198⟩,⟨Z1969,Z7613,Z1969,Z1969⟩,(R u113 Z2928 113)⟩,⟨⟨Z501,(R (R Z4761 u14 14) u78 78),Z501,Z501⟩,⟨(R u92 Z1336 92),Z5707,(R u92 Z1336 92),(R u92 Z1336 92)⟩,Z2199,(R u94 Z3202 94)⟩,⟨⟨Z908,Z4964,Z908,Z908⟩,⟨(R u94 Z1552 94),Z6813,(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3489⟩⟩,⟨⟨⟨Z176,Z3724,Z176,Z176⟩,⟨(R u94 Z1132 94),(R (R Z5147 u14 14) u78 78),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1779,Z7160,Z1779,Z1779⟩,Z2754⟩,⟨⟨Z347,(R (R Z4152 u14 14) u78 78),Z347,Z347⟩,⟨(R Z1225 u56 56),(R Z5379 u124 124),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2008,Z7842,Z2008,Z2008⟩,Z2978⟩,⟨⟨(R u107 Z557 107),Z4799,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1383 u28 28),Z6006,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2228 107),(R Z3263 u111 111)⟩,⟨⟨Z960,(R (R Z5066 u14 14) u78 78),Z960,Z960⟩,⟨Z1576,Z6875,Z1576,Z1576⟩,(R u49 Z2500 49),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3608,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1017 92),(R (R Z5092 u14 14) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1599,Z6941,Z1599,Z1599⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z232 65),Z3820,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1163,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1163,Z1163⟩,⟨Z1855,Z7415,Z1855,Z1855⟩,(R u120 Z2822 120)⟩,⟨⟨Z376,Z4337,Z376,Z376⟩,⟨Z1275,Z5492,Z1275,Z1275⟩,(R (R Z2074 u48 48) u56 56),Z3063⟩,⟨⟨(R u16 Z732 16),Z4874,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1453 92),Z6727,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u112 (R u107 Z2275 107) 112),Z3324⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R (R Z5113 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1617,Z7023,Z1617,Z1617⟩,(R u49 Z2576 49)⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨Z1184,Z5216,Z1184,Z1184⟩,⟨(R u109 Z1918 109),Z7504,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2884 120)⟩,⟨⟨(R u65 Z446 65),Z4749,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,(R Z5548 u124 124),Z1305,Z1305⟩,(R u120 (R u112 Z2095 112) 120),(R u109 Z3147 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4920 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u94 Z1496 94),Z6787,(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u109 Z2327 109),Z3433⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z5131 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u94 (R u92 Z1664 92) 94),Z7102,(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,(R u49 Z2682 49)⟩,⟨⟨Z330,(R (R Z4052 u14 14) u78 78),Z330,Z330⟩,⟨Z1203,(R Z5300 u124 124),Z1203,Z1203⟩,⟨Z1985,Z7624,Z1985,Z1985⟩,Z2942⟩,⟨⟨(R Z510 u78 78),(R (R Z4767 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 (R u92 Z1345 92) 94),Z5759,(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,Z2203,Z3220⟩,⟨⟨Z926,Z5028,Z926,Z926⟩,⟨(R u94 Z1560 94),Z6827,(R u94 Z1560 94),(R u94 Z1560 94)⟩,(R u112 (R Z2482 u111 111) 112),Z3496⟩⟩,⟨⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R u94 Z1139 94),(R (R Z5151 u14 14) u78 78),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1784,Z7165,Z1784,Z1784⟩,Z2759⟩,⟨⟨Z351,(R (R Z4166 u14 14) u78 78),Z351,Z351⟩,⟨(R u120 Z1236 120),Z5423,(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2021,(R Z2993 u124 124)⟩,⟨⟨(R u16 Z576 16),Z4805,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1389 92),Z6110,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u107 Z2233 107),Z3271⟩,⟨⟨Z984,(R (R Z5072 u14 14) u78 78),Z984,Z984⟩,⟨Z1580,Z6887,Z1580,Z1580⟩,(R u113 Z2508 113),Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24392 ok24392)
