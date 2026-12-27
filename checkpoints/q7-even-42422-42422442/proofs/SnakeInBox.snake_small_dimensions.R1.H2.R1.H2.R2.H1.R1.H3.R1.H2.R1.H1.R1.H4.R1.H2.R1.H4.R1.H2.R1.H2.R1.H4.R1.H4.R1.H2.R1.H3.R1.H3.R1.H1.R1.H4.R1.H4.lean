import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s30335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8560172053591711318066) (lf 57349)) (node (lf 10994736873683535806474) (lf 9150395792063801491480) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595147913) (lf 1004392885984198664) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 8560027917512914272268) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268778631) (lf 3375457) (lf 9445795919713545322558) (lf 10268778631)) (node (lf 31339638464533) (lf 954862082686615580) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191291231262545068174) (lf 950362886474530852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323242064) (lf 846754799298215950) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7748434236364146507923) (lf 107212585041944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 9150404802561591132190) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 129757338239032) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 6936741473815424745508) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 109964249792584) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 837768493180338228) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 747672308692598792) (lf 876647) (lf 876647)) (node (lf 9445881521099197104318) (lf 1044926379994841126) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335435) (lf 3391789) (lf 1153024867290284088) (lf 1335435)) (node (lf 11068532865973856059428) (lf 954846691403137048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13893214411) (lf 1153044109281198088) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 9445498654650347634700) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460757) (lf 927843783054671900) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396716473473078771788) (lf 1153037514090479652) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 66528305913909) (lf 8560027921910960783380) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 810731505810817156) (lf 109962102112284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010609527555859234970) (lf 9150539910550412492830) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1117012018828214424) (lf 1153044112770859068) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 16980599027) (lf 9002812838871671652388) (lf 16980599027) (lf 16980599027))) (node (node (lf 6509797401) (lf 1135023667417153620) (lf 6509797401) (lf 6509797401)) (node (lf 1614019) (lf 1144014369366736950) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 855758700152291336) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 9445795906519405789222) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 1099008059235991608) (lf 9463472261)) (node (lf 32439284441139) (lf 86867861291036) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939109294114947084) (lf 1044951121422778380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 8781496932788888633356) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112159649513604) (lf 3195253) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730989123407757334) (lf 954875276826345500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 950363986388828202) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 936830091722686484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546503) (lf 138551552344092) (lf 10671546503) (lf 10671546503)) (node (lf 4094074909) (lf 109957605818408) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1153055659186454644) (lf 1728715) (lf 1728715)) (node (lf 141304224768237) (lf 8781496945983028166692) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274414891845003001860) (lf 711652306021744664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 927851480844189768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 8560145008904202862600) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 9002857878166480322602) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 9002947960054632546364) (lf 10134560903)) (node (lf 8929061900174174208146) (lf 139646432772124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8117504253868195217548) (lf 1004407180440879124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182222) (lf 9003074034455920082956) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13892837519) (lf 3441021) (lf 13892837519) (lf 13892837519)) (node (lf 3825655833) (lf 136347495825436) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038938879508502) (lf 950367285460631602) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114800375) (lf 9003056024455457079316) (lf 17114800375) (lf 17114800375))) (node (node (lf 118757524668552) (lf 107214464090164) (lf 118757524668552) (lf 118757524668552)) (node (lf 1564735) (lf 100063074762796) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 8707529810309797806088) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 8707908128071660404772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1035927981061849222) (lf 7822131139562495524888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1117009263874277460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 8707502790911056789516) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 9445804915917683802154) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 9003056040948131495986) (lf 155659)) (node (lf 15772115115) (lf 9150404799263056248856) (lf 15772115115) (lf 15772115115)) (node (lf 128106595131529) (lf 116007603994632) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 9445471633052583362572) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13490004101) (lf 3490145) (lf 9445831951809099235396) (lf 13490004101)) (node (lf 64325524299813) (lf 1144013269854748700) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 1004407181514620964) (lf 1712209) (lf 1712209)) (node (lf 8255348851) (lf 8707709957593427836942) (lf 8255348851) (lf 8255348851))) (node (node (lf 46732801187861) (lf 89620801110044) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559963) (lf 9150422816960100646942) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288969) (lf 140752454680632) (lf 6510288969) (lf 6510288969)) (node (lf 141303956185305) (lf 8707628904894762926116) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 999886538786652302) (lf 1144024269602144328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019321196298398) (lf 1144013269855109172) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892581) (lf 8707610875103090622472) (lf 1892581) (lf 1892581)) (node (lf 70927023841401) (lf 7231970444888118886438) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 1153025966801928248) (lf 7158066364012550996100)) (node (lf 1400975) (lf 1134990677303361560) (lf 1400975) (lf 1400975)) (node (lf 13893197963) (lf 950350790235832332) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 9445534683447366664204) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3211631) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574676) (lf 1116994970222805020) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14027448521) (lf 950362886608748582) (lf 14027448521) (lf 14027448521)) (node (lf 112434676557187076642734132) (lf 8560036929110215540756) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 954862087049461892) (lf 113262784528412) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 1134993975838244894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 1044951125180874820) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 882795691481956388) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 136350381572192) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 927843784262795322) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1098953083654176776) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 9445534699940041080874) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 8560145037491505184828) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 1144001175226662940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082829) (lf 1098994316951322636) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930598604) (lf 9445588726642895208460) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1216014782356905994) (lf 3375481) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 100617327796375) (lf 954876376337989660) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1004417077522071594) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 7010609506107596963860) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1253401) (lf 107212987695134) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 116554675683368) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 6936606350433440595976) (lf 1663131) (lf 1663131)) (node (lf 139105067180221) (lf 8560145024297365651492) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125355399856260) (lf 819738698689249304) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670172895966150788) (lf 1144024264971386952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 8781587002582412951560) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 8560172049193664806954) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 9003056046445689634876) (lf 13355835527)) (node (lf 31339638579237) (lf 109955994976284) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 1071972719723921428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 6936642382528994508814) (lf 17114718415) (lf 17114718415))) (node (node (lf 1712271) (lf 3359103) (lf 1712271) (lf 1712271)) (node (lf 3825639465) (lf 1144050653250650140) (lf 3825639465) (lf 3825639465)) (node (lf 2023641) (lf 1098994319501459506) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 6272640672762163413028) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959676955) (lf 918841538581725238) (lf 3959676955) (lf 3959676955)) (node (lf 4228309023) (lf 109957605818412) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 6272631650169745866760) (lf 16980353229) (lf 16980353229)) (node (lf 9445872510601273245884) (lf 8781713118765142343716) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 31338833174537) (lf 9371657641756916432920) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 139646433362016) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 6936642381429482881036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293455) (lf 882803388063350834) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 9445831941913494585394) (lf 1204357)) (node (lf 59926403964965) (lf 7527172385566955733016) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 1004407179635572744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 765688906225369100) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3228003) (lf 9445831958406169002064) (lf 1138699)) (node (lf 103915996995749) (lf 954863182198259740) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750412361) (lf 1044951123033391140) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 9003056021156922195982) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237060) (lf 10939105308) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916399583387) (lf 900806794409476126) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 950373883201585212) (lf 5973286937) (lf 5973286937)) (node (lf 1121531563521933528) (lf 801730897383931940) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140077751713934) (lf 112163273048140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657559609) (lf 7527172402059630149686) (lf 8657559609) (lf 8657559609)) (node (lf 1876131) (lf 7674611221371986198536) (lf 1876131) (lf 1876131)) (node (lf 8658083961) (lf 8781496947082539794470) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 1153029265336860728) (lf 2483101701)) (node (lf 1958055) (lf 86864371630108) (lf 1958055) (lf 1958055)) (node (lf 59928820162629) (lf 116007872430092) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712109) (lf 1062926485121597452) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 927851479636181020) (lf 1499191) (lf 1499191)) (node (lf 679955) (lf 1062965521677123622) (lf 679955) (lf 679955)) (node (lf 139104664576213) (lf 801722101290909716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691175955) (lf 10939531292) (lf 3691175955) (lf 3691175955)) (node (lf 4094124077) (lf 9298275992726942973982) (lf 4094124077) (lf 4094124077)) (node (lf 1810643) (lf 1062965524495695952) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 1071946878650089508) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 139648916504672) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1116994970223116346) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 7674692286165279014920) (lf 7047258149) (lf 7047258149)) (node (lf 17249059064) (lf 1098971775351849002) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 7674728343549600366652) (lf 13221666949)) (node (lf 133603213615283) (lf 102258474024988) (lf 133603213615283) (lf 133603213615283)) (node (lf 130306155323589) (lf 1004392886386851854) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554371768524) (lf 8707800028486463782924) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13892706443) (lf 3473785) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161174) (lf 116555749425180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9002984002601856041108) (lf 1071972721200316458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298262528114529304756) (lf 8707709960891962720276) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825410057) (lf 10939531304) (lf 3825410057) (lf 3825410057)) (node (lf 95509714816837451367415836) (lf 138546787385384) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510321749) (lf 9445363544462503018504) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 8560172045895129923620) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10846928731713944436742) (lf 927825091356753944) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6912860231) (lf 112157703012428) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 8781695088973470040072) (lf 15369543845) (lf 15369543845)) (node (lf 3211529) (lf 9445669807928862441514) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3490133) (lf 9445795918614033694780) (lf 1122313)) (node (lf 33538661834773) (lf 136347495268380) (lf 33538661834773) (lf 33538661834773)) (node (lf 100948774286038799349235726) (lf 1004393987374891044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946257) (lf 6936714440123032567822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114358739894408) (lf 3473791) (lf 114358739894408) (lf 114358739894408)) (node (lf 3825541145) (lf 86868935114782) (lf 3825541145) (lf 3825541145)) (node (lf 1728663) (lf 116011093688376) (lf 1728663) (lf 1728663)) (node (lf 9372063017957968363702) (lf 7010510435711887654948) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 136347495694380) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 7010501413119470108680) (lf 778271) (lf 778271)) (node (lf 115457138711704186634616894) (lf 9445804912619148918820) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57728185999397) (lf 918817891967893528) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1135043453861691504) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 6125057699778824273932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195157) (lf 7010609522600271380530) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1044938474622779448) (lf 1204359)) (node (lf 33538124849165) (lf 9298077831044803428376) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 936823495659749384) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 8560054939110678544396) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3309929) (lf 9445831973799331790956) (lf 9597722763)) (node (lf 134702322573477) (lf 1135007169977434140) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 1071972720797663268) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727597867123) (lf 738671706507608084) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516071190661) (lf 100066497314844) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 9298077834343338311710) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 1062972120223285308) (lf 14564368537) (lf 14564368537)) (node (lf 8523849851) (lf 7674647265562168016932) (lf 8523849851) (lf 8523849851))) (node (node (lf 253977) (lf 116559172075604) (lf 253977) (lf 253977)) (node (lf 1056829) (lf 954863183003811894) (lf 1056829) (lf 1056829)) (node (lf 1892515) (lf 6936777487219280986120) (lf 1892515) (lf 1892515)) (node (lf 70926889590881) (lf 8707800042780114944038) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 1153035862406725688) (lf 4630618117)) (node (lf 16040583339) (lf 900806791724777500) (lf 16040583339) (lf 16040583339)) (node (lf 51132458639373) (lf 950363984375562252) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930605) (lf 7231970430594467725324) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81000834017453136196747268) (lf 3457393) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339772698647) (lf 1117002666804314140) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728659) (lf 116009885696042) (lf 1728659) (lf 1728659)) (node (lf 139104933028021) (lf 9002812830075578630164) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10268893319) (lf 13087146012) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860085) (lf 1116991671687872552) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827027) (lf 1099005866588143720) (lf 1827027) (lf 1827027)) (node (lf 114852675792889672658288700) (lf 7231970443788607258660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29140078370853) (lf 138551552344176) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 7600977402648716738632) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 9002857859474782650376) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 7674692304856976687146) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 9445615774628938547260) (lf 2617319431)) (node (lf 133603213598867) (lf 6442778652) (lf 133603213598867) (lf 133603213598867)) (node (lf 121509793800333) (lf 950350790772703252) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584177088541573222) (lf 8781695091172493295628) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302671) (lf 3219847) (lf 1302671) (lf 1302671)) (node (lf 3825655861) (lf 7516979228) (lf 3825655861) (lf 3825655861)) (node (lf 729111) (lf 1153044111562899498) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 8560172037099036901396) (lf 8121147447) (lf 8121147447))) (node (node (lf 972861642219094152) (lf 13087014956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551150198964) (lf 98962489376812) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241820749) (lf 6051198663690790535176) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 8707800041680603316260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10847144912192639614982) (lf 1116976278524887064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 954876377143345230) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 6051171644292049518604) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 9445777894319919530026) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152082650513412) (lf 3490135) (lf 8560172060188781084734) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 837768490630152220) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967755) (lf 1004400584444756004) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926084186217) (lf 6936723447322287325198) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403094675) (lf 107212584484888) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399027) (lf 1116979577059901470) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 116012436029496) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445950943320) (lf 9002758795676143108132) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 4093878293) (lf 1135009371618508858) (lf 4093878293) (lf 4093878293)) (node (lf 140200551866551) (lf 138546787516460) (lf 140200551866551) (lf 140200551866551)) (node (lf 8657838161) (lf 8707601867903835865096) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985919) (lf 8560090982201348735014) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10920940896786378440712) (lf 83569326522392) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 99135754527527676485877768) (lf 950336496316022792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 6936714439023520940044) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326229) (lf 8560145031993947045938) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 9002893911361545863218) (lf 548869)) (node (lf 90068884532266470469812234) (lf 7379517368183718068248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035269) (lf 1004393985495842824) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 8707601870102859120652) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490004103) (lf 3408225) (lf 8560226106682844512324) (lf 13490004103)) (node (lf 64325255864357) (lf 98962489376796) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297806) (lf 846766896274964516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323209296) (lf 7231970431693979353102) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1220629) (lf 107212585173016) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 9371765731446508404766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 134154579509304) (lf 6510288981) (lf 6510288981)) (node (lf 141303956300009) (lf 7010528450110397169700) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 4228112399) (lf 109964249923656) (lf 4228112399) (lf 4228112399)) (node (lf 17114325175) (lf 900818887963639860) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 6936723444023752441864) (lf 942183) (lf 942183)) (node (lf 9445881518900173848766) (lf 1062940778772758566) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597579) (lf 3162419) (lf 1044939574134423608) (lf 1597579)) (node (lf 11068532865973856059404) (lf 9371900836136794882072) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 950340894631034892) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 801717703244398604) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 954865381221548060) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078771784) (lf 1153044111160246308) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727329169461) (lf 8707601874500905631764) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954846693886673028) (lf 109964249595932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029098) (lf 9298113863140357341214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761931) (lf 1062972120357503038) (lf 761931) (lf 761931)) (node (lf 16980599019) (lf 9445534696641506197540) (lf 16980599019) (lf 16980599019))) (node (node (lf 794653) (lf 1144030866671910996) (lf 794653) (lf 794653)) (node (lf 1630403) (lf 9298276005921082507318) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 936823494652919816) (lf 1990819) (lf 1990819)) (node (lf 70926621089889) (lf 801734195918815274) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 1153051255569743928) (lf 10000343173)) (node (lf 63225610002451) (lf 86868935032860) (lf 63225610002451) (lf 63225610002451)) (node (lf 100344827939109294114897932) (lf 1062965519932293132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824868412175078228012) (lf 9002857861673805905932) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 112156629106716) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 1004407181917274154) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 1062930883168108564) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282224791) (lf 139648916504604) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 109958679560232) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1153055659991761012) (lf 2056403) (lf 2056403)) (node (lf 141304224768189) (lf 9002857874867945439268) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125906229436549) (lf 83565568294936) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 927851481917931592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 9445579735936314867754) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 9445669817824467091516) (lf 11208302727)) (node (lf 8929061901273685835922) (lf 98959536521244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707800064226900869260) (lf 950367283447365652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718443) (lf 9445795892225754628108) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171597) (lf 3473789) (lf 1171597) (lf 1171597)) (node (lf 8120639543) (lf 138546787516444) (lf 8120639543) (lf 8120639543)) (node (lf 1777875) (lf 1044951123972915250) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 9003074038853966594068) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 107214464221236) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1116992771199516716) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 9002677715489687502856) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 8781695104366632828964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31338833174565) (lf 711652310450946072) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 1144030862041153620) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 6051198665889813790732) (lf 16040911047) (lf 16040911047)) (node (lf 3162383) (lf 9445831937515448074282) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 9003074055346641010738) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 7379535382582227583000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668971721) (lf 122604673761288) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 6936723446222775697420) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 110511187370117) (lf 3514795) (lf 8707908152260916215888) (lf 110511187370117)) (node (lf 64325524299797) (lf 837769590141796380) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535523156041) (lf 950367284521107492) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 9002857862773317533710) (lf 7852679219) (lf 7852679219))) (node (node (lf 83417800140907063963435012) (lf 107212987154460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001528627387) (lf 9371783745845017919518) (lf 138001528627387) (lf 138001528627387)) (node (lf 8120967257) (lf 855787288863948860) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360920) (lf 8781415881189735350308) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999903581552459926) (lf 927853686511222860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228358201) (lf 837769592691966006) (lf 4228358201) (lf 4228358201)) (node (lf 1925349) (lf 8781397851398063046664) (lf 1925349) (lf 1925349)) (node (lf 70927023841377) (lf 7674692302657953431590) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1089541) (lf 3391797) (lf 936856480001851448) (lf 1089541)) (node (lf 1958059) (lf 1143997876692320280) (lf 1958059) (lf 1958059)) (node (lf 8634004080183119200394) (lf 950352989259120652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 846753699786588172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3244399) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 1135009369000722460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027432137) (lf 1004406082137194534) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 6936741465019331723284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954862087250813060) (lf 116559171977244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227823600260169882) (lf 1144001175227203614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 1062965523690389572) (lf 1007643) (lf 1007643)) (node (lf 17114816699) (lf 936838887815708708) (lf 17114816699) (lf 17114816699))) (node (node (lf 352291) (lf 136352529055840) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 954865382027067450) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1152996279987929096) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002361) (lf 846770192461004842) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 8707718990081450033212) (lf 11074117765)) (node (lf 102816619602099) (lf 2953117724) (lf 102816619602099) (lf 102816619602099)) (node (lf 130305886871749) (lf 1153037512479866892) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554371817700) (lf 7674728317161321299980) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1216014782356905990) (lf 3408249) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 135801968418983) (lf 113256140750876) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 1044951123436044330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618513076) (lf 7231970434992514236436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1677893641) (lf 89620801781790) (lf 1677893641) (lf 1677893641)) (node (lf 33538661785629) (lf 1117009263874179112) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056347) (lf 7231754255613330292744) (lf 2056347) (lf 2056347)) (node (lf 141304224719085) (lf 8707718976887310499876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1026919682161262724) (lf 837753097467166744) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 927853679867445324) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 9002947931467330224136) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 9445615764733333897258) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 9445777904215524180028) (lf 11208417415)) (node (lf 31339638579221) (lf 112155286667292) (lf 31339638579221) (lf 31339638579221)) (node (lf 1695823) (lf 1098994317488193556) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 6272631653468280750094) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155209) (lf 3383707) (lf 1155209) (lf 1155209)) (node (lf 3825639449) (lf 1144052852273938460) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 1099000916571226162) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 6567788577942053109796) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579283) (lf 954870335600754742) (lf 10671579283) (lf 10671579283)) (node (lf 8523341879) (lf 112156629106732) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 6567779555349635563528) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 9003074047650059616292) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999399) (lf 810731499300388888) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 1135043453861691488) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841)) (node (lf 3326223) (lf 1062947375842525234) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 855787287454646328) (lf 1335429)) (node (lf 33538124898317) (lf 900803494800850968) (lf 33538124898317) (lf 33538124898317)) (node (lf 7969930299079227113608) (lf 950367282642059272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 6936741460621285212172) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3342691) (lf 9445795942803289505896) (lf 1006739467)) (node (lf 103915996995733) (lf 100062001020956) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843434569) (lf 1044957720103157796) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 6125057704176870785044) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190675) (lf 13086588956) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001394393259) (lf 9150485867354883948574) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901657) (lf 1004417078730031164) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315186392) (lf 6936777502612443775012) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2080612377) (lf 112163273179212) (lf 2080612377) (lf 2080612377)) (node (lf 1056831) (lf 9298059833138968330294) (lf 1056831) (lf 1056831)) (node (lf 1925351) (lf 8560054936911655288840) (lf 1925351) (lf 1925351)) (node (lf 70927023743073) (lf 9002857875967457067046) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 1044949469739221048) (lf 4630585349)) (node (lf 1564815) (lf 810734797835190300) (lf 1564815) (lf 1564815)) (node (lf 44535388872717) (lf 122604942196748) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722662989) (lf 1098955282677432332) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887652997285959254020) (lf 3375473) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 34638441930803) (lf 954873077803057180) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 1071972720931880998) (lf 1745107) (lf 1745107)) (node (lf 139104664576181) (lf 6936777493816350752788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691241495) (lf 6442999836) (lf 3691241495) (lf 3691241495)) (node (lf 4094124061) (lf 112155286667304) (lf 4094124061) (lf 4094124061)) (node (lf 1810635) (lf 1071972723750453328) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 1098968476816965668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1400995) (lf 139651063988320) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 1135009369001033786) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 8560136001704948105224) (lf 7852630117) (lf 7852630117)) (node (lf 17249042680) (lf 1153014971685601322) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 8560172059089269456956) (lf 13221798021)) (node (lf 102816619585683) (lf 109955994943516) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724033677) (lf 950352989393338382) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 8781587004781436207116) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 3506553) (lf 10671480967) (lf 10671480967)) (node (lf 1107986125593821334) (lf 1117009263874179100) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 1098994318964588586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040562678857908) (lf 9002857866071852417044) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84122774184073) (lf 13087014952) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021045) (lf 139646433230888) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321741) (lf 6936615357632695353352) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 8707745998485074772004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10847144912192706764834) (lf 954846689523630104) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302181895) (lf 1135019264605683788) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 9445777875628221857800) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 8707908131370195288106) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 9445804925813288452156) (lf 40134926082057)) (node (lf 64325524299827) (lf 138546786959388) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929465358) (lf 950352990869733412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084202601) (lf 8560027918612425900046) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 8120639529) (lf 1116979577059868702) (lf 8120639529) (lf 8120639529)) (node (lf 1827015) (lf 122608163455032) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 7674593222366639472676) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 1144021519950659638) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 138546787385388) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 7231862342004387381256) (lf 1827023) (lf 1827023)) (node (lf 115457138711704186097745982) (lf 9445831934216913190948) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727112224777) (lf 954846689523728408) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1144050653250650224) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 6272631652368769122316) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227925) (lf 8707709977384637136946) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1062952873400696888) (lf 1335431)) (node (lf 59927477723173) (lf 7822347312344609701912) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 1044957718224109576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 8707628891700623392780) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573461) (lf 1144014369366392860) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192781) (lf 1071979317867429924) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528306159701) (lf 6936714443421567451156) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117108257235077) (lf 107214597963804) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610987) (lf 927828391100006430) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 1071979319478042684) (lf 16711885001) (lf 16711885001)) (node (lf 8389615675) (lf 8560090981101837107236) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509813785) (lf 116561319559252) (lf 6509813785) (lf 6509813785)) (node (lf 1056825) (lf 100063075106870) (lf 1056825) (lf 1056825)) (node (lf 1990891) (lf 7674647250169005228040) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 8707908129171172032550) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483200005) (lf 3178813) (lf 1062977062656868408) (lf 2483200005)) (node (lf 16040386703) (lf 918821190502694940) (lf 16040386703) (lf 16040386703)) (node (lf 59928551661581) (lf 1004407179904008204) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 7674692288364302270476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797121271134789636) (lf 3482023) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 65424767508519) (lf 1135017065582231580) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 122606955462698) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 9445534687845413175316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282175639) (lf 136350381572124) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860077) (lf 100062001020968) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827019) (lf 1099008065611399276) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672121417788) (lf 7674692301558441803812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88253503491431971867082756) (lf 139651063988336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 918844281589432392) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 9445579717244617195528) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 8560136020396645777450) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 8560226102284798001212) (lf 2617368583)) (node (lf 6863008549520194945170) (lf 7516520476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130305886822541) (lf 950352989795991572) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995278) (lf 9003056020057410568204) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892837519) (lf 3375485) (lf 13892837519) (lf 13892837519)) (node (lf 31339772813337) (lf 136347495694364) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 116010422566962) (lf 974919) (lf 974919)) (node (lf 7986896951) (lf 9002947938064399990804) (lf 7986896951) (lf 7986896951))) (node (node (lf 118757524684948) (lf 136350381572140) (lf 118757524684948) (lf 118757524684948)) (node (lf 16912982202) (lf 98963563118636) (lf 16912982202) (lf 16912982202)) (node (lf 8389369941) (lf 6567707497755597504520) (lf 8389369941) (lf 8389369941)) (node (lf 139104664395965) (lf 8781587017975575740452) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282290311) (lf 1134990677302804504) (lf 12282290311) (lf 12282290311)) (node (lf 15503843527) (lf 113257214640206) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 6272532573176966791180) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 8781713122063677227050) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 8560226103384309628990) (lf 79791760605869319544422404)) (node (lf 33538930286629) (lf 900818886352863260) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405532717255) (lf 116009483042852) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 6936741461720796839950) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 819744752580083736) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399019) (lf 810734800788160542) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 127557509644344) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950943288) (lf 9445480653445977653284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4093878285) (lf 918844288233209928) (lf 4093878285) (lf 4093878285)) (node (lf 12819325087) (lf 7527091336166825705524) (lf 12819325087) (lf 12819325087)) (node (lf 106390194929471084095537232) (lf 8781388844198808289288) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304358887615) (lf 846767993437749286) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10920940896786378424328) (lf 83570400264216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 99135754527527676485861384) (lf 1004379691844468744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 7010501415318493364236) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391773) (lf 8707718984583891894322) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 9002947954557074407474) (lf 90119)) (node (lf 10994736881380117200906) (lf 7527091320773662916632) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455598217) (lf 950352988990685192) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 8781388846397831544844) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 110511187370119) (lf 3440993) (lf 9445669822222513602628) (lf 110511187370119)) (node (lf 64325255864341) (lf 98963563118620) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092566125265038) (lf 1004406082002976804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132188991568) (lf 7674692289463813898254) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 46731190509587) (lf 1135014318682636312) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559987) (lf 7822257243650597011486) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385289) (lf 134155384815672) (lf 5973385289) (lf 5973385289)) (node (lf 141303956283625) (lf 7674611236765148987428) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86441664369572064459407374) (lf 1117002671837872200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 98963563479092) (lf 140200551833759) (lf 140200551833759)) (node (lf 942187) (lf 7674593206973476683784) (lf 942187) (lf 942187)) (node (lf 9408965512754617893054) (lf 1098969576328593446) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3227955) (lf 1062953972912341048) (lf 1335443)) (node (lf 1400999) (lf 83570400690200) (lf 1400999) (lf 1400999)) (node (lf 13758980235) (lf 950349690724188172) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 8707664920497642422284) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 846776247694688404) (lf 102261024309276) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 114912858317001) (lf 950352991003951142) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434676557187077582389300) (lf 9002749779680795328532) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954862087250813074) (lf 112163272884252) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150620029082) (lf 86868935573534) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007709) (lf 1153044112905076798) (lf 1007709) (lf 1007709)) (node (lf 16980598971) (lf 846766893926121508) (lf 16980598971) (lf 16980598971))) (node (node (lf 794649) (lf 10939662432) (lf 794649) (lf 794649)) (node (lf 1663171) (lf 9298059835337991585850) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 1044909887320424456) (lf 1597603) (lf 1597603)) (node (lf 8658034801) (lf 8707664936990316838954) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 1153055653616320568) (lf 11074084997)) (node (lf 92484965266054652776169490) (lf 1116979577059786780) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724082885) (lf 1062972117002059788) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 9445579719443640451084) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1215988393071165446) (lf 3309941) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 105015642841239) (lf 112157702848540) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 950367284923760682) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664330421) (lf 1098959680723943444) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159239) (lf 139651063988252) (lf 12282159239) (lf 12282159239)) (node (lf 4094009373) (lf 1117002666804314152) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 6051162634893771505672) (lf 1728667) (lf 1728667)) (node (lf 139105067245805) (lf 9445579732637779984420) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98967120789636) (lf 83565836730392) (lf 98967120789636) (lf 98967120789636)) (node (lf 8412634141899923931268) (lf 954873078608461896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 8560226073697495678984) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 8707718980185845383210) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 8707908141265799938108) (lf 10134610055)) (node (lf 1482805) (lf 100059182366748) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 1044951121959649300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 9445804899425009385484) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026924173) (lf 3506557) (lf 14026924173) (lf 14026924173)) (node (lf 66524279136297) (lf 139646433361948) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827033) (lf 1062965522482430002) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 9445795896623801139220) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378259) (lf 1144021519816441908) (lf 1946378259) (lf 1946378259)) (node (lf 4228341791) (lf 102261024309292) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 9445399573259522048008) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513899808129212) (lf 9003056033251550101540) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 22542605918217) (lf 9150296712871999160344) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 136347495825504) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 6567707499954620760076) (lf 16577781927) (lf 16577781927)) (node (lf 3211535) (lf 846774590507515954) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 9445795913116475555890) (lf 1106053)) (node (lf 33538124898341) (lf 837753100017549336) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035209) (lf 950362884595482632) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080093896) (lf 7674593209172499939340) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 13490135177) (lf 3162467) (lf 9445777915210640457808) (lf 13490135177)) (node (lf 64324987297813) (lf 900819985864507420) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 950373881590972452) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 9445579720543152078862) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 10939072540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648939) (lf 7600959365160463040542) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 1004407183125233724) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315284712) (lf 9002776810074652622884) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 999903581552459918) (lf 954875282128011340) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516157) (lf 9150422830154240180278) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 9445480638052814864392) (lf 1990885) (lf 1990885)) (node (lf 8658083965) (lf 8560136018197622521894) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 872488965) (lf 3506485) (lf 1044942872669356088) (lf 872488965)) (node (lf 1564839) (lf 1134990677303492632) (lf 1564839) (lf 1564839)) (node (lf 1679437) (lf 1004396184787566604) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 936825693676175372) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 1144016568389681180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912791199944) (lf 950373881725190182) (lf 114912791199944) (lf 114912791199944)) (node (lf 136905641320661) (lf 8560054943508725055508) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237015) (lf 116561319460892) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1116979577060458526) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 1098994320709419076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846315707) (lf 1044925280483213348) (lf 16846315707) (lf 16846315707))) (node (node (lf 417827) (lf 138549404860512) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 9298113878533520130106) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 7010609499510527197192) (lf 7852597349) (lf 7852597349)) (node (lf 141304291885304) (lf 1044928579018096682) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 9002866895261339729980) (lf 13221601413)) (node (lf 133602945179827) (lf 98959536488476) (lf 133602945179827) (lf 133602945179827)) (node (lf 112713566560397) (lf 1153044109549633548) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307833233612) (lf 9445615748240659480588) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10671480971) (lf 3424633) (lf 10671480971) (lf 10671480971)) (node (lf 855784546461073558) (lf 113257214492700) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8117540287063797563540) (lf 1062965521945559082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040563618382004) (lf 7674692292762348781588) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3825410069) (lf 109964249595944) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 7516979240) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956932425629850) (lf 7674476113383164837896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719069) (lf 9002866882067200196644) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1026919682161262724) (lf 900803493189877784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302198343) (lf 927853680941187148) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 9445669789237164769288) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 8560226092389193351210) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 8781713131959281877052) (lf 13356032135)) (node (lf 64325255864371) (lf 6442811420) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028331806735) (lf 1153037513016737812) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946281) (lf 6567779558648170446862) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1712269) (lf 3408255) (lf 1712269) (lf 1712269)) (node (lf 8120639541) (lf 900806791724859422) (lf 8120639541) (lf 8120639541)) (node (lf 1728711) (lf 1153037515030003762) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 747687701855387684) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579275) (lf 100066497658934) (lf 10671579275) (lf 10671579275)) (node (lf 8523341855) (lf 116554675683372) (lf 8523341855) (lf 8523341855)) (node (lf 778319) (lf 738665109437841416) (lf 778319) (lf 778319)) (node (lf 70927023726655) (lf 9445795905419894161444) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 57727112241161) (lf 819738698689347608) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 1144050653250650208) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642341) (lf 9002677717688710758412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391763) (lf 1098976173398360114) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 882808885621522488) (lf 1597573)) (node (lf 59927477723179) (lf 918817893310365720) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560226109437932765320) (lf 936823494854443016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 7010528436916257636364) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3178857) (lf 9445804950002544263272) (lf 2885787659)) (node (lf 134702859460787) (lf 100063074762780) (lf 134702859460787) (lf 134702859460787)) (node (lf 62128917192783) (lf 1062965521542905892) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 6272631656766815633428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 98966985670684) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 918821191845249054) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 1044951124644003900) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410180968664) (lf 7010564478907416199204) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 253981) (lf 1144026468625399884) (lf 253981) (lf 253981)) (node (lf 499769) (lf 9298077847537477845046) (lf 499769) (lf 499769)) (node (lf 1990887) (lf 8707628889501600137224) (lf 1990887) (lf 1990887)) (node (lf 8658083953) (lf 9445579733737291612198) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1062963868517138488) (lf 1409392645)) (node (lf 1958079) (lf 819741997224149020) (lf 1958079) (lf 1958079)) (node (lf 59928820162573) (lf 950362884863918092) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662957) (lf 1152998479011184652) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9887797112474035109892) (lf 3408241) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772796967) (lf 109957605818396) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 1153044111294464038) (lf 1728707) (lf 1728707)) (node (lf 139104933028069) (lf 8560090972305744085012) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893331) (lf 13087014940) (lf 10268893331) (lf 10268893331)) (node (lf 8389107771) (lf 6442811432) (lf 8389107771) (lf 8389107771)) (node (lf 2056413) (lf 1062977069569114216) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658419804) (lf 1153011673150717988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1466531) (lf 136352529055856) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 1144016568389992506) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 8707709954294892953608) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 7010609518202224869418) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 8707746011679214305340) (lf 7231862348606289805445)) (node (lf 133603213631667) (lf 112155286634524) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306155323533) (lf 1004406080526581774) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929871) (lf 9445669791436188024844) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1171591) (lf 3539321) (lf 1171591) (lf 1171591)) (node (lf 1107989974220062870) (lf 1135023662652096540) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729159) (lf 1099000916034355242) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 9445579723841686962196) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 138551552344104) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685099188) (lf 138546787516456) (lf 12685099188) (lf 12685099188)) (node (lf 8389402717) (lf 7674485120582419595272) (lf 8389402717) (lf 8389402717)) (node (lf 141304224522429) (lf 9445615761434799013924) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10847144904496058220550) (lf 83569326391320) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 1135019264605814860) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 9445795890026731372552) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 8781695107665167712298) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061028098481635332) (lf 3408215) (lf 9445831947411052724284) (lf 9740061028098481635332)) (node (lf 29140480991253) (lf 139646432804892) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929432590) (lf 1004396186398179364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 8707601871202370748430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120639513) (lf 86867861405726) (lf 8120639513) (lf 8120639513)) (node (lf 2023647) (lf 122608297689144) (lf 2023647) (lf 2023647)) (node (lf 70926621122617) (lf 8560036937906308562980) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 837756402512576650) (lf 102265520914490) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325111) (lf 139646433230892) (lf 12819325111) (lf 12819325111)) (node (lf 2089183) (lf 7674584199774221926408) (lf 2089183) (lf 2089183)) (node (lf 115457138711701987074490430) (lf 6936741474914936373286) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57728185999369) (lf 83569326489624) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 1144052852273938544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 6567779557548658819084) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277077) (lf 9002857882564526833714) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1071960072789655608) (lf 1597575)) (node (lf 59926403915789) (lf 927825092565123096) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1062965519663857672) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8781415867995595816972) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 900822184887795740) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192777) (lf 1098994318561935396) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867093) (lf 7231862348601457147924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136316053) (lf 102265520603164) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816351084699) (lf 927828392173748254) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 1098994320172548156) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 8707664933691781955620) (lf 8523833403) (lf 8523833403))) (node (node (lf 794655) (lf 116559172206676) (lf 794655) (lf 794655)) (node (lf 1441222253663977528) (lf 1116992771199860790) (lf 1441222253663977528) (lf 1441222253663977528)) (node (lf 1925315) (lf 9002812823478508863496) (lf 1925315) (lf 1925315)) (node (lf 70926889525345) (lf 8781695105466144456742) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 1099005860212703288) (lf 4630683653)) (node (lf 1071961176328683662) (lf 927828389891653660) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344827939109294114947140) (lf 950367282910494732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 8560136003903971360780) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758472331) (lf 3506545) (lf 13758472331) (lf 13758472331)) (node (lf 34638307680295) (lf 1144024264971190300) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 950362886877184042) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 846758097833099284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546515) (lf 136352529055772) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860061) (lf 1116992771199516712) (lf 68723570860061) (lf 68723570860061)) (node (lf 2056415) (lf 1099008066416705644) (lf 2056415) (lf 2056415)) (node (lf 114852675792886373586534460) (lf 8560136017098110894116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88255274414894044227608610) (lf 1135043458626453624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747289221) (lf 918844282663174216) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 7231979435594699227144) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 8707709972986590625834) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 8707800054874742849596) (lf 4765048839)) (node (lf 8929061901273753084066) (lf 136347495235612) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306960629901) (lf 116008409301012) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584177088541573198) (lf 9445777877827245113356) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1695887) (lf 3391869) (lf 1695887) (lf 1695887)) (node (lf 66524279136309) (lf 138546787385372) (lf 66524279136309) (lf 66524279136309)) (node (lf 581655) (lf 122607492333618) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 9445669795834234535956) (lf 8523800631) (lf 8523800631))) (node (node (lf 972861642219094152) (lf 136352529055788) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551150198964) (lf 1116991671687872556) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241820701) (lf 6936642379230459625480) (lf 6241820701) (lf 6241820701)) (node (lf 139104127525053) (lf 9002947946860493013028) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503646887) (lf 1143997876691763224) (lf 15503646887) (lf 15503646887)) (node (lf 13893165191) (lf 1144027563506401358) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 6936615359831718608908) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 9003074050948594499626) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083657170950) (lf 3490139) (lf 9003056047545201262654) (lf 9740205152083657170950)) (node (lf 33538930286613) (lf 918833285130780700) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532684431) (lf 122606552809508) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186193) (lf 8707628892800135020558) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12013723795) (lf 954870333587488792) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 6863008537417445982238) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 127558314950712) (lf 2023575) (lf 2023575)) (node (lf 113643749955258445950812216) (lf 6567806592340562624548) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 927851487487967304) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325179) (lf 819754094670823476) (lf 17114325179) (lf 17114325179)) (node (lf 843877) (lf 9002749773083725561864) (lf 843877) (lf 843877)) (node (lf 9445881521099734106334) (lf 855775192826708006) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400875) (lf 6715425574329711493144) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 950340894362599432) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487591464) (lf 7231862344203410636812) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359007) (lf 9002866889763781591090) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 8781695112063214223410) (lf 155655)) (node (lf 12550758539) (lf 819738701508034584) (lf 12550758539) (lf 12550758539)) (node (lf 128107668906181) (lf 950357387037261832) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080093924) (lf 9002749775282748817420) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10268778629) (lf 3473761) (lf 8707908145663846449220) (lf 10268778629)) (node (lf 33538661720085) (lf 1116991671687872540) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092016033906830) (lf 950363985986175012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 8560136005003482988558) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 1144021517937393688) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559979) (lf 837756398552432670) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901717) (lf 140751649374264) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283609) (lf 8560054952304818077732) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 105014032031895) (lf 1135017070347386952) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 1135006070466150452) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 8560036922513145774088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1153012772662345766) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3309875) (lf 1098982770468175928) (lf 1597587)) (node (lf 1564843) (lf 1116976278525444120) (lf 1564843) (lf 1564843)) (node (lf 15772278987) (lf 1004392886252634124) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 9002812825677532119052) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3162479) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319574692) (lf 102262098051100) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027448525) (lf 122606687027238) (lf 14027448525) (lf 14027448525)) (node (lf 112434528969722038816768052) (lf 9445471637450629873684) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7822230218758660702340) (lf 113260637044764) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150619963546) (lf 1116979577060327454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761883) (lf 950373883738456132) (lf 761883) (lf 761883)) (node (lf 17114816755) (lf 855774093315080228) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 13087146080) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9298077849736501100602) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1062924286098341896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 9002812842170206535722) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 7674701321951836094524) (lf 13221568645)) (node (lf 92487031319406406334308386) (lf 1134993975837704220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306155323595) (lf 1071972719187050508) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 8707718963693170966540) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1216014781350232070) (lf 3252619) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 135802505322675) (lf 1135019264605519900) (lf 135802505322675) (lf 135802505322675)) (node (lf 121510330671253) (lf 950373881993625642) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 1153002877057695764) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6715326495144419672198) (lf 89620801650718) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389107757) (lf 1117004865827602472) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 6272523563778688778248) (lf 2056395) (lf 2056395)) (node (lf 139105067245757) (lf 7674701308757696561188) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125356406513826) (lf 810731499300290584) (lf 125356406513826) (lf 125356406513826)) (node (lf 8412670170696942895236) (lf 109958679756872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 8707800026287440527368) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 7674728333653995716650) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 8781695117560772362300) (lf 11208351879)) (node (lf 33538930286643) (lf 102258474057756) (lf 33538930286643) (lf 33538930286643)) (node (lf 8707854107422429315212) (lf 1062965520469164052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 9445831921022773657612) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171593) (lf 3539325) (lf 1171593) (lf 1171593)) (node (lf 66524279136281) (lf 1135043453861691420) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777863) (lf 1062972119552196658) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 9445831925420820168724) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959660571) (lf 900819991971561526) (lf 3959660571) (lf 3959660571)) (node (lf 8523341883) (lf 102262098051116) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 6125057697579801018376) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 9445777891021384646692) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112241189) (lf 9297870665461944008728) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 138546787516512) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 666609714423037964) (lf 15503777959) (lf 15503777959)) (node (lf 3244303) (lf 855781789896474674) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 9003083062545895768114) (lf 1138821)) (node (lf 24741897609229) (lf 9150422813661565763608) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 1004406080123928584) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355080077512) (lf 6567806579146423091212) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 900803497552822404) (lf 3195235) (lf 9445804936808404729936) (lf 900803497552822404)) (node (lf 93091568025198314593337364) (lf 918834384642424860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 1004417077119418404) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662515) (lf 8707908115977032499214) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 13086556188) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399648923) (lf 900806793335734302) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901705) (lf 950367286131720252) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315284696) (lf 9445498667844487168036) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 999903581552427150) (lf 954875284275494988) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516153) (lf 9371783759039157452854) (lf 516153) (lf 516153)) (node (lf 1876163) (lf 6936741458422261956616) (lf 1876163) (lf 1876163)) (node (lf 70927023808625) (lf 8707709970787567370278) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1098986069003108408) (lf 1409359877)) (node (lf 1368207) (lf 86864103194652) (lf 1368207) (lf 1368207)) (node (lf 59928551710789) (lf 950357387305697292) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 1044912086343680012) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217674763) (lf 3309935) (lf 42334217674763) (lf 42334217674763)) (node (lf 1098981675319459988) (lf 918844280247222300) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696403) (lf 1044957720237375526) (lf 696403) (lf 696403)) (node (lf 136905641320629) (lf 9445498659048394145812) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691192343) (lf 6442737692) (lf 3691192343) (lf 3691192343)) (node (lf 4094124085) (lf 1134993975838375966) (lf 4094124085) (lf 4094124085)) (node (lf 1827037) (lf 1044951125986181200) (lf 1827037) (lf 1827037)) (node (lf 16846250171) (lf 1062939679261130788) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351843) (lf 138551552344160) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 102262098362426) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 7231970428395444469768) (lf 7047258181) (lf 7047258181)) (node (lf 17249059068) (lf 1062942977796014122) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 9445588753031174275132) (lf 11074183301)) (node (lf 102816485367955) (lf 100059182333980) (lf 102816485367955) (lf 102816485367955)) (node (lf 130305886871693) (lf 950349690858405902) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554371817676) (lf 8560226075896518934540) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 1171595) (lf 3449251) (lf 1171595) (lf 1171595)) (node (lf 1107989974220161190) (lf 116554675683356) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406036) (lf 1062972119015325738) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150688575524852891828) (lf 8560136008302017871892) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 31337759285257) (lf 112163272884264) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570745373) (lf 136347495694376) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810525) (lf 8707493781512778776584) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 9445588739837034741796) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1368103) (lf 918817891967795224) (lf 1368103) (lf 1368103)) (node (lf 6912811079) (lf 954875277631717452) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 8707908112678497615880) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 8707800044979138199594) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 9003074060844199149628) (lf 7305658333200028598407)) (node (lf 33538661834789) (lf 7516553244) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929465414) (lf 1153044110086504468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 70926084202605) (lf 738668407972724750) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1712265) (lf 3441023) (lf 1712265) (lf 1712265)) (node (lf 66524279119913) (lf 86867861372958) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023635) (lf 1153044112099770418) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 6936723459416915230756) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 107214598307894) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 7516979244) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 6936714436824497684488) (lf 1040479) (lf 1040479)) (node (lf 115457138711704186634747998) (lf 9003083054849314373668) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 31338833158153) (lf 900803493189976088) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 1144052852273938528) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 9445399575458545303564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 1153019369732112434) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 936852081955274808) (lf 1138823)) (node (lf 59926403964941) (lf 918817894384107544) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 950373879711924232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 7674611223571009454092) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3211625) (lf 9445831971600308535400) (lf 2885804043)) (node (lf 99517816152213) (lf 1116992771199516700) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 1062972118612672548) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 6567779561946705330196) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 107214463729692) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276699) (lf 918821192918990878) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 1062965523153518652) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 7231925407792333471780) (lf 2056315) (lf 2056315))) (node (node (lf 6509813789) (lf 113262784675918) (lf 6509813789) (lf 6509813789)) (node (lf 8657543225) (lf 927841585239539766) (lf 8657543225) (lf 8657543225)) (node (lf 1892547) (lf 9445498652451324379144) (lf 1892547) (lf 1892547)) (node (lf 8658083937) (lf 8560226090190170095654) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 1098992666072973368) (lf 2483134469)) (node (lf 1958031) (lf 837756396002066460) (lf 1958031) (lf 1958031)) (node (lf 59929625468997) (lf 1004406080392364044) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 7010609501709550452748) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 3441009) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 109958679560220) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 950357389318963242) (lf 1990867) (lf 1990867)) (node (lf 139104933028053) (lf 8707664924895688933396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671562903) (lf 10939662364) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504349) (lf 98962489376808) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810587) (lf 1062977070374420584) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658419772) (lf 7010609514903689986084) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1351717) (lf 138549404860528) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 9298276008120105762874) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 8781496930589865377800) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 7231970447087142141994) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 8781532987974186729532) (lf 1006706695)) (node (lf 133602945163411) (lf 116553870016540) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306960629957) (lf 950349691261059092) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 8707908114877520871436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 1144030862041055260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 1153037514493132842) (lf 974937) (lf 974937)) (node (lf 8523817079) (lf 8560145015501272629268) (lf 8523817079) (lf 8523817079))) (node (node (lf 84122707067016) (lf 10939531308) (lf 84122707067016) (lf 84122707067016)) (node (lf 138551150198964) (lf 918833285130780716) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321693) (lf 8559928836122088685576) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527069) (lf 8560226089090658467876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88859811120682653817520134) (lf 83570400133144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 1144026463994773580) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 9445831918823750402056) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 9003056036550084984874) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205143286557491204) (lf 3424599) (lf 7674728344649111994430) (lf 9740205143286557491204)) (node (lf 64324987412517) (lf 819754091852234780) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300615) (lf 950357388916310052) (lf 114912858300615) (lf 114912858300615)) (node (lf 70926084202577) (lf 9445471634152094990350) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10134659219) (lf 89620398440472) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 86868935147550) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 116011630624824) (lf 1826967) (lf 1826967)) (node (lf 66528306077753) (lf 8707610890496253411364) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946329101) (lf 107214866743354) (lf 1946329101) (lf 1946329101)) (node (lf 105015911309471) (lf 136347495825452) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 8560027915313891016712) (lf 1826975) (lf 1826975)) (node (lf 141304358985975) (lf 801731996895559718) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10920940896786378440740) (lf 1116976278524985368) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 99135754527523827993837576) (lf 9372081032898448162936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820840) (lf 738667308461096972) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293461) (lf 9445579740334361378866) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 1098981670956531768) (lf 1204363)) (node (lf 59927477723149) (lf 954846690329395224) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 1071972718918615048) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 9002776796880513089548) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460773) (lf 918836583665713180) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396716465226540220488) (lf 1099000915631702052) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 68727597867061) (lf 7674584206371291693076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117110136283269) (lf 107214866432028) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001260109995) (lf 954849988864278558) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711884953) (lf 1153037515701092412) (lf 16711884953) (lf 16711884953)) (node (lf 17114833147) (lf 8781451909986754379812) (lf 17114833147) (lf 17114833147))) (node (node (lf 237593) (lf 116561319690324) (lf 237593) (lf 237593)) (node (lf 565315) (lf 1135007169977778230) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 846751500763332616) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 9003056034351061729318) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 1153049056546455608) (lf 4630814725)) (node (lf 1466419) (lf 954849988058529820) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 950373879980359692) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623630630988) (lf 8707709956493916209164) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13758472325) (lf 3178869) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 927853678659469340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1004406082405629994) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641074869) (lf 882786895388934164) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282159251) (lf 138549404860444) (lf 12282159251) (lf 12282159251)) (node (lf 4094074925) (lf 102261024309288) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 1153051261945249900) (lf 1826971) (lf 1826971)) (node (lf 141304224768245) (lf 8707709969688055742500) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 88255274378863047984037892) (lf 1144052856904466556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 9150503904843137646664) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 7674701293364533772296) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 8781496949281563050026) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 8781587031169715273788) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 138546786926620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 950362885400789012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541540430) (lf 8781713105571002810380) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655849) (lf 139646433230876) (lf 3825655849) (lf 3825655849)) (node (lf 974871) (lf 950362887414054962) (lf 974871) (lf 974871)) (node (lf 16712130803) (lf 8781695095570539806740) (lf 16712130803) (lf 16712130803))) (node (node (lf 118757524684936) (lf 878301994975412276) (lf 118757524684936) (lf 118757524684936)) (node (lf 16912982196) (lf 100062001020972) (lf 16912982196) (lf 16912982196)) (node (lf 8389369933) (lf 7674512142180183867400) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 9445669804630327558180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005875298439) (lf 6862900447727854010392) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503777927) (lf 116555749523540) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 8559928838321111941132) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 9445795908718429044778) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152083657170948) (lf 3318163) (lf 9445777905315035807806) (lf 9740205152083657170948)) (node (lf 64325524332597) (lf 927840484519739420) (lf 64325524332597) (lf 64325524332597)) (node (lf 8781650092566125297862) (lf 846766895469658148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084153425) (lf 9002812826777043746830) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12013756563) (lf 89620398997528) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 819742000042917918) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 129756532932664) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445145505848) (lf 765702100364902436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663780156267462668) (lf 954873085252239432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140200551866527) (lf 9150404814656219037748) (lf 140200551866527) (lf 140200551866527)) (node (lf 876645) (lf 9445471630853560107016) (lf 876645) (lf 876645)) (node (lf 9445881521099733975230) (lf 936839987327336486) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10994736881380184383522) (lf 810731502253277208) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107132035271) (lf 950349690455752712) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 7674584201973245181964) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 9445588747533616136242) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p30335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad417e8245104a1efc40e90b7040516b66e385cf035e0a7c0e6804b00a635346e1846308762d5c10b90d285770ae46e582bb1b620a7c238c75906bd0aee15c8dcb0b9e06bc15d82271b22084c6a68437809607221cbc2331aa90aee1968d850572372c1cb85cf0352368c0d7874b0c96184430c861f1b9236442ec82331aaa025c02d820110361eec40681d9056a071c14c8d9a857336140d4841b1abe368c0d785b31b36194415882b71b7e0aec6d882b91b8a17140e4802b009635340be8227046a36446e4861704260254059820107cb43443ec42b98b66366c1588da3056e36fc15d8db10352175c0f582b90e621ccc6e385cb0c96184430f8d910466355404b8d59101a1eec40d82050676080215ccda303d6175c37b85ad0b66366c15882b71b7e0aec20d8d5f0d4a17ec1f188c10d5222fc3db880b05710aee0d782911ac50ae66d186f70b5a106c6af81eb0bae1a942fd83e311821aa446287c50fee230c3e088530bee0aec15c82b70d2e36c459983ed07ca370a1f6c3a100a617441e243e58836357c1f188c11b4607ac37b85ad0d2e306460a8c17073e0e9c01e83ed07ca0ebc270887310ee1f343e4888110c623bc84e84711b8e10dc31d86790af62db2238c8a7111a175c2d681a91832172c32686110c32187c2c38dc91b221a243398d590ee2198420f8470a13b134c26885670a2e05e45734b338836357c2168b331b860e7c01e83ae966736c46d182b71b7e106c6af8c170742014c2e883c70aca133c28b8b331b8e116c6a6803502fa42740884b338cf219b46e68dc90ef71dec3d848c1897612f46e187f18742014c2e883c68d4b368c37b85ad056e36fc2d98d9b0836357c0d78895112e1edc3dd880b0fe2227c46086a90d4a12ec25e85851b860e8402985d10792073421682911b622ccc6e38643042a434e1138d909667116c5998d4ca19f187c1054b339b6205f401a8da303d6175c0d482e10216001c0ea46519b0a106c6af8da32186370c1cf85b9007a12f43288dc50dee175c0f58b330d521cc4867880b0f6e213444a83af0bee10b431b864f1b8d433e6d181eb0bae074e0d481d2821b42740864b3383d6175c0d488bf0f6e202c0e946518836357c8618dc3097a16e42d98d9b0d2e06bc60b85c50392071c007804b052235346d8817d072e2ccc86790d31b221cc404a82130ca210b48624b339a9a357c0be8b331b85434e8618dc30836357c25e85c50b66366c0d781c7052207240258d4d1b6205f41cb800f0b721a5c0d48c17219e364404a8213218a10b432685930c22181c37986a9040222fc868c8d71031433e30f864b04161d4412584d31521433630f864c9667371c231843b043e29aa2d9c1a90836357c6d180f30d160ad412488230f6e213445f90c31b860e7c2dc803d097a1a9c1d686f30dee0f8c3068dc4883706bc027841b1b8e172c0e4441b809e368c0d78b331a9a432c132829d052e0a8c6d88d9b1b961ccc0d6868b0b6607242c585c51b8a1bdc35288bf0f6e202c411841b1b0a433412382f705fa364404e820aa19b0acc863c22d1b7d106e0d681eb056a106a599c04f035e07148638d91009e0a746d8821f21862cca20dc41b000e0922599c0ad0c5a06bc6e18463087607246d185c51b8a2ccc0f582251b09431e04a82172196431c14e8db0a197013c234c1af0389118e234853308c5432645187df90fe1f7a863c2650c2a06ac14b82a31b46366c6e582fd0b661ccc3458203103220743db87bf117e209435282e3048d431601c839f052e0a646af8dcb02fa12f405c83af11431f74428c8c710a10d7634782608387013c6af804b1a9a00ac008839f035e16342d485c50b96173c0e18dc51b8e372c21d84bd075e213442887b70f7e202c40c888d0fba22848628d910356185404a8217040602e432182f702fa1cc41ae8db0a18b08ac11482251b9235546c286130baa016c0d4858703b21a2c158825f1b35430e0d780530ba2072285bc0971aaa02540718d4c9007231c40146298c5202a41054d7d8b9e1a3c1308011039922463df88910b0d358e182825b04ba00442c681cc8c9f193c2c586509ab306ac02d81d48ffb23ac3fe4b2d8b861812589c2f305c60bd44f643979b6237341cb8da295e701642eb81d495e302942a64aed919a233c421460f8c1e2bb458985f11621183e3078af30bde2bc2307c5f30bea2cb2306c60f0b12183261dcc3b1ac609d46be4c3b84f209dc6ac44078ae642da1fec40707fa13fa61ccc39187613fa860c6210cd542fe397872d0b4d42f685781910c4705b4014441b8bae075a20ac41b09ce1052310c6230c42153285dc51d02bd42e644185ff91be21b22fec5ff0afa17f2433c8df11051dde2ba84ff0eee15323e5c7cb10cd12962b983d50842129424050b787aa121285ac72b0f0142ce3928766866f147c0af432382ce0cdc18141618c5215320abc16109d6055a190c3230a960c82858c5d50c2e196a857c13d02d60642856c6450c8e169a855d0ab154a0cc453650ab86660d145b250a982de062a853c2d906c6429612082bea1470904197828ea14319d43389064a13f427c5938199144d2dfe5bf8a0905b228025bfc2eb05c22dfa84fc1a5033a279284ecd5f029a368a04dc09b013e153284dc0fb04bd35ce0d381be9a9735cc01b80311a9535ce6fe802d1ae5) (ReplayFast.packedGroup 6 0x237c41b43738e320dca417c8eb105d4546331884aa29f43f4464487391d621cc270484b8dce1bac2d344cf8a32133a424c84b1091219645d8864a29b1b142b38762a14b1b6416e90a486470904191514b8aee0dfc8545149823a133a8a3c50f228b17bc37f50f7a17e43da8a1c509093a15ea87bc375064a0c9c12a90f6a2831784304513f813600a289ec6e50e1d44ee2e281c6a273159c26744a581ba129289bc38105a144d62a587629067233c41951338dc61b7c2d350e5a1ca23a2898c7290e4e169a897c0490242007c060512d896e1c9c34a512b8aea1cac1bf8784a253036c24051278966159426751258966133a891c3b109954486253842108c1447e2df864aa23b12cc26548899116222288dc6190791446607d825aa22f176c88ac5bf0c11444e11882d4a223198c33285a6a21f1abc35e85a6a21b092c190510b8e360cd439c510984823fc2883c24b0649441628f815aa207147c875510182da03340c450ff910243f647588e89b9b0d246e650fb84960b4287cc56f0dba0dac3b843738ade1b741b98770a1ef08242d350f58dba0dac878486d91be237242cc8e110de130a1fdc3fb10da237c42c4b3584820c0a437c8cf10dd292e59a8a4aa1e70ddc0a190a8966b068c59a50f18ade1c643c68dcd0ee22374877c8df11d943b62ed877c90cf219c46e50eb8276056a874c6ab0d6a169a3fdc8df0ff5439e444888b11a54396475883ea19f04ec37682d09b9b1e346e5c7190e71372609b90a89b8f145c3874d9b82da062a0dfc03f037d36162b283b10999357e03c880b9016235c3e745e78bce179427f4d558e563066376877e80db06c42f3806c9033166c2cf80ff04c11c5602480c08d2316fc30346598b82181a1e4c5bf0c99000e0018d5e872f1db4339865886af038c11e4003a1ce43940de8d9b021a35d41138d910006371c108839680070d5c6d882271b2204346ba81a700060bdc11982351aaa372404b86170bb222fc1024357844e36440de8d9b021a35d4137820d06ad0e5e38a8357844e364408683971ae9000e1138d91037a366c0868d75034e08cc11a8d551b92185c2ec8d591016203446b88d90ffe223c1ab83c91b9616ec34581c10006161a1e4c75906b50d5e0de8d9b021a35d4132827706ae1d646e541ff814e15320decd5f036a04346ba81ff044e36440de90cf042236c46e386911b9a0e6c6d141bd9abe07fc1138d91183243a40868d75045a08cc6c281bd1aa907fe8748d5f1b4604346ba82f7062a0c146c88db104f608341e487ff11ae20640ff50e99abe439e6d1810d1aea078c872c22d1b09358e28f815c8d231d4c1ad42cb836a1a441658d6303c1433e08690cf1ae9438e27e815c8d1316fc34450df8dc21c426afcdbf071e368a60ccda3021a35d414082831abe372c40dc1b521c515fe2e686ca872f06f41cb457d8c2e43821e4c10d1aea069c1e441bd80b6069c2bf81d50afa16040de90df21c115fe0d3880b101a235c46c87ff103606f42bf90e0879306f460c81bb0b6e372c1e48dc6a1c703ec14d835ca1c3025c10043af873e10ec1d7486380920304431835e889b153404d844d0181437e86887fe90ab21fc42a48a58f6e1ffa0ffc10d1aea069c11a88a503fd437606090db889e11742a650d987ae106286bc1e71b09435607d90d380920482867c219041a086c6a68d911b8e431e04e90cea18b185432150b78bba169a84ec3d90051370e04a80b8875b0e7c25e83ac9afb131c0944d638032098a1e4c5c7021a35d4015803f007600dc6e18d5f1a9a0e8426483c89833069c2dd82890379305628a84fe96af17043044b3380a21324094471584d2368a036c06d03c11c3638684e90e29231630c864a918705cc0b880288fb723643ed48c18ad21d8a45fc81d08fa3562452c6171b911ed63da800a912705c419247b98f72002a43bc5cb0c95218e3ae8749013520ee1d083c988b60f22412c39f0b7212f41d741cd835e013c14e81cc90471454267480f88ae112c2a6476991ae208a3b0c7610a6a1da23fbc3a107911f3603684fe8f93176c30447c78bb6181a3e2c853115a230a0e2c1af009607123e0c1af1af91efe2c3880d11b2223a3ddc7c711491ede46b880a8d4b06bc02985d10395178e2ed87050c0d11f63df880e8837161c3e3889280d30e8c034847d0bc60f821c5c61b0c3a15320efc5a70052077c2d380290dde051416a42bb835e173c34781cd0022097a0e1c74f0e0a1b2a086c10d04ca070a15cc80d0567236440d410d8572431c15c82bb03860acc08642bb83560aea159c1c305760bec17f82b28387430c6e181af038e070c0e242b39b360a446d8410d9b460434159838b1b35043620d90c31b861a946d1810d07170a441c546898bc2181a086cd5f1b9612f401e8d9b01e61a2441187b70fde0432352cda3035e173c0e3829f07170e2c6d842bb844a364215cc1af0572372c2e782bb1b620a7c0e3468981e60912328c61f0c9516ce2e78437835e10da15dcda305760e2c6df45ada1a220ea15dc2b91b9636140d4841b1abe368c15d8dc70b5a36c41138d91042a16cc015804b00a635346e1846302fa02542da843b16ae431405c8d9b0fb203cc15a82fd0f6e208c12245b38572372c15d85ad1b62371c1138d91042a18542e78d850352106c6af8da3035e073414c8d9b01e6)) (q (ReplayFast.packedGroup 6 0x14648d1489b8aee42f21cbc5d5072d223e16c90a2911b0a2c8da41bf8b7a06fa445c5631b991dc60d490e0875f16d41d7457b83da2bca0e8c1a903a109260d68248848f06b41234245835a09120eac1a903a907660d481d8840306ac10042038356080a102c1ab04090eae1cf83aa898712bc26144bf895e12fa2b5c56b0af515be2b78770830b15c40c247738ade1dca3b7c56f0edd11d62b6847488df15b423744738ada11ca0e0c1a7038106ee0d381ba8a5b222c29644e191161382005c8c700151fce46387f28fa7231c3e9487591b221d23dcc8d90f71213e46c884e90032364400487f91b2227a40bc8bb102d2056467881490fb233c46647ed91be1fb207ac8df01e9217e46f885e9057237c415482191be208241ac8eb106920f641e88b090f720f444d486b907a21aa42bc83d10ad1fa643f87e88fab21fc3ea47f5915a1fd22c3c8d70b0d1ed646b87b490f3235c45347e391ae1f8a2c3c88d0b0d21d644785868a5b21f429647ed90f614b2270c87909c11ef643a84e081eb1fb407a400b8f7a002a0ebc1a903ad450e2b59142838717040e151238a2a159489151b7826e062a3bac56f0ee90ede2b383b6a1db15d487651ab8a3e46aa88cc51d236d366e2bb8d9a8bcb06d488c42cb8bca0b2a412c03d104915f60d5857c86bb06d41ae47c185321f0215dc299057542d62ba90b4839706bc0e543c187420f021e3c3a1078d1a5625b8694820312e408041c7835e071a0e4c1af039107860d881e089a712cc26944cd89661332268c4b309a110ae1d2842a87870e841e143c587420f12240c57309010f861d183e0841706cc10544838ae6120a23fc57308fd12162b98484890f15cc24347858aea1e123bec5750ef91e062ba87809aeb04346ba4261836a0982131c1b504c5097e0da825e84b706d412d425d836a097284dc1b52135476609d8336831f15dc0c741898aee06220c5c57703151dfe2ba877e8f0715d43c1517386ee45ca8c3c71f230d44b6373912ca18f06cc8634629836618a2857c577215d475e09a8158832315dc0c851d58a2e1adc38751d387aa12a420c51d181b2473e0b7837b031b15dc0c6514fa29e1bf28e6c74b08c5472e2558412a393165430343b789661b041db50ed8dd643b28e2c4fd02b547066a48e0b03da38f28dac285051a3c928d1c15b02be04548ad51018aee44021a6c6a30699467604681372175216e3418859a33a216a1a6c4af0ac60d3442c516b90e223928b2c5c50c11216639c810910b1033606680d3005144ee20a84130b82177c30351378a9218aa5b4c11d22c923a6474918096c712448d04b5d95da0e7257cc49d0d05256e0d7913a91d323a438f895b230e1eac2ba86e1046a1df24adca4b0346256c1798b7092b7470419988e903461c7c2ba819515ea2dc45b781370f4a468c1ce8843119e23348af8b7114962dbc2f8857516d2143c17286ff16be1b541c28785046e063a474d18122d6292c0d188e90a3e14748da48e98346292c4ad88e905be0ba45af8b59027625644ab9185066e472488148e9a2d6068c5b28b7506ce1c742b7833302ce2dbc8c28795026e0e7441f88eb106a23a418190ef0ee208fc5af86d5226d256e52591c505e60b7c1748b6316ba04ec4ad895d032a056c0af8af92393044c8ad816d22fd47168e0833303462dd438e83672389471e424839ca38b15bc5b887910dae1dc48e1d0e5073947060d1916b16c946fe39187210b4d46f6253845ea37714dc2a58766a373233c42d51b5a36a2da28dbc137011a05628c2c195230946d65b28b7116ea17d4287879105e61b5c38e836723671bfc46491b191d615bc4748770a35f1b948d6c6b90e1d43be38e856f06e21b743b84837a1de20da8d5c6e50e250c8e38e8371064546a635c870ca25315dc1ea84a922510b9617286d90dfd469e8ad815ea29314648a44c198aee0e1460c51a5817e00a2260c4af0981468e1b080d9031d46861e683f8a33f1a14466919d919e22da89cc5172271466e0d782a6a3331c4c2ef84fea32f1eac8c8c6e10e1d45f61539191055145ae0ca917c8f87002c43f87c289970de4265510784960dd4883817102e645aa8a4c6c52291133e2598567099d46560b984250a9935562ba8d54a32707d46bf5191809e07226c5c4fb02b121c644588709af737446bd81e71b1521864758860a31f1c941a986b90ec5441e3928353220d44e62599138a31b12bc28381090d42157426151238966448a6c2c4b31b0946060d19180917322ec45c518b89d613f438751898ad21d7a265c24b219d0ede1db84caa30f15d43d586e10efd208e25985670d8a208a6e4c37f0aea37228c2c1a315e944e635b9138a30715dc6e450a98aee42a28c0c19f13f145262598567229145fe09b85770312057c0ad80cd0226456a8bec1a3033e2bd44fc917b826e45e62bb837b2151237637e82cf859e23728bbc86d108145d68ae86fc822f047c08b8028a2e715dc0a1816f032145c627d84f905a145be2b38766a2db10842a6516b82760b3416884e922b6076c0ae9169823200a2167c8df11950b3616684fd059d459e38d869f06721ce28b2c13b22c714640ad5161895e1a7426150f38aee43ca6aac3791aa9457e04690baa2bb17fc465515b810e020401451598d421bf28abc6d721e1455628e815a90630afc181883122a7) (ReplayFast.packedGroup 6 0x18c0f053278aee276c523819b15b94c9660081e918e14c8e2ba930917ee1e5c5f546418c261902858c46d21614c8602b8074a63f243c8ad48a5914a4c0298ec577262b4c4c98a531b8aee4c6c57ec36d06d60d9c57e531b8aea15dc98d8b8f06ca2c0a98dc5750aee0d8c1b48b0aa63349b405953178aea1d2c3d75315945e068c5775313832a067452c531183060312987c05925f94c361c4822d05a54c2e3d487950f3e2fba0ebc05903ad4c262ba8791260f1e9c3cd8beea60b14f42ba852f0f5e1ec435c876685870b0c1c453038baa17e2980c05b25f94bfe0a88074a5fb17640ea52fb80b6175c0ea52f98bf24bde43d8812837700dc0dd52f584fa0a047a152f382a649a2978c0390756228405a52ef806235ca976c0371ae54bae03c8eb190ae1f5a4c7c98f1d620a1c788498f84e209bc74c498d931e2634014478f8dae1e3c3b74bcd8d1e097a5e1cbc3177a12445e64bb989362ee2974c48f09262eea5dcc495093a2ee25e1c48d092e2f0a964c06102a64b22973c5170ace1adc88e50bd8f1242f2972c4090b86011c1e348bb8a3622ea971c509092215aa970c50925bf15542b552dd91e223cc432888908de13542b552db8a32021c08d8158a5b3142424e812a878b011c2e1840907894b5e30f85cb0c992d062f885ef16814b5602580c09f0324e42f789229b4b361c7968ef503d235da6c3cda503c607bc6c34da59b4a07947c052d39172221a968c5c90b9a1d82967cab70be2294a966ca5b0bde294a965c5690c8e1d92964c043011d4b1e9638f3b041e38ea963c213041a37fa962cfb91c2e086478252c3855e4abe07d82629c274b0c9578e13042237e2957c217255d4b0e71f8f3f041e3ef270dce1b042608647844e1b9c36083470152c1842e417295fc0e301da120295ecfd9041a3d9a95dd2bb257a3f141098e46a57b085410f8e14a577412c7da82171c6d4ae64d585ef130115862e5856103914ade2e581c89bd700ec01f80371bd54ad695a92b71306126c4bd52b7893a125c4c952b5934e26042498996a567173c0e352b1a492181a957c21d1e014ab613b8ee6a4a340a41348f4e9c4b494437f4e0f9c1e4ab4108820f1c494ab678e82171be9383e7d28efd043a383a6cdcd9b00514aae00f8128a5534aa49558f21050a3a5a955c28305023ae2954cfed1d620a3478852a78b96071a952c049025115860098015109505fe2b080b102fd4a8e114818c8f031e043c186eb22614a862a9856aa53f154c24d856aa53b154c24b856aa53717ac93c5299809e014c26645298a5211ba94bc5c70d954a4e88e929322494a56892911d01f64a4e0288120a52314d429b83269b0b14546c2528f8c3a10aa946c51508314a2e2c98604a513012402684cca50f49cc311c0cd028349cc0c7818d0282188a942c84b0f054a0e06780d500514a06025925ca4ff44c48a8c77f22a21e0293ec54708bd49ee0b7818ca4f313ac27d8416a4ef12ac20a527587ba035c240527382d604f40c5523ba4760eaa938c6fd059e1cf241bc7d511310c8e191883721dd49be3928324a1c3050487044e189c21bfa852c71b0c6e1cea1b7c13306dd20b62cd864c86df0dbc852452d8a5a2392147c4c3105a0a3a936c8030fb949ae31e873aa3631a7c8d8526981ee051a933c04f24cb173c0e5526380a21fda87fc77521fe15aa930c40b07fe13fa92fc5df0bba13fa1fdc49907f549262e09248825704ac2b5525d8b96072a92dc0db031149662a891fea4af0ea42605255a2d6372a929c69f229f1c648a7856ea4a3439c2b5524f8dae1b645d0524d8a0e1a742ad91fe905b21c441651b191ba459a095d1b11101049609580110249492e34e86fca49316fc3b0434d8e320d32923c61f10ed49161d2854ca487176c89852418096072a91fc6190b4d48f642883aaa477215c40448d38b920f1206fc16d01be06221f0c3e109fd138627088d2a473109423352378e561e1291ac4f9083148ce1ea847ea46304ec0af522fa202227a916d0ad237e1d7a915c08d02ad48a636f8694a1c713a487152278b9a0f1a912c3cd1199488e06b8028a4430f1c2e48464a43f03340c8521d8bea0b9290dd0ed0c1148663d5871f242f1b843be521584aa1a526c5c4e71b15428e36e90a2a42717443fb521189fa057a907c865110d483609b815ea4170e9c20b52098dbe0972903c6650cc643a2902c6190c99480e1d38697223948061c2818a87f70ea42ac83fb098147fe8ba84c2a3fb01341e251fb89fa062a8fcc54708cd47de37683850f0947d61bf91f38e561dfa1fcc7110bd60fe28f8c4df0df947be21185a6849b1ba41268694a3db14a43b751eb840e0c9a18fc31f0a9947a60b78190a3cf007c09051e587aa12028f1c42508c1478602383c2a3bf0e1c0c851dd8b8e192a8edc4230a99473689183b1239942e685c84bea36b052c6d351a3905e42928aec387230d1f2e3e588bca28b03e40c450e1827a00a285ec6d721471c642b748bb9176105a6e6d15d097d1b4e210847e8d9b1b4c2c686cc95e71c7c3c048eb8f4645120dec1bd021a0a9a46fc5c3078923662b1871b067a1ce246bc71f0efd233e38f877c919b107c23748c784960b3245dc4f90e2122c6294873a915b108424048a78dca1c4242ec043008e13321ddc3bb223910f62478637087a11bc430885c913f))) (q (q (ReplayFast.packedGroup 6 0xd8c54d446f82860e040c743d381ba19a424243d1883e195c3ba88ef11e221f44198865117211bc341868109ba13541e883d30be217b431782bf05821bf434587bf03a9495e198839ca14b156492b4b0386c60d9c5814bc38abe42921fdc50507f523ae28488ea97732ee45e152e9892a4ba22f1c5c10bc54bd609e818889630a1497a40f5896203d2986c791261937462ba8dd09817154460544c98b9a13224f2c71913c94bce2ed869080c3018497952d5813a4b52900c04508d106fe0a19200834f069c0df43af80720eba933c2a324cd0ede28a83b6a61b1c741b392c6a613094489653058cae14a43b952c78dae15ba962d143093a221c95cc8b90d0930562598c14a2eb1a748ba84be9b9712441e6846e91bb1b5c46e8dca887b107c2af843ca13f0abc152868f0d91425e0b785770e4a15a42a64f9d82de06227b1c13702be44048ad4dd1896a0e8c28f86e109fd361e19a90a49af7406c715843b2029349635c87609a47348c692827f05123cba692d01b20de0a0c79f4d23a0823dac13d906e9a33165c2c7860699cf339c64b82771a79343634e909699e735ec67981f503e63cc2365c3a10b42163c28c84cd223a0474365415382a613fa67ed2a91d8a09a47524cf58a961d92679cdd11f3a07947b14ccfa572269a664cd871e59330e1d083a30a3a105a65ad2792175313696392c4931706dc709821b1c350c6618c854c92fb1bb4626497b92f6123424b897c92f7262c248897a995f0e841d1808d0a3a104a655c51f235d26563d48994994f145c2664c718a3e12d41d186e5189b04ec27f4c4582860b524cac5a70f4a26ac3ca89b30dc215d425a83a3184e147c27f8137132930ce0ca8934984f2404601c19f1269268e35c851f232d26566018934931326544c483a91345308604e820a90b3124c8d088590d09306e06884290901302e281856a899313241e349e58f1a43e239ec37d23e51cde39b85250e79278631c8680907701342e4883a8f5b33241068d128587346461b8c2704363112148c78b17e5064e0c987ad18660a4498e93050a7e14f499782c318c227941168225064d064e605829106a630cc27b84e501d6057c0c98c4d13c24d1c98e49e198160a441a98193189a342461980eb1842054427a85770a5e139414f829d0e1e350c892909f0d3a27840ce8a1e8c5718ac2d34c0ba6960a42601c195129115ee0d4857a93d30c94113832893bf277c6388c9303da30024efc9df1806079c60d49df83ca07cc65747ad8f5a0e641ca8d088f5b33cc1cd8d2085230a4498e42c389ea15d4272874b26810a461618291186614f427a84f70a5e1394986822d13d2277c02581c905320a5c2e587670e22056c3d649e9858608b46198c6113cb27a40758ca718fa079460549df93be279464981e3195d27960f581f118e1277e6538cfd03ce31f2161c2c31866277c9a489e51a46431c661820d1912304602592b693cb085410d8cc319120274105804b0b1607224efc38d05870a44686838f19e50a4661989df05224cb414e82c319ea304498e42c385224cb4149930c85234c744ef8c3305220a7414982c3261a30423d6c5750aee4c243d6934d1a110a464ef8c330aee0d6c14882c305e60bc465589e513b2065c5134cab89ea139435c8711055631862e2843685874c3467a429193be30cc14882c318fa33d40758c0b045a079465342c38aea15dc4f482c3182332240f780eb182127a6075932503de078c60149df89ea13dc1b0931b05a20a4c996857518c2277c0ce836d1455277e2ba857713be0d9c4f44c618aea15dc0d28199160e0d9c5954c4d8aea15dc3c687a115be30e60ca8b2a986732ac9a484f509ee31346678cb5186630e41c78c7d05220b4499f932e987331346678cab269213cc27a84f70aee139467a8c392662056c630814d02ee27540ce89c0999f333c67a839b1a49333e1c783931a1130ce667838f186608746804ccf89e613d427b84e5266630e2626d349264e31341138c2d999e30b41088c44999f083c10e8cce989b4c9c6559349189a4d2c9868291044e31d29a5c353265d31d66138c75042e325a626c22d18994c9e6559349044e08b465a934b189932d63a9932e989b32ac626839b264e31f41a982912619313627a84f709ca34246518c4d196a0a4414e82d319de056c63782b5029a05dc4e4534d85e6427a993ccab09ea13941cd9309264e31f29a5d317073630cc1078cbaa62f33641078c4c99574d246559317186e32141078cbf19e60e3c1138d0c93c7067c0d189e2a62f32ac9a483951866086463e4cab995630dc1ca8c3299574d2c27a857509ca33cc1cd838f1a423434116931d19561ec4982931703d21c449a18c0ea6974d241c68213072a33d41138cbaa69315dc8c28a31033a29b29a3cd09194607bc610534592a625448ad53438b8a4cd29a0c7110f614cd602281c89a334cd410e82191a314c3627a857509ee15dc986533da67a201a99fc35326354cf63ea8074a67701e43ea8806a673182499bc5930c994cd6642821f192d4cce10e8d22a66313d427b829d05264cbc16883530ea64c6c691821d19114cbe2ba87aea64f0a7c3874bf597ea1e5c5f34193a64e15dc0c98b290342279a0c9c193032e28a2996c4f709ca056a995c19914814c8e2f081e0a61315d498493230f421e345f653298bc2) (ReplayFast.packedGroup 6 0x12ac20c42c18a0e492a02ec05d217a23b42ff8199033a065439b89d5058204749dc42c1a17a23bc43e88ed10da17fc36b8a5905e60b04549921d156a14740468159085e2b0c6c28acf0ab64a6a217c71924d629b2160cb6921d62b3c280924a8123143c463405da76a21bc0cc819d032a1cdc13286f30ae206049a8934f152624bc4998adf0db20b8c1b48133085e2b3c25785070ab61a7492691750dfa040c01e88c9119620bc439886d05820afc02e910b01e62a940858171264a1fbc87187b50122456a217c195033a10bc561836905c61cdc379811d1b0a296455a921d11aa21249d58aa5066a0e72217c2e30db206540ce86f30abe2b3c283869d09ba493437e8ab50206232c046842f21c64c94552455f86d20b8c0ca819d0abe0e741a38a6c8abf06540ce873714b204742af86f31082210c436887d243a2ad404690e3264a2a946c38ad8a43b143c90e486f8e6e4ed45b4819d032a21bc875851d159e2b7c55a869d0996296455282f30bea0d9419a93ae975b17bc4e6486fa7722b3c56f886f0ab61a7426588e122162a925d3c03103812e965d28bad174d05c60b89348a443488423053b98206458456753b78d3a442a98dc6ed07064e1a93bc421094e119242ec43b139d01561dc885d25124a6402a522589164892929d111271d1cde39b931aa2c3156c8b047378e6e198289dc19d15b91cde9da82ed0e6e1a7c0ca819d227642f492988ef10fa1bec2f5850f0a0e2b3c5618ab50762023493b513b833a065489d8adea4a70bb41b69252a2774c6c0ce819515ba44ec1a1869f05da06740ca8a9315b20da45ae82ef26254ebe5ae86faa2770d0c34f86f30f66355489d86cd275d44ee39b86f30f6635549d98343033a06549da8ad90a321bcc9db912307620234255913aa76f1bcc3d9860d16820d6483553b5833206740ca89d4a76706740ca8ac2a763156c88553af86b241d29d6c34115551f2e34187cb08e91cde98d819d032a0bb439b8aa515ba0d9419a871b0abe4e168bb8e7c8aff13342bf91248e6f1cdc98dc195033a2a0a39bc6610abe1a7c1a1931b0e6e06540ce8ade8e6f067433086f3032a4e14549836915b20d0c34f82ed0c6e1cda8f8c4d923e119860ce8660a757471499243f58bde143c43e83f509b6451a9d4c10322a94e5631b8ad893fb03ec1954661832a2b72319c2e305da0bd44fe42ef85de4e52317c62f0c6622a43304c15827230529d3c2f305c62cea9d2c6ed06f248da9d1c5c907814e8609d8b7ca2ef45dc1ce52718db249c29cfd30d273b439492b526b8abe0d1c935539b8d861acc2d35399875240c2302d0ed0c094e5e23e87dca72b17c437d50bd86da42f28f8c87d23e14e4e828843b1c754e461b4904aa13b0e8c84e52038b9216fc20847018fb61f421fac87d23721c0490183f4975b0ea45d6538f8dda0e0c3c246fd8db20b8c37e47ed883e1fb29c6c36d06d22e829c5c57b00b2357a84fc2af0b8e427a9c4c6c30d6644429c3c7b30efd4e163769324a70712a420353818bde1264341537f809649929bed01f050e3cca4c7c98f1e4a3f9413a8ebca6f749e40ac53798b1e165c3025377a4be1812816d03b1c5e10ec81653758b22166430353738a0e47fa9b8c13b05a910be2b881690e3610ba909c05324254dbe96883c0a56343b4958536d8b16164c303536b8b8e43329b4c40d0c194d9e027925ca5874b0c153536581f60982463c499118d4d8e2c8859f0c9941f61ee84fe982b0f6460a482d8b1a20b2748d07d03063a42221c61f0415077e0da825303bd10fe21f8523088546d687e92c69ac335848da48e3a572238a46fc40311bd4d8607d8324a2c3141c8b046498b921874324535f89d213ac168535d8b16166c3644d61829a05446b0535b8b9a01343fb42c7858e0b1427f53598b8e172426953578b1a166c32451b5a36a3b0a5e2c5070a1e2f12911c48d254103460689222a4a71b5c92953558b8e1b22931c3dd090d467e38f87649b9b037424145598bea15641d48dcc8e6b1cd446d4c1b8b92498a25fc3d5183510be43685ff0abe141c34e84bf085e1fb285cc497075242e42b54735a1fa42f2217c42f0e690a960d782a49ff71a842614fa58b9e1d9a5c7c2cf0df52c2e45c884496070da41b28b8e95fb2bf45818b0a9cfb0d0c34f87388e6f0e748bb8736918f467c37f46338c6618bc43a42ff86ea231a17dce891cea083473e42f985f23f147fd82fd20950be617d8fbd05f23e9217dc2ff05f63fca967c3a3096a13fa966d2cf0bea4b329a9c5750966159c38f809aa6a3242c0ce8934a3af146408a91d6a69f24c40ce89089b9b141c6e6534d8d2216fc99b4ff9846208b43c24ed79ff23b5c13c907c81ab03540ed8d18a697089c11282d4a693093c080534789c613c40ac4101826a04029a0c4e309e2056a8e2c4e923894cfe09c806ea6674a9c0e385cf0ebd4cc60da81b105a54cbe27784b704c20b4a68cc3d900dd330e0468d1919852c0e1b28b02a64f106420985c30fed4c963d9873ca2b3141c8ac491b91da454c18147ed895e15643f6407f925624b4014407d92362464014400180fa000403f46fb8df6135c3804dcd9b9a1c0294dc5070d3a12fc38083a725354c7615782a50d1e098a98dc6d706da43c28f2c0dd0f7f12a48f245ed8dda1b9c12f44dd8abe0ea48ba44d586ce)) (q (ReplayFast.packedGroup 6 0x3a6c1398ea49c270a1c75982771da50a1e146828704ea3fd26f9ce131c36087c10a8df2a7c319c432042498d16092201dc5bb051a00ec0e053df818e1fa440f4eb1856a3ac29eec1e3038146ce3c691b2a7b7147484e8029010a104a5a7cb4f034629729a4c08d0a3a15941d88d8509564d242098115213a02f48f153d9844e383a9ebd3d7050209d47f753d79d8e09a475d410b81e6042a9eacdbb07e241629e9c29b21354f46213848697e72fcc3ca87a917d92fce5f2879717e54f3e3c887a50f4e2fa29e6c0f902e94f2e32b8474a79315442a9855715814f1e3a58694a78b01b40f085e1082d38962858e249d631edc3b481d70b07160c12440018b5e0fc40008eb10755439e28585ef2286439c37c53c3808a4f062e281caa77f12e42598128a77b1a3c12e53bb80ae4ee60168078a75716ac2eb83f30cf617e29d0c5af0af64e361d5884f1019015628a80548c4f189c1054feda71a3c847fa827b1fd94e369c68f4304d2407a9c6c26704de3cca23ac86121fa11d274ec51f0e1d37f6031808e9bd737ac74e8de3007a37f274ec03500723a7274cce9904f23cca2f3c5e707c118ce3198b7e82571b743cb812a9dcf3b9c82282811ee54dee07c81208da312cc25b86d0a3db1bb43c2447588ea11cc26d91eca6a704dc0c753318022003412f859503c14c7e1f883aa9d8b3af476282891d3145fe8bf816b1ec543c626b90f0a62704ec37293309607180c300913087771aec28b83ba95fb2c0c57e52158dd248525e2c50b178919262258648a14b141485252f582d64bd296cc90d263d4b1e3c992d8a4b3141c92c462f8c5e1182927c6b72245493634786d0a4974b9402383c70b9a1c42922c60107ae1042333c667090d48461be9236a3ff17cc96251eba4ce4d9c3b351d78b8e1b428dac3a50742119a0efc25503bd46ce38c873aa2eb12e425b825ea2db19a46e25167840e02aa5fbc3db09010a465fb879d05212fde5f8879317ed456631c873aa27f145c89350938c061c4257cc50b15f141fe376838324d6494a463c4a9118d40c681883f1207d12fe25484bea04714749bd47378aaa459a361c7370d66169c36187369ff712d49224d119a2208346634f979e1e3db410b8e089efb12dc36742a5836a0a926e2c0dd1b43129c585c42109052be62a88ffa90a71fd4429433b8e3618e419d49918ae645b2499c84f112d24be1be915091a337147ab81e51f2d1ff61c18ff905a91fde2f792c48f971c7c9c7434b89e204e489f417f869605fa2b8d25f0c0d1566028841289c3230c8f5802885cb17c417244df8026009409044dd81360302264c42124e90fde2e487f687a7013c09443cf875226421e5c2e305ea281a1dbc05109910dbe2749210830b20f440941698bde2be2048d313032a02441db85f50a1e0f8c379860d033a0bcc37987b115be1b5c1b686ff20fe2354424839d044e29b47ec820d042608547b38e5d1822424a099c6d7236502460ca84dd05e60edc2fa83e30de60674099860d012205a4549836906fa408a0b4c19d15b21c7c2fa83790dda1e140b4865305e619a456590e309262c2c1ce41698ca606740c186690f962b2a048d3b5033a0edc1798133099602441b48a92826706749da84dd0aea0bcc1db85f50a1e06049a8934f154a2b640b4836501222a0c1978559217a0e7434b86a1107e210c56787fd105e21f48dc84b30a320dbc8a3911d224a0fd454986d509be136c1d38051022a1224249813b09fe06141fb8acb07ba030c038802926a603c2048c4dd126624bc56c876b0bea143c2b89149159e12bc6d08a9302661b6417284e111a20f2c1e683cf11722b2c0488ac3094e0f4a6d0c3e30de618341c190228f970f3424987ca8ab3159c2b48acf15861a842ac49eb83723cb239bc24d215a1d9a1e8c2ed05e60bd44f543b7a76a45d40ce924d0e6e06540468da102ae040c92584dd15be2a0c36b836d076e2b3c28386a122b247fc464852523690ede1db85672692072c04691d709662b7c36b8a8314b224cc498892f24961bcc66187251efa2a4c8af84f7027200a446180cf013615340788429084a2b642448acb07a22b0a7bec37514da1ec40dc8f4e9b43023428e9231271a13748a48195011a1474918924f15be29645678a930a0e04cc56c85f105ca23243fe90fd258e1dd429586530cae061456580c3270505c608981708e6f065439b4b0b9616361a39bc19d276a45d4926873715260b8c1b4808d22be13f452c86f306fa2b646d092370be2199411890230c0e3df42e281e51e4d4e0617182ed14ed4d2628e811b00a94a6e0ca8ab4a4d706d40d882d6a49b4ed48ba819d215606549358acf0a0e1cdc54982e30db249341b28ad9073a210c43e86ff0be24c4a935c73715260b8c926836509ba4524541832f06de20bc41f839ca49b0654552524b85c60bb49d0915e96070db45815175832a067455a516fa5a61a0a871ca83067e29b285ec5f1275d361e2f88682918f0f541e940d58106051406a48ad836a06cc19048738d8a45ba437c2330f091ed693a88c28e6f04ec8af406780ce078234dc0490245198610e82111c3d18be2e4864a85cf144c17386d909c1167e25388ac8abf164c32545018b3e192a19dc33b0e7502462f8855901220f349c0869b0c5d017e02f8028847f08fc0e782d289bb0174330442f8a3a) (ReplayFast.packedGroup 6 0x3cca94cc6e50aee050c9674cf58a8614f427f4b638a122d8a32fcdf71c220844718465d8a6e33d22c0c65d0b02197a148d30705222fb2911c5672239466e0088174a2fb1b9437687b0a2c7184ca1a429d809e0a742344ba785062e9a8a7c3cd075210f289fc04f0391429e08e916294e3466c8be47898f12453a20dc1a90bb2106a533ca671d7a05446ae4a67829a052c6cf4a638ad22642488c91114e9244e24e8c0a922324441b5913e922329bc5369425288a20dc53291d114ce43bc477887d1222244c09b80d90312058c8538a63283a29c428582e51495429e38e832f123511d624a865708e920ce87788f3111223bc41986dd24461364853513fa84a29923c7c1890a9244a2294c3cd0926195c294878e8d671acc89f52598a92117a5b9c11d09a1094e9f6825327e10b7635086d905ba4962539cb7314e51ff637687fc96e7068c5b95271870e490e06c9352a3ab04745cd452d8a5a2f0a7bbc1371c2703640c44b7981c2473a5bbc5070d3a49c25b0d44323c2055a3e6d29924c9179e3e685e6906f20dc4748b78906f2d8441b8a750f2629ba5b3c3a920292d960b0832a96c320dc5ba879516dd2d7e7c28eed04ee3dda5adc68f27a50a7e14f92b295ef082419549fb905e429a26fc56709664b9c35b91390e1a371c1d085c300a2137c27a86e30dbe4dec2d391bf287d098e9578263055e00440e448c18e422304416483796f220dc3c387a70f522ddc370918716be2bdc1c2940b16b63a740d289fa96b71ea45b38b610f4e2ddc35c93bd16b6090416c832f06aa3f925afc19d106d2d662e09242906f384c3c38b73289a2dc4370883723aa2db241bce1316e651345b8871f0f0e4c7c60c8b5f106e2d94a1e8b59065e0b641208a6d02120d547f285e51d7950f64d1943ca89b1e945b7531f95ea065453649f980664c7a41bc83713f229b46e49184a8971b8428d8b030e2551269fe8d82a88f12ac23252438dc23fd4921877ea88b06944e2544380a20f0a7fdc023004e05d47fd460b8b2a182aa20d2a725661d82884c36322112de67098b730f522de2709c79f1c2550fe1c5875ea87b27e441bc19f14d917f602b83f100f220dc2fe424984da09226acc05b1ab203143f48810a3bb18648ee543b88a6237a226c04d089950e62e191fca86f19ec37b83f303ea17f29efd3df040900be0a7802f00f550d633885d908da031c32d883d0fd5502602b80330b6a0faca0487c4a867146488e52f983da175c1f880330b6a4e842bd863b25f10eb601e83ac9d6303cc7584853904a00f425e88529f8f175c7e35431808e234a40cc30f1031214e4298110a85f0a7c932542da1861342a15c7a5012150a611782d4a84f067c54151f7837e152c8fb542581b211baa11d0e109fd5086372851f23562d5c387541f8dda0b5223ac4751815453e34e86d7229d44fe390824c863f05bc2a6411f863a0c7a02ac11f00a92e6e35f913e822f045c8924a9597362a52a0ec51f22fd506e0228156a83304dc8a2815aa40f497c3044b9b83462e6a35dd20724311ab635686bb2221505e09a9104a82b13e420954138a9214dc25583b5017e11822b8c5c50ae1504627f840102bd503e0da81b105994c7e2d7931ea81b05bc395837f064d1dc63db90d11ab216043b852f7a5ee3bcc0f688d0a5ef06dc0f988d09f8f075497b85f69b233f1c1f88d909a9700cc6a5540b86fe461a0c8c38701c21e142a3854b090e13ec0c8524d8d424dca8abc55b0d3a455a02ec73100b947c6372851f23561c3c2e0924ca36345d484d86930a99468e09a8113220907fe314861f03fe082a5c6c36906ca2e32598c26920150f9630a809501720f941004b23896e098241cc137031120c638d869f06860bb412086d91062149c73e91b111b613648d148318db20c0c41891f110712c865918b310d462c82591c69f0d422c8aa04c8570fae01da450c8a10171501e1f892f092fb15d44be540588764bc22afc5890abd4d769ae91dc974f16ec5d3434b826a0d2a1e3c5dd24be0ff41e385170c194286a0290a120b619b482e5405a0be419c33d906ca2d7038c0c451618d3a23648b59160a80740847a281e31f29451609b815f1ec6039c8a2540182da06229ffc01104c54ff60f781e91ddd4df62ed861913294ac67c581e31e753b1638f92b0911b3b14446937ca7f70a24788427384e63fb29fcd3f904da0a0c78953f99e4a09dc7f253f78b4e181c85f86af04a248a29fac30d04c14bb62db821d25d94fce09b8f9c919b218487e88cd09b61dba9f8c6e505a14fbe09d82d0869f158c1a79158a7db440c8ec80430251219e43392a09237090448d90eea7d730649f4c54b037d476e8ed85a6a1f71b9487d447588ea22029f3c139010a42ea872d0e521dd4f968388f4504223f0a9f1c84b119d4f3e2df870ca6b3050c0c548bf917e1dc27fac6e10f053c869ac84d3224a116c28a91fc8c5712d425b85410a8618aa354c5b90d513ae62e183c68f8b10c41f583aa8d5312f41d687c50d511a9e25e83ad0f8a1a9a5eec46d0cee2f7224fc67108da127a5eecbdb0f2e2f7270dc5930c11384e3d08b6e97e74f3c5f948a58c2a080a036c5e100d701b40f0806b09fd0a1e45281c084e31e9c712405d8f360172137c271050e384c144826f1d7109c670d82711e8609e4789427184e20a2c7904e1b9d2e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c4f047f78f461fda4bdc4f1265d25ae3cd8e7c92d3077416a4965826e4b6c94349638e5a4852451c29f28590cf630a8095109a215442b90d111461f841018643067a02e24b0c5bd2476069a4afc04d1076116c94688d286bb0a5418780ff06b9206640c86208d4f3cb40f68eec831709d413c8f72828316e435340a38aee1534278818a804706cc0078023014605024aec6dd258d25566f38ded04da37924a7c5b725dd022e28e808b02b1253606289298fc61f6248fcb1f16521a745934917a76a278c4e081a51481241e2c691c8832319a40c8488b825200a409c889e803b0074419c181032a4d4200ec833126a00740cf8900803b222c8bd8833003a25da266d11d0546133247cc2970532134a419c88b003a20cc0d181a522f623e2481c4eb22f123f61bf816f23f64c92466d1f509fa452a445c8fd12910b0634e879b0dae0b0444548cb8cae1e543ba48338346247a415c08d082d1dbe2a9841f25ba23343b7888109ae15aa37dc6e10f561cf237cc99512711b2e1b593048d9317cc8d043cf8aca329a1d0c6e10e790bd60a1941f047747dc11d818e859f0b049db401d803a20cc16781a305ea330c47c42f5834a0b3e00e8935033e24040ca919d12910b0616782c085cf1e54483401d906632bc41982e705ea0f3c2b383a10d9614648a484cd223a040c34b86c90a16007437c81a31f011be637e86fb0df20bb436b896512fa257a00ec015004e008c00e88c9119643f4415930d0346251448b897d111e01f2364c2e705ea159c1d086cb0a32447434b84cd0206452441983cf26f2333c4b086c905da25f437d896f119620ac44746cb984e0694a1a43cf8b3a16842d285970b1e265436589b485eb0bd41e787a50d971e9c4d343cf8d964ad425682f5178a20cc9bc83a1079e260c4d3899f132615441d490b921061bdc81543cf8d964ad425682e705ea2f14419937912061c7c49486531be60e842f79083079e253c94f83a9110a21f49c7894d12d5253e00a8027004600744c68c0b271e22144b4887d129b1b6417188ea925320cc95a84ad178a4de449483a1002a009c011801d129a17bc84183cf12aa263460588871172361c4a74955a53e483c91243cf879e266a4a6d2b5130225fc60588871172361c4a64903a56a12b449483a10b3a165c33587b1211e421432b89888d971b2c9de899a8d9737cc17382f50d9624d42a889390f4e15a41d083a50bde240c22fc46701da117a481c62d25891b2e173856910664de417b81a3199e1b242ba871f1ff6067c93889008d9316842d2858f0b3a165c4d38995125226cc33587b10cae425217ac833195d0b9e4198caf0b4216942c7859d0b2e24a441987b305ce0bd44ca86c926f21b2c66789af1a1a266a365c5a10b4a163c2ce8597125220cc3d982e705ea26549bc84950d96261c4d085ef181622148dc8b63074240c417989548d9724a441987b305ce0bd424a8bc50b4216942c7859d0b2e265400a8027004600742aa856b110621b4885869d289d0bd64c189b5134e26e44cf84910f4e302c34e931f11050b9e419892907420b9c4c189b5134e26e424887a70e361554970888310da442c73e869712c62dcc0d2890285cf20cc494859d0b4216942cb858f132a0b9c4d58985137a12549708555110621b419d895c85cf16842d2858f0b3a165c4ca883326f20b9c3658cfd0346333c48082f5207d1b2e2d085a50b1e16742cb899510664de425692b5211a068c66742e78b4216942c7859d0b2e2654419937905ce159449a8f8112f612b484642e7932e20cc36588f8825f04bc173452d8e3615b420f852ca2ef3db4731820f1fbd3a661b391569be7248c0d189809ba3084466c4cfd8aca1b2a4bec4b5074614644be4caf9356068c49e4c33a53225ba601ccfd255209b413b8e989317262c6f949bf9fda25cc9fd93f892e73fb413f93f88aaf155c49a85630aba4fc2482c33d1785155e2aa8556906720cc4b98c33120925ce4198c03137e25cc4d349bf86ce26cc6e8890092e720cc60189010aee20cc2ce85a10b4a165c2c78dd118e226544d9896f21de23d442489350666254c4b8c2df073924b616f9176920b2524419c8331209241e1b38772920b067447ec1a3121520ce601943d287e300c49488fd286a1c6c2bb851f026e4b3c419888121fa25cc87794429067155497188331816068c244944490671554971857718e2068c2aa8335074200540138023003a2514496807d124643d434b8b732246245c419892491fb50fc2bb8c0311fa26fc4828c7112e243bc4798889120e155e2ab855127a5241e49492e3130e241c2448cae920f302c0d193d291fb50fc601892907424b9ca26890711fa0d9ca288c0b110243f43b98902a8a324a424a8902a89b24a42bb8c71002a009c011801d289a068c03e544d87424b9c00a802700460074a26944f834601faa26c3630a0615440d189450e3a04ac2448491288b32bc491543f8f2e50fca21c1a3128950fe601943d9ba250d60d188f89ba304dc6e847738e3a195c3b953f187424fc24b9c6d50dca25cc1b3856ea7e326bc973899aa7a70e8400a80270046007403f92e712814ef60d1892ca6a709041b18fe6980706946014997834a24d2494c929132d4c7e43693b0a60f1afc5b94929834624a2957c51909992dce28c8b7299fb4aa467e826b04ea) (ReplayFast.packedGroup 6 0x6fc48b8c2b06c2286c39586cd169615fc02e8195155115fe1b08c2b16961b342a581bf14361cac51b85630a9606fc09d86ed0e4e1c7c39587170a6a2c244b588e510e24634582857f26ca0b42366c54b185606fc50d83430e3e1cac1ac87270a6a0d946299365220615fc3668b21071e407a2bfc5190afd314e6158361219d30ae1b08c5b18561c7c395835914360d0c393825d2212152c6298a3503462bfa62dcc2b0e56316c51b81a3160d316e1b0854b18a703640c64c2b8e560da41b281951515309e02793c096971cac393851f0276433c9b2815a9437286c5a5871f178b068c0ca8b288c5f18bc3274b4b94362d2c38f872b03462eca5a5ca1b03461cac393854b037e097438f8b4b06b22f141208b9e978b152c0df871f173e0d8c1c38ff094371cac38f8b4b06b21c9c5558bc504ba2a6416c8a1a980b20d441f4bc5a7d21c7c89d8a46974f150c2ba813b0a3e46aca25925f28412dce0f98eee96970cbc9d64b2389722c8a5a2d1c32145288e1ba90fa94430b6419a8a1b84823f924f1c37b243d17de2fb89e31a6127ce27784f105a1270684f874b055d25ee4bd8d349327319c69d84bd1a5525ee69d86f719fd22363998d38900b4d044c147f5806e00d462b45f9896613b427183f72746011c20c45f7886622322ddc42d1049049e0af84b480f713c4271815e80c7057c093400780c630140038c730a8a150c27884e300f6499c62d829f0b664acc65e8c2b053205f41948cb902ba053c4e28331139501ee0318cd30b76001c639804f19a6301427684ef09c6430c0e48cc5197217146658711082e1bdc0fa807a8b7732e40318c5b09e2138c0ae8063180a053c0038c730a86150425984ed09de430c66284bd13e607a4652822f04623fe466884871446288432b8a1a80c732e40038c730a8a150c277853109c6018c9338cd3266a48049a1829d0b960a5c6658711197a1d9c66683290dee1ccc5db833114e5018e62d8cb9000e31cc02284b309de138c99a93432186173c6658cc519a61c4425e86f7169607ac0318ca4896b12cc25c8122878716c40f385d70bf10a1e14682868377176c0dd4007800e32e2031c4b5097206c403180290a8a150407580e7015509261f88992837712dc25a85bf247d001e00381bb1949074e8b58916837708b45b940998dee2d3a03dc3f11689017e02493be80831d644e04007839e2dcc003826504f609a402f897b197a0c1465b400783c612cc0dd88070faa001c2de85b70b7616c46628ccd19a6332c41d92e51856301401b805900f201d41f1814f076e316a003c1bb100e1f5403d8cc5007e001c61581d3056a32dc0da824900820262124c1e3037601ec662803f18a60a1c668823516e5074e0dd87ff0f6e2dcc0f1823503a61764668400783c62dcc0dd87ff0f6e1da403d8cc5007e0f0c40287f5072a32f40038cd30bee32dc1248c5b029a05dc085424980860a849df4007997a2e9c62d8bc5196e0ad40038248978b12dc25c8305052609825d3c14d02ee12f408845f7896e12e4182829504c10f0e0dd807b198a00fc40387d50133078c6538c0480f7202443d88070faa078c25984b900f630ac01b8bc50bee32f410c83c3180a01644dc80750132316a1e1c4b709664b9466585d70786331c20283e30bf217ec33f867b0de61bdc66b8ccd19a61d2c9aa44058a8212cc2988c26878732f42a184b30a6210141e1922708a2334c66687670e6629ca2fbc8070faa01ec6158bc5101221ec5b981e309662e9c6578c0525ca10148f08ccb244e11442eb8cd3199a1bdc2fb866d046a3342657c03703c6329e02c92fe974f01ec615803703c62e9c5e2c04700a2301462d805913712e9e663880910f6201c3ea8541096614c45d38ccb0bae2f141f18c27a4420f0a5e2c5f90bf619fc33d86750dee335c6668cd119a61d3c8ee4ba789664b9475c8c0507c6016403c407b901221ec40387d503c612cc0268bc5198e2e9c66592e51d7230141f1803100b2054403d4bc5809a12cca1d845319964d6c1e185d719a60f8c37b85fa974f12cc41d8ccd009a175c33d85f90bee0f8c37b922719a506ee0dd93dd006200dc60280eb185506ee0f181cf096613bc27885a90b7a16dc2dd85b1198a33346698ccb107630ac0dd8219197a1d6432786d1130e4d74228829519a21c1466382d3196e335c15a867715292dce1c78cc081330524091405f84ca09a48ba8cb6800f001c0e84041808212d425c809900bd2d8e62f814f181926e60f280310502053c99e93dc8cb710c44dc41858bb24c040c2865a967311b498088110fd2031a598c2831661278e21d8d269383171c36849bf85e22ce2446c4351a55190e258830518050a4614887970f221e345f544b1911a190c2588e9b05063b4a139c27327f23fb2139c273137d26f62e086ce8c872234258827b04fe3a9218dc7bb0c850ae630b930f0572080218cc31b063126d602d89b493731e641f5885110d2127a4dac09322c526863d887af0e0a1d9a4cfc6e9216d265e07d81228d5300f4354492f8e5624ba418c79b1061264e01993a0800300cc000498d8f46439a4c0c7a51301258601f89608f8b00b499047998b6a1f1239bc7990e6d25ee25c897a931307bc5d349878c32447a4c2c0711a950eb62dc83ac930701146fe43bb8aca0eea361c5690d85260617990bc92ff)) (q (ReplayFast.packedGroup 6 0x1d92358c5670e421ac43b146e98a42179a152c013004a048c15246958ada1fb22d1c01f0022030212bc5a30dd2095c014419b93a628fc0cd8ace84af095c34a415580260094094415382aa4efc0a94cd38092012c6014cd18a32333a21fc499075210fa667c5670d4a1f349114ccd8ace134a665c7cd2239331e07f8174998b004407f90dc96434f5c5908ea699871b9416a4cc1801e4aaa65ec26d18ed32ce7738caf995e0a0c1428ea6995f3b1c1468f34995b147c89e46eb8cca1bac9084c99809e4d942c681ca99031b841a1877e98d3092c0ed82cc988f1c941a984e0983f159428b911c982f14748e94c138a9214dc05f84a701b6118402380f0979710848de4bc98e3e1eac3b2412b86d604aa5c6c72b06552c262f382d296032e34580836316112ee616c9352944f09a41368f728aff15fc59b482b922e13e4274882a94132904a158ad8932f04944cb82a693df03e49e68353025126e627e84e9101703bc0af45f9949e0bcc54b4127824e2c4c2fc47f58cbe085c10e8efe8da7289c0cf8ada8c83026c38a45f985e20b7c50444b58a3e46b221cc29924c906ee336864082b316d401c83aa824f049c58989f6824f0b845898b3c816f011c202404189fe038c21c80b70082430c6124041824e010407180e717f203a400980511846052c0dd8159188616dc1178c2900b226e4618415982b217e20ddc0e301ce2fe40288c23029614c400980e9187e150423283b502b231041f981f313dd0566018822f037630a4623805903ca01d4405930e8083038c0738bf9006203a42a08531080a2f241f18465045e08a4614800700b2079403c87cf0fa2200425a8c23029600ec6248041186a05e410689c4808301046188265052a3ac4617412781ce057a05bc43909fe039c60980b700a2049a05bc0e72186056411780b6840316c40f98d72816f1fd41148007012a10b407386d317fe083c05b87d921a2080411b8c1e8da703a4114800701ce08dc3fa8095085a1b4c5dc8bcb016e305c3ec8cb321a208025e5c20f1796315c0a589d513ae12544e84c1780b21fd404a80b70fba1f643e990d10402326463481e5029601d25e5cbcb02ee2ff463482b918b1304e27f80e3087203a40738bc900a205645edc0d9122d2f6656181a5139d2f2e0bb8c56979312cc9938404978301640f280788403185c1004bb9982e323469982b9195927c610782131901125e2c49336891707b4657443989fe122c21c849690df2f440d18ac4892f039c074822f195a038c2a0853108c2305c0af8cf902a207a44f842b9812a079410782b88873039c07484ff0916305c6938cc1082612cc67a85f7092e10e45dc82370a8211fc6998bc10cae21bc5e44bb98a8212cc1f883a91a5e26640dd847f1a662f6432b886f17c510e621c843b01ce03a460b8bb907e21ea49624bb981b206740d18a38892f125c5dc83a903462ada5dcc1a315a1125e5e383a917bd122e27f8cc101c603a42a0853108c2039c2098cbd1986304c1f98d29177217dc24b848b09322f6c4d281bb08fd2ee607180e90a8214c42308bcb1771330e07480e30a8214c4230843319862ee65e8819d1772036c58b4cc381c603a42a0853108c22f2e24e92e901ba2f2a660c0e301d21504298846101ce104c61f8bf9187a0fac65ecbbb197a2f1c9748bc101b64a6c5874cbd9772126c06d819d16212eee5dd81a3155d32e63558694996f15a42324caf805a4e2a652c5c50c0d31ce2b4846098b70e5481c4c2b8a36104a5e1cfcf1ca2083c7ac4867803a49fc33541cd8b960732363c6c722491e763ce8866974f4a4c0924b8f8e4e1ca4888928496ff12c49b2827296972e3c46c4b219e6a09ac79148678936219c5e14b05960a360a519c00f23cd283e2e185c122390d0e1a18a0f0a962c821a1c34310e321c45418a21833a28ca507c343141e286e4e381a313fd283e1a181a5284d21c60d1819515f51de651981a315f515fe59d8241167d0d0e2bf8a1b06861c7c395835910e21e6c1768779202521c638f872b06b2286c2bf88711696283c393854b037e09745548a21152d283e39587270a9606fc12e8343174e2c845bf8fe5033e283c1208a08974f0d0c2b1871718551de63bc9020969715fc50d83430e2e2d2c2b18ba718571e6c1769384974f21c45a58b27832a068c5934b4b90e2286c1a1871f0e560d645a58779174e1e840ce8a4505da40825a5c8710afe286c38f872b06b22d2c5d3cadb16e701745204b4b8686067452282ed202521c650d83430e3e1cac1ac872710e22dcc6158917174e2d2c12e91091526314e0ce8a34974f4d449a7891714360d0c38f872b06b21c9c3bc8ba704ba314c3d0819d1fee090451a4c5386862a4c1208ff70f3e2b62615c72b146e06745524b7390e21cac2a58b73154a069459089ca96e71cac393854b037e09744388a1b06861c7c1ac8b73034a0e1c88491b713912dce39587270a9606fc12e887114361c7c1ac8a21152521c6615818110e22dca615c72b034606544388b0696e7067c2a5872b03462834590c387236d2c165b98f8c90e3286c1a1871f0e560d64393854b10e206fc12e819f03460e1c88491b7140d23968ad815890e3286c38f872b06b2245c0d18947129221c45a58779174d21c61a187270e56097457f910904821de47fb86cd8f3e2c922bfc54b1856) (ReplayFast.packedGroup 6 0x2bbc16f9013046a37149c18b1516c22d9c587492d86d61b7458d892d11952c260d18c3884a31c9436f82511971288e7528a230666067c0d18a0c9447245c75281bf033e50940d18a0d1456281c1b190ef11ea21244b889f4935f15a4890495388c611941d991ee8aff04ec51144c386ea0b421a7c0e127e50d36872897082ab04dc28f910502aa451219dc1370a3e1b946f9910327da467425c80fb16110a5619d834f037e12ec3d78bf517de0d340d18bc5053626bc5d989ad052a50745cf8323170d0d365f781bf17ea1ebc19d834f034606541a684c31ff50d361a484bb2062059c1b3834d052a15fc4b7896d283a2df22bfc3670e32279447688f522a62124181897112a62544a0e857ea06325dc4ba8b3f283a0d648188b8097df06fc81c81a317dd40e60df8bf50f5e0cec1a78349034606544d989b1165650741ac8b8916a640c617490209fe31504910433b869e06fc2ae8bf5033e068c48b8a29144a28ac506833b284a281a19dc9e511da21b419d918096af170c304478d87024d62351c70f16ae1c4a1a7c1bf034606541a78ff121e6130e09d910322be040c2ae87af17ea2ca45958b0f195a0d24282869709850d363c683490aba1a8c878834c9fe30d3c0ca81a317ea3fc48bd8bc49fe3147c7f88ffb27e6039c9064ffb86922bfc4f2836b125b24b447a4ff1a2f62caa1a7c34f1fdb43cc48b434f8346067c5fa8a07145628a451289e50e3223b4436834f2301130e92a84c29fcb16fc8a04bf5a6162fd43d0878d17d13e1609d87fc9f0315a438f92cb0eca1d8c322938927c506fe0df8b2724e23e022c3c5870f9d3e060df86d29dcf172420a4ed381ce49ea758d0af04bd311637683851889188e1c38e7d24e600743114e7d870e064407084fd031d368637683851135335e66b912a91371e0c44d878499af0dfc27e91e896b30dfc0b7832a8da7068c36948e7834606544a343e1803204d41f048e393ea0b7c50342ab82460aaa447c669003a4442414d131242d12be16f82d9166d0a6e1998349176506fe0d1829b095e223c1a18b85037e1eac47184d6837f04244148baf066626944d3855d17ce06543518b25037e2d3454a82e9051d223e14d84af0a3e269c4d2917f09ad20a66e484d7832a2c92147c241111e0a3c41484d909ae27ea471c8e30d6a147c3708713233a486a471c6e11d391ce60778462853712bc14d81a324e21ce41a19217046a320239cc8e30742147c3708265096a1c3c34b86bd0d5e1ce4199834916b11ce62ae819507422ca45838aff0d9a1ce41b188e7125b21244b88aee853712bc93887ab05360d245e2429b834612bc938851f0dc212ec0ca8947129224b409d8383219e440c8ec82d522be2bbc07d810300e2021c8ad8b0f27da4a0c2f9829b07f61c4458a91411a9603bc07584250b7e335c232492d8f5649c45e281950f0e157457f8da1160e0d8c0ca918515de24b419d4da1832a49c457f87ab178a1b841be92111b422bec08482d90d4608ac1af8321203e2d6c75e4da1a4e21b8490886691636198c32986eb1292251c28f8171221e4c2438891110c062c3c8a78b15019e456c0af8157027245a25accb81096a2eca39cc3a127621ce44ba89770e2e39f2471c57523564c4c638838316b232b2257c917095e068c0cf915d1d6112be0d18917033e289475284af22ba28a2296c0db1b4112be506833302ce1b842ae84af070e064450e852d142a036447f8901031a4a1ca098a13092646044fa85f311c53a968e889168b3f036c2cf451189261442366cea50d993ac6512879f14513a963d487a1165d1b363668b289cfb444490b48b1916238960d18bde916322c40d18be081a7034c03748b1979e065445881a30f4a2e6458f9271248645ec5f1836117564c3419988f5109225c45a448b1a84a068c58f489b8e3e1eca06ac14326b2036406a941311351a060d18b9888e71a0445988b510c221b44588472979f2f3c0cf8a1e91c70cec31c88e29bfb18ec5394af7a17e2bdc2d34c058a8e1524192440186c60cbc12084010739206e0d289d2880330141814295870204dc2bb851f0dca32b48d582d505a2206c2f091f102ba508414a84011a3e13fa6f9c577262631c4a0e41bf870a4a1c0df80870a9647643d98c189bdb01c48ec40cf817a10940b980cf22cd379e1ba82529bcb17142e787109b53121c00e4253827643ec12946e98a8a1ba26c3c6e10f09360605e91a4979f06840d189d295832b040d18bce9a9704ec9a54c17811a305a4bcc9791a963cf410f8e009a97086c10e8e3c92f3395c7b0821920c91b260f38d808a23144403986c88d271a4c48e834912f11a4e19a8333127d0c7e2bb825f04b645d4349831e9a7337a476882171d5534ce6dd8f4503e641aa4dfce4520e2085c7e143d187a226fa4fbcda903da3e124f6c2eb05b227b23fad275084233f21e8c3d105d60ba44fb465f8fea3ebc32f820f1e5d28060d288f6937f0f444df8a009a63168c9524d2f8db23892694c4b325121372378c68d0de1349e04e871498ef33f49914a27944e3fbc79182832021315e62b8c7704f23272305c58d0c15289e5138f3504ee4112686d25d24ca1d8267ec00d002e030267cc4e709d217a267ac725065117f601985fc99af14cc29b80aa88ff0e8c1d2847f0039224e1e68b0e849f093c44947ed8c4e))) (q (q (ReplayFast.packedGroup 6 0x204e20d881285cb1e941728aed12e123961718b5d0df91dbe212922082131574084924c8a53195c34188b310c243f4294448d891a1dba167c55b059d050601e81408d8f1c7436348c18dca352a0ddc5ab03750bd61c282f48cb700cc32d42c185820552451c29d11451a8e2ad86a2912719d485847898a0e1e22431c1ed275520c6473934e902f1cac5ac47fb852e3262100c0310401056621d81588f331b7c65c477380661e6208bc6f3022d098e131825c8d971e54365471b8a3a50421e3c589078d138645684e0859f1e6c16746d38ab62dda1a5c4f706951b362df937c8d8f0dc448d46ad80be218a351c79b276d198e04b8d588adf23043b0452b80e24bda26bc3631061134676781771c7912be6c282a1224506162368184887b04dc853417f870e05fa200c72b06fa0d7c192433380d2063a0aac1a302a9095636385a682ab045c593833302aa045c12a8be0869304dc88088e48667045c3694255935626a411fc137245d07e61d183a51b5105fe5c79150822f05540ca81a3033e045c1a488e30666135c57d834102fe1b9409d91d922be01c45778b0f05d217cc12a8b0702ce07e41bc8b2a83f31e5438e8367073a20fc4218835102a0c0c11f81f886f30d0c7c242558666068c0ca851f02fe04ec8af91d91292239c44f82550dca033c1ba82d503ba1a8c3d786b717de4b9a0bfc1a3032a238c1998afb0682135c57f83791656288c3ca86dd15de25c441f884121fa1fec4f290f90eea232c5e2852b0ca62c6c89c8dc502062c540bf918486f3068c0ca88e306662bec57f82d9173e2ca4366840106f22c1a200c1a3032a0ccc4718b9f16521b8447384d72422198c20081a3032a2bbc5948afb0682135c8c2835f08d218e40dc8f3f0c9e0eec32544018cd22c6c4a486ad0ca6147c08d8b7109a22c541d383b9112610f2199c57706664c4c6389103023604545b04333880204dc2bb88e30966147c0d192db220212bc8e88b67125a0ccc6198a9512da2e2c3ca871d073a3ddc41f816b21fa00a42b787730daa41f45cb43338346100447191d1125a04dc96d91010666269c4d2889e8667068c5b3813722020ccc7bb80d90a9205ac38d43338f2a0ccc1918b368e371e5436e8975167e25dc0148971107e43f446587751752194c9314401826e068c93889b3136248ba1bcc1670e3610021a4cbdf163e26645a48b9924e22f8c19991d11755045e0d1819f122e287ca128917102e068c0cf8a07022e28ac4fa834906670dac3ca8332869347445064117833e068c503891706f22e7c5148117069247441c38359141a0d8c8094117920223fc06c83870c460634006800f0a6e045a57bc375281e2bda634d0bf16ca169a57bc96306ea0bfc63481dd11862bda59dd0271e4e09dc7f34af784960bfc1ba81b115ed238e28f86bf023a47549838157238a2fba2f3c6bf1d710de659d88e284ab04ec3708379274a0b4416a82550dc215d428b84b30cd21ab444790930bcd40e61c1938f281e223a75cd18b1d7140c69848ffb911e48427b1c3d518552d8609b86e507022d8416a41178a2e1afc08b4eb98d7e047498391d51ac60f143864df3a25a223a5f7c3c50e21266e85f91da9333266c4cc833b143d2fb69898c71113d2ed602984149763262c41b4baf8902007259dc2e105e22cea5cfc5170d6e465a5cec4ab24892e268918608970f0e2c3254b71877a1ab460f433386660d32512c0ef246106fe00e928282ab068c0df8155068a2dc20dfc155164e50940d18155037e2fcc0aa8b270da628945ce836b22f62ec487788f5109225c45a74a2582aa06fc0d18bec898704ec37284c294470dac1b68afe895f12bc59d82e916f924b61b583671715216682d8f3b03ce3e2a25dc1a314550cee09b85770a3e3d8c19d816b24b50a5637293ee851f15a49164155851e06fc42c84d7125a205c25d82950f2e269c0aa492d89ae205c14a8797125921660df828f10b2135c511829522f6068c5d78b85284a0c8c54a4a2389ae068c496c9a7134a507226bc1a309ad21661478817833e14160d18a24852b068c5f4428f852a06fc28287870f2a1ea442c88170aba2e240848341125a30e45da8b89026e509406c8ba1031212bc29b854b051e1a5c1aa8762925b45ec61c48178f2a1ea440b4859902e26c44d9941d1871205e0cf8a2a8a0b288c0df892d0a0a068c0ca8b670976216457d8b0716560c8c1b38aff0dca04ec9f6910323b2457c07d807115de2c3c16982e90be6073c1ce81f9102e211242cc4bb026e03640c4816b10b12d9e19983411701216609b851f02aa056c00a81288a0b24b451185050666068c0ca8b87160d1416511892d0a3e0a540df81a3032a468c5b391a30d72064c28f84bb173e1b9409d9313284a31c487592310e22457c081811900e2456c2f58eb9161e14141fd8b150ad202f42128467135e18b442c8b1a973f2e7c5838afd15fe0d345774b9fa346147c09b9243241a44041b09345170e0d344b6896f28392e1e4ba897728392d9e4d889b31ec62caa5b0c1db1b3524b6511892d068a45ec8c24b09827202040af492d944612ec6f38a2322f624b40df81a3032a2bec57f8b2b02121b741b58aef12e220fc42090fd0bfe232c3ba8b1b0ca603746e29383162a4294587492d852a288c1a981bf22f612ec58481a3032a2bfc1b5892d01ba) (ReplayFast.packedGroup 6 0x3d146dd80390876056410e896110ae07943f08f950c6e20be1178e8c8f9b0fa41d547b58bb64592393c3e90e4d1ca605d90c927c11c9e21985af8b5e4bc22fac5ab0876501a213c1e920410f2e04a80930bea3f0a1b2c0931b76015c01680b50fb21f8c06343418b9247f20cac3f307d641aca1c9058815f02bc076906301d6038c5618d1f1a422b6424c848f156a2b2c3df85330a8e152421381950792113420a4195a0e21d941a040af815e0d940ca84a901d22b645658e8d239e2904504818315b6413c1d0823515be195c839419595863914831843520e210cc82c85c9015e2b642478acb240a0652057ce45158602bc1e58611886a10cc838943120b10f2e0779062815f36ec55a8e4515860d9417b8ad90932418c256846b14da0f2c057863b20e2158c326861101d23a3402b90cd27be3f0a2b1d2d10b7e158a377c14b1da91b9e0f890208d3f3a341178f948d0336ec7a28d3303ca16fc8a08f948c6f024c059460783de40822fac2291d19135626a8aad06d62a2a2aec5370a6a0e1c2ae4563a7aa41aa2aed1fb0efd0d961b28aa5284a2a4c1b1904f070e2b7c282c34d14b10d961b2891689b32eb44ec44d7948629142f78a388977083c722440184623e521b2c40107962a945208365209e0e2423d8adb0a3e46bc541902105d2296223dc091148110061e5840108cb486411a9186880329040488ada8797193c15f9070868b08c4a0142bf857e2f9c6fe8bd286832b749ca8ac2857f0afc5b7863716d50c8e2c6859b0c95008e011844282ab41c43b0821d02a90c06090937b26c10bbe7158f25041e3eaa160ce2b1e4a087480d42bf8c7218f45e8429b8a321a943e6943284ab1bbc4b441a3894e10843da8990833f067c516863d142d067e31c863b14310656326861d2465059e07d92a482b73d04720820f1f7d05569338f4482671194078842522b504b6358825d1fed047623d84fe80ab067c0d18054822f1b6417186fe80ab065402a41098696057a02ac29b1292251c0aa811d0f22015457782f3025a04ec0848117163e141c1608b29220e2c1c38e836702b604ca08bc109025a2da402a4109825a055414d8aef05e6047436b87910ed6015408b8afb02122c7c0b385670a3212cc57d813b15de2c943d885f115ea333c0dc8f6719460afa0b3c1550f222ca42b187190d3e25ac470887d05de2c92096c29b15de04745118aff04aa04b40aa829b00aa0c048a48b1f0a0e059a180c15505e60a6c08e8791168a2ca212ac29b15fe04740aa8aef05e61b5c3c8876b00aa045c57d8109163e146412a8b2915ea333c0dc87b11e6909561a081550ac61a7c87a415b8bea457c587411d832a047414d812d868a2bd208ec19500aa04b409d811d05362cac38f87fc825b065414d8055023a04b48a48b1f02aa141c57f8aef02b62c1c1b1816785ca2c920adc29b15de055402a811d025a2cac57f82e31292251c08b837d0dd62c942f8835302e24064303860d0cb217149f382af0232311a096c29b15f62bfc0aa8aef025a2c1c59283630db21e944b882e5107e13644fd412d85362bbc08e8b2b02aa2bfc17186d900aa045c3758b250f4a17c40848b1f0a32159c12a9019114627ac57a411d825a04740ca805502760a6c0aa8117128e2cac59484cb07061bb498d879b160e2bbc16a872705e607740b38b1f123e45845a581030bea056a08ec1950239056e8aa8b0e823b055414d8aff05c61b64594879b165604b402a815b160e0d8c167839d163e210428c811d10da236434b9127162a2414592415b822e4c940aa829b15fe0b8c36c84fd02aa0a6c594879b0ac6015408b91c5214e040c58f891f26e504b6191819502aa045c1a1931b025a0a6c02a894712922bec5948aff0f361b641808109264a2c7c27484fd0dce056c84d840102e6227a191c29b18710c065948b0709ae2bea14dc1a309760154a128155274e0c8c921836122f60d140aa8791053614145c5429b8602490c1b0917b06460d140aa879105364524282924306c245ec09b9101068a05545d5855d07950a6e1a281550f2214144bb829a860304dc88081550dae1e44096830112de25b45be8109113e1a02180d17b06010c8e8bd90ab24860d840aa895712b208fc4748b6d22ae29ca180c155025a04dc88086d70f224674180930d064623bc59b8b8310fa4872180c15512ee25d41808b808d2b0464045462385da14168e1930c8977068c25d805524e20d140aa89b1136650949218ba106c208fc5f1850716a60b945f444c182de278a25dc1a316ea49c402a429b92ea2e2c11f829b17550f2e36c8507073a210442185ff10fa1bfc2f584bb12a22d341e58b408977141c172921d134a2f1c1e5c51d2232023408181190226130484e920a85370554283829b17661a7447243018212227c5d542bfa4be0956507860684471e943cd8be682cf1ca429a897d0a32047412a412d85da0b8c5be4055922e068ca1291d1141a46041a2805506ce055498688f510921e441e5839c80ab50948c0850523a212ec0d1838701b242bc0aa87a5068a23fc1e58a07141a246c36c836302ce495c41f8841108620bc410887d228e284c4638a1d0c4606340c78537282604b402a8a15057e2f3c34a8301016218ec111491b940e28344ff825b177124063d988cd122d239e50183a9140914a624985ef0a51)) (q (ReplayFast.packedGroup 6 0xc660c28f45015e41cc045842d06ca3e5418c8fc3041e391422a845b20c6416415c83e58b7a00fc0f2805907d64e3497e4319811602bc7a2818506ca3e54839842d0c3e08a488f8e8d063239141e58037016a1f7423e940326010c660458569015e08a474690731a3e348422a844f218e418c5859097063211b4827818314790d962df9073085a08bc8a08e8d07c608947e1820f012e391422a845b20c64164236803f0b7a0eac42687e303760ae60758dba8377015c06341859e8a061483586e7149506167a281851f86292ca0180af0b7e41cc045842d045e450474683e30afa207440f88510fbe0e9c722845b20b200fc2de83aa830b0894a018a4a815f41cc0459071037602bc0c28fc3042e0d92100c40d1f290616838842d030a4d0c99a8225218641ac2d485cf1f2a41641149075073e3a3402d840d035219b42ea861325fa3f1c406887f10ea1a6431f4185a0e23d1410e8364815f06ec8399071011610b46dd82b9030a3f0c10b8e4518c241ac2d590c3120a02ba0c2cdbb20e2184c045842d044a3e541f2906b0b5619b40f680af030a391401682291d1a024c10043e5844a3e54045842d18c2391401682291d1a024c05a87dd08fa109c98042b99b763d1415c83e51f29061622980e320c6061474643e5a0e6079483881bb04223f0c10e8e450c26022c1148e8d07ca416422990630ce206121f2d071043a391432d80ed20c50ae683881bb05723d12057cdbb015e416215cc211044a3f0a0ddd07320e2022c21682b920d606ec44e90d107ca3e54525840d83d640821f2c2251f8615f441743a7806e370a1b2c0eb1c890ae683882b90b8a0d9499a8dba86cb3184722808b085a00b41d382251f2a109c52542b9a0e2022c2168f45057236ec0758e45006e0d941d3c3e51f850d967a2808b20e20ae46dd80eb1c8a00dc216822504523a3404980b90fba200ca0192ec85733d143038a4a84034c049cb80b4817710343da40b3805a024c9dd8701016902be9ea89f912661a7a045c0bb011623fc05d808b01d639141e58f450166418c100906b015e083c7e1872720b2172486640af8166418c0578a6b093629ba100c0b320c608041f18f450176022c0758e45079616fc1e290cd20b23f0c10785bd08662282100c08b01d63914057861106c902ce077808b817636ec0598c111c8a022c83185cd074e208a045c0bb0166304472285cb1b76193c24b864d0c360654835820107c60ae493c848b1f2a0724006804f011607842b1d425122d0ae6909914d0d49080605980bb0b96193c24b819520d6193430e8c111c8a48146dd8d1f1a420fb425693d501d2122c2438f9509ce13e403592a7259a46bc55c41958e6245944ad8ca50392430c1f182650de61ae4027905920ea1aa476a40b39b7602ec7a280b320c6065472283cb0ac641ac15c83e3040241642de88c68ac736ec0599063032a391405d83cb1e8a1c9c31b90590b9216da15cc5bf228243347ca8fc30572446c83941958166418c6dd8f45006202ec0718e8d00ae06541f1856320d634cc20a8079009a17243e780c1240a21e404e907311263f0a2b1ce8d20c602ec057911b20e6101c2368abf09362b320cac0b320c636ec0578195155e126c55b40b39b763d1401880bb01da391405983e3040241642de88d9041e16dc7e185c70b7e08a483a8d331d1a4eec3e8880113124082059c0bb01da39141e58dbb1e8a00c434080e91d1a015c059906b0c6e083c3278fc3219a158c529463780622382059c0bb01d23a34256846b01da39141e585bf219a3f0c10780c7125202ca2e6c3ed20b210cc1f58aae82ab067452140bba0e21734722815520c610d405d8637011a2f6205dd0710b9a39140aa9063086a02ec835867b158902ee6dd863701760f8c0aa90630b9a391483886ef1047430c82c46ef8b8a00b42da88c70ee6001442b81c90fae013c37780768c6f41c42e68e4502aa418c21a80af06cb2abc24e8ac482ab03bc6dd815506ca241483543658b9a39140748e8d012641c41b283e3080641642fac5b528090d960748e8d11461734722907107da12b482c846b08760d920aac5cd1c8a03a47468093114636ec0169071123641ac2fa905907da1744909805307c64eec3e887db0c6e02d431e863b03962b8c0aa882292371734722907114aa10ec82c840307d924160fa9020914717347228dbb005a41c47a2821d01d23a3431b87dd1006181c97640bb8b9a391483883e30176228c82c45cda0e203b407180eb20c63a346dd85cd18c241ac1f990c320b210542188aae8b9b36ec7a285cd04223f0c04e822b018241cc026865b20b11ca63e980768d3f19b498145cd9e8a36ec39490590c0e36ec018894f100e20243ea887b0d3e170c2e6906b20ea50dc810469f9b7647f41f1807900ae016434f47299e8a36ec1f584310c0e2582100ce451b7617241f182010b6f3d1410790cd1f85080672283cb1e8a00b405987dd0fa60804746822f17823e52100cf451c8a181c9dd40bb9e8a08746dd802d0176418c201906b0402201c3ef863701d23a3205dcf45043a16dc6dd802d086a1ca405d90730fba200c1a28d7291ff172c99a48e981261c9a450c03911420eaa1d3c3cb074e0f8c8318415118e256c2dc864f269a1ae483a48e1a632080246cc3cb01661f74401860725dd231e21992f09147) (q (ReplayFast.packedGroup 6 0x1e7c3d48adc884f109c5fa82b90f722ec4113822b0cf1109e3dc8879084e15a43b28547196e03bc4064427901a109c077887510dd228e07785ae91431d8435c94408f7300bc450822b01da03ac11388790d021ee42d9876117ea3fd412448a1914200be02a802e900f015452d47b9900e22743dc48a181d603b441b8879114231842d987ff0ec21c3412448a1900e1b9c44ec5791047015456c46799fea19e412447df90461f7a43cc899057211941d5c05507550ae643c82b8913301541e548978a96063244acbf31d8a2136426824890ff3e2c80b81eb20b521e63cf87a916a119e633c866e90ab1784652419f829e067a339cbd717a21e2c5ea457d9b1e36d410b8d48884f15f440680ef078a109c42a466f8ce619ba401cb6319e119be832866f20cd19e63409369100500fe2d083a5111e00fa339c6730cf241b243ac8550cfa3cfc7c7886383c6406a42ad2b1202d201e3dc867d100d213e7d5901b04223c923dcc7b91b6121363d487a5105f1e7c5f548238f3e1ea44d6481f85064182406c80d28923dea406c80d03ca4ff4792480d9ade078c6cf4803900619bc403cf3f1f1e07946da48039f223d040f28db68fff1ffc82e867920b51ffe33e867f20c91f7e4db87a113491a06340905f0cde4172340c6770cfa41b22bec57d0d0240640f18f3c8f9b3c940f28f7a8f733cec0f28f8a8f373d041088fbe8efb41947dd82171c7918fe3b8905307e636ba213c42720aa109c31f477187d20fac6d945bd8b7a4192394d05b1e7607cc6d847139ade36d41088d8e8e031bbc789826b1d351bbe13482811d651a06340857c8dcf103482e469f8d3e3cf46b781f51e491a7e34f81ef03e236ca34fd01903e6367a34ccfb51e6e0844825468183d6079c7924453884e41742298e3e8c7f10cc71f4637a0aa38e410b8fb68c2313a4a0a45af8b5e2c12303ce891bba087473845cd843a38da2decf3d04223eea2d7c5af03ce07b46b745b79ce2084473d45af9e7a36cc0f28f8c8b57414c6d781ed1f1115f67c68eef03e23dea229c43320a910d682e8f3b043a38ea213d393086a10c471c440d9f72084479d4401834a276a1e5ca590f2e29821e1c3c30f4e1e5c57443c395b61e4456f43ab94ba1e9c52c43a795c61e8456c408f802e003c047422384461e9c3cd8adc8633265418c40bb817635ea1b2c57728450d163cb87a115ca4864571431993761e5c4d342b9969a1e845aa424983ae2f943d08bf084472b6c3d08ae684031a942b487610eca4dfc8fc41d78f4e088a0d3c4ef0a861df205dc1a7029e02ea0d3ced11bd210ec765419595ca2b643c58ae2830b3b145f940bb9a9236d421d8dae816743a4899871309ce17a2057c4e70e15022e68e8d0f097a317a01fc3a31b5100dea1c9054805f00fc0178619006e23fc2e58dbb0c9602bc835808b03da1002045c03f005e00dc2e586190c9602bc83588ff1b76022c2168c111c8a0f2c01682311f2a0164059845120c60fcc05a870100f102ce045842d007e00bc01b88ff0b96186432580af20d630440c240af8bb6065201bc03f068a3d14017803f011610b40578dbb01663f0c0758e45006e083c1d387dd100635cc0d385b120b241ac2049116815f3d14017808b085a00c40578f950176418c0598fc303ae391410783a70fba1f4c653902083af0164018842d08b641642de83eb25d60eaa05dcf45005e022c216845108aa416472285bd01663f0c10783a724da4bba059c22b007d00be01f80b320d602ec045803f20e202cc835802f1c8a08c47ca85d704623e5411b8e8d04563f0c30a8217117d00be01780bb84620802017c2b901763d1421682311f2a075c831802f2041075e216845304924162017c0590bae218c1f98895112e22643db884f0faa075c4fc802f056a416476a8ff7052e1a9205dc2311f2a079c1188f950bae08ac7e182110c2a22fc11b8e8c816700fc04585db015e3e54059831906ca459421380ba86cb0c641a2803e8633022c01f80af1f2a02cc72285db20e20c647a2916504563f0c1b280bb9b7602ec204846286cb022c2168059005a0d943ee80b9812a085c05c436587c61f4c9dc4319811600fc0578f9501663914838842d043a4bb440387df074e08ac7e140b3a0e231841a28c611e8a08ac7e182110bb608dc74687710ffe253c0d38dbb20b210245ab40af846200fe059906b015e00fc47f808b085a304486181859c8a41649ea83cb0b5d02ce057803f11fe36ec2e59073011610b46308e450392430c1e5802d009e416476a80b31f86185c0c28f9500b20c644068427261d0c660d5839f0566213c3dc8205104a03cc17b90750f823fda0c2c03f015e172c0e4804f1daa23fc6dd8c611c8a00b41e5808b085a08bc8a08e8d07c6015c81080b5029e1ca43ee40b3807e02bc2e581c9001e3184722895b11fe36ec045842d0452089492384431d1a3e542b4918f0c1a0f8c81081e9016500fe057907301163d140c2831920d60d947ca840d1d1a08a47e1820f1c8a115422d803f20c6416442a867507d222641e1440d9e8a0c6483583651f2a079c0579073011610b4980880d0fb6213c01f8e45079600dc05a403f8b6210b422a845b20c6416401f87cc86cb41cc18c906b1e8a16c40c280af011610b41128fc3041e391422a845b20c6416401f83e90756213443c8893105d) (ReplayFast.packedGroup 6 0x1e6e480835a8f07036c2cf84fb031d11ce24a84728f0318cc32f45f98bf20b7c1718a5c8efb45cc75842eb85d6271c16c89c885d70b841758a768ee30154573476f80aa2b8a3b6c055148d1ca62f989c28d0318e431e8b168cff17bc546467d80aa28fa33cc055147119be2a4832a8a23360423142b98be6216c28841f983f20ae2332c58b251518fe0488a428c6f01549c0429385260b422ddc65713a1158602a836d06d628d22aec9e506d60b848e1452985c60eaa283d2311469109e1be8b8c878f01541d58a9d0a522a821d5c367273d0e5e02a89d31d32272a1a2cd451a9e08446a34319843a38b217cc55b0d3a141c46e42cb9ce6377c10e8e8e83f307e4108820f1cbd0ae67ed8e1d043a3c2a0fccf69042e3812017c037005d075e2e5913e832b445c30c808f89560f2201bc08f045e00da05dc63f068900de0ca80ed01d600dc608808f046221e405d87290eda075a05dc037032a023c118822d09462fd45f9839701da02bc07581b10bc242b405d8c76832b07e40478195045a128a0cac08f006e2fcc5fa82f9045a089441b81950e1a1ae40e382ca832b20dc112822d05f2178430482cb0a3623fca2081c9218646bc0ca41f98462023a0d3ce7b041e39c20c2c1f91a91023e0c282b9006e0c640478c11084d023e18c8185057221340d3808f006e186433486650aba08d429a8547078e228c3174319830a00dc4c3808e830b00dc18c8c110b7606141d5842781d616ba18cc037011e069c38f83190c32158421345bb88ca069a2d5c05512610e9e33c83a68b030154570457980aa1e943d48ada8943015456d44059f6e3aac25e8fc0878f18640d785cb10cd0e4e3cb8ae4868b416c6d883f120a107e66c7820f1add069e0fc8bf3011e00dc5fa81a7113216bc0758319906e08ac11a82cb8726079a0fcc037011e18642df85db222e19ac252920481674bd448b40af87460e945d7408f815e023c11384a2811f2fd40578037045207e4047861f036602cc5f941d78942208a059c2f901661c32047c0af006e023c2df861f0792256c92381c90ad2003c221918f17e5011e20480470c12101496483c6811f2fcc01b80af0b7e0b2c2ef86e30c022fd430f864d0ad2075c0d9822901de2c2c0758227011e021c25a834502a60c6489c8ff0868b346c6898bdd18a90c6628f80870bbe1b8c30085970ad2054c92f9139026a1dbc8ad408f806e023c2218ed3122d0b2e5fa861f036619341cb83192159075e4068898834f46a495340af8596075c01b81a717ea00dc0eb82cb0af216ac0d38397106e23fc2e581af03924a9c44c80150d7247040578581104621d405883448b5746a49404579806e075c165839711fe172c4ad81c90d72013c2bc458180aa1e543d48ade8af329c48c58d63122e036411e837b0702098a0d3c5cb0aea069c90c92170a6a152c5c3447f9bd238e425e8e4285970b2c074847f006e075c2e581af17e608cc3c042cb83ae00dc47f8bf3109a233c27484f90ac230448618879059619149e884170b5612b43dc886f10fe19dc3b884331779128e7fa867c894319fc33b9066815f191432390ad226602bc2f4440d800e27c461a43978d5615ba17cc5c7279d092679e8e3d041e3eea0f3cf371f6a083c71b41d783ce08cc17c8bf503ae3fd412487a9105d0be643c81e701c603a4073883702b631342d78677072d079e43c82f90b5e079c07788590cee227217cc1f9006e16fc02a840d0f3e1e943d4879509421f7c5fa864b05f22faa250c2cb15bd103601b85bf072e1f7c5fa864b05f209221cbc2cb17e6208c02a834485f3164c41442cb88ca3b120f3cf9120ce079c7a042b3843a391201bc037005d065600693c4817750940ca40378176089401b4195a3b2245a01bc0bb046210347de906d0c2e12843378837006e02ec5d890c30c6e419471f8095045a4aec1cb88ab11522144159820505ee0be416587c10ff61e0c3b0906f1a7216ec0ca44a1806e2ec405d82310941114e0fa901a881b02ec118803701762ec425088370efa114c2068878894306c42f0822f0b8a32940fc882911422fd2229c03709422ec441b90c3123e03bc2318452894300dc5d885c5266a247c41b440d83ea246a01bc40d1f7a03ac07180ed1b6a3a2482e85790b02015c04b905d20da1a0423680c70fd621ac41e84a30942224c1f183eb085a00dc832440d817608c4206467d95e62132206c40d0cde19f405d476d8af21ca233ec0ed104608b42bc8393208d103620688368b0308c405d440d98c202ec076840d0cfa08c40758713100e318405d822f0b6e03b4206867d0f3611b44968f01012e06ec3f5883d0b021db41168698925b31840f7884e92533ee49608e3a9237246c715491f9a92085c6c7491b842e3eaa482c04524c923864da8e8091b314dc92c40bb817600ba463c059277121be7c8901d03d236da339c1e9203506560ca80b10ce51ee67058e2b03d235222aec6e1242e109e11a877e840314d48fc40bb8176080402a8678840302ec02a83a68177109c3dc87610b9e499c2ae86b904021a940e58045017621ba44ac189122d02ee0ab8055112a1ea405d89d490df21bc0ab80bb117f01544eb48958f522b0a43acbd70f2e2f422aec761084e1ee45f988950e3e1d942b385692426114c07792670aba1ffe0ab891688a71ffc229886e8cf3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e541a98aa506ce0cb40cc816b1482024456d81db04e314141ad41db80ba01fc2d5851f16120dcc8d18d81229215a409d8cab0dca48c48af8753249648e48ad416b8332017403f882300aa1e542b48a6d0b560dcc1a98f77283a4674a1285450a962b6c9d3816b078d066602e807f104601541a98aa514da27540cc8a4103b6509454941db8f2a0d9c87782e1273905ae21084a724ea26440b6816b182600a2095c05d22ba0e1c2ba86ed0f1a050c622812b0dd1057e281850d13a504ae02e871f271e19a400e86ed0efe1d3c359927302863114095926b20fe076c6cd83bf199904ae0a18381052501fe02e807f122e45240ce867d0aa2140c02a8353146e290c3d4812b1472450c4408885110e43f443e88b902be291426b8169261a045c32982a10f9628d20afc07f00ba067402a8a43122e452433e85510f52140c0958a392286220487e8353146e147c35c89a305420d9c38e90ef07f237b451a412b80ba01545218353146e0cb48af813b146a0d8c0958a4505ca28ba095c05500ba0d4c51b8363065a268c150834d145d01fe200927108020e4c03f812b233a057a095c07f00ba10048a4805506a62444a1283ab02562a6c5728ad704e22ba21d5c055154e2a8c5458271155104ae02e83932292015438e812b0aa22a442948ad2825701741a9805509aa0e4c196812b152a160417184588257142402a849d258e04ac36b8a9682bf015402e835315722a745348abd075650942fc407f880204dc02e914900aa0d4c196851f234644140af811900fe023426d407f826e147c0af839300aa50948808b09095e135403e807f05be154422c44db9242248ca0e439380aa1ea41c9445980aa0e7441f884721fa22248a18aa721de2b92200c1a500aa01741a9832d1396275ca1289c906c610044ee915d13b2142c17289c2880301740d2805506a6272ca1289c906c61ea4196834d13850fe624e9143258e221436a84db23720fe2138c2e30db215442f7849d04e10dce02a893486b7015454942a180aa2922126c19d1461088e22c844c82e306944e540699c420874787405d82e21f7c034817100ba015456f405d82e2208c111817105f2093402a805d15b509360b8824d0c72088c03487af17ea0a8417c85e700aa1c64196835b159e156c39d88db21fa0dcc2bf8a9285f3015452042a1922e088e111813722f20d6a126c05514d9088e0b88069065a2fd402a89d504462a942ae90f3152505c61268171105109360348171049a0154575424d82e21dbc12682a102e201548bd8aaa854301a45fa817100aa09341508771261a23cc444843d233a2b544898aba8543147c49f894122fd093620081718ac60be40b8878b049a0a842c08091284a0e5e02a8a4285f3093417c8563054301a488182a10f5e32b217cc1710f16093419683970f3a04ec02a819d16d21fdc35e838f05f2509433e47f7955243cc522479d80aa069448b90f313950e5e0b8824d065a01540ce8367072e04ec5b486bd284a291235ec55500aa1c6436b9157258e457c5594397865a1c641b381a500aa0bdc2aa89d90dae142c963879d072d158e2b1824c874f0154572424d80d22fd41118171049a2a5438c90f911ea21241b5832d034a015449b893913ae1af42c0819d283a290a126c055049a0e9c54591d118a50e9e38c80550aaa0cb40d290f906d623b447a83a710da21248d989710c72271428f91a3095e4832126c055049a15841d38a97012228d21d3c71900aa0cb487c88f5109225c40ce8a2e849b093402a8555074e2a5c53286390fee467454643a78e3201542aa832d0dba43e41b592c711ea21241d386bd85c60e72126c71900aa09340d289c8849b015419681a521f20dac4ec88f505c6471a0b8c05500d22b940348055049a06944ee817100aa25144a1941c849b01540348a750c721554574824d0fee2af48ce84cb834a2772257c13722024b621d3d19d15710e5e02a832d13b227345ec84af072d093602a8171833a2922034c0690fbe0e9c126805500d2088c536817110462a944ea8a410c72132c28f8a9306d2015449886e106fa484435786bd0e2229644c382df20490e9e0a48917049b0154034822323a22a920b8c06900aa05c456d4069906e01a44178055074e0d6c3fd86e100aa06744718a31148619f490886530cd2093424a8a3c906f01a448b447380aa06944eb4069905e11cc370806888e720bc02a835b074e11cc200c055080111ce370912b0ca60dfc02a832d0aaa069493d89c513ae030c06d863908e62742417c17100aa20bc93886d2905f01540b887eb834a2762357c6e11ff61abc81840698a3e04dc2ba8387220a46dc0c782a10a8a152c38884ff0f0a1c6c034479f8a36229c0cbc383281e180c58181972071093660592d313c1088e17b835a832f1abc12641718de61e7c0b887df0de61e7c0b8876d0122065c111479f8de60e1c06c818d031e152c27e938682e31e7c0b8805514611e7e0ce805516e505c60b8877102e21e7c3f5835b1b9220a23cfc1710fd61e7c3d38091034a279a414c0550ff7067452347eb82e21f7e02a8adc82e31e7c0b887c180aa1e6e56d86d3833a29120b8c79b0f820154426805d0f360d6c2658a3505c62424485832d264a05c427e8a3b0c7a1b4c8538a3e8f8337241ad479f91fa0d6a0b8c171264a033c27484fd234d) (ReplayFast.packedGroup 6 0x860b186c6803716ac00d8055123a280402a819d22f6242200dc30300aa24fc41882f7060601540128013004206d400d8885067206c41ac807d070e033219cc5a5110a0bdc18181b50f5e167c1ac83388b3f16ac0d2805511ee20c42d588850bfe015401280130042006c4a1807d0e6a167a2ffc05506c60d9c4a181b112310c0e18188308b3f4c4c49d430380aa06cc0da8303123a05bc392837b06550c0e44285ff060616942cf8055140216aa2cfc59f065e015449d931312321b1c0b18f768bff0c0c02a894306ce1682181c055126e1c042ff85670c4616942d5888510620cbc176850b00aa06c448c83630482069447b81370a320e7442183030e3212544908571124d17fe02a81b3036a1bfc2d586230a1616942ff859d133a06744a581b1152a0d8c42345ff910a0cbc02a883103621e942ff892a8f4b015401280130042006c1b1807c8bff1a840d882ed0b56142c2d281a5073a23949d7884111f617bc2ff813712ce4ea457c46238c461e4602a893a8e0301540d981b50dff247440b88308c471eac5cf88850b4a06bc0128013036a04a459045a58b561ea444542d783da35a20d8c6ed036206d41c2814305ad16863c8832f0c45167e02a89428317062c9568ea688b31164380459d80aa2a122abc5570f4e1e945c2455780aa2a1402a8a8300aa142c2ab858f149a0bcc2f892710ff61b5c37f88c921fa4c348e88a788b1f01542b1c1a5138d155e3bc942b01221e9c5c243a58a6a49f206bc3dd01ae4cfa1d1c05514410dce00d8081002e055a1b8d2bd20d50d36198834c815f0864783401980aa2a0a00bc015002e0062013c505095e4ffc0e4401d94ee29e453d871d06e2167200ac0551066009c00e83a31216167c49283730aa6005449e850b003a0e941d1859f01b644a424389391032248c3298562804f0dcc02a80150f4e24f200ac3730aae168402a858f002a009c2d288dd037e02ba46ec939003a0e941d184a901d2248c24386530afe243a46dc509253923461f48dc087330e6401b46638306198a456c98b0499211e19786a111c920d612582a706ea2bdc9af8de48a4f0dd412a90f68a4b3c9c1449026849b015453681a504990c0e41f8847106a22242b585270a4a0c0a126c24d14ea27140ce9271146109363b58911049922ae36c88ea9153208c31d88a091474f944518f6d042a3c3a451c20d04363f7a450c0551585227602a8abe91330154554488b80aa24da442c055122921fe02a890c90f319d43388f611f3607946e74875950a0cbc5534873817a109465b452b8a56234486b8d7490df354470481f31cb921ae6168c7490b74c5c6514859842a39aa41ec83d1bb2087c73a483d843608646f048378d4a332a417c2191cb920a631c91fe87770eec5c44819a2864a7c55746f98aca50ca2ceca7712ba2a120dfc0dd037d165e384920688b3263c22c827d04ce3a5a2c7c58f0b2e16942ce86f88ff7015454447df80aa27223e6cf871b1a07bc77d473793ee40f22f2c2730bca12c239ac7350e6d1e7615780fb054d1e663e68d9e8f27078c6bf478f9ece40fc0f78dd28673090419c8ff68f1700dc8354771920e26f239dc84b23e51cbe2c6825e849f0abc39782a8807f0174456872b007e093c270403f803a037401f472f852e50b238cc49d07e9041674e870d249244ca07ac10501e900fe2c7803e8ddf04643778156849f017412746ef808a010c15746e98cae43fa36ac4ab0c191b0e07581568d7b0d643d9802e8d5b1dec3c143fd89661adc97383fd0e2117e60da81af054d179e014909d01a515fe8a1849d0be645ba2b8c0db0f1d0b8609b91010aee0b8463882928ac74b4c0b4455d8c1a14742b84019801a006419e455b82f205ec6f7452989523d8a289c537226905a63d1816885cb1e54172450d80ba2062282c05d258511c602e84708a07017498e44db80aa438a0dec05d037912be02e8a7088f7017435644758f2611d2175c05505d5116613d86ee8803146c5ce42a580ba0a920edc38503b50fee8a48cd087f3017443943e180ba44321e3c05d27e90f0e02e914c838701740e142ad80ba0ab2154c05d05510abe02e82ae854f0174153435f80ba0d7a1aac05d06a90d6602e83588683116c1a043bf8e421e6202fc05d00bd0eae02e920086a701740e2433d9116048219dd1b512a5007e00f8cc485eb017436142e586ce0d32170c13b17d90a4e989833a84e312e41f040d5870203520a9c04302a5095e3978b64847701744e041998dc64662095c217067903862d08256819b0cbc884407f80aa17e2038c0e1003a033201bc787006d017602a805d00fe04ac03889a315b6208c2bc847b00e249c4095c05500fe2754995805500ba01fc4ea8353154a0cb4411812b15b6144c0cc82f500e1076e0a1823a825701748ae807180fe208c02a807f00ba0cb41a98aa515be1e541b381db1482245c0488adb04e2147c02e86b900aa01fc8a48acf02562b0c09d91d92206229c8af8071020617ac1fd8ab483b7015403f805d065a0d4c5528adf0f2a0d9ca12827082d72b6c1e18090825705ac02e807f1046015409589a324e22b6c2bc847a8257245c02a805d00fe27540b5882306a62a94196915d15b6144c095819986b60d8c1728a58825705ac1c3916d00fe16ac1b980d5025505ae03f805515be017403f882300aa)) (q (ReplayFast.packedGroup 6 0x8487985a1154d008602a8823033a290c2ce83a70f2e008246fc8230b3a0e9c3cb8055034a06744eb8a4305c200860108a9483bb077446f49479c4a2b424a2c331154d250e01b90209283038c93d493f904606744964937979a097c2c685950dbe1824442492d80aa24b45729271148524b63b58055126e290c3d888758a3e24b2010c05522f63ddc5538875004122c6a008028906f22c45688ad30bde2aca266c4cd106d0a9e12582a6927b36ec6cb82131aa11fb622187ec9277406c37b90648adf430c95381c50add24e605f89088f4b1e9477e8f0d04da3bfa49ac20f108d24ce0f4930e906b00dc83841c1a6760702312c6250b4d005600a88348a4f0054293473b802a1cea2f3c0150bcd041600a8104832f00540cb479f802a1e7a0d1c01503450d9600a8364826700540994931802a266a0bfc01502fd24be00a8c68869300541a4423f802a08fa496c01528310a4e00a8292925700547c040d5802a0352493c0151b01249600a91329247005462344c1802a130248fc01512c9247600a899e867b005419e428f802a0a3a068c01501a1246e00a939a923300548704915802a50721a5c0150695244e00a892e89c300542704911802a4512487c01527ed243600a93da9217005492942f5802a0bd20efc01503bd230e00a88c29213005494346bb802a1aea44fc015113d240600a91be91bf0054887484d802a456a425c0151095207e00a917e9033005485645a7802a169a014c015005101a68bb8f97042201a225dc4bb1f86388410c8f0e8b2301544e745018b2214023c7c21f1e5e3bdc0f48d7883c7086c3c78da703c636223c7c1ef03ca3e0a3a4cde5227d1cf639e821b1a9e07bc718473d9a8a37c40f48df68d031a047b0820d1fa51a0610d82151e0d10d634084348e73422c7cc81eb20691a06340821b043e37fa39bc78f0e6e07c40f98daa8e6f464c79a4109802a03ac05f81088e5b03ac39c456f84024cca292d2cd15c217cc55c4511802a1442263c121024a01449114289898e0d5414444c7851215bc3a984fd09d61c3c29284c705121d4c3a484f709e209945138cb31e6a03ec12d830f061a426c7d9882d049a436c40c456f86be0a22292c28906be0a2427e84eb0ea61c3c03f44c78e7a2fca148c7530f5d0a2613282730962426c032805105220a2409b812509d6488c88e856526ad0c5627d84eb23950a2614884b104ca09cc84d859b0b1a1934032831500a2010c2ca85e509fa13dc27884eb00d6131c3d8869100aa0df414444c789fa13ec27587110c1212ac615428991ee0a242928a2f06d2293a18ac29109620994139909b0ade0c8a148c2650bca09cc2588065009222b418e8315001a0a4493492a311590a4626384b100ca012427e8291109a1ebc159824c852312c403282650bca09cc02488ad063a13dc14891b10e6e348c02880430ad20934396879980aa23da396c5590f3235ec02a8a548a4b149480944c784ca17942588065009222b4139909b0e5a13f418a84c70f090a4612682650bca14cc85984b100ca09cc02488ad062a13f426392370f5e13f4275870f05211cde11288ac80cb0994258827301f6019409045598436087c6fb44c7845622b2144c28919910c06180881f1e750c0613d827f1eb904e617489ec80cb12c41328273213603ec032813909d604a491186f926ad0afe02a8a3a82730054032873704ca006c2f284b104e6426c396830101f604e401484c70aca13ac9118d23026e0afc0ce8558909b1e1c74e884c8ab315641264737802a099400d84b104e603ec09c8cc100511ac61f1860885230a441594065802a099400d84b104e603ec09c80290bca426c396830100ca35f4263c01509ee13c42a6834b015222b2032c0150962099400d827301f604e401485e521361cb418084f709e2203c60d84c70a9a02a41939357026e09942f2837d00c90a263cc873705123bb40f68d6c8603005400d8317118604e4180406584ca006c2f284b104e603ec84d872d0ace13ac911805100ca237c3d886b080cb005427b84f100ca230c578802891bf0054258826504e6426c27584fd0e22018491180510bca159c859872d09ee13c400d9295069604e4461880f11be03c2292c52504fe09ec7a648fda15e45cc5e648fb834a270a464c8c91a1123de17482d9149d23ae0ce867c91cb238c63d8d0304ee336a471c8e3197a3272471c269050633a246ecd09194609a467748c999460a0c6a148858a3e1c42423c8471c6609dc711484784d20a0c71348419fc63abc25e8fca90673dcc1078e669033083c71a48179cba3d9c1078fd889a715941e7929709a51f366e38e9d024913d627284f50e1d1e963d28fb104d23e9a3d2c28304ee3e8a3c9c05515691cd63e6873503d21e4a39acdab03ca3cd238ccf0b0432387225dc719041a12ea38ccf4504263822159c2b31e8a382410f8f6c85671c6415990708e33086c10c8e628d033d6410c8e508ab31a042ac470187e2122a331c6630e023fac13c90408e03198c142826b2015198e7718eb704da3b0a2ebc5d70cc51bfe54a863b0c722e52363c283051a3b0a2ffc5ff1d29188e2d28f0c8bff3a8c10b8de28b4b3dac10b8e068b3f3234647854c8ab32cbc31d8b1886733c647ae826d1e55073602e81cd28364972181cfb32086085c71a40cd8086156203ec20f1e69) (ReplayFast.packedGroup 6 0x196c19c8d6b045613d440588071e3e19c478e480b83d20894775465b849a03b432d844912e60d5418387cd871e3c5232dc4f51c1d011e2e18046889309341c8c28304d225cc601839101c639fc471826506be0d5439284f5166208443e68fa70eaa0c44693822b089a03ac2a68449201e400c6ce865b20091f363af91890f2f159c698439184d20a0c4b986cd126a08747d3900b1036089c3a98ffd0722289a3bcc779050609a46754779993e09b463c46cd908e1e5a27acc0304e6239440d8753144e20fc2df875d049a099400d8355108a2fcc01084f50f9a0efc8c586cd09d21774492828f0c3e0e2c23d87a501f224d426387790cee202c19c48458b7e09cc3a982650036244a41fc27310361d4c513870d0af1206e1af82728ffb341413b8c7c82bb499c482815c8ff72f345ad94168f4f0e845fa47979bea09b470347799e3e09b47b743e987e20fa46d14775944e0062394cc030031062e00c87590ea6062a391cf0f1d5e0a347f145798af2208c3d385808d771aec74f8f5d050a3caa35dc6bb1db60a0c76046bb85020a3481b418b83163c8c35d90108df73d7c848828d1db91aee1468eba8d47150c8ba832a8d0705ac51e458f909648422b7c49b092a22722b1c05512c1155e0b5855710462c442488b1c8aaf158c2ab8493161d158e24e84951619155e0b58b1a898316043c3809112590db677c8e9304f23baa1a4cc3b1ad50b9e1738f07043a3862173c211042e38020b5c16b05ee0d520b5c055033a0db456d82e7069205ac6aa8787012105ae02a819d02d60db69da82e702760d241b6872b0ff90db602a819d06920b9c9da8adf06da015400c8a5905d2130428f83752052093400c805d06be06e43a78f2712b6229a260c7871aaa1a0a173c2e7033a0d6a1a4c19d0add045608a802885cf09340ce82e6865b1aec8cb42e780aa0b9c56d88230af20242173c35f05ce01541aa86fb15bd0b9e36e876b00320b641b48055065a00841a4839d107e211487e88b911961dd456586531b8a03749c188a111522ad424c8a59052717cc342401980ba0a4c00c42e580ba0a7c4ad870c85270a4c351872306b10b86173865711e221946e542938d4606042ab805d00aa2a1c00d82e128161fec3cb829322724b9c02882e5026e045426042e580ba163a170c55700ba015454386a30e521fec53c859d0ac6015402e832d05c229dc1728a4c8e531a8c0c0855700ba01545438b9f05261ea42ce455780ba155a351c19d0d450a4e351872900aa01743bc82930ac51de602e87790ff645741ac477980ba015453b8a7906c60cb487788f5109225c452647298d461c8e02a805d034a45ec4e346a380ba1de232ec05514f10d4602a83508adf015455240d39232034c014453580aa2b7419a8aa4899701543514325a2522742072c24d01ca0c9402a835f005e47443514325864a0932221c5b521890c9607285690ade039419283930886172c316856900ba1c8c01084cb00aa00bc1988aad0cba1d8c29a8a9d0e52154455183fb02e11ca68ff8a508a6b12ac29a81c88cbb015434b82a30d721b145548aa30dae15444c68a9d223205c2221c05d0ad206bc3b287610cba110c8b580bd017e2462265c3250ad20394265805d0e4642ac01747238e4a05bc67a82990ec51b2e4d78c1117950e4e1c9868386920082265c56901ca15ba192c32523a20d521a4c0550f2a2b7a192c34901ca15a406c83250e461c9461084430ec21fb400792b68887151c2b487450d8a119ca2387f0869303942b480d9064a1d94965876305320d2420ec443001e07221a4c16f06f649ba192cd0d001e1fb4392816f06f61d8c47e832481cb25643d780e500a6254402589af009e00442b48787035e1ec41a486830ea6015423184670912107401084cb12ca2752265c0550d96237c265894a8d97302c40d44cb80aa22044308dcb0cae132a341c0550d0603944ac804f004206bc00887b106921b2c0d2872913990d2628f83488d9700843418959156a17cc52c46838f0e1ebc0728053009626bc4a88959009e00843658961002206bc3d7856900421ec44d787870d0a1a0c316895704021d9c38383490996195c46f46cb92c222cc43090fd12ce2b7c5658ab505ce0f349e586cb154a030c8b9835a92cf22f444488b310c2302c56b8ac91566195c8a185231b9525964b08acb156a29644ab82b892c3257456584931569257624e8495156125660728053008a504c18a8e1292af2b7c32b8aca81cb1ebc86187b1035e4adc234856900ba1ae43b391bb074a080407280bd12a724640c44951a5ce1ec24a7c569218607241a983a51f49252e0d289cc91bf06944e84461835e00a449384608a6b151c29a804b08c3014c23046a3868e0cc455545a1806e347a28bce291bde09e47334513a7660afa21ec51f110a229c904424f8a2e1afc12743a783fe08f2010c3a71116015441185a10042237c02a8949154e0e9c2d0802110462b8498688ed10da06944eb851315c61a8c0ce8ad1087a290a289c055074e208c2d0802112922a9c57087b1034a275c98688ef10fa142c3cb819d1486144c34b86fd284a2a52289c05d0a263dda4a4c0551046067452181a522f6275a46fc1a513ae24540aa45a180aa0d9c1b5836d154e2a548798a428043208c02a81a513ae208c2ce805511be2b841d3819d1486))) (q (q (ReplayFast.packedGroup 6 0x1fc4489892b020e09ac4738ce0925712cc05187f118c631945fe843b07e22e42489c4b301461fc461e8c23020e239a405d34709de13c416985450a86150429885b311ea23f415a89131006087c611814f1015244e25980a30fe2272450288e7016230f247ecc31043e33c247accdf043e30ba2d9cca9043e30a204cc1af0a8a150c025809911ea16cc1a98329044a0274071868091eb017c47a4099849a244c00388fd00be499c495821500be33c46308d15126a13bc27192670e22026249ac1f501d63032495c4ef09c6318438885430a621d9c4898007049a33944bd8d1705fa0d1c5db48fd9226001c630804b0966028c3f885b3268e24ac6958cff18ce33944c98d35183a50bc1f8814f11fa0bf4505492b849a0d4c10a88fc8b6716cc15492009227012c0d78225013a3084114858b266a1a0247ec4b301461fc42d9808a91eb15142a189e891b714c425980a30fe21504145c4670515028e86180a28c7b18f468b821718691cf6624821f1a750f4e6248c2f18820f4c61446ff80aa2b1a095cc31025633da051c0a304990f4e15a86f717450a8e27784e30e22343c68e8cf11a2a30d4654843b0dee07ac5a340a387a6028c14b82a309da138c3f7841711fe138c1e980a305460a5c3f784ef0e22017446d86ff0e7a087c10b8d0f1a3a33c468a800708761bdc1128b4703d632a239ec3d301460a8c14b87ef11ea017468b873d0c7a089400347ef8b8a12ba39ec3d3014633fc14b8ce519620ad427784f105a60a8c271871112f634d439e8b3c8dff0f4c05182a30a8614c402e876711ea0a5c46d84ef09e230d46178c31188618f4003822505a630a415a86fe8c7b08541098c428147028c31e82f18b9e4cd2085c2fd0013294417882df021600243f7412b807216d421d812b02b118f631e88f589da138c63080eb082d18f605188ff0c7923c669687331a1d238e61a8733189118f61e9805d11b60a2e12685430a621d9c02a863d0116264c145821f189118f62598ac115aa18f41a38d168517022c4c9821f184612f461e427f84fe31ac13e8d0284ff09fc1458c5c91bf308c6248279185d0f4e25984b907a6237c051462b8c56178411e40a38a6215142a1854109e24d1c48b80a30466062246fc4ed09c64f0c077841091b712ac27684e308264d0c20848cb80aa274a459c53909da13bc27884e300822252303cfed06a90e8e1d182130c0d22761068c24908f22747818219108d229e2ec85e4913b079c1098846911b223410782131d35223675582191d29211e0f38e15041a37ea366c6cd108e37da440cca11946153237ac6f70dea3d9a38ccf1118f2005a0adc71902b503fe07f80f905511c6638c8213041a38122ddc5bb13b9219674d814b1add216622e838b170e19343a090da88bb1d4422e864e907b099413990d50961204e057869f102607c410686069027204c10983a303ea3512409c60703ea35a21d1c3a31c551f367a58e470432412a2dec67b0cea16f23cad01b042e38aa3c7cdcf1b6608546c943e987e60fa4815442b897203e440740db81b6166c2154023845249ec011409999e2026468e473d99fe07ac65846998416162c2cd80268d0313c427684b90f9901be27384eb00dd16de80b903504363caa0f1c1e30d310bee17d85b704361a02373c6e70e7a085410d8f048e7b3f3c1068f588e5f35a410a8d788d03216417d465da0ca114c6da459d9ca2084c7e741a7834e16722b8c741170d148e2918e19043e3f4a291c2150426395a160cfad2032084c1068e2f18223cb2124c523058102be12480af042615c2303ceff1c2208647d545bd9cbe41b410c8f688b3b376c6ec820d1bb915c61068e008ab31a042de440588fe085c20245238ab238c410c8f2e891b085471843a39c2208346fb40df81be2032057c0af1c310b8641e8606838f11a40e380110e5d078e0f18215041a3d2a0f1cf0304363f1206fc73d03c61e3a00ec05515060e8c2ce805510260154a128a7722f619749388a890f2a43bc4798889003a29fc09b80550ae22a0c06f8a7a803b45ec02a942524e22a2454186570cba015453b879521de23cc444871d003612542468c0b14fa2a049a4801d14f6148c1704813938e069454140df81be006c02a88db14fa036c253842103124bd493a8c130051179640981d8802b1b9400a434d86c60d32251c26516fd10be13285e4807f0df401f42ed8f0e128a16cc2ed05b10596046842e81eb059407a46258366189206bc08101ad0a96152801a8bf317e400d433d80360cf215cc4930571007e25c801e90c30174495484f80aa2ac2422c05515711f3603780288ed30a5c9b345858d4a0714953846287c3213c1f08eff04363eba1f0c20d042a3cba123c37507c109162a185410f9a223468a4009a1a21da4122824700121614101483f8c2e025c102481b99ca09ac63342d980aa0b6454b480b97f22fec2a647cd9a6e34d42a6479782de0d52312c5db0c49196e19f83310cb913d63cb8640873725cc1aa8265122e43cc17540178892093400b87cd01d613d49ec422384ca0f4200bc973002e09341aa835f0e4a300c47184f504461d54320880b1c1d088e1cd8a26802f112432d83391ad6093460188e312e6099400d835f06aa1c9440584f51e3a383c1118cd3002e230a111c62d1c1e038c1118e6d1e2e0544a04480b8892) (ReplayFast.packedGroup 6 0x643cc835f036a18ec0b582be827302e400b85c50b7e17042e187090c060984126918306be488c3a187550b1a006402e855704e213dc29d910508be426c09c84ad0ef20572138c5890b1617142df85c10b8602e400b87090e06180c130824d06be1eac33592230e861d5402e893f0b52163400c827104be2394601806d027204a4366808705a22d7c0da865f167618c410e82291cde3ccc7948d6d0e323cc4185c057073e1a2c15e88a685a31e6400c426181721c242e185c106be488c6f34017802e0dd41aa401786aa17142e08019060e0c143d280b90292170c2df801704c209340da865f042203ac07180ed1cde3ca46b69409067109861be87ae8273017400d82d0802f04e402e858d0b8a17041308019060e0c143d2830b017216fc00d83a90ef2005c134837d0f621ebc3848755049a1694168c1091a6104e605c85c30b82146491187af06fa0d6205cc5c30b8217142c6805d122e02e409c8261024a0d7c1aa92e706fe1ec2130c01900ba190c12e8c02827302e41c089168173017448b858d0032116409c80b922fa050c11782d1215e47a4130445980ba245c2e185c10b7e17142c68019049a0d7c1aa845918060494481922288b30d5402e830d0efa038c32f4443834a208a1e9c60f07a602442c043d38c1e024442285f3169d0f1e19f801c87530a0c136871886a30d44713826b1c650d4614282791c4504ae2a68881051a31b2085c12b0215022e5e18351043a022a1d1ce1f042239821a8cdff1ca2084470b42dd82d6006417c867d148a0b7451a42ab90221fa4988427780aa29620dac725003201746808cff1e5e1d3c3aa90410d8e09dc7f5830d01f60c3c32f844d09ea4a9437c90d2804b358c9a182ae802706d4009802505550d167e0820f1c85079e42381e6865320cc7f1431b8f621d8a18cc04517690bf6392862684371c4c397821b041a3652178c12704890bbe7af82191ca90b7e80b8e2b203a406c4708f7a85b706cc104858e85af49bc1138cf485a7410c10f8e3485470f8421b828b85160a8c7d7821f1c210a8e109848c85171e547d542879e923bc40f68d7084ff1f3413f821f043637ea13fc5cd1e6d099e11285e8848b0e8c17742238096253a101d0c308c5074e1bd929082bb3cac18c9034829b3d9c77d81ed1afd04ae28b82172132403413c8ee482173ea475782791fc50266316809905ce085c16b8ee8817304e41118143198502ae7b88fe1041e3992051c1eb03ea359a04cce011be207b41a2408b9e0a085c6ff40639d9a3e2c74290611e760a1c82f403588b2263a004c00901d601ec004854509e2074a004c54509e2138c27684ef0a72028c25987f1006a00242a0853108ce2b040318041031203bc03d891680c717dc61e8c43086230fa01ac03503ae317447f8c09029623fc9a380090966232a01ac8ff03ae4d1c00484b3006a2ff40a688ca806b075c47f9347001212cc0a888ca801300d42a2800911fe4d1c45940358012013c47f84b3097201ec0914009896612e40048035001212cc05187f10a8214c404c80ab05320a2c04c84b301461fc400480ab0532022c031824d042a001c04e8225009606bc11480eb0d0102ae25c84b70012097c59180990966028c3f881af0a8a13c405585cf0a4d02ae045827f0039026603180090966028c3f884b7097201741268353078e001c10b8c3d18464acc25e8c4880c7002425980a30fe233fc031899305320a7c6338d1704fa0072031c4b3097200d60278297025100260048cff19ca00d400c881b04da499c69d40358012345c1ca8cfe8013150429884b301461fc404c8467035e15142a18539097213b427784f109c6018c1128007048a0ca431e800924ce1d9c01a8095021602e44c1804101562132085c6151a1e338467b88f105fa099c10185ad06a102e69338225000e00e421d82df181a1bfc68e80a30d3a02e42f09164817313bc27187111a2a0fc45df40358966028c3f882d28013089400382450c7a150c2a283290a8214c425980a30fe2119c09580b9006a002461e40b98146201201ac4b301461fc49a38055006a343c401885c806b02e46318ce119ee00d408540b98c2a16d401c843b01722a7c3f08335063504ae1128007048a236c2e785310a8612cc05187f1096e13c42718265120a1b44367815d0eca1c140958139045a27ca122c019049a0a7414f821711bd018e25984b909e2138c16d804f0546091402e8062848b091412642d3987a30d461788e305fa2e92122c2a305b613bc27882d30a8214c425980a30fe2026423385450a8616cc47a88fd24ce0ad43b382f1043e343c68e8c0d087609b45c88b9516f60fc43f7824485e312cc05187f1187a238c5ca83a917250a8e16d84ef09e20b4c2a085310966028c3f8809908ce150c27183ab24ce1d9c126934311fa1d24151873d043e1ccc1e942df812a015405c87d90fc243443dd88a508860bf43998ce885b7026416d83ab05e2236a01eca5505be2a3a004cc31186a308c617803d05fa015400442db8132150429884b301461fc423382db049904ae67b8c0919e233ec1f8812a85b74d1c27784f105a612cc05187f11016017400c895b05b633dc6188c0918ba33ec21d83f1020e284216dc8e705b624ac4898c2e925709ac15a8c58922712cc05187f119c2301c671843b07e22842473c4b30146)) (q (ReplayFast.packedGroup 6 0x40c17b80db0ea61d0c3aa874f00321e1c09c80cd0132004402881b52866460c021816b0cfa098435080550fed010e06d874f0eaa1d0c3a98139002e0264021801104ba06d204cc0db002e04743a787550e861d4c09c82e7050a017400d8909122e4c5449f867b0cda022c0fc80ef0462026209cc05d0d4a013c09c81bf13fa0cf206dc05d038a057204fd0f300ba006c182831f04be49ec49c809f01b50b2625e829182d619f20aec355050a1d0c3aa874f002e038c07580ed02ba0c1493d87ff040a017402f817302ce11342628c511912060c164415d81da03ac0718355050a1d0c3aa874f00ba006c00c829100be012416893f306960dcc0ae90bb0672230c27a8a630aad0b4602e801b122e4dec5198952859313cc6498c01083219e41f98c8e85231d3c394428586aa00640dc81c2823b006408e81b906aa070e8e89314836b01743038125098e1e0426292e6823b1d4c08e805d036a181c1758f2e836b04741aa81b5060a070a0dac355230604743a98019262a0ba40da425d86de221212bc05d00360d5448b8305127108161878354838700643a9874f19ce0d540da844907523daa0dfc05d02de4deca1989ee82e701740b3943321a9058602e860705d504e651983fb198104761aa805d24020a7408e81c721e61ffa08ec29d0ea61d3c33180188237046c33d86751ed1046e7ac866d1eb50186030836d03da3d9475082791e35041e0838138822b0cbc59a40b9849a0d7c3a3875b0eb20d5402e85c1022a005c0df80b9015305cc04d854d015201a208ac4b31ef902e600c801702c2245c590824d06aa0d7c3ac81bf0e8e1d6c02e811501722ccc07c844c822b170400b805d003601a4183831104ae1cec08e87710c1a305408a40b98032005c0b08917164209341aa835f0eb206fc3a3875b0b82017400d80490696046c367868d0171058600b824d06aa0d7c3ac81bf0e8e1d6c2e0805d00360d74186868f00d21b3c259844d122e046e25992af0a32046c1a58160837f006446e8d3f19460c346e84161a4be196209ed2511ffd04762e084ef0bba1bc40b0891c822b046c08a40fd80ba03ec18285ed0efd033631183a3041e08747ee40b98e36182a030c349187636741468d5a802f02e400b868f0385005e03087b3017201740668017213601844834017819a1d4c05c806105a2017400b824d061a0c143d880fd122e48ac30640fd9b9225043c040178172033402e8061002e472412e40cd819a0d52035c06b174d03363a18061002e258c81c87b0817302e43a780cd0e861d4c030801700ba006c1aa87b1225a1bac6f98427226e169a066c0b90e9e005c02e801b06aa033407bcdf305b5033603087b0817301843d9406b8a3a1454092406186aa1c0c384870505a2005c1ba82910f5e1d543a180610bb601ac05c8577060a0c3c85484f116f2430205cc06b060a0c3c2ed80b909ee14e408e859b019a4cb448b40cd80ba444c84d40b980d60c14187830d00ba02e427891130d4502e6035830f0f92176c010805d0036006428690c1023a15342d38a6308f203f44b1806d019a1aec0b580d680d7176c126805d0036006460188e52452057431285a70c420c241bc832a80c30dd43d7824d0e861d5401082910e061c2438282d1002e017400d801900c215dc3cb805500d623dc0da80b91806239491480f724be13fc304892f12620f5493083070c8222a42b7808a81ef04f409b8ba681730174186830522ea197c036835680d745cc0a18377285101861ba87af0e861d5414887030e121c14168801700320e04030806b07360a543cc406b8042093405c82f700320c3418780f7037e01ac1418660837f06fc3618916837f017402f839080d7017400d801903f2188c3388285011617fc07480ef01f608f43158ba70bc248c403540f780ba006c00c80f71e123dac64a8f69050a185c75180fb174e0e447018095040a207423e87d30886014409481bf047a45042f0806b05920ff2221c14900364b9c7a98cc1007221346bc89331dee450411783e31cea015c03b439182ce113497340f7803206e498a40b980321de4186886b0172325c1418d3c817314fc29d80b9193619c4076859e81730a0c1088cd480c30b44382870906ea0a443d78381049a1d0c3aa80210e06005c00c81b500c231f405c8211061a32ea030c24d00ba006c030830d061e197c071862b047a113448b85e100d64b9c6f34061849a18d4318922900322cec4728c03049a017400d832b044a08a41888207059a2d7c49785d30bbe497c07b8061174e4cfc014804900a21b3410e8f331e521c647378d6d1e621a2c1cf82bd00ae1792195c01b0656197c07c84f502122e9a1c0c24d0e861d5402e801b0032190c182830711ca05741bc865f09ea042448b437980321e940ae88e500ba006c1cd83a90722169408484f486eb1eac1af40d785f2126c15f40cd897e0f54254801b019a048406b8028823b19ac2b9811d0a990d4622188be85bb40bc75f82791fd1034e27380d285a301744ad427186a225520aec779017104e60d28ace81731ff466e401780ba04e42e080b90b86005c3d98755286617142c687870036183428e815d02062444130c05505b9057600c805d1806097c07e9154827302e400b805d06f21ec200bc3550b8617142df80b9002e0984126835f0eaa04e45e59183127e) (q (ReplayFast.packedGroup 6 0x12604c80a919fa0d7c1aa8725027a017400d801700be012427a8d31225e230c297853b19b234fc14d821111010266054835f002e006402e92810eb20264464847a813302641aa835f00ba4a040c58305026a1d643ae8f210152168c00c809f02d60a443508055148902661af83550e4a0174940875d0eb2062c10280cf0c3a3c8441d8019002e05cc05485a3000a422407683c90df6027c20a83eb0131033e00b801902a615340958d40817324647ce40a9819e02f405f835f06aa1c94002805d002e006407e937f01c6042c590833d05a24bd405480b90385042e05e80bf06be15a41aa872500ba006c12b834b02ae227c0b340fd8ad2005c02e875f2502042a067c35f06aa1c9409e80170032017410380690eb2094c51380fd020e033c1e88e3500fa3eca067c05d06be005c09e820700d21d641298019144e03ec1aa856910b6191c322830f060a033c0ef8121003609744b1813b04aa0a3a12ec355000a005c02e93310e6a070a090c1210df204a20efc44b00a2077c8d8425b8ad21c9400d89af00a24efc0d14253840e0d7c00b813d00d21d640558caf0031081e1aa8005002e081c12992670ffd094e00b8355040e0d7c2b4805d0e4a1d7c9b381cc840f233407241cd800a1ffa085c45b021505ce0028017003235fc6b2828d1bad001607583ab000a005c71a813d003238241418e6708e20732085c017003232cc0b98a26815704f400b8328800b093400283ab015a04f402e801b002e01a407385bf08e2042c055823d0c32446c2ed9117094a219a055c6891fca4ca4372840f0e1d001610383ab015a04f400b824d041e205c07380ef1cee3d7c12980ab112611b445787e902d60012129c01701ce39dc1188efb04a607ac79a4253802e175c11a8f4e840f04f400b82071fbe0eac787801908e23f8c1418fb2840f0eac09e80ad0c5a005c0e6c069049904f609e824c82a7005c00c8d4311020a34637413d86aa054c1aa8307061a005c112822b216a0a7c1c98135059a04f400b801905b23cd47c38fef03720af40dac055149d054e183813506be06d40a98313002e07348c441b582a606d40e6c1cd1d4906d60a9805d0d4a0c341838019036a081c33183ab044a055c166863300aa0b7421d8bd8840f0a740a941b582a64b540a9830d00ba0064865827082a7054c18681b482a7054c1838bf304560bb20a9c307026b005c02e8c81020f01740548107026a081c1ac4135a3a204d2083c393020e01740548125002e054c1758ec6820f0154083805d026a015405480170032270c17481530fbe474406c804325ea090412d8fee820f041c00c4207802e137a0fcc4e9246907c62e38650829b08640a641c7866222620e2c9290b3a087c10a8e16837f19fc54a40b9802e02e439b410b802e006408582e506aa0c145138199802e0e841c941718b1a1654304410b82160df41aa410b97e6005c00c8355060a042c5134153a84a04d648b80a986be054c35b813501520d541828252826b054c02e87fb0153005c05483a106a902a61aa81c502a6017400b801922f60934959835f0d6e1d6c3ac87470d6a1aac1c988dd164206fc054813500d2089c0b8813c826b147c02e801b002e1c54952813501f2066449841c589860d5209ec017027a00620dfc0170032328467682691a0d06d600b877482170d4c00b801900ba09341828307254e432c085417182d61584150415d80aa13520a9c0170a3e32b474e870d0dbe471402e909b184e00645139191072504e63ae838a819701540654133866613fa065c7a10f522b8a064c0c91b7e41dc1f8907a819303246de83f320f103261f588d0800b032400280ca823b3014314411b879e307c35f90d28203159447c40db8d360aba066c09d23c5028e3958626811736940f880a280c33944727866d1ca5005e1af80170499010e02a81711549005e1aa80db050a04743a780170032017402184e309e213bc27685390a8a00240208c25192206246278217122e001c186830718ae321c9df8153030601445ff841719160fc433c4043a3a2010c1888307061a036c142811d0ea61d0c3aa874f00ba006c00b801901161eac01086310c7618d448b8513052a089498a8229040e08ac066913902022134099806109561a9408d85f30131046e183830d00323b5c0ae81390236401c13c8ede82bb3aa47bc82791f3d046e00c830d060e3b5c09c811b00b601646ab41399cb640247708e9102ee0af451a411b861a006408d8eb50592400208dc5d904f21a2c15e81391db1033693b86350c620a74066854d02360a1c67980f10cda111478d8ef505963d446bb830b1ec904e61cf85e482370064077808d0aae0ce2066c53b13be03bc65b408b80860c1c14287530e86005c00c891702d6022c11587b1125a0a7491b91ed05b226e408d8f2c8117010c183822b0f62471491b40438e9e1e1c021808b02d647440e1891705f224b43d884cf238a48ac908867d0cf2194c2a8857e81173a9408e87ab004218ec06d87530e861d5400b805d220647440e18513019a04e4173867b0be6022c255809882731a940e3866f08cd0336010863b23a2144c93b81c300ba006c1828309046608d402a81010d0604cc25580990be6033432b816b1491033672c82171fa902660b586788087010c18280db0ea61d3c00c829d019a383c136865e8087) (ReplayFast.packedGroup 6 0x29400e8135049a1ec400d88ad0e9601ac62684ab08a24b9c00284b104e603ec09293ed126d01ae00280a5003622b43a0874b049a04fc09a87b1003a12c413980fb00d6096c4d78a63094601442ca937b02520eec21e406b800a007400d88ad0e9612c413980fb091215a42b191cd00d604a40468051062a42ea00dc005003a006c39287210e7e128a00dc00501c2093407686e7026a1ec400e801b0ad21d9c4d087070d6e156408483e10cf6049409e803081c304d43a5844f08aa1d0432387b1003a006c12680eb067e03842b99275257e249c276813b10b1038622a874b0036054c070856302890386002845b08aa1d043a580bd017e100428d841310320f64070842e82a7116c22a80bd017e05142b184010a36104c40c909d04b20efa0a2c0050602405a0a0c0bf257e13b40d140a5803a093419f802e800f0294003413f800a001c2068213113904f613e827b1d46085474a413b800a007c07c826e826b007412685750e3e04ec09e8465026a0b6209ec005048a0f8407580bf017a055c03d833d01f2436a09dc917000a04d4126940d003a196c01787ab027618cc1f0402f800a00ba09dc0050e9610ba09cc233113504d61c186ed0e3e3fe4126846526e2001400d83d105aa09140a2813f124d04ae00284b082430154528410b9096226a083d2f5046649ca07ec40925ca0f145cd860c819f39341098fca81573f641098e5c8153001470582171ee9025e02a8a5714ba29441678a5e806f11b40dd4033800a00da018c005006238fc0198f3f115a02ac7448093045608948368f8f012e36d4077905d10c6033a04bc00501563a240188033115a08947c7805b044e412c115906d1e7e38fc04981e505564c3a019c00501fa00c471f80a91b6a00b40558e8900ae025c768804f0066024c06381c921861f9c2e290550fa641941f8807881fb00140548db5012e3b440278033006238fc0558e8901fa41b40e4846924ce430c2d485c5052e41bc80d893b20aa41947f98151073e17f42ea81ad0d161f1432a858681fb00140548db5012e3b4402780311c7e08c486181c91f1e41542e2870120c902a600280a8819f016c59c4097800a00cc0678225012e03f407782312142201a07ec033000a36d408180311c7e05dc0a581571385033e002803301563a240188e3f01263e3c02d80cf20ba03bc6da814b0f8a1f3c3db87e3260241b411a81d127220312067c03101561224078800501563a240188e3f012605dc9a190c320ca1c9c82a4033800a00cc6da80a981de41740188e3f01563a249a190c320ca415402a88e8806700140198fbd044a02a2019c005006641940fe8097015319cc7c740978b8a00c442a824d0392013c054805c806700142294031800a03ac0188c610cba00140758db50062025c01990550ba210da04bc00501da41740758db50062318483283f301563a2402b80790f9e1edc8618415168615ec85082311f1d00c6002901b01d636d479f803101da41740558e8900ae07bc97f87cf0fc6033c7de8097018e0314236818320da08d482540cf800a406c0758db51e7e00c40558e8900ae07bc97f87cf0f6e08ac112906d26023e3a065c823033a069449688be815708a405540a98e0a02a2055c00501c638fc074905d115a0364861905508c610cc28940a9800a20d2052c0051942083468f406f81c603ac037409f800a187430f861b0b3e027c3d6838a813f00146884099800a3d7c831820d1fa1022e0028393006e1c7c39580cb0a6901f60c9801a80d300141cc405f809e0aa202ec005115a4d0c4ad805d1a4a1eac02f803c80bb001445685c512b600f400288ad035e1abc3d7805c80bf001402e87af2166074c3ff405d800a1d8401787a7009301747ef821f1c4100f600285c50392003c01e91650b26082c4ad82a902e2098c2ef80490e1200bc3b084ca80bb084c10a8e62809300142e282a312b6064c00482c7071e4aea01ec95b049e17140e490c3268606bc2f5805f007a1e7c28d86e50e1e1ebc00291bb0f1a1ffa01ec005001a004428d805d0a520f8c132800f0de61a6401382a30d0e1b7c387878700d21eac0108049215615bc02a8c0b007a221c31d92b880930014202804880d3003c34c83e304ca1bcc37784cb000a34e42be819f0091017e008800d00ba2b044a3863b0dde3584465405d89561442024c0051da241bc0a090548033108c22f40178116369400b86c91ad9005e0f986a6800b001400b819906a9005e2bc8005849a04f400b801900ba0d541af80a90092001403e805f00d21d649b3885b0156289c141830f060a328409c813507921bd43e04069800a012409e8017053a01a203ec00500920d5400b8019119a43cc08382d900bf04f400b805d060638d47d9936700f900160248355027a005c02e8005060a04d402f81cd230643cc319830280bf0d54002830500be49ec0e6405f86be0d54002830f0eb21d74392805d00be4a9c067405f8152029406e928e800b0d7c1aa8725002e0174002875d2666062a002c017009204f4002815702c20c0a024c353009202a42d1835f06aa04f400b8019013206e402f87231d5e1d6c13a9315013e3ea204cc0170132038c076804901520d7c1aa8725000a00646508ca31eda35fc73b8ea71ebe052ca048f55009a13743ad8cb280bf005c04c80490032084477282812085))))) (q (q (q (ReplayFast.packedGroup 6 0xd2e002893c856700141594349800a1a7a19fc005086901960028064867b0014406412d800a04b20f3c00503cd0ce6002840c86670014268432b800a11fa194c00523750c9e0028978864300144cb431f800a2682189c00514cd0c46002944084c70014131430f800a4ff2186c00509c10c2e00290a0861300148594035800a00d2183c00526dd0b0e00282c2860b00149684303800a3132180c00525750bee00292ca85eb001492442ed800a382a175c0051ddd0ba60028c7e85cf001464242e5800a30da16ec0051c790b660028f8c85ab001472142d1800a3e4a165c0050ec50b260028c82857b001482442ad800a4132155c0051c710aa60028e82854b001480a429f800a36ba14ec0051f6d0a6e0029052852f00147c44295800a1d9a148c0050ec10a3e0028764850f001482b4285800a36da141c00520cd0a060028e4084fb00147c8427b800a3d0213ac0051e0109ce0028df884e3001479c426f800a3cda136c005115909a60028d6e84c300146f4425f800a32fa12ec0051cd1096e0028ec884b3001475e4257800a357212ac0051b31094e0028c0c849f0014685423b800a303a118c0051b59086e002905a842300146d9420d800a41a2103c005203108160028db883c7001480f41df800a3d0a0e9c0051f1507360028d48837b001479d41bb800a36c20d8c0051d9d06b60028e78833f00147bd4199800a360a0c5c005202d05ce0028e8a82d700147434167800a39c20b0c0050641054e0028e7a829300147ba4145800a3eea0a0c0051f8104f60028faa827300146c74123800a354a089c0051c5504160028d9e81c3001480940db800a3912069c00520c5022e002906a80df001481040498c7200c201fc005009226fa00dd081043e3922003cfd104263952000c0050036000435c80e10c8a001c01f845b25ce1e742fc82af020a1a6a01fc0050ad2006c00086b9000e1d8c126808b0975001e00d80010d721e74003803f00de245c00d80010d720abc08c851f0bf2093409f87ab01c21d040c98569161200a4212919518e62894035406f800a001c00087ab0042093401f89af00361ae42fc80e10e82191448a8135284a14142ca866b0026056a01fc01b00021ae41578051049a001c09f819301c21d044078451089617e43d586450ad200fc93a80d1014a068c01482f502da01aa01fc005049a001c0708451189a006c00086b9055e014432286470bf224943d580210e82158c28d924f0e22048c300890f103e0bd4035401380aa16ec0d28956800f006c00086b90bf20004070845b25ce006c35c86470c8a2494003888501b5001e00d80e10002116c97387410d7215a438482af02121a6a000c0e10c8e006c003874b0e82034c01f845508b602fc05e806f0002448c20a808d0106004c0144001849a006c0708647000e1d2c3a0803f00de115406987870002044c1e9813a8227044c49387f50ac6160402a863e80df064c25c806f10b1044e44587910b56024424e86788003116c22a842d000204e4356852c80030014075813b00aa044c2928149037a00048288395205504ee002905b1f9a08347ab41398ac6032a089c055019613640d28ab50bde2b6a01fc005007e034c12680af000e1e1c08987b124e20f4a089c00501c2001c3a086470036093417886b30f62245c0d8890a807f001407080070e96448c00d824d007e004c17880d5122d00fe00280070f62093425580e101a602bc3a0864700360594046927109f20f6420a83b5007e044c11a81e702721acc81c4139960204e42f89314827324b41b48a948227023408940d381c24bcc0708691000a001c070801b032609342cc85df0bba1834069813f0272103c04684ff122e050c17841398036038400385990c1a034c2ee8113895603c409c87b081a712ac3448647032602fc05e80eb01c6034c340885881a71d2c05f85f90e8201bc22d912301a61a6c11d406f832603e403740d383262434089806f803e0ab2003c0e1049a001c445879100de001406984bb0f4616aa069c45508b603ac20a85ab0f46026424e8055124101be9ba8007800a0384322801b032609342b480d30e4a1d8c48d813b0976001c22a844f08b6050405f80eb21b6026484b88c307be04f434490ed00de00842098562827b001404c8371082a158c02a85810122135a09dcbf310c2006a069c0e10c8e006c0c9824d000a00bc85581c70af212ec003845508b602fc05e80eb01c602640488055128a04ec1b8868901a60cc451b40d392324bd42f380d326ed04ee2f5841509ae4bd44ae87f5124d04d6002816f06f60c9a070c24d0ad2038409a813b000a108445680eb01c603b422f87bf04360bec58586e7014a2cb42ac877b07e6078c3c181830cf104ee0028135084222b400d85690d721d9c8dd90b30e4204ec8b584fb257d04d600288ad01da00142b4801b026a1ae43b38721216646ec5e488ad049a1b9c1d2804d027602f4071916b004220e448c8563249e004a09dc005115a03ac48b91d90a0904d600280e1115a006c12685690f621c7c1fc813501da245c37384c10ac614744188108826b015409a410b911e042a09ac0050f62503445680e301da4bd437380cb12c24674094c69b054a140c1c2893881c30014126801b0ad2467c4518d2517e502962108bf680d7001457e838903cd006e09a8021000a) (ReplayFast.packedGroup 6 0x17840ed865900ce0ca40c4407d80fe01f40aa84fd00da0cf20aac07d021215dc00f925f0cb2038c8b58f9d06521af2084c07f0e121c0c0758c61067a01b403ec4f10a8a45aa036c577284a01b200fc0eb08ba03b400f80bb068220ec22d895f0a2a193c27987411a51007e07580e300fa007c48b407d88ba05540b484e50a7a01f40844155a69a47640aa416980fe30440b491d90d120cf20b4c07f18220dbc19e807b1fca1474036401f849a30448e8846f218e0554000801e82ab01fc6088cfd26460cf20a1c199052e0fc416c40bb882a02ec02f4133a5ea22c2097c24d218604bc07680eb1822105402f80bb026603241f59087042a3f24113838d20f1032612690c3025e03ac076841500be02ec608908b042a3f34113838d019104ce12690c3025e03ac076841500be02ec6088373044e0e346e0412f85ba0e547174103820605e425e8ac7199a2b02096c3f100bd02f631c80bc82530fa4819412180aa28f206ac82308e604841cb92710041010e01080550242290c4a48aa7008601bc8ae876f066a0d44496802e808701544a48aa70242290c021888b004204b456880d5152a0b8c36c82cf0ede032c094412d90464d242394121833a208a021c8230042010c02a8154823733e486c41178566115c407888106aa0864625411586de12d2070c08d00bd02f61a380308173105402f409780aa2a82037c4a100aa1fac2508097049a01bc0e3803300aa50940378899152e49c4574834d00fd025e02a86d280df01548e8879a8087025c02182f700be01a402a80b90de61ecc03783350a6a1a4c3b780bd27d62a6205ec5ef093a01541718d2f0aa2069456a823f13b501be04b80b90de61ecc9f5809701721bcc3d9806900de1bcc02a81bf0c1a0e0204bc04300be02e404b80bd284a0d6a05ec8230bde143c034836305c6045c46a884924ae093204bc3870086046c04b80bd01c206943d5857524e214843ef878d02861bb46d085450265038605c804306c6038205ec05f00d202e405e8115024204b4097849d0ace12cc04b87ab0e3e15d40bf819102d21a14329862d1b421e1414a83f909d213f4360863726ee081a0c8c49d116e0e3c1fa84eb01b2063a0bfc05f00d202e405e8115024204b409780970f56183415e412f8ace0d841c2812f02fe2c4c8a4863682ff127402a839d034a210c4e4851907e904be1718b5d115504b609080bd00be02e4034812d0085038617180e0825b16ac02a83871cfa247c565942513aa15b41e6835b06c6093c09741218236010a08ac0cb012d02f605c809700be17bc065409780d21c7c02182f71832025c5cf83c3022a007402a80b9065e0e0405e812c812f1cc404b871f183201a4021805f0de6015409085ef037e20dc1718129060e4e64562412991161c7c17d817e82431bcc08a838102370cc412641158e3e0bd430240bd848206fa037c2e300dd010e8e89271008502e605c927106a102e605c811502c601a405e809700aa017c1c3927101b2046c56589d50242194c15c807e8243225c6c3411b870e1cc4284855525be220c436811b1b0e1c5c12684cb22b1046e28492df110e22e4329897f0499045605c86e1032102f61bf80d924f502e602a8adb24e21faa04bc055012e2b6c02a915d15b9025e02a81a5012e457493889da812f015493889d880bf015402f8abd0f2606940ce89cd24e219e202fc793034a01540ce89cd0cf2017c4228055124221d202fc793033a017c379876b00d2015433c80b9026e44043d88115153a02f404b8aba822b248411f93f3069e2acc0618475109d02f6285876b00aa0bdc98688f311124a7c557856901ca0d5c000405f80be1e4a05cc055156d017e02a894a802b092c153805f002902ce3d9802e812f015455a86791296015404b94251519025e02a9271157a2484171836b0f1208fc559407f80fe06d4a12931480ff015413b88fb00aa09dc0e18121016629841e590ef033a28bc477887d11da454c36e82b106ce1c7443f8f77022a14dc2a58a5d00fe142c37e8697047e0c6c04b40b380aa09dc47d827700aa06749388a2e806b0a7c21d81cc803f038c280864f017e02f401a864f08b602fc07580ed01c61ecc3d7801f017247743828b0b082a058c0f8864f017e116c3d987af003e02e48ee80ed01c602cc08d40b9855e307c1904035805e132c05c8916803f03ac2ba864f0646116c1a183c7003e434c26991d706be0c4c50d401f8972007c86d80f9006a007208dc0690c9e116c04c89170f66335c08d81288733126c24e8bba872722a4855803082c7158c02a8ab7159a124441141159eee24540b18115003908e6467823911ad0e26706821f1f310b4e2c58e1a816f02dc40741eb833204140f58210823b0b4c1c44005800a047205dc00501750b7e00282de872300142be41a7800a069a145c00505150a8e00282a282b700140ad4389800a250a1c0c0050f150dee00285ae86f3001444642f1800a0bc2122c0050489071600281c480c700140314377800a219218dc00506350d16002834485af001416b4375800a204a057c005015d0dce002878e85c300141704371800a12ea13fc00504fd0926002824886db00142db4369800a16f20c2c0050309037e00280de86bf001441e42c1800a0b021aec0050dcd0d6600291ea86af00143f64355800a16821a9c0050f71)) (q (ReplayFast.packedGroup 6 0x44006895b0326075c00480f3222e0b4c99c823d10ee1ae490c802f01ca165c2578157058a051a079c5cb03920044006895b0326002420583ff011e12ac01786190c9e1d2c381823d02fe1fbc3779261058e0e2c0c381468147256c0c9803d0b96072400481af007623143e387b50bb605fc4d7851b065a504c860405b818600f42e5862d036e07f48668221104222d403f80d501e200ce24484ab00be00cc149403d805600d401d8031007a02ec054814300b60fc4051405b806a00ac01d803d0062016c05d80a902860164155829b005a07b407482a9054a054403a87cf0f6e4c041158286815302a4155829709160a6a054c0e90152056442b87d701e605ac0d681ed118d03ce04980550be902a616e92f905d9028e03f81e9040d00f602d8229044e17140e4804f001e08ac4ad802b035e00d401d802f014602546c38705034e0c7c01e85330412243c03f80d50c02177c05481790cce12b2054c03108c60b7c454848303d215bc0e94095920e1ec49b6810a80b700c40158035015201fc0f4828a807317c4037402b80560894018803500721714145805b03ea01fa02dc145042e0b7201cc02b044a0a8c116838f060100ae0eb802b045a096c1c7825880574a9c01c82990b960724008800f001a075c0048035007600ac089832b029e055c0828101119500e62e581c9001a08b401d8039017621548a0932322e230aa01cc225045a05842e581c90022003c00692a7032608bc00481b70072193c24b864d02fe0784079838a807301fc06a84890c5a073c255805f1fca00cc2f982bd0d0a0e3c45b881503ed00ae112822f0072172c0e4802b0022003c00692a704ca08b40eb8009006a00ec14c80d500fe025402d87dd020a10b407c4105832608bc32784970c9a05fc0f0838b049603ce237817480b708bc3f9805b07c601cc2f98fe5066604cc088409583c60e3c156405b90a21f4c1d682a9054a015c0a780768073024c04a8152806b00d40cc822d04620e3c0824035806a04e41c88185039a052412a805b0072075c12b4039840a1a2c01d829f0b72172c1cf803901e609e40a084bd085a02c408792050ff20a1430b841a80b7052412a81cf039a00d409c80950356061401d829f073e00e49338257020a03cc13582b502d2016c091823302ae0b340bb8313139105a63e18811104e160c0ec4149806a06141c8814905324a9a0a4c035030a0e443b48257039e172c09c803b053e073411d8253028210b42199205037603a4327882d0c9a05fc1c5823d254e072418b800f004e11bc663414180760a7c10280950072209442b87e101f305dc05a4035845203c401a80f90c3e447c11583c91b8a089c11882850452048c04780230c1a060c06a812108ca195c15040f9839a08a409180930422089411381990462016c0c180c50fce11f40f580f8806b00ec0e68031006a05041088225045605a406a4141843a09a4112819900760a7c01c85c50392089c114804f0462048c12b805b012605dc0c1894d016903e611492fb024500ee00f803b21860524136406584560146140821d04f500ee86185c9038219340a081810076007c06a806500a20ee489c805f0cca01bc2f780ae80cb17240e0864d007612cc0a0817f003e060486181c307164d8c41688d30a2a00bc3a5912501f205b4263920d10e2457c918806482db14542599149122e05b40b7909d06ca45f428241c18282060401d85c9077a072400040d1835e03c406881628283060401d801f0b92193c2af86490a022314325845107620ef430d8141076e13140e0916503860c0c215816301a2120a0e0c02f0f66437c0d341418076193c1de85c90302007c0a081c90309050601d864f0762017c1de845708a21724324855f0302007c0e09165028107060e081cb173602ca0e0c30307e602ba0d3c7af005d06062e490cd08a208a400f80f08077007c2e4803b0fe20f042288457089605040a4c225067a01fa039c07300fd050602f8303000206141f9862f05a602ba065c149041e0bb201dc01f0b920f8c0658451240a100c327849726c6193486683f71836484c0bf89010c3a0ce400780110056070c2a6803b04e609d404a818502b603a40d3837700ae01dc3e790d10fc620fc06282f7030205d201dc64f219a0614057920507c616c40f9803b04c203a401781a70e96015c1a2828d038100ee0ad80af0baa061432783e306f2083c01d8141038f1d2c017403b841e07cc2d8803b101221ec2fd86f70279070e172825f041e0b9a065c1c30b92032c22b802f003e03c40df8229000223143d987af0466361a0e1c5c901960ed40e4419f820a044c0cf848b040d06fe2a1853d0a9615c2065c01f0b92481432690cd242618741819233036a032c017401f803e00ba0dac56f1142123c0d8c05515950646382802e8147028c17e87ae82ff1d4401741798ad20bf414a41698cda0a1413e92f9050d05562df90cc826706c414d84bd0419019e0998916803f007c03f80eb01da02ec8618348803f01fc03380eb003e1c24630833d122e47645849322803f03ac03385eb01aa01fc00f878726ea4db4037860d0212245c3d880b30e3e055414a86970bc61704425889b06c226020aac09105f2153c2b480d700aa0bcc69785068213147448b407d811a245a033c0eb18c2042403f801f00fa13ac3d880b3067a) (ReplayFast.packedGroup 6 0x171c901851b06350146114822b080d00ce01a80d5036a122402887bf080e152411a818d006601bc03e87bf0a92151c2a083d50ae603c42268c2a80a3035406e81b4806b14cc2b4803501aa06d48f2803f80be0e6424c88a0806b01440568059006a00fc13680ef001601c6113838d04fd00fe028805901de002c10f8035015a01a4038874d007e37541128fa100d201fc0f4811c80e3014402c80ef0016087c01a80690ace15a403885eb0b8a256c0e4804f01aa1a1445e88890dde35844658591181602c44ea407180b203a406a8059006a0144077800b043e159c2b49213015a153c29b807f00e201a402f91ff0be622841ca902c80e332d493c8894806b016403880ef006901c63a88051015a01a42b3856924260c148668370806b014400582190eae1d4402c80ad00d215a429b807106e235fc7aa861f04520f247b383f100be12a493c8189105604243858239006901c6028800b04261d5c3a880ad00d215a4398807500e24b5c24b8fe3194a45944ad86f307c6075c13286a91d5d01d696b80ce80e3172c028800b04261d5c3a88059015a01a42b385690a6e43341a58fd907e2017c93c831103ae0724074855b10821a540c4819a80b3014405680690ad201643a880d305de4b5c003405980a202b40e2833f044a01649a1807f01aa08ac032c30b043e1ce202cc0510016087c056833f038a08941c4810d00fe07a481a40579c9635347278415025901462b3856900a203b4075800b00ae01649098c61021a10541ca812900bd0166005839506d9015e02880eb001603b4034875118b50146034805100b2015c06d91d12155015e2b488a90ea2015a02cc05500a229042b488a900d20244037891700ae1d4472a80db01de045426d405780620e54718405181aa159c02b805111d5015e06a85371eee015403485670ad2153c299815f0ad6220c42f81a517b2232c31d843f0882017c20f832480a3245c0348c0b110e22e4441885f0ad2153c0ce85130c7610fc220868500be107c2f58c17024100ee02a803a802b0bfc00a8246807700ec56e4029921204dc880802900e202141168d18807706743b681a513b649c48bd81a70996093200ac0150412077201bc337122d00d603480d500de1ec4048802f057e0be415081210aa6142c1c686d70dd100ce06a80690122035a016cf9d122d00ae005814d10dd007e00583950515002e00f805101e201640158033005a00d402881670126015c01d8271130a002c057870107e20bac11681e7030603143f387d306ea01e2005c02d006a0144015805902ce00cc0498057001600ec4c2819502b609140a880370f9e1f1403b830f07c63f9201bc0570f6e1f8c49980c505d6060c11681e6806700ac02c800b006e035431681fd0442208445a861f044a01fc1bd8033079100de005861f005a00d4028802b00b2059c049803b04e2261405d81bd223e0fac219822b005e09ec3a5803703be1f9c2dc923c80b301fc02c802b044a0cf202cc02d041e00d403f81ef02790146074802b045208dc0ad822f005a00d401d89850606014413882eb07d60cf402c807480a3083c065829d08660f9201ed20500022312016c02b04e600d403f81ef0225002e01a803b005600c4016800b067e00c413680a90ee6214443483eb0862127c032400b807600ac018802d04da00d44c2803d01d2028c170805f00ae0f9c1f78093043a0b24174843b0b6a0e7c112822704560bac13780510352060c30985d9018a1f9c3f2847d10a2002c44887db03b20ebc09882430db602d407a87bc815308a417040a387c6056442b87d701d212ac1708057012601dc2fa81a1115100f601d802b006a261401e83e301d20b8402b827304da00c4112822b05da01440f280759abe4c3a01ec035005609cc01e802f049207bc01d898501d20b8402b815100ea1f44400898905aa016e382860c807b00ec0158327006a00c401683f104da0894054402d85560874138402b805600b41a9807e805b00f40158035007600b402d80c3014603a4047861f01e5028e01a802b007a00b402d80a30322071c05940a3807600d4015803d005a016c06183e312b609940eb80a3085a193c9a687310de630ac0638d8b17b5028e01e8035005600b402d803b0186256c1f1826503ae028c327934d0e621bcc06380d90a25031e154825d0d5205ca051c035005600f4016805b12b6172c0d780a3120e00bc04a87b107060df401340a3807600d4015803d005a016c061895b0b9606bc0518323034e1fbc0cb86af04c5028e01a802b007a00b402d803b01860c540eb8d630146486407289168187256c13281d70b96183488b82d3267221dc2168dc50d72030c03f80d50ac6074c0f4818a818703a4154825d02e6052c0bb885280b700ec05d80e9055205ac38081ac805b00d4016803d0056016c06180f9005e02cc3a5819f018e0b6416886f700dd031e016848b018d03e601d80350056050c07c80c7840e015c0a881e900ea1f3c3db930103a20a0c15b82350579030e01a803b00b6024c02b802d007a172c01580c300be050c07c820702a207a403a87cf0f6e1f8c98081d5018e0a0c2e9846b0c322314232866a81f3015c1f881ed25f620443ea807502a20a92061c03b00b602ec01e84ab005e193c3a588ba80b7016c061803d005603c4079c0f30daa4d32079c5cb0392))) (q (q (ReplayFast.packedGroup 6 0x89c11281b3003201bc2f8803d0792183434883d7007e00ac22d89390212104a015c03f002e00aa01fc019044a01fc01b801701aa01bc2f8803d0c1a0014113808d012d00f601980eb0a55005e1138005004603bc01b807f0c3e08a4112822b036600d403480170e6a0f24047860d0e821d2c2238709122e2c2403d833723b213dc144803f0dde21c201bc00504564b5c47f85cb03ae107416d801b81ca1ffa002c041000a4b540768222800b010411382250456006406a807f000a006c0328060803706cc01a85c50392003c17e828f007a0a52002c041001208a4113822504560084077800b006a01a40028311051e006c579829105321c94166815c800b430c01a80050f62010c14a832905fa08040c6800f095a07242e29279006d010e35c92b2800b00d438f87cb0f0a0a5415d84e909fa13e42e78005031e1ddc0e482db014e466a020c2250032010419f80ef01be01fa020c035013a0bf4147829501d6089c11281b3003203b403f852b0b8200f63828094805f002c017805704263642010c021008100be03c821a804301fc010800f007a006407580ed0096010c1128051005e14aa021c021009603b403f80d5007a00641ae849700b2445402f85f300c5010603f80d5007a0104021849700b2445406a807f0082010c316801900d200f402c805f0be61a1445e888901ba008439880af025e0fb4022804f0b96002c32692050156084c9e8874b1f92364c7568d8b1fae0fbc039817d02064a844ea405981ba12a402c404380320714254805f0be60172020c07f01ba0354010800f007a006411582252706017c2f9802f0082032496b80450016087c7cd903b03d2373a020c03d0042003c06e822b270600bc06a807f00be17cc1128019006603bc6d2402f85fa00d416983c9005e0a52019c0430435008601e8021008200ca03cce4f04263f32019c05f0032035403f85f30066125c88a8063256e02ba031c0ed182204ea019c01900ba02b4076835d006604ba02ec019038a09b407780330a46002a020c021007a006406e84a9097e016406081c4804300f42b98019006a089c02085410a8e10a400284dd00420a5421c833f095200d426e829500be0354017807f087217cc1934021845208ac010805d00c601de02f805b80b60352031c4a90909017601e822b044a08a496b815500421214077809a804300f486685c90b5201040aa936b25ae00d42b985470a82137411380050c5208a41158225003213e41ee847707aa1e14186805f004203ec6f5805d043617cc031405d8032010c02dc5f300fd010e7ab82191c9d01061148227044a08ac0d9803d0ae600d403b848701da139c27c84ed07ba0f5402f804125ae4dac86685bf007e1c7c3a080210e1601bc5f985ef1ece20bc045403f807e1532020c07701da089c020827f01de0e340054041845608a424383d507b6139c01e8077006a0fb48b284cd01de002c02f803500d2035403f81c90be6173c0978309043e0e4c9e491fe807b129c01e403f91860e9a01ec421006a01dc00090c30d9500ce630895b0b8a18340e486b9009e0172015c22901e1006600c802b007e0352017c03500790066015802f0082016c115801900660c9c1b4804280671224071803280331224017887300b605e4015803500f2173c231801911b24904610829905ad016e017802b006a00048618bcb02c50106244802f10e600ac020800118c2080a020c03502f200f617e805b051d00be0178647005612240b180dd014a2c2c8b2822b007900ce5858162805f00cc01a8647037e1c94015805f01aa1274855802e806700cc02085450a920214015805f006a024407580bf001603540b181a3093a42aa048c02b091231cc04880798fe21b14352407784563732020c033010a1224020857314c6132421084b90012249c03b8c72808300ac0b1403380f2024c005802b091200cc0b18a630842138c27884ef09da0104240409b9b4a01fa049c02b091203ac0b18573016e26ba03cc02b0912152403c88ff012300041158dcd02c501e63238645010a00ac02f807901220004105831d01ee089403f80210be63692048c0790a9200ac244803501224a0407f84610fea058a048c5490056122463986a500a603fc06840798a7e151401a84890142026c078403383260f1a015c0330086122401a807f012201bc2f880790002028c1158225096e241c390809313be10540fc8cf30cee21e422d844b03fe00ac08f93c68127089c075808d012501e6861807911fe1cb203cc4890b0a064c8618009094a010c0058415062a157475280788147024403f8033010a010c2448035000208ac11280a3103221cc19d817901d6196443c8cf2814700cc0008489006a164c1eb80a3019a082c054808d1d4902a624484130a3a3a92051c4890066010c03f809100de17c400080a30b12089c112808507624b9403f8069012a1cd2051c3d7044e0894115811b02ca03ac049c097064d0246019809301220f5c20086010dc6430c000822b04cd024e01984a5008600d439086ab052a024c005808d11fe00d414a8001044e025e0118916812701e412883c6812312240198085006a2064439833b01d6088c0058001078e1ae40bc4085835e06cc0004079a1561254198809680ef01a43a2874b022d01d632683c91dcd01661ea8035080e120490286690a8e) (ReplayFast.packedGroup 5 0x17a006c08900bd00261d9805e800f020c02f4005868e002a001c24d00030064002800100060024006800700ed00367e6908b042a086a004c0ed0006001c02f8001000a00640e280ef0016016c29140078002001400c8003000e07141ae80eb21861052003c003000203b400280ef0016148c13680d500fe430c2f8806f008622ea001c001000a006400180ed01de007a001c1c518c20d72000c0050032000c0008647001223fc005800d0326003c255801118c2075c86181c9062a504c03480070e96004c48b80250ab9004e06c91df01c90046007800309560014000864706320722007c00f01aa017c0068265000a000c00088ff001610b403f81d7218617cc097821302f601a47e48d931d5a3f6403988530e963f5a007c0050006000447f87b503ae183490c801a801b0014001800111fe002c32d800900324a04352895b001a017c0178447212e4d9c3ff400d800a000c000895b24ba12ac18c4003800600344ad86a511fe00d49b184970b9624041ac800f204649e492e83190016196c074802c801f000c006803526c6125c2e589010d4a23fc4ad8009002600140108019001e017a006c035000600249b184970b96240400988ff000a008400c801700a6003402f9115001f12b4017400d8006005c06a804f00a60044007800d0b96002401a9363092e240400988ff00160014034802300524d8c24b8901006a0b2c06a864d03260e2c902882d02ae12bc015934d0e0649840139425002a331a013c027026a051a015c07f117601bc3d885f10f96049c160402980fe1d2c35c8659007202aa011c00311fe005c0298035009e00249b184970b9624040098415269a30ac6c5891701b203c200bd2b70005004e025928103261372001c019002603b400280eb00461d0424b8035000601fc00b8075013e151429f864109ba013420a8611269a1c2401f806d0ffd004e00c8021000a0354011874b0e824d8c24b8035060604fc25680ef0016004c28e8029005611941b791d900d60f1c0c9888516121bbc1e488c3071500ae03f806f0d2217c40574029826a041c01491190232196a009c00501aa008448b8ea5284a0bc402a846509aa079c11a801302b5008e002801900d20dc40768098802f035403f805f222a17cc03180ae800b00ac00b803700fe03540028227044a0064020852b007a17cc011807d00bd010600b8069006e01fc06a80050c3e18b41138225036600642f585bf0d0a249445b8815007e000c0118917011a021c04088c102e201040dc8871096a1d2c3ce89230a0901060fd838f1e8d00fe01f8ef303d23caa01fc1ef03ca3dfa015c017006e01fc06a80050c3e)) (q (ReplayFast.packedGroup 3 0x2e00080050075000e126801f002616fc00b86b10042186c9b68025002a0064001803b005600b43d787030e0a3fec9c7801d0776002c28280e1024900b6034802906e100ae001803b11fe001200fc24d003e000401d802981d6001200fc0010076118c86180290586007c002400f81aa1724861802500550036006800f0171007609582af003900ae0ad80af0cea0c0a014c0d5000600ec1e38048802313ac27d8010803f011c07e400b803e002a013c5551051009600086508047000446240218002192a00fc0010995006e000864e8033000428040178002157a00ac0010645004e00089868023104402f400f876a) (q (ReplayFast.packedGroup 2 0x35400d80bc8007093400180ef0015000e1268001007600a412680010076001412680072186000401d80d50c7201fc00180e700260024006826d00e200c2006c023001d001e03f80d5049a000c23180190016039c47f8013001a001c00880e100cd004e0348001007617cc0138033015e124c1158b0b0361) (ReplayFast.packedGroup 0 0x934000803b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30335 : (runProg 6 (evenMask 217) (s30335,get4 s30335 0) p30335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h72 h78 h87 h88 h92 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u72 Z1230 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 Z1233 72) 87) 88)
  have u96 := (R u88 (R u87 (R u72 Z1235 72) 87) 88)
  have u120 := (R u88 (R u87 (R u72 Z1237 72) 87) 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7713,(R u1 Z3 1)⟩,⟨(R Z1065 u23 23),Z4988,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1873,Z5972,Z1873,Z1873⟩,⟨Z2662,Z6941,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z172 72),Z3758,Z7814,(R u72 Z172 72)⟩,⟨Z1321,(R Z5121 u78 78),Z1321,Z1321⟩,⟨Z2044,Z6314,Z2044,Z2044⟩,⟨(R Z2864 u24 24),(R Z7128 u92 92),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z455,(R Z4104 u112 112),Z455,Z455⟩,⟨Z1484,Z5255,Z1484,Z1484⟩,⟨Z2242,(R Z6556 u92 92),Z2242,Z2242⟩,⟨Z3078,Z7414,Z3078,Z3078⟩⟩,⟨⟨Z724,(R Z4604 u112 112),Z724,Z724⟩,⟨(R u87 Z1615 87),(R Z5603 u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2495 49),(R Z6796 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3261,(R Z7526 u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7740 u92 92),(R u65 Z29 65)⟩,⟨(R Z1117 u24 24),(R Z5043 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1918 109),Z6028,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z6970,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1352,(R Z5141 u78 78),Z1352,Z1352⟩,⟨(R Z2073 u8 8),Z6346,(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2962,Z7197,Z2962,Z2962⟩⟩,⟨⟨(R Z506 u78 78),(R Z4154 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1513,Z5300,Z1513,Z1513⟩,⟨(R Z2294 u112 112),Z6600,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u109 Z3137 109),Z7442,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z790 16),Z4688,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5701 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6840 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u32 Z3280 32),Z7563,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R Z7764 u92 92),(R u65 Z62 65)⟩,⟨Z1255,(R (R Z5068 u78 78) u112 112),Z1255,Z1255⟩,⟨Z1967,Z6082,Z1967,Z1967⟩,⟨Z2757,Z7006,Z2757,Z2757⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3843,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1385,(R Z5166 u78 78),Z1385,Z1385⟩,⟨Z2177,Z6418,Z2177,Z2177⟩,⟨Z2989,(R Z7251 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z556 107),(R Z4184 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 Z1531 32),(R (R Z5385 u84 84) u112 112),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2322 109),Z6710,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3186,Z7458,Z3186,Z3186⟩⟩,⟨⟨Z907,(R Z4904 u78 78),Z907,Z907⟩,⟨Z1778,(R Z5797 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z6858,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3324,Z7603,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7785,(R u65 Z116 65)⟩,⟨Z1305,(R (R Z5087 u78 78) u84 84),Z1305,Z1305⟩,⟨Z1991,Z6204,Z1991,Z1991⟩,⟨(R Z2813 u23 23),Z7032,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),Z3876,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u32 Z1419 32),(R (R Z5187 u78 78) u120 120),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u43 Z2225 43),Z6506,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3031 107),Z7285,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4452 u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1572,(R (R Z5450 u86 86) u120 120),Z1572,Z1572⟩,⟨(R u45 Z2338 45),Z6760,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,Z7479,Z3206,Z3206⟩⟩,⟨⟨(R Z986 u84 84),Z4931,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1833,(R Z5854 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6897,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3380,Z7631,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7725,(R u1 Z12 1)⟩,⟨(R u87 Z1083 87),Z4999,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1879,(R Z5990 u92 92),Z1879,Z1879⟩,⟨(R (R Z2677 u84 84) u120 120),Z6945,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3762,Z7832,(R u72 Z180 72)⟩,⟨Z1325,(R Z5126 u78 78),Z1325,Z1325⟩,⟨Z2049,Z6320,Z2049,Z2049⟩,⟨(R u49 Z2898 49),Z7141,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z478,(R Z4122 u78 78),Z478,Z478⟩,⟨Z1495,Z5265,Z1495,Z1495⟩,⟨(R u43 Z2247 43),(R Z6568 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3095,Z7419,Z3095,Z3095⟩⟩,⟨⟨(R Z772 u80 80),Z4620,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1621 u96 96),(R Z5646 u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2506 113),Z6802,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3265,Z7532,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7747 u92 92),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5049 u112 112),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u109 Z1931 109),Z6046,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z6991,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3820,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1356 u92 92),(R Z5145 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u72 Z2082 72),Z6366,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2972,Z7210,Z2972,Z2972⟩⟩,⟨⟨(R Z510 u78 78),(R Z4164 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1517,(R Z5305 u112 112),Z1517,Z1517⟩,⟨(R u45 Z2309 45),Z6634,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),(R Z7446 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4698 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R Z5733 u112 112),Z1742,Z1742⟩,⟨Z2522,(R Z6846 u92 92),Z2522,Z2522⟩,⟨(R u32 Z3284 32),Z7587,(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7771,(R u65 Z66 65)⟩,⟨Z1278,(R Z5072 u78 78),Z1278,Z1278⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨(R Z2781 u120 120),Z7015,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3858,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1400,(R Z5172 u78 78),Z1400,Z1400⟩,⟨Z2201,Z6428,Z2201,Z2201⟩,⟨Z2993,Z7257,Z2993,Z2993⟩⟩,⟨⟨Z565,(R Z4236 u112 112),Z565,Z565⟩,⟨(R u32 Z1535 32),(R (R Z5403 u84 84) u112 112),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2326 109),Z6722,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3193,Z7463,Z3193,Z3193⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4909 u78 78),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1782,(R Z5810 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z6871,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3333,Z7613,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,Z7789,(R u65 Z127 65)⟩,⟨Z1309,(R (R Z5093 u78 78) u86 86),Z1309,Z1309⟩,⟨Z1995,Z6222,Z1995,Z1995⟩,⟨(R u87 Z2833 87),Z7044,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3880,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u32 Z1424 32),(R Z5191 u78 78),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2229 107),Z6526,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),Z7398,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4484,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 Z1578 32),(R (R Z5476 u86 86) u112 112),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2363 109),Z6780,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3210,Z7483,Z3210,Z3210⟩⟩,⟨⟨Z997,Z4936,Z997,Z997⟩,⟨Z1849,(R (R Z5865 u112 112) u120 120),Z1849,Z1849⟩,⟨Z2626,Z6908,Z2626,Z2626⟩,⟨Z3388,(R Z7690 u92 92),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7732,(R u65 Z21 65)⟩,⟨Z1102,Z5021,Z1102,Z1102⟩,⟨Z1884,Z6000,Z1884,Z1884⟩,⟨Z2681,(R Z6961 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z194,Z3769,Z7842,Z194⟩,⟨Z1338,(R Z5132 u78 78),Z1338,Z1338⟩,⟨Z2054,Z6330,Z2054,Z2054⟩,⟨(R u113 Z2934 113),Z7165,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z485,(R (R Z4130 u78 78) u86 86),Z485,Z485⟩,⟨Z1500,(R Z5281 u120 120),Z1500,Z1500⟩,⟨(R u43 Z2251 43),Z6578,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3102 u92 92),(R Z7434 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z776,(R Z4632 u112 112),Z776,Z776⟩,⟨(R u32 Z1632 32),Z5672,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u32 Z3271 32),Z7536,(R u32 Z3271 32),(R u32 Z3271 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R Z7753 u92 92),(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5058 u78 78) u86 86),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1955,(R Z6062 u92 92),Z1955,Z1955⟩,⟨Z2738,(R Z6997 u92 92),Z2738,Z2738⟩⟩,⟨⟨Z267,Z3825,Z267,Z267⟩,⟨Z1360,(R Z5158 u78 78),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6386,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2978,(R Z7238 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4170 u78 78) u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u32 Z1521 32),Z5310,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u109 Z2314 109),Z6658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z7450 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4706 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R Z5744 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7595 u92 92),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7776,(R u65 Z70 65)⟩,⟨Z1287,(R (R Z5077 u78 78) u84 84),Z1287,Z1287⟩,⟨Z1981,Z6112,Z1981,Z1981⟩,⟨(R (R Z2786 u86 86) u120 120),Z7023,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z330 72),Z3862,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1409 u92 92),(R (R Z5179 u78 78) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2205,Z6438,Z2205,Z2205⟩,⟨Z2997,Z7261,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4294 u84 84) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1544,(R (R Z5410 u84 84) u112 112),Z1544,Z1544⟩,⟨(R u45 Z2330 45),Z6730,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3198,Z7469,Z3198,Z3198⟩⟩,⟨⟨(R Z957 u23 23),(R Z4914 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1801 43),(R (R Z5828 u112 112) u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),Z6875,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3352,Z7622,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z7793,Z141⟩,⟨Z1313,(R (R Z5099 u78 78) u86 86),Z1313,Z1313⟩,⟨Z2018,Z6296,Z2018,Z2018⟩,⟨Z2843,Z7073,Z2843,Z2843⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3884,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u32 Z1430 32),(R (R Z5204 u84 84) u120 120),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2234 107),(R Z6534 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3047,Z7403,Z3047,Z3047⟩⟩,⟨⟨(R u109 Z663 109),Z4508,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,(R (R Z5500 u86 86) u112 112),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6785,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3234,Z7487,Z3234,Z3234⟩⟩,⟨⟨Z1004,(R Z4944 u84 84),Z1004,Z1004⟩,⟨Z1853,(R Z5869 u120 120),Z1853,Z1853⟩,⟨Z2646,Z6932,Z2646,Z2646⟩,⟨Z3413,Z7697,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7736 u92 92),(R u65 Z25 65)⟩,⟨Z1112,Z5034,Z1112,Z1112⟩,⟨Z1888,Z6007,Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z6966,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,Z7851,(R u65 Z221 65)⟩,⟨Z1342,(R Z5136 u78 78),Z1342,Z1342⟩,⟨Z2061,Z6338,Z2061,Z2061⟩,⟨Z2947,(R Z7192 u92 92),Z2947,Z2947⟩⟩,⟨⟨Z499,(R Z4142 u78 78),Z499,Z499⟩,⟨Z1506,Z5290,Z1506,Z1506⟩,⟨(R u107 Z2272 107),Z6588,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3108 45),Z7438,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4674 u112 112),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5693 u112 112),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2514 113),Z6830,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3276,Z7553,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z7758 u92 92),(R u1 Z42 1)⟩,⟨(R u87 Z1189 87),(R Z5064 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1961,Z6070,Z1961,Z1961⟩,⟨Z2749,Z7002,Z2749,Z2749⟩⟩,⟨⟨Z272,Z3829,Z272,Z272⟩,⟨Z1368,(R Z5162 u78 78),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6410 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2985,Z7246,Z2985,Z2985⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4176 u78 78) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1526,(R Z5349 u84 84),Z1526,Z1526⟩,⟨(R u109 Z2318 109),Z6682,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3181,Z7454,Z3181,Z3181⟩⟩,⟨⟨Z894,(R Z4716 u120 120),Z894,Z894⟩,⟨Z1772,Z5789,Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z6854,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,Z7599,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,Z7781,(R u1 Z91 1)⟩,⟨Z1299,(R (R (R Z5083 u78 78) u84 84) u112 112),Z1299,Z1299⟩,⟨Z1987,Z6178,Z1987,Z1987⟩,⟨(R Z2809 u23 23),Z7028,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3868,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u32 Z1414 32),(R (R (R Z5183 u78 78) u112 112) u120 120),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u43 Z2214 43),Z6448,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),Z7273,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4352 u86 86) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5438 u86 86) u112 112),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2334 45),Z6749,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3202,Z7475,Z3202,Z3202⟩⟩,⟨⟨(R Z962 u23 23),(R Z4918 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1819 107),(R Z5838 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),Z6886,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3372,Z7626,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3722,Z7798,(R Z164 u8 8)⟩,⟨Z1317,(R Z5116 u78 78),Z1317,Z1317⟩,⟨Z2025,Z6308,Z2025,Z2025⟩,⟨Z2851,Z7086,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z437 65),(R Z4052 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1467,(R Z5219 u86 86),Z1467,Z1467⟩,⟨(R u107 Z2238 107),(R Z6546 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3073,Z7409,Z3073,Z3073⟩⟩,⟨⟨(R u16 Z683 16),Z4546,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1611,(R (R Z5504 u86 86) u120 120),Z1611,Z1611⟩,⟨(R u16 Z2455 16),Z6789,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3241,Z7517,Z3241,Z3241⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4961 u86 86) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1862,Z5954,Z1862,Z1862⟩,⟨Z2651,Z6937,Z2651,Z2651⟩,⟨Z3420,Z7707,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7716,(R u1 Z7 1)⟩,⟨Z1067,Z4993,Z1067,Z1067⟩,⟨Z1875,Z5976,Z1875,Z1875⟩,⟨Z2668,Z6942,Z2668,Z2668⟩⟩,⟨⟨(R u72 Z174 72),Z3759,Z7818,(R u72 Z174 72)⟩,⟨Z1322,(R (R Z5122 u78 78) u112 112),Z1322,Z1322⟩,⟨Z2046,Z6315,Z2046,Z2046⟩,⟨(R Z2865 u24 24),Z7138,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z459,(R Z4108 u120 120),Z459,Z459⟩,⟨Z1489,Z5257,Z1489,Z1489⟩,⟨(R u43 Z2243 43),(R Z6562 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3083,Z7415,Z3083,Z3083⟩⟩,⟨⟨(R u16 Z732 16),(R Z4608 u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u87 Z1616 87),(R Z5620 u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2496 49),Z6797,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3262,(R Z7527 u92 92),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R Z7743 u92 92),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),Z5046,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1924 109),Z6034,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z6982 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R Z5142 u78 78),Z1353,Z1353⟩,⟨(R Z2074 u8 8),Z6348,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2965,Z7198,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u78 78),(R Z4156 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1514,Z5301,Z1514,Z1514⟩,⟨(R u45 Z2299 45),Z6616,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3139 109),Z7443,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4692,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5705,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6842 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3281,(R Z7578 u92 92),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7765 u92 92),(R u65 Z63 65)⟩,⟨Z1270,(R (R Z5069 u78 78) u120 120),Z1270,Z1270⟩,⟨Z1969,Z6086,Z1969,Z1969⟩,⟨Z2759,Z7007,Z2759,Z2759⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨Z1397,(R (R Z5167 u78 78) u112 112),Z1397,Z1397⟩,⟨Z2178,Z6420,Z2178,Z2178⟩,⟨Z2990,(R Z7253 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z557 107),(R Z4186 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1532 32),(R (R Z5386 u84 84) u120 120),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2323 109),Z6712,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3188,Z7459,Z3188,Z3188⟩⟩,⟨⟨Z929,(R (R Z4905 u78 78) u84 84),Z929,Z929⟩,⟨Z1779,(R Z5798 u120 120),Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6863,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,Z7786,(R u65 Z117 65)⟩,⟨Z1306,(R (R Z5089 u78 78) u86 86),Z1306,Z1306⟩,⟨Z1992,Z6206,Z1992,Z1992⟩,⟨(R u87 Z2828 87),Z7033,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3877,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u32 Z1420 32),(R (R Z5188 u78 78) u120 120),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u107 Z2226 107),Z6514,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),Z7288,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z618,(R Z4456 u120 120),Z618,Z618⟩,⟨(R u32 Z1573 32),(R Z5451 u86 86),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2339 45),Z6762,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3207,Z7480,Z3207,Z3207⟩⟩,⟨⟨Z991,(R Z4932 u112 112),Z991,Z991⟩,⟨Z1837,(R Z5856 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6902,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3382,Z7632,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7728,(R u1 Z18 1)⟩,⟨(R Z1093 u86 86),Z5003,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1880,(R Z5992 u92 92),Z1880,Z1880⟩,⟨(R Z2678 u84 84),Z6950,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z182,Z3763,Z7833,Z182⟩,⟨Z1326,(R Z5127 u78 78),Z1326,Z1326⟩,⟨Z2050,Z6322,Z2050,Z2050⟩,⟨(R u49 Z2902 49),Z7143,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z480,(R Z4124 u78 78),Z480,Z480⟩,⟨Z1496,Z5267,Z1496,Z1496⟩,⟨(R u43 Z2248 43),Z6569,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3099,Z7420,Z3099,Z3099⟩⟩,⟨⟨(R Z773 u80 80),Z4624,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1626 32),(R Z5658 u112 112),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u113 Z2507 113),Z6803,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3267,Z7533,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7748 u92 92),Z35⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5050 u112 112),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1939,Z6050,Z1939,Z1939⟩,⟨Z2731,(R Z6992 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z244,Z3821,Z244,Z244⟩,⟨(R Z1357 u92 92),(R Z5146 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u72 Z2088 72),Z6368,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2973,Z7218,Z2973,Z2973⟩⟩,⟨⟨(R Z511 u78 78),(R Z4166 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1518,(R Z5306 u112 112),Z1518,Z1518⟩,⟨(R u45 Z2311 45),Z6638,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3147 109),(R Z7447 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4700 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z5738 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z6847 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3291,(R Z7588 u92 92),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7772,(R u65 Z67 65)⟩,⟨Z1281,(R (R (R Z5073 u78 78) u84 84) u86 86),Z1281,Z1281⟩,⟨Z1975,Z6098,Z1975,Z1975⟩,⟨(R (R Z2782 u86 86) u120 120),Z7016,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3859,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1401,(R (R Z5173 u78 78) u112 112),Z1401,Z1401⟩,⟨Z2202,Z6430,Z2202,Z2202⟩,⟨Z2994,Z7258,Z2994,Z2994⟩⟩,⟨⟨(R u16 Z576 16),(R Z4238 u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1536,(R Z5405 u84 84),Z1536,Z1536⟩,⟨(R u109 Z2327 109),Z6724,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3195,Z7464,Z3195,Z3195⟩⟩,⟨⟨(R Z933 u84 84),(R Z4910 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1784,(R Z5818 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6872,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3337,Z7617,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,Z7790,(R u65 Z128 65)⟩,⟨Z1310,(R (R Z5094 u78 78) u86 86),Z1310,Z1310⟩,⟨Z1996,Z6226,Z1996,Z1996⟩,⟨(R Z2834 u120 120),Z7069,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3881,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u32 Z1425 32),(R Z5192 u78 78),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2230 107),Z6528,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),Z7400,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4492,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1579 32),(R (R Z5483 u86 86) u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6782,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3211,Z7484,Z3211,Z3211⟩⟩,⟨⟨Z998,(R Z4939 u84 84),Z998,Z998⟩,⟨Z1850,(R Z5866 u112 112),Z1850,Z1850⟩,⟨Z2628,Z6910,Z2628,Z2628⟩,⟨Z3390,(R Z7693 u92 92),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R Z7733 u92 92),(R u65 Z22 65)⟩,⟨Z1103,(R Z5024 u112 112),Z1103,Z1103⟩,⟨Z1885,Z6002,Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z6962,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,Z7845,(R u1 Z195 1)⟩,⟨Z1339,(R (R Z5133 u78 78) u112 112),Z1339,Z1339⟩,⟨Z2055,Z6332,Z2055,Z2055⟩,⟨(R u113 Z2937 113),Z7188,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z488,(R (R Z4132 u78 78) u86 86),Z488,Z488⟩,⟨Z1501,Z5282,Z1501,Z1501⟩,⟨(R u43 Z2252 43),Z6580,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3103 u92 92),Z7435,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4636 u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 (R u16 Z1635 16) 32),Z5678,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3272,Z7537,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7754 u92 92),(R u1 Z39 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5060 u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1956,(R Z6064 u92 92),Z1956,Z1956⟩,⟨Z2746,(R Z6999 u92 92),Z2746,Z2746⟩⟩,⟨⟨(R Z268 u8 8),Z3826,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1361,(R Z5159 u78 78),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6390,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2979,Z7239,Z2979,Z2979⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4171 u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 Z1522 32),(R (R Z5319 u84 84) u86 86),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u109 Z2315 109),Z6662,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,(R Z7451 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4708 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,(R Z5745 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2527 49),Z6851,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7596 u92 92),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7777,(R u65 Z71 65)⟩,⟨Z1292,(R (R Z5079 u78 78) u84 84),Z1292,Z1292⟩,⟨Z1982,Z6118,Z1982,Z1982⟩,⟨Z2787,Z7024,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z331 72),Z3863,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1410 u92 92),(R Z5180 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,Z6442,Z2206,Z2206⟩,⟨Z2998,Z7263,Z2998,Z2998⟩⟩,⟨⟨Z593,(R (R Z4296 u84 84) u112 112),Z593,Z593⟩,⟨Z1552,(R (R Z5411 u84 84) u112 112),Z1552,Z1552⟩,⟨(R u45 Z2331 45),Z6739,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,Z7470,Z3199,Z3199⟩⟩,⟨⟨(R Z958 u23 23),(R Z4915 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z1802 43),(R Z5830 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,Z6877,Z2575,Z2575⟩,⟨Z3353,Z7623,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z7795,Z161⟩,⟨Z1314,(R (R Z5100 u78 78) u86 86),Z1314,Z1314⟩,⟨Z2020,Z6298,Z2020,Z2020⟩,⟨Z2845,Z7077,Z2845,Z2845⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1431 32),(R Z5205 u84 84),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u107 Z2235 107),(R Z6536 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3052,Z7405,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z664 109),Z4512,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,(R (R Z5501 u86 86) u112 112),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6786,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3235,Z7488,Z3235,Z3235⟩⟩,⟨⟨Z1005,(R Z4946 u84 84),Z1005,Z1005⟩,⟨Z1856,(R Z5870 u120 120),Z1856,Z1856⟩,⟨Z2647,Z6933,Z2647,Z2647⟩,⟨Z3415,Z7701,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R Z7737 u92 92),(R u65 Z26 65)⟩,⟨Z1113,Z5036,Z1113,Z1113⟩,⟨Z1889,Z6012,Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z6967,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,(R Z5137 u78 78),Z1343,Z1343⟩,⟨Z2063,Z6340,Z2063,Z2063⟩,⟨Z2949,Z7193,Z2949,Z2949⟩⟩,⟨⟨Z500,(R Z4144 u78 78),Z500,Z500⟩,⟨Z1507,(R Z5293 u112 112),Z1507,Z1507⟩,⟨(R u107 Z2276 107),Z6592,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3115 45),Z7439,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4676 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 (R u16 Z1644 16) 32),(R (R Z5698 u112 112) u120 120),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u113 Z2515 113),Z6833,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u32 Z3277 32),Z7557,(R u32 Z3277 32),(R u32 Z3277 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,(R Z7759 u92 92),(R u1 Z43 1)⟩,⟨(R u87 Z1193 87),(R Z5065 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1962,Z6072,Z1962,Z1962⟩,⟨Z2750,Z7003,Z2750,Z2750⟩⟩,⟨⟨(R Z273 u8 8),Z3830,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1369,(R Z5163 u78 78),Z1369,Z1369⟩,⟨Z2155,(R Z6412 u92 92),Z2155,Z2155⟩,⟨Z2986,Z7247,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z548 107),(R Z4178 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1528,(R (R Z5358 u84 84) u112 112),Z1528,Z1528⟩,⟨(R u109 Z2319 109),Z6694,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3182,Z7455,Z3182,Z3182⟩⟩,⟨⟨Z904,(R Z4720 u120 120),Z904,Z904⟩,⟨Z1774,(R Z5791 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z6855,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3320,Z7600,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,Z7782,(R u1 Z100 1)⟩,⟨Z1301,(R (R (R Z5084 u78 78) u84 84) u120 120),Z1301,Z1301⟩,⟨Z1988,Z6182,Z1988,Z1988⟩,⟨(R Z2810 u23 23),Z7029,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u72 Z335 72),Z3873,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1416,(R (R Z5184 u78 78) u112 112),Z1416,Z1416⟩,⟨(R u43 Z2222 43),(R Z6494 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3015 43),Z7281,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4358 u86 86),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R Z5439 u86 86) u120 120),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2335 45),Z6753,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3203,Z7476,Z3203,Z3203⟩⟩,⟨⟨(R u87 Z979 87),(R Z4919 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1827 107),(R (R Z5843 u112 112) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z6888,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3373,Z7627,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z165,Z3735,Z7803,Z165⟩,⟨Z1318,(R Z5118 u78 78),Z1318,Z1318⟩,⟨Z2034,(R Z6310 u92 92),Z2034,Z2034⟩,⟨Z2852,Z7098,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R Z5242 u112 112),Z1468,Z1468⟩,⟨(R u107 Z2239 107),(R Z6550 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3074,Z7410,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z685 16),Z4592,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u87 Z1612 87),Z5590,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2456,Z6790,Z2456,Z2456⟩,⟨Z3246,(R Z7522 u92 92),Z3246,Z3246⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4962 u86 86) u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1863,Z5956,Z1863,Z1863⟩,⟨Z2652,Z6938,Z2652,Z2652⟩,⟨Z3452,Z7708,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7721,(R u1 Z8 1)⟩,⟨(R Z1068 u23 23),Z4994,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1876,Z5978,Z1876,Z1876⟩,⟨(R Z2675 u120 120),Z6943,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z176,Z3760,Z7822,Z176⟩,⟨Z1323,(R (R Z5123 u78 78) u120 120),Z1323,Z1323⟩,⟨Z2047,Z6316,Z2047,Z2047⟩,⟨(R Z2866 u24 24),Z7139,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z466,Z4116,Z466,Z466⟩,⟨Z1493,Z5262,Z1493,Z1493⟩,⟨(R u43 Z2244 43),(R Z6564 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3089,Z7417,Z3089,Z3089⟩⟩,⟨⟨Z750,Z4612,Z750,Z750⟩,⟨Z1617,(R (R Z5643 u112 112) u120 120),Z1617,Z1617⟩,⟨(R u49 Z2499 49),Z6800,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3263,(R Z7529 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R Z7744 u92 92),(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5047 u112 112) u120 120),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u109 Z1925 109),Z6042,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),Z6988,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1354 u92 92),(R (R Z5143 u78 78) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2076,Z6350,Z2076,Z2076⟩,⟨Z2968,Z7200,Z2968,Z2968⟩⟩,⟨⟨(R Z508 u78 78),(R Z4160 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1515,(R (R Z5303 u112 112) u120 120),Z1515,Z1515⟩,⟨(R u45 Z2300 45),Z6628,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3141 109),(R Z7444 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (R Z4694 u112 112) u120 120),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5723,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6843 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u32 Z3282 32),Z7584,(R u32 Z3282 32),(R u32 Z3282 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R Z7768 u92 92),(R u65 Z64 65)⟩,⟨Z1275,(R Z5070 u78 78),Z1275,Z1275⟩,⟨Z1970,Z6088,Z1970,Z1970⟩,⟨Z2768,Z7008,Z2768,Z2768⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3848,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1398,(R (R Z5168 u78 78) u120 120),Z1398,Z1398⟩,⟨Z2196,Z6422,Z2196,Z2196⟩,⟨Z2991,(R Z7255 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z558 107),(R Z4188 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 Z1533 32),(R Z5387 u84 84),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u109 Z2324 109),Z6716,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3189,Z7460,Z3189,Z3189⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z4906 u78 78) u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1780,(R Z5802 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6869,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3326,Z7608,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,Z7787,(R u65 Z125 65)⟩,⟨Z1307,(R (R Z5090 u78 78) u86 86),Z1307,Z1307⟩,⟨Z1993,Z6214,Z1993,Z1993⟩,⟨(R u87 Z2831 87),Z7035,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u72 Z383 72),Z3878,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1422,(R (R Z5189 u78 78) u120 120),Z1422,Z1422⟩,⟨(R u107 Z2227 107),Z6518,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),Z7289,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 Z625 45),Z4468,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u32 Z1575 32),(R (R Z5459 u86 86) u112 112),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2360 109),Z6763,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3208,Z7481,Z3208,Z3208⟩⟩,⟨⟨Z992,Z4934,Z992,Z992⟩,⟨Z1840,(R (R Z5863 u112 112) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z6906,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3384,(R Z7688 u92 92),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7729,(R u65 Z19 65)⟩,⟨Z1100,(R Z5007 u112 112),Z1100,Z1100⟩,⟨Z1882,Z5994,Z1882,Z1882⟩,⟨(R (R Z2679 u84 84) u120 120),Z6953,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z185 72),Z3765,Z7836,(R u72 Z185 72)⟩,⟨Z1327,(R Z5129 u78 78),Z1327,Z1327⟩,⟨Z2051,Z6326,Z2051,Z2051⟩,⟨(R u113 Z2921 113),Z7144,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z483,(R (R Z4126 u78 78) u84 84),Z483,Z483⟩,⟨Z1497,Z5278,Z1497,Z1497⟩,⟨(R u43 Z2249 43),Z6572,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3100 u92 92),Z7421,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z774 u80 80),Z4626,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5660,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2508 113),Z6805,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u32 Z3268 32),Z7534,(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R Z7749 u92 92),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5052 u120 120),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨Z2734,(R Z6995 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1358,(R Z5147 u78 78),Z1358,Z1358⟩,⟨(R (R Z2096 u112 112) u120 120),Z6378,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2975,Z7222,Z2975,Z2975⟩⟩,⟨⟨Z512,(R Z4168 u78 78),Z512,Z512⟩,⟨Z1519,(R Z5307 u120 120),Z1519,Z1519⟩,⟨(R u45 Z2312 45),Z6646,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3150 109),(R Z7448 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4702 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5741,Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6848,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7592 u92 92),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7774,(R u65 Z68 65)⟩,⟨Z1284,(R (R Z5075 u78 78) u84 84),Z1284,Z1284⟩,⟨Z1976,Z6100,Z1976,Z1976⟩,⟨(R (R Z2783 u86 86) u120 120),Z7021,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z328 72),Z3860,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1407 u92 92),(R (R Z5174 u78 78) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2203,Z6434,Z2203,Z2203⟩,⟨Z2995,Z7259,Z2995,Z2995⟩⟩,⟨⟨(R u16 Z577 16),(R Z4280 u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1538,(R (R (R Z5408 u84 84) u112 112) u120 120),Z1538,Z1538⟩,⟨(R u109 Z2328 109),Z6725,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3196,Z7466,Z3196,Z3196⟩⟩,⟨⟨(R Z934 u86 86),(R Z4912 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u43 Z1789 43),(R Z5819 u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6873,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3341,Z7618,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,Z7791,(R u65 Z130 65)⟩,⟨Z1311,(R (R (R Z5097 u78 78) u86 86) u112 112),Z1311,Z1311⟩,⟨Z2006,Z6230,Z2006,Z2006⟩,⟨Z2841,Z7071,Z2841,Z2841⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3882,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u32 Z1426 32),(R Z5199 u84 84),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 Z2232 107),Z6530,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),(R Z7401 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4494 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1582 32),(R (R Z5494 u86 86) u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6783 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3220,Z7485,Z3220,Z3220⟩⟩,⟨⟨Z999,(R Z4940 u84 84),Z999,Z999⟩,⟨Z1851,(R Z5867 u112 112),Z1851,Z1851⟩,⟨Z2639,Z6915,Z2639,Z2639⟩,⟨Z3403,(R Z7695 u92 92),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R Z7734 u92 92),(R u65 Z23 65)⟩,⟨Z1104,(R Z5031 u112 112),Z1104,Z1104⟩,⟨Z1886,Z6005,Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z6963,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,Z7847,(R u1 Z200 1)⟩,⟨Z1340,(R (R Z5134 u78 78) u120 120),Z1340,Z1340⟩,⟨Z2057,Z6334,Z2057,Z2057⟩,⟨Z2942,Z7189,Z2942,Z2942⟩⟩,⟨⟨Z489,(R Z4138 u78 78),Z489,Z489⟩,⟨Z1503,(R Z5287 u112 112),Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z6582,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3104 u92 92),Z7436,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4648,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 (R u16 Z1637 16) 32),Z5685,(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u113 Z2512 113),Z6814,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u32 Z3273 32),Z7538,(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7755 u92 92),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5061 u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1959,Z6066,Z1959,Z1959⟩,⟨Z2747,(R Z7000 u92 92),Z2747,Z2747⟩⟩,⟨⟨(R Z269 u8 8),Z3827,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1362,(R (R Z5160 u78 78) u112 112),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6400,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2983,Z7243,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4172 u78 78) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1523 32),(R (R (R Z5322 u84 84) u86 86) u112 112),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 Z2316 109),Z6674,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3179,(R Z7452 u92 92),Z3179,Z3179⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4712 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R Z5746 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z6852,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,Z7597,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z7778,Z87⟩,⟨Z1293,(R (R Z5080 u78 78) u84 84),Z1293,Z1293⟩,⟨Z1985,Z6136,Z1985,Z1985⟩,⟨Z2790,Z7026,Z2790,Z2790⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3864,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R Z1411 u92 92),(R Z5181 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2212 43),Z6444,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7264,Z2999,Z2999⟩⟩,⟨⟨Z606,(R Z4308 u84 84),Z606,Z606⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R Z5413 u84 84) u120 120),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2332 45),Z6742,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3200,Z7473,Z3200,Z3200⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4916 u78 78) u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1815 107),(R Z5833 u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z6880,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3357,Z7624,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3718,Z7796,(R Z162 u8 8)⟩,⟨Z1315,(R (R Z5101 u78 78) u86 86),Z1315,Z1315⟩,⟨Z2021,Z6300,Z2021,Z2021⟩,⟨Z2846,Z7078,Z2846,Z2846⟩⟩,⟨⟨Z429,Z3886,Z429,Z429⟩,⟨(R u32 Z1432 32),(R (R Z5217 u86 86) u112 112),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u107 Z2236 107),(R Z6540 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3065,Z7406,Z3065,Z3065⟩⟩,⟨⟨(R Z665 u78 78),(R Z4534 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1609 87),(R (R Z5502 u86 86) u112 112),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6787,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3236,Z7492,Z3236,Z3236⟩⟩,⟨⟨Z1009,(R (R Z4947 u84 84) u112 112),Z1009,Z1009⟩,⟨Z1858,(R Z5871 u120 120),Z1858,Z1858⟩,⟨Z2648,Z6935,Z2648,Z2648⟩,⟨Z3417,Z7703,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7738 u92 92),(R u65 Z27 65)⟩,⟨Z1114,(R Z5037 u112 112),Z1114,Z1114⟩,⟨Z1890,Z6014,Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z6968,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,(R Z5139 u78 78),Z1350,Z1350⟩,⟨Z2066,Z6342,Z2066,Z2066⟩,⟨Z2958,Z7195,Z2958,Z2958⟩⟩,⟨⟨Z501,(R Z4146 u78 78),Z501,Z501⟩,⟨Z1509,(R Z5294 u120 120),Z1509,Z1509⟩,⟨(R u107 Z2277 107),Z6594,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),Z7440,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4678 u120 120),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 (R Z1647 u24 24) 32),(R Z5699 u112 112),(R u32 (R Z1647 u24 24) 32),(R u32 (R Z1647 u24 24) 32)⟩,⟨(R u113 Z2516 113),Z6837,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3278,Z7558,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R Z7761 u92 92),(R u1 Z44 1)⟩,⟨(R u87 Z1200 87),(R Z5066 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1964,Z6074,Z1964,Z1964⟩,⟨Z2754,Z7004,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z277 72),Z3831,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1371,(R Z5164 u78 78),Z1371,Z1371⟩,⟨Z2175,Z6414,Z2175,Z2175⟩,⟨Z2987,(R Z7248 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u107 Z551 107),(R Z4180 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1529,(R Z5360 u84 84),Z1529,Z1529⟩,⟨(R u109 Z2320 109),Z6696,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3184,Z7456,Z3184,Z3184⟩⟩,⟨⟨Z905,Z4724,Z905,Z905⟩,⟨Z1775,(R Z5792 u120 120),Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z6856,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3321,Z7601,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,Z7783,(R u1 Z104 1)⟩,⟨Z1302,(R (R Z5085 u78 78) u84 84),Z1302,Z1302⟩,⟨Z1989,(R Z6194 u92 92),Z1989,Z1989⟩,⟨(R Z2811 u23 23),Z7030,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3874,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1417,(R (R Z5185 u78 78) u112 112),Z1417,Z1417⟩,⟨(R u43 Z2223 43),(R Z6496 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),Z7282,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4360 u86 86),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1570 u78 78) u86 86),(R Z5440 u86 86),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u45 Z2336 45),Z6755,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3204,Z7477,Z3204,Z3204⟩⟩,⟨⟨(R u87 Z980 87),(R Z4920 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1828 107),(R Z5849 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z6892,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3375,Z7628,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3739,Z7810,(R Z166 u8 8)⟩,⟨Z1319,(R Z5119 u78 78),Z1319,Z1319⟩,⟨Z2041,(R Z6312 u92 92),Z2041,Z2041⟩,⟨Z2854,Z7103,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,Z5247,Z1471,Z1471⟩,⟨(R u107 Z2240 107),(R Z6552 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3075,Z7412,Z3075,Z3075⟩⟩,⟨⟨Z688,Z4596,Z688,Z688⟩,⟨(R u87 Z1613 87),(R Z5593 u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2490 49),Z6791,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3258,(R Z7523 u92 92),Z3258,Z3258⟩⟩,⟨⟨Z1042,Z4979,Z1042,Z1042⟩,⟨Z1866,Z5962,Z1866,Z1866⟩,⟨Z2653,Z6939,Z2653,Z2653⟩,⟨Z3460,Z7710,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7724,(R u1 Z9 1)⟩,⟨(R u87 Z1082 87),(R Z4997 u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1877,Z5986,Z1877,Z1877⟩,⟨(R (R Z2676 u84 84) u120 120),Z6944,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z178 72),Z3761,Z7823,(R u72 Z178 72)⟩,⟨Z1324,(R Z5124 u78 78),Z1324,Z1324⟩,⟨Z2048,Z6318,Z2048,Z2048⟩,⟨Z2893,Z7140,Z2893,Z2893⟩⟩,⟨⟨Z475,Z4120,Z475,Z475⟩,⟨Z1494,(R Z5263 u112 112),Z1494,Z1494⟩,⟨(R u43 Z2245 43),(R Z6566 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3090,Z7418,Z3090,Z3090⟩⟩,⟨⟨Z762,Z4616,Z762,Z762⟩,⟨(R u87 Z1618 87),(R Z5645 u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3264,(R Z7530 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R Z7746 u92 92),(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5048 u112 112),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u109 Z1930 109),Z6044,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),Z6990,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3818,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1355 u92 92),(R (R Z5144 u78 78) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u72 Z2079 72),(R Z6364 u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2970,Z7201,Z2970,Z2970⟩⟩,⟨⟨Z509,(R Z4162 u78 78),Z509,Z509⟩,⟨Z1516,(R Z5304 u112 112),Z1516,Z1516⟩,⟨(R u45 Z2301 45),Z6630,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3143 109),(R Z7445 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4696 u112 112) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z5730,Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z6844 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u32 Z3283 32),Z7586,(R u32 Z3283 32),(R u32 Z3283 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z7770,(R u65 Z65 65)⟩,⟨Z1276,(R Z5071 u78 78),Z1276,Z1276⟩,⟨Z1972,Z6090,Z1972,Z1972⟩,⟨Z2777,Z7012,Z2777,Z2777⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3854,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1399,(R Z5170 u78 78),Z1399,Z1399⟩,⟨Z2199,Z6426,Z2199,Z2199⟩,⟨Z2992,(R Z7256 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z559,(R Z4234 u112 112),Z559,Z559⟩,⟨(R u32 Z1534 32),(R Z5394 u84 84),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2325 109),Z6718,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3191,Z7462,Z3191,Z3191⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4908 u78 78),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1781,(R (R Z5807 u112 112) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6870,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3328,Z7612,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,Z7788,(R u65 Z126 65)⟩,⟨Z1308,(R (R Z5091 u78 78) u86 86),Z1308,Z1308⟩,⟨Z1994,Z6218,Z1994,Z1994⟩,⟨(R u87 Z2832 87),Z7036,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3879,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1423,(R Z5190 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2228 107),Z6520,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),Z7292,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z628 45),Z4478,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u32 Z1576 32),(R (R Z5460 u86 86) u120 120),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2361 109),Z6779,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3209,Z7482,Z3209,Z3209⟩⟩,⟨⟨Z993,Z4935,Z993,Z993⟩,⟨Z1841,(R (R Z5864 u112 112) u120 120),Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R Z6907 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3385,(R Z7689 u92 92),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7730,(R u65 Z20 65)⟩,⟨Z1101,Z5009,Z1101,Z1101⟩,⟨Z1883,Z5996,Z1883,Z1883⟩,⟨(R (R Z2680 u84 84) u120 120),Z6960,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),Z3767,Z7841,(R Z191 u84 84)⟩,⟨Z1330,(R Z5130 u78 78),Z1330,Z1330⟩,⟨Z2052,Z6328,Z2052,Z2052⟩,⟨(R u113 Z2928 113),Z7163,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z484,(R (R Z4128 u78 78) u84 84),Z484,Z484⟩,⟨Z1498,(R Z5280 u112 112),Z1498,Z1498⟩,⟨(R u43 Z2250 43),Z6574,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3101 u92 92),Z7422,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z775 u80 80),Z4628,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 (R u16 Z1631 16) 32),Z5662,(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3269,Z7535,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7752 u92 92),(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5057 u78 78) u84 84),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1949,Z6058,Z1949,Z1949⟩,⟨Z2737,(R Z6996 u92 92),Z2737,Z2737⟩⟩,⟨⟨Z257,Z3824,Z257,Z257⟩,⟨(R Z1359 u92 92),(R Z5157 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6384,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2976,Z7226,Z2976,Z2976⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4169 u78 78) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u32 Z1520 32),(R Z5308 u120 120),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3151 109),(R Z7449 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4704 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z5743 u112 112) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6849,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7593 u92 92),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7775,(R u65 Z69 65)⟩,⟨Z1286,(R (R Z5076 u78 78) u84 84),Z1286,Z1286⟩,⟨Z1979,Z6110,Z1979,Z1979⟩,⟨(R (R Z2784 u86 86) u120 120),Z7022,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3861,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R Z1408 u92 92),(R (R Z5178 u78 78) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2204,Z6436,Z2204,Z2204⟩,⟨Z2996,Z7260,Z2996,Z2996⟩⟩,⟨⟨Z579,(R Z4284 u84 84),Z579,Z579⟩,⟨Z1539,(R (R Z5409 u84 84) u112 112),Z1539,Z1539⟩,⟨Z2329,Z6727,Z2329,Z2329⟩,⟨Z3197,Z7467,Z3197,Z3197⟩⟩,⟨⟨Z936,(R Z4913 u78 78),Z936,Z936⟩,⟨(R u43 Z1792 43),(R Z5823 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),Z6874,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3351,Z7619,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z7792,Z139⟩,⟨Z1312,(R (R (R Z5098 u78 78) u86 86) u120 120),Z1312,Z1312⟩,⟨Z2017,Z6232,Z2017,Z2017⟩,⟨Z2842,(R Z7072 u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3883,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1428,(R (R Z5203 u84 84) u112 112),Z1428,Z1428⟩,⟨(R u107 Z2233 107),Z6532,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),Z7402,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4496 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,(R (R (R Z5499 u86 86) u112 112) u120 120),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6784,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3232,Z7486,Z3232,Z3232⟩⟩,⟨⟨Z1003,(R Z4943 u84 84),Z1003,Z1003⟩,⟨Z1852,(R Z5868 u112 112),Z1852,Z1852⟩,⟨Z2645,Z6916,Z2645,Z2645⟩,⟨Z3412,(R Z7696 u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R Z7735 u92 92),(R u65 Z24 65)⟩,⟨Z1105,(R Z5032 u120 120),Z1105,Z1105⟩,⟨Z1887,Z6006,Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z6965,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,Z7848,(R u1 Z206 1)⟩,⟨Z1341,(R Z5135 u78 78),Z1341,Z1341⟩,⟨Z2060,Z6336,Z2060,Z2060⟩,⟨Z2946,Z7191,Z2946,Z2946⟩⟩,⟨⟨Z495,(R Z4140 u78 78),Z495,Z495⟩,⟨Z1504,(R Z5288 u120 120),Z1504,Z1504⟩,⟨(R u107 Z2271 107),Z6586,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3105,Z7437,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z781 16),(R Z4656 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u32 Z1638 32),(R Z5688 u112 112),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2513 113),Z6817,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u32 Z3274 32),Z7552,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7757 u92 92),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5062 u78 78),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1960,Z6068,Z1960,Z1960⟩,⟨Z2748,Z7001,Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),Z3828,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1365,(R (R Z5161 u78 78) u120 120),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6406,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2984,Z7244,Z2984,Z2984⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4174 u78 78) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1525,(R (R Z5347 u84 84) u112 112),Z1525,Z1525⟩,⟨(R u109 Z2317 109),Z6676,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3180,Z7453,Z3180,Z3180⟩⟩,⟨⟨Z883,(R Z4714 u120 120),Z883,Z883⟩,⟨Z1771,Z5750,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z6853,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3318,Z7598,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z7779,(R u1 Z89 1)⟩,⟨Z1296,(R (R Z5082 u78 78) u84 84),Z1296,Z1296⟩,⟨Z1986,Z6174,Z1986,Z1986⟩,⟨Z2795,Z7027,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z333 72),Z3866,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1412,(R Z5182 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z6446,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3005 43),Z7267,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4350 u86 86) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1567 u86 86) u96 96),(R Z5435 u86 86),(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨(R u45 Z2333 45),Z6743,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3201,Z7474,Z3201,Z3201⟩⟩,⟨⟨Z960,(R (R Z4917 u78 78) u120 120),Z960,Z960⟩,⟨(R u107 Z1818 107),(R Z5834 u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),Z6883,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3359,Z7625,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3719,Z7797,(R Z163 u8 8)⟩,⟨Z1316,(R Z5115 u78 78),Z1316,Z1316⟩,⟨Z2023,Z6306,Z2023,Z2023⟩,⟨Z2848,Z7081,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z434 65),(R Z4050 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1466,(R (R Z5218 u86 86) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2237 107),(R Z6542 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3067,Z7407,Z3067,Z3067⟩⟩,⟨⟨(R u16 Z682 16),(R Z4536 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1610,(R (R Z5503 u86 86) u120 120),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6788,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3238,(R Z7512 u92 92),Z3238,Z3238⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4949 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1861,Z5872,Z1861,Z1861⟩,⟨Z2650,(R Z6936 u92 92),Z2650,Z2650⟩,⟨Z3418,Z7704,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R Z7739 u92 92),(R u65 Z28 65)⟩,⟨Z1115,(R Z5042 u112 112),Z1115,Z1115⟩,⟨(R u45 Z1892 45),Z6018,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z6969,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1351,(R Z5140 u78 78),Z1351,Z1351⟩,⟨(R Z2072 u8 8),Z6344,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2959,Z7196,Z2959,Z2959⟩⟩,⟨⟨Z505,(R Z4148 u78 78),Z505,Z505⟩,⟨Z1510,(R Z5298 u112 112),Z1510,Z1510⟩,⟨(R u107 Z2278 107),Z6598,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3134 109),Z7441,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4680 u120 120),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5700 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6839 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u32 Z3279 32),Z7559,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R Z7762 u92 92),(R u1 Z45 1)⟩,⟨Z1254,(R Z5067 u78 78),Z1254,Z1254⟩,⟨Z1966,Z6078,Z1966,Z1966⟩,⟨Z2755,Z7005,Z2755,Z2755⟩⟩,⟨⟨(R u72 Z286 72),Z3842,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1383,(R Z5165 u78 78),Z1383,Z1383⟩,⟨Z2176,Z6416,Z2176,Z2176⟩,⟨Z2988,(R Z7250 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u107 Z554 107),(R Z4182 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 Z1530 32),(R (R Z5368 u84 84) u112 112),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2321 109),Z6700,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3185,Z7457,Z3185,Z3185⟩⟩,⟨⟨Z906,Z4732,Z906,Z906⟩,⟨Z1777,Z5793,Z1777,Z1777⟩,⟨(R u113 Z2549 113),Z6857,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3322,Z7602,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z7784,(R u65 Z115 65)⟩,⟨Z1304,(R (R Z5086 u78 78) u84 84),Z1304,Z1304⟩,⟨Z1990,Z6198,Z1990,Z1990⟩,⟨(R Z2812 u23 23),Z7031,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z341,Z3875,Z341,Z341⟩,⟨(R u32 Z1418 32),(R (R Z5186 u78 78) u112 112),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u43 Z2224 43),Z6498,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3028 107),Z7284,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4424,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R Z5449 u86 86) u112 112),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2337 45),Z6758,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,Z7478,Z3205,Z3205⟩⟩,⟨⟨Z982,Z4926,Z982,Z982⟩,⟨(R u107 Z1830 107),(R (R Z5853 u112 112) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),Z6896,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3378,Z7629,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3756,Z7811,(R Z167 u8 8)⟩,⟨Z1320,(R Z5120 u78 78),Z1320,Z1320⟩,⟨Z2043,Z6313,Z2043,Z2043⟩,⟨Z2857,Z7126,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z449 65),(R Z4102 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,(R Z5253 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R Z6554 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,(R Z7413 u92 92),Z3077,Z3077⟩⟩,⟨⟨Z696,Z4600,Z696,Z696⟩,⟨Z1614,Z5595,Z1614,Z1614⟩,⟨(R u49 Z2491 49),Z6792,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3260,(R Z7525 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z1064 u23 23),(R Z4986 u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1869,Z5970,Z1869,Z1869⟩,⟨Z2654,Z6940,Z2654,Z2654⟩,⟨Z3488,Z7711,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30335 ok30335)
