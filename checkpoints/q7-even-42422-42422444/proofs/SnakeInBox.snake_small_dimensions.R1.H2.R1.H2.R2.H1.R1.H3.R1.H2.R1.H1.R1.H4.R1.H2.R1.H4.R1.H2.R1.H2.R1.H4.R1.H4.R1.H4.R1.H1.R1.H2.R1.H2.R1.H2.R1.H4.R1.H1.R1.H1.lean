import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s39889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 882790196339834906) (lf 57349)) (node (lf 10625756950164884652048) (lf 131950724382822) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106338197510) (lf 4832313388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 9372026978707803340900) (lf 1876069) (lf 1876069))) (node (node (lf 684626317392527492) (lf 3375473) (lf 999906876395864132) (lf 684626317392527492)) (node (lf 7046766631) (lf 9150404799263056248856) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 8633995060882726027318) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 7010528434717234380808) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 1080947482781679640) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688749) (lf 1116985074618007580) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531270608053633044) (lf 1080987063388209210) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 7231844329804901122060) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 1080963975187660854) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 7822239234749645635624) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 1008918473562914892) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 7453367392674450538516) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597573) (lf 3391829) (lf 7305658340891777351716) (lf 1597573)) (node (lf 12013838499) (lf 83565836730392) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 954875276826345516) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616103) (lf 972891876976427088) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 3506553) (lf 42334217805837) (lf 42334217805837)) (node (lf 792726454291169416) (lf 1053925882802536472) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 8855419040162426601526) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485263) (lf 882780300735184904) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 9328967708) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1116992771199516700) (lf 1466419) (lf 1466419)) (node (lf 16577667271) (lf 981896874993221704) (lf 16577667271) (lf 16577667271)) (node (lf 1040507) (lf 8781415867995595816972) (lf 1040507) (lf 1040507))) (node (node (lf 972865490711134344) (lf 116553870278667) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1144019320927797406) (lf 1008898681950765096) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12913288357382577569822) (lf 9150593983432754987092) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227941) (lf 7305604289999667413014) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 936838889426518052) (lf 4630683653)) (node (lf 125905424130211) (lf 756688305114120216) (lf 125905424130211) (lf 125905424130211)) (node (lf 99740291233317385855918090) (lf 1144039658134208556) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642341) (lf 7305577260705321746440) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (node (lf 128654538793098) (lf 9150539907251877609496) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085573325) (lf 1116992771199909942) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 6272559594774731063308) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 116558434312338) (lf 1116985074618007559) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638307680295) (lf 1026937269984591900) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1026940568519524424) (lf 1777753) (lf 1777753)) (node (lf 140204243271870) (lf 6051225691885624573972) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143888187405) (lf 1117004865827602443) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 9150539916047970631720) (lf 15235342531) (lf 15235342531)) (node (lf 17114587295) (lf 8634085152666482901082) (lf 17114587295) (lf 17114587295)) (node (lf 3244337) (lf 7305766419586253045782) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3424615) (lf 7674728333653995716650) (lf 1122439)) (node (lf 100616656707747) (lf 981868287690637336) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388921925) (lf 1116992771199549494) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 7969687068957837836296) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 83567715745803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 9150611964845915668504) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 136347495497786) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 7969669056758351577100) (lf 811059) (lf 811059))) (node (node (lf 12282159251) (lf 100059450884107) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1117021358502264860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 128649974825032) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 7969714097152671875092) (lf 3326217) (lf 3326217))) (node (node (lf 10805829787) (lf 123154362843232) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 1116985074618515496) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958062240) (lf 9371972933313251541088) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359035) (lf 6272631660065350516762) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3408201) (lf 909811794104107034) (lf 548869)) (node (lf 123705863954585) (lf 1080992562758418538) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933166964805) (lf 136347495383084) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727339044) (lf 1144042956669141094) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1138699) (lf 3482023) (lf 972886378143219782) (lf 1138699)) (node (lf 57727649128485) (lf 954846689523875864) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 8043735279319965663286) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574799) (lf 8191120055436793167880) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027202705) (lf 1116976279800709144) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126824) (lf 125351036813340) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 117112149942421) (lf 1080989262411497530) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 7969714092754625363980) (lf 2089207) (lf 2089207))) (node (node (lf 84122774184073) (lf 1144014369970962486) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732412989545260630046) (lf 819747498003709992) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489244874) (lf 9371972922318135263308) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391773) (lf 7969885233938512265236) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3539285) (lf 7674611236765148987428) (lf 1335435)) (node (lf 15235080355) (lf 918817891967795224) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1117004865827602476) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118798918) (lf 5682227753418909384712) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017453136398098442) (lf 3375485) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768366002312) (lf 7822338305145354944536) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040845519) (lf 1008906378935009334) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317913600174) (lf 7674755336560062316552) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1946329107) (lf 136347495137291) (lf 1946329107) (lf 1946329107)) (node (lf 3959840803) (lf 136347495383068) (lf 3959840803) (lf 3959840803)) (node (lf 14967005335) (lf 1053954470104891464) (lf 14967005335) (lf 14967005335)) (node (lf 3113082) (lf 7674728317161321299980) (lf 3113082) (lf 3113082))) (node (node (lf 50031738740763) (lf 123151745351691) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 1080956277062434856) (lf 1450145) (lf 1450145)) (node (lf 123710025195679) (lf 9371972926716181774420) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 8781343815899115896854) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 7305703377987562766374) (lf 11074084997)) (node (lf 1026913085091496068) (lf 8264898033328603856920) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129206509478091) (lf 1117021358502264876) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500738601) (lf 5903633718300100444168) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 83571943637016) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 981868288496320536) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 9371999931821271629878) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175186096) (lf 7305577262904345001996) (lf 16175186096) (lf 16175186096))) (node (node (lf 1237015) (lf 100064886702124) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1053962166686400540) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 1117012562409111624) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305586188) (lf 1026937272601968724) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55530505150531) (lf 9150566937645734903848) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018337) (lf 9371972930014716657754) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 7969903249436533407766) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3309929) (lf 8781587021274110623786) (lf 1122313)) (node (lf 819747502366670982) (lf 1116976278525018136) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1495239061920104516) (lf 981884780365283382) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13355992209000575352874) (lf 6125057697579801018376) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 3288473613) (lf 954846693215076376) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 1116976278525493272) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1053954470104891450) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 100064886849590) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120623145) (lf 92362869407784) (lf 8120623145) (lf 8120623145)) (node (lf 15101272217) (lf 1080992560946430024) (lf 15101272217) (lf 15101272217)) (node (lf 3211535) (lf 7010501419716539875348) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 1117015860944044039) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 9372062974519473537064) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 8855491120846208843872) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 738675008263716890) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 1071941381092343834) (lf 286739)) (node (lf 15100813457) (lf 1117024658043895920) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874311) (lf 119852807815212) (lf 57729796874311) (lf 57729796874311)) (node (lf 125909316706469) (lf 9150666053121420951658) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 614411) (lf 3473779) (lf 1071971067906293840) (lf 614411)) (node (lf 3288670217) (lf 1080947480969297944) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 8634031089679745056822) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 7453277314084833198088) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812127763) (lf 100064886702108) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 918834384642424860) (lf 11879702697) (lf 11879702697)) (node (lf 972894631594852500) (lf 136347495743546) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147481) (lf 7674584201973245181964) (lf 8121147481) (lf 8121147481))) (node (node (lf 119307280507017) (lf 6845579275) (lf 119307280507017) (lf 119307280507017)) (node (lf 96114251522628260181950494) (lf 9371765736944066543656) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999919527894007962) (lf 9150666036628746534988) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522845) (lf 972858890352525332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3342681) (lf 7305703376888051138596) (lf 1597603)) (node (lf 1351717) (lf 1026904284635299864) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1144030862041055276) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 7453115184498247565320) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112159850864778) (lf 3473789) (lf 112159850864778) (lf 112159850864778)) (node (lf 32438613270563) (lf 8855355973274968883224) (lf 32438613270563) (lf 32438613270563)) (node (lf 53331750395977) (lf 9371954895824997842998) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 972852293282758664) (lf 1974385) (lf 1974385))) (node (node (lf 5704458261) (lf 819747500218302504) (lf 5704458261) (lf 5704458261)) (node (lf 100067571941522) (lf 123151745351708) (lf 100067571941522) (lf 100067571941522)) (node (lf 16577716375) (lf 1008922871206674504) (lf 16577716375) (lf 16577716375)) (node (lf 14093884496544902529086) (lf 936825695286984716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86871821664394) (lf 9328967752) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033730115) (lf 8412634124301227360296) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862863) (lf 1144030862041202772) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 7453250300183650320406) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 882796793409601574) (lf 13221601413)) (node (lf 1368103) (lf 8855193843688383250456) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 918834384642457654) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129453998121) (lf 7969669054559328321544) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1433739) (lf 83572212203544) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 8412724187497681911832) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322190992) (lf 112155286896698) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007735) (lf 8191020978444014092300) (lf 1007735) (lf 1007735))) (node (node (lf 10256632912558071889926) (lf 123154631229484) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505322663) (lf 1053965465221333020) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287234073) (lf 1080987063388209224) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 8781343814799604269076) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 1117009265149542484) (lf 4228128799) (lf 4228128799)) (node (lf 42336097181701) (lf 8855446054063609479208) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457315872) (lf 8855491117547673960538) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506485) (lf 6051252716781923729434) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 882809987549134910) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 7527091320773662916632) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 1053942375476953142) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 7453223270889304653832) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 1008889888475185176) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 9372062965723380514840) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 1117009263874179130) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 981884783385329718) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120508441) (lf 1008898681950535720) (lf 8120508441) (lf 8120508441)) (node (lf 1117015867454554264) (lf 1144046255204073544) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326223) (lf 7010510426915794632724) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 1144037459715145824) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 981884780365135916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778806307) (lf 9372026976508780085344) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 7305676349792728727578) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7969930276531855818784) (lf 1106053)) (node (lf 2885984291) (lf 1144050653854679160) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 128649974579244) (lf 57729259986953) (lf 57729259986953)) (node (lf 125909249589412) (lf 936825696562053132) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1663115) (lf 3408249) (lf 1663115) (lf 1663115)) (node (lf 97318121824421) (lf 981868287690866712) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448519) (lf 8265123229802647207990) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 7305793433487435923464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161191059) (lf 123151744991239) (lf 14161191059) (lf 14161191059)) (node (lf 16174686377) (lf 1026920777309929500) (lf 16174686377) (lf 16174686377)) (node (lf 14564352199) (lf 1117024657037197370) (lf 14564352199) (lf 14564352199)) (node (lf 2040054) (lf 7453250294686092181516) (lf 2040054) (lf 2040054))) (node (node (lf 720660063086346376) (lf 136347495383051) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17114325167) (lf 1116985074618155048) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701855) (lf 8412724220483030745172) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277089) (lf 6051225692985136201750) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 8781442902787499622436) (lf 2483101701)) (node (lf 6778331173) (lf 1143997876691763224) (lf 6778331173) (lf 6778331173)) (node (lf 58829979623499) (lf 1080987063388209196) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 5682263782215928414216) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8412670144302153367576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843385361) (lf 9150611981338590085174) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 5682263784414951669772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108257235091) (lf 1026913083346157608) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 131948912115740) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060246) (lf 1080980466318344264) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 140204310388959) (lf 6124994653782087483412) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981871590588432522) (lf 136348770959432) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 8265096200508301541416) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 9150666041026793046100) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 8781415873493153955862) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3506533) (lf 7969786166841337839658) (lf 73735)) (node (lf 88859811084653856798556166) (lf 83566776385560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 1026920777309962294) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 108807456308923179341512744) (lf 6272586614173472079880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1695879) (lf 819738704393715736) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 9150593950447406153752) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 125351037042746) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1007715) (lf 6272568601973985820684) (lf 1007715) (lf 1007715))) (node (node (lf 10268893331) (lf 136347495268359) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161190) (lf 1117018059967332380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691900407449987481624) (lf 1053967664244621384) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3178761) (lf 7231844334202947633172) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 119856096395354) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 8855464068462118993960) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 9372063002007264231514) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211577) (lf 7305631313796454940698) (lf 3211577) (lf 3211577)))) (node (node (node (lf 92918464454789) (lf 3162479) (lf 909834883848290372) (lf 92918464454789)) (node (lf 3288670247) (lf 8412535036313332006936) (lf 3288670247) (lf 3288670247)) (node (lf 936861435992506508) (lf 7822338321638029361206) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857655943338) (lf 6494001586253917896712) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10805715085) (lf 83571944243224) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 92363808899100) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 1117012562409111610) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 693631315408535564) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 1026920779927552054) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 1144006672784916520) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002698) (lf 9150539935839179931724) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 7231916391796985692180) (lf 3277079) (lf 3277079))) (node (node (lf 18143888220177) (lf 1117018059967332359) (lf 18143888220177) (lf 18143888220177)) (node (lf 12027628456416746422278) (lf 1053942375476805676) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 1144039658134224996) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 7305766421785276301338) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 7969885237237047148570) (lf 90117)) (node (lf 10625756950164884619280) (lf 136348502524006) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893165251) (lf 112155286781996) (lf 13893165251) (lf 13893165251)) (node (lf 55531981545509) (lf 9372063007504822370404) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 756683911430455428) (lf 3408241) (lf 1071964470836527172) (lf 756683911430455428)) (node (lf 57727112241161) (lf 9371765728147973521432) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 8855355989767643299894) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 7305676339897124077576) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940553) (lf 1116976278524854279) (lf 14026940553) (lf 14026940553)) (node (lf 26941055115281) (lf 4832198684) (lf 26941055115281) (lf 26941055115281)) (node (lf 1531272257522401300) (lf 1117015860944044090) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114800375) (lf 7305631306099873546252) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972959257) (lf 1080963975456096310) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 8043600163634562908200) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 9150593979034708475980) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 7674728321559367811092) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3424597) (lf 747687705076613156) (lf 1204359)) (node (lf 15235063971) (lf 819738698689249304) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 1008918473160097836) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273252903) (lf 114357464531024) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768366002340) (lf 1080947480969412632) (lf 96768366002340) (lf 96768366002340)) (node (lf 16040714443) (lf 9150566945342316298294) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485231) (lf 7674737322161552801800) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161240211) (lf 128652189450268) (lf 14161240211) (lf 14161240211)) (node (lf 450611) (lf 1144014369366392860) (lf 450611) (lf 450611)) (node (lf 14564253847) (lf 1008918473160097864) (lf 14564253847) (lf 14564253847)) (node (lf 1007723) (lf 7969786150348663422988) (lf 1007723) (lf 1007723))) (node (node (lf 972865490711117960) (lf 116557561364552) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564849) (lf 1026913080728682536) (lf 1564849) (lf 1564849)) (node (lf 15101321435) (lf 9371954912317672259668) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 7453178242589612261398) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3293535) (lf 972867686445547556) (lf 4630814725)) (node (lf 125905424130181) (lf 7527028270378879615000) (lf 125905424130181) (lf 125905424130181)) (node (lf 99740291233317385788735498) (lf 131948912361516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227529) (lf 7674512142180183867400) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723245044590002182) (lf 100064886702087) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128654337392778) (lf 9371900836136794882072) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178595533) (lf 1144014369366786102) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 6493920523659648335884) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 954846693886673028) (lf 1116985075625295912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 1117009263874179100) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 119853613269064) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243140798) (lf 6272586620770541846548) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1279039888305635348) (lf 1117004867103031372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 9371900844932887904296) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161129118) (lf 9150593986731289870426) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260721) (lf 7453367393773962166294) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3457383) (lf 882798992432857130) (lf 1237127)) (node (lf 100617059377319) (lf 1008889885857513496) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921869) (lf 1144014369366425654) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 8191047997842755108872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 83572212432920) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 9371972893730832941080) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 139646433034298) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 675616916899020812) (lf 679987) (lf 679987))) (node (node (lf 12282224791) (lf 100064886734902) (lf 12282224791) (lf 12282224791)) (node (lf 450601) (lf 1117024657037197340) (lf 450601) (lf 450601)) (node (lf 16711885013) (lf 131948912361544) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 8781370836397368541204) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 123154631278688) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 1144006672785391656) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709957996704) (lf 1080987063388258400) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 6493992588950267789338) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 936833391868379162) (lf 155659)) (node (lf 15100813471) (lf 1117021358502264843) (lf 15100813471) (lf 15100813471)) (node (lf 57729259987013) (lf 139646432919596) (lf 57729259987013) (lf 57729259987013)) (node (lf 13134550210374361710628) (lf 1117024657037197414) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 106507) (lf 3506545) (lf 1071965570348154950) (lf 106507)) (node (lf 2751766537) (lf 981868287690752024) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 765686710423339016) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7674638256168252833928) (lf 1143997877296545816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494582086001678942224) (lf 136347495268380) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 1117018059967332410) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 720652913172807692) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307280507029) (lf 9328721978) (lf 119307280507029) (lf 119307280507029)) (node (lf 11732696719070832541726) (lf 8633895973994342301736) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 122060489244826) (lf 1117004865827815500) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440925) (lf 7674755343157132083220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3227993) (lf 7969759141945038684196) (lf 1597579)) (node (lf 12013887651) (lf 954846689523630104) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 1144026463994478636) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 5903588682303826657288) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768365985928) (lf 8265060162915189489688) (lf 96768365985928) (lf 96768365985928)) (node (lf 1712209) (lf 8634085132875273601078) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 7969903241739952013320) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46731190509587) (lf 136348770959388) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959840787) (lf 112155286896668) (lf 3959840787) (lf 3959840787)) (node (lf 14161600663) (lf 1080976068271767624) (lf 14161600663) (lf 14161600663)) (node (lf 2089087) (lf 891789699013197836) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 123154631229512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12752126112) (lf 1116985074618269736) (lf 12752126112) (lf 12752126112)) (node (lf 15101321423) (lf 1053958868151615572) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 7674566193072293806102) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 7969786164642314584102) (lf 13221568645)) (node (lf 1026913085091496068) (lf 8412471985918548705304) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410282221763) (lf 1117024657037197356) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731139051561) (lf 6272568599774962565128) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433745) (lf 83572212072472) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 8855419023669752184856) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 9150666024534118629430) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124760752) (lf 7453151215494289850380) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 30238650343447) (lf 4832198663) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 1117012562409111580) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 1026943867054456904) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 7453178241490100633620) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 116557561512020) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 9371927866530652176424) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 1080983764853375066) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 909809595080851478) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 1071950177185366058) (lf 40134926082057)) (node (lf 819750800968704134) (lf 1143997876691894296) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1495239061920104460) (lf 1008906378532159542) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13355992207350703931434) (lf 6272631650169745866760) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 2214731785) (lf 981868287690473483) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1143997876692369432) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1117004865827602490) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 6493947545257412608012) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 918834388870463542) (lf 1677910037) (lf 1677910037)) (node (lf 335897) (lf 92363808931880) (lf 335897) (lf 335897)) (node (lf 16711884953) (lf 1117021358502264904) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 7231862348601457147924) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 1117015861950873696) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839618) (lf 100060390408236) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913040483) (lf 9150639026026098540640) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7453232287984164061210) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 738678306798600224) (lf 548883)) (node (lf 1008894837821472912) (lf 1117024657037197323) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120453641) (lf 123151745351724) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369781444) (lf 9372063010803357253738) (lf 15369781444) (lf 15369781444))) (node (node (lf 1155211) (lf 3506547) (lf 1155211) (lf 1155211)) (node (lf 7046832169) (lf 1116976278525132824) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 8855392018564662329398) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 792708308187611144) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10134659219) (lf 9328721948) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 954863182198259740) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112082825364) (lf 139646433280058) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121032793) (lf 7969732107153134878732) (lf 8121032793) (lf 8121032793))) (node (node (lf 88520954912905) (lf 128652189450298) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292335) (lf 1026913080728567848) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 9372062994310682837068) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 8781623037976501747732) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7453277329477995986980) (lf 7158066364012550996100)) (node (lf 3020202019) (lf 1053925882802176024) (lf 3020202019) (lf 3020202019)) (node (lf 50033081294923) (lf 1117012562409111596) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731273498665) (lf 7674476113383164837896) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112159649513604) (lf 3506557) (lf 112159649513604) (lf 112159649513604)) (node (lf 58827831877675) (lf 9150503878454858579992) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418185) (lf 1026920777444524086) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 8781623031379431981064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509573) (lf 819747500486737960) (lf 46731190509573) (lf 46731190509573)) (node (lf 417829) (lf 125351037042716) (lf 417829) (lf 417829)) (node (lf 16577519767) (lf 1026937269984591944) (lf 16577519767) (lf 16577519767)) (node (lf 14093884496544902398014) (lf 972854492306014220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 981871590588432522) (lf 128652189450312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 918826689806041128) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862815) (lf 8855491114249139077204) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 7674611229068567592982) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3391845) (lf 972868785957175334) (lf 11074183301)) (node (lf 56628003282983) (lf 9150341748868272947224) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314768067) (lf 954863182198292534) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500509225) (lf 675614717875765256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695883) (lf 819738698689216519) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 1008889886260592664) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080978823360118928) (lf 116553870278714) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974947) (lf 666609717644263436) (lf 974947) (lf 974947))) (node (node (lf 10256632915856673923078) (lf 125353654517804) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 1080987063388209180) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 1117015860944044104) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 6051252713483388846100) (lf 3326211) (lf 3326211))) (node (node (lf 6375612447) (lf 1008926172358901850) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 9150593959243499175976) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 9150639022727563657306) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522869) (lf 6272613645666841002010) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869319544422404) (lf 3457387) (lf 7674737355146901635140) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 7822239225953552613400) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 1080963973643829302) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 738665112659066888) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 1008889885857349643) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 92361929850908) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1144030862041055290) (lf 14698569923) (lf 14698569923)) (node (lf 135255098540210) (lf 7453178237092054122508) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1677910025) (lf 981884783653765174) (lf 1677910025) (lf 1677910025)) (node (lf 1405189058061467672) (lf 92365822197800) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1794139) (lf 1144050653250650184) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7231889370199221420052) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 125353654534244) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 1008906378532012076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 9372063005305799114848) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 7969759136447480545306) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 6272640672762163413028) (lf 1138821)) (node (lf 2886000675) (lf 1144050653250650123) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 131948912115756) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369535652) (lf 738671711003901972) (lf 15369535652) (lf 15369535652))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 1008889885857742872) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966989007) (lf 8412697182392592056374) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 7453367386077380771848) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 123154362794012) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 100062403674140) (lf 132503030800529) (lf 132503030800529)) (node (lf 14564352151) (lf 1144046255204073530) (lf 14564352151) (lf 14564352151)) (node (lf 16712122584) (lf 7674611223571009454092) (lf 16712122584) (lf 16712122584))) (node (node (lf 7969714099905612644488) (lf 136348770959418) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325151) (lf 918826688061177896) (lf 17114325151) (lf 17114325151)) (node (lf 69825364451407) (lf 1008922871609426004) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293473) (lf 6125012669280108625942) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7674728330355460833316) (lf 4630585349)) (node (lf 3020201989) (lf 756688303235072024) (lf 3020201989) (lf 3020201989)) (node (lf 58829979607107) (lf 1117015860944044076) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755017) (lf 5903624711100845686792) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385035) (lf 3408255) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 954846690732048408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553310987325458780586000) (lf 9371972910223507357750) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792662138960) (lf 5903624713299868942348) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108257235077) (lf 92368305700904) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309031) (lf 136347495497756) (lf 4228309031) (lf 4228309031)) (node (lf 1108004269683425430) (lf 1117009263874179144) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 140204310388927) (lf 7674521155976508391444) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 8412670153098246389800) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 9372026969911710318676) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522861) (lf 7305703369191469744150) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3539301) (lf 792726999885283370) (lf 188423)) (node (lf 88859811120682653817520134) (lf 83567715909656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058123378647646346) (lf 100062403706934) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108807751456828358694338600) (lf 6493947543058389352456) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1433759) (lf 83566776221707) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 9371954879332323426328) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 6845694010) (lf 1728595) (lf 1728595)) (node (lf 1007699) (lf 7231799293808627335180) (lf 1007699) (lf 1007699))) (node (node (lf 100615985504407) (lf 136347495268363) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220161174) (lf 1144039658134208540) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900403601361141784) (lf 1080989262411497544) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 1117012562409111563) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 9150611973642008690728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 1026943867188707424) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227961) (lf 7453205266386399789082) (lf 3227961) (lf 3227961)))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 7969930296323065118788) (lf 92919001325701)) (node (lf 26940786663433) (lf 819738701910687768) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260748) (lf 8043699250522946633782) (lf 114362968260748) (lf 114362968260748)) (node (lf 129207784521898) (lf 7969741112153366380552) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456909) (lf 83572212678680) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 1008898681950502940) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1144034160575987770) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 6051252709085342334988) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893641) (lf 100064618659894) (lf 1677893641) (lf 1677893641)) (node (lf 11585104751532957909034) (lf 819747495050919976) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 9371900864724097204300) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 7674638249566820237332) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 1117018059967332363) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 1080963973643681836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 9150639028225121796196) (lf 15772442819) (lf 15772442819)) (node (lf 3195205) (lf 7969849208440028119066) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 8191246166121964421146) (lf 155653)) (node (lf 10625756950164750401552) (lf 136348770959462) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 113263053914246) (lf 119852807700524) (lf 113263053914246) (lf 113263053914246)) (node (lf 57731139018789) (lf 1080992560946430054) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 756688309476966532) (lf 3441009) (lf 7969930297422576746566) (lf 756688309476966532)) (node (lf 3288670245) (lf 83567716024344) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 9150503894947532996662) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929839) (lf 7453250292487068925960) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879587985) (lf 1116976279532273688) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 116553870049308) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 1144037459110920250) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040055) (lf 7453205258689818394636) (lf 2040055) (lf 2040055))) (node (node (lf 5972893705) (lf 1116992772206690358) (lf 5972893705) (lf 5972893705)) (node (lf 69823216705583) (lf 8264961092519480180776) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066907) (lf 1026932872072429644) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7969876226739257507860) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3473749) (lf 7305676355290286866468) (lf 1335431)) (node (lf 11476983971) (lf 83566776254488) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 112157031759916) (lf 57729259970569) (lf 57729259970569)) (node (lf 65428391780423) (lf 118755511042136) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792726454291169416) (lf 1116976278525247512) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972615) (lf 9371927874227233570870) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262788374734) (lf 7969885227341442498568) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7748434236364146507923) (lf 131950724382748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 4832313372) (lf 483379) (lf 483379)) (node (lf 16577667223) (lf 1026932871938015304) (lf 16577667223) (lf 16577667223)) (node (lf 1007707) (lf 792710507210866700) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 119856096297032) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 92365822427176) (lf 1564833) (lf 1564833)) (node (lf 123710025195727) (lf 8855464092651374805076) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 7969687076654419230742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 1071946878650482724) (lf 9463472261)) (node (lf 92370051022980) (lf 7822176175558769311768) (lf 92370051022980) (lf 92370051022980)) (node (lf 113813212455107) (lf 136347495743532) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454227497) (lf 7969660047360073564168) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187979) (lf 9060286475) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 8265123213309972791320) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 8855491097756464660534) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 7010429357724455305228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 116558232961156) (lf 1116985074618007563) (lf 116558232961156) (lf 116558232961156)) (node (lf 65425170161703) (lf 1144030862041055260) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 1053962166686400584) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203706269886) (lf 7010456383720266088468) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1279039888305635340) (lf 1008922873824018516) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 8265123222106065813544) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 8855464095949909688410) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7674728322658879438870) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3178857) (lf 8781541985277836836906) (lf 1368199)) (node (lf 6715398561535624495238) (lf 1026904284635430936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 918834384642572342) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355992209000575549514) (lf 693629116385280008) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1140957193) (lf 918817896196046872) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1053925882802782232) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 1008918473160097850) (lf 1745107) (lf 1745107)) (node (lf 13651140118577370775602) (lf 6051225687487578062860) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 6715326495144419672198) (lf 100060390408199) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 450585) (lf 1144050653250650140) (lf 450585) (lf 450585)) (node (lf 14564368537) (lf 136347495743560) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 6272631656766815633428) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 1053965467436007520) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 9150638995239772962856) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976446263456) (lf 1117015860944093280) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440955) (lf 7305649328194964455450) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 8191327230915257237530) (lf 286731)) (node (lf 10805780625) (lf 1117021359777448042) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 112155286896684) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603336999258325028) (lf 1144046255204073574) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 221195) (lf 3359091) (lf 7969930299621600002122) (lf 221195)) (node (lf 7046766629) (lf 1008889885857628184) (lf 7046766629) (lf 7046766629)) (node (lf 6375989323) (lf 8412670160794827784246) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 8781415865796572561416) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1204243) (lf 1143997877564981272) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 100059450884124) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118761551708356) (lf 1144039658134208570) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023607) (lf 7231862344203410636812) (lf 2023607) (lf 2023607))) (node (node (lf 88520954929289) (lf 123154631229498) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732696719070832476190) (lf 8855256902879259574312) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122060489179290) (lf 1144026463994691660) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473693) (lf 7969903248337021779988) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3277145) (lf 765702103586127908) (lf 1335443)) (node (lf 15235113123) (lf 981868287690506264) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 1008922871206674476) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243941) (lf 6272523563778688778248) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 79174300680324) (lf 3416479) (lf 79174300680324) (lf 79174300680324)) (node (lf 1400875) (lf 8412634115505134338072) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 8855446061760190873654) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788145326) (lf 7969930263337716285448) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1946361877) (lf 139647305891868) (lf 1946361877) (lf 1946361877)) (node (lf 12282388643) (lf 116553870278684) (lf 12282388643) (lf 12282388643)) (node (lf 16577716423) (lf 1117004865827602504) (lf 16577716423) (lf 16577716423)) (node (lf 69826438225983) (lf 7674755338759085572108) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 125353654517832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1144006672785145896) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 1080980466318491732) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 7969714098252183502870) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 792724800862027814) (lf 10000375941)) (node (lf 125355399856260) (lf 756688307127386136) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206375243971) (lf 1144050653250650156) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642313) (lf 6493929528659879837704) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695889) (lf 756688309341978648) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 9150566928849641881624) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353681) (lf 9372026953419035902006) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 7674512144379207122956) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84022336846697872777953286) (lf 9060286508) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 1026943867054456860) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 123152148201544) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 7674539170375017906196) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 1117009264881107028) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 8412724196293774934056) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1117012562409209946) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 7969930271034297679894) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79790579942186610048679940) (lf 3359083) (lf 7674728336952530599984) (lf 79790579942186610048679940)) (node (lf 819750800901554310) (lf 819738698957897752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495237412451287052) (lf 1026920777310076982) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962059) (lf 6493992579054663139336) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 981868290979348504) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 9150638986443679940632) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 1008922871206674490) (lf 1794259) (lf 1794259)) (node (lf 1859795) (lf 7010456379322219577356) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 954863185621057590) (lf 18143619768329) (lf 18143619768329)) (node (lf 991273) (lf 918826688060948520) (lf 991273) (lf 991273)) (node (lf 123709622493337) (lf 1144042956669141064) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260687) (lf 7674584206371291693076) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 1117015860944044043) (lf 14966579355) (lf 14966579355)) (node (lf 954875284410613892) (lf 918834384642424876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181475939) (lf 9371999954911015813216) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 8781397861293667696666) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548899) (lf 3490125) (lf 882793494874718240) (lf 548899)) (node (lf 1335331) (lf 1117024658312331376) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 125351037042732) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369781412) (lf 9372063014101892137072) (lf 15369781412) (lf 15369781412))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 57727649128457) (lf 918817891968155672) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 9150539923744552026166) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 8781442887394336833544) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403094675) (lf 116557561364508) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 981884780365135900) (lf 16174686383) (lf 16174686383)) (node (lf 118761551593620) (lf 1117021358502264890) (lf 118761551593620) (lf 118761551593620)) (node (lf 1693419988264484952) (lf 738667311682322444) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 119307817394325) (lf 131950724382778) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819292319) (lf 92365822312488) (lf 12819292319) (lf 12819292319)) (node (lf 69825498701915) (lf 8634058127770183745620) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 1071938082557460500) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3391835) (lf 7969786163542802956324) (lf 1089541)) (node (lf 3020234789) (lf 1080947480969052184) (lf 3020234789) (lf 3020234789)) (node (lf 58829174317131) (lf 1026943867054456876) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642343) (lf 630578721601978376) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 9371864807339775852568) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192781) (lf 8634103147273783115830) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1071931485487693832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704491029) (lf 92368305455144) (lf 5704491029) (lf 5704491029)) (node (lf 303125) (lf 6845693980) (lf 303125) (lf 303125)) (node (lf 1108007568621060294) (lf 116555078336584) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 14093884496544365527102) (lf 1071933684510949388) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119857371897994) (lf 131950724382792) (lf 119857371897994) (lf 119857371897994)) (node (lf 13356277955) (lf 9150503887250951602216) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 9150639019429028773972) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 7969759134248457289750) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 1071947978162110502) (lf 13221666949)) (node (lf 56628540203047) (lf 9371702677753190219800) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 981884780365168694) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205487820872) (lf 5903651732698609958920) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1302663) (lf 819738704125280280) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 8634085116382599184408) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 119852807815226) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 9328967724) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 1117015860944044060) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 1144037459110920264) (lf 66526426767385) (lf 66526426767385)) (node (lf 3482023) (lf 6272613642368306118676) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 1008926169741606923) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 9371954888128416448552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401054597152) (lf 9371999951612480929882) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424567) (lf 7010483408616565243930) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869320014209030) (lf 3506539) (lf 7969885260326791331908) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 8043600154838469885976) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1116992771199664182) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139978) (lf 8781388844198808289288) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436219409) (lf 1008889888743620632) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 819747494782369820) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1026940568519524410) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7674539165976971395084) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 1008906381149601846) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576115739) (lf 1080956277062205480) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 8265096220299510841420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 7674611227969055965204) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1053967666459263076) (lf 1318945) (lf 1318945)) (node (lf 1026937276964839556) (lf 1026920777309929516) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772459235) (lf 1080989262411513956) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 7305703371390492999706) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 6494001601647080685604) (lf 1204357)) (node (lf 11208532131) (lf 1144050654123114616) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 136347495497772) (lf 57729796874309) (lf 57729796874309)) (node (lf 65428391796839) (lf 693636814241742870) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318121824393) (lf 1026904284635660312) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040730831) (lf 981884781170737206) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735759) (lf 7674728314962298044424) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013723795) (lf 123151744991243) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 1053942375476805660) (lf 16174686353) (lf 16174686353)) (node (lf 14967054535) (lf 1144050653250650170) (lf 14967054535) (lf 14967054535)) (node (lf 16712122584) (lf 7969759128750899150860) (lf 16712122584) (lf 16712122584))) (node (node (lf 972865490711134356) (lf 112159514787912) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551833775) (lf 954855485617012776) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913153249393756454942) (lf 8634085149367948017748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 6272586621870053474326) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 882795693897973796) (lf 1409392645)) (node (lf 6778363941) (lf 6715371531134182948888) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 1144037459110920236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 6272559592575707807752) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (node (lf 95668988559498) (lf 8634031073187070640152) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901283135817486237712) (lf 1053942375477198902) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792662138928) (lf 6051198665889813790732) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 83572884127876) (lf 1080956277062172679) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228309015) (lf 1008918473160097820) (lf 4228309015) (lf 4228309015)) (node (lf 1108007568620961942) (lf 1144030862041055304) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 140203773386943) (lf 7969669061156398088212) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236557) (lf 112159515000908) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 954855486825070632) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 9372062998708729348180) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178801) (lf 7969786155846221561878) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3359079) (lf 8781442906086034505770) (lf 319495)) (node (lf 88859811120685952419553286) (lf 918817891967926296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 1053942375476838454) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487591464) (lf 7010456377123196321800) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1695903) (lf 83572212318232) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1026904284770107416) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 128649974579258) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 7453160222693544607756) (lf 1007667) (lf 1007667))) (node (node (lf 10671562903) (lf 136348770959404) (lf 10671562903) (lf 10671562903)) (node (lf 1107986125593821334) (lf 136347495743516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691900407449987383320) (lf 1117018059967332424) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260681) (lf 7453205263087864905748) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 1117012563684425818) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 9371972902526925963304) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709622460577) (lf 8855464099248444571744) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277113) (lf 7674566195271317061658) (lf 3277113) (lf 3277113)))) (node (node (node (lf 92919001391241) (lf 3309935) (lf 936856481612562500) (lf 92919001391241)) (node (lf 57727649128487) (lf 8633895965198249279512) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713499443340) (lf 8265060179407863906358) (lf 112713499443340) (lf 112713499443340)) (node (lf 1071985919098699946) (lf 747672311913824264) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940557) (lf 1053925885017407512) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 1026913080728420380) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 1026943867054456890) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 6272613637970259607564) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1053942377423388726) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909018) (lf 819747495990444072) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 8855419052257054507084) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326231) (lf 7969786154746709934100) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777233) (lf 1117018061242564708) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736542807803314182) (lf 1116992771199516716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15772442787) (lf 9371999957110039068772) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 855768598575562778) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 891797395594592282) (lf 286725)) (node (lf 10805829785) (lf 139647305891942) (lf 10805829785) (lf 10805829785)) (node (lf 44535120453701) (lf 123151745237036) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727339076) (lf 1117021358502264934) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 756688309946753158) (lf 3457393) (lf 936857581124190278) (lf 756688309946753158)) (node (lf 26940786647049) (lf 918817891968040984) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 9371864823832450269238) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 7969759126551875895304) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027071633) (lf 1116976278524854283) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 123151745122332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 1053967664244621370) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 7674566187574735667212) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929301) (lf 1116992772475125814) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705567) (lf 8412535045109425029160) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245001371) (lf 9150611993433217990732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 7674737328758622568468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3490133) (lf 7453250307880231714852) (lf 1204363)) (node (lf 12013854883) (lf 83567715778584) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 1080976068271767596) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029808136231) (lf 5460866824533992112136) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919873962120) (lf 1143997876692123672) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040714439) (lf 8412724203990356328502) (lf 16040714439) (lf 16040714439)) (node (lf 1144046262788374702) (lf 891787499989942280) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1220629) (lf 136348502523932) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 123151745237020) (lf 3959873587) (lf 3959873587)) (node (lf 14967005383) (lf 112157031759944) (lf 14967005383) (lf 14967005383)) (node (lf 1007675) (lf 7231979437793722482700) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 123151745351687) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819243169) (lf 1053934678895558696) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862875) (lf 9150611997831264501844) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 693636812966674454) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3342687) (lf 8781415882289246978086) (lf 10000343173)) (node (lf 125355601207458) (lf 8043537104443686584344) (lf 125355601207458) (lf 125355601207458)) (node (lf 120410416455883) (lf 139646433280044) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 5682272789415183171592) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187975) (lf 136348770959367) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 8412697165899917639704) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 9150639002936354357302) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175186128) (lf 7231790286609372577804) (lf 16175186128) (lf 16175186128))) (node (node (lf 116558434312324) (lf 1116985075893731368) (lf 116558434312324) (lf 116558434312324)) (node (lf 93696104730988573316399126) (lf 119853613269020) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332377) (lf 1080983764853276744) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 1008922874092453972) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 981877084589342760) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 9150612001129799385178) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 7674755344256643710998) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1630343) (lf 3228009) (lf 936842187961401386) (lf 1630343)) (node (lf 783718705347707014) (lf 1080947480969183256) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388872717) (lf 954863182198407222) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355992209000575549482) (lf 7969714090555602108424) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 2214731789) (lf 954846689523597323) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 1080947480969658392) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1026932871938015290) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 100064618414134) (lf 1253401) (lf 1253401)) (node (lf 991287) (lf 819747494782402600) (lf 991287) (lf 991287)) (node (lf 16711950553) (lf 139646433280072) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 6493992585651732906004) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 1080987064931844192) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 9150666016837537234984) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709555343520) (lf 1144037459110969440) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473723) (lf 7969732114849716273178) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 972862188887408666) (lf 548875)) (node (lf 15100813465) (lf 1117024657037197319) (lf 15100813465) (lf 15100813465)) (node (lf 48933703852103) (lf 116553870278700) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603338648727093284) (lf 1144050653250650214) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 352267) (lf 3424627) (lf 972891875701358672) (lf 352267)) (node (lf 57727112224777) (lf 1026904284635545624) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 954863183406465078) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 7305703361494888349704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 100064618266652) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 100060390408220) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118761551708308) (lf 131948912361530) (lf 118761551708308) (lf 118761551708308)) (node (lf 2039929) (lf 7453223273088327909388) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394327) (lf 125353654517818) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732696719070564040734) (lf 9150404808059149271080) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 120410617757850) (lf 9150639015030982262860) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490077) (lf 7969930269934786052116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3293529) (lf 8781415881189735350308) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1008889885857382424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485861384) (lf 1117009263874179116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755045) (lf 7231754255613330292744) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 32438747504683) (lf 918817893713018904) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434569) (lf 9150593966940080570422) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696787118) (lf 936823496263729160) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 46731190542357) (lf 92368305225768) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 119852807815196) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 981901273039798344) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544902529118) (lf 7969930265536739541004) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120407194820755) (lf 9060532296) (lf 120407194820755) (lf 120407194820755)) (node (lf 4765294659) (lf 7822338313941447966760) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 1117009263874326612) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 7231862349700968775702) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 7674728331454972461094) (lf 11074117765)) (node (lf 125355601207428) (lf 8633832914803465977880) (lf 125355601207428) (lf 125355601207428)) (node (lf 129207314784459) (lf 100060390441014) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 7674521149379438624776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1302667) (lf 756688309610414104) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458380) (lf 9371927857734559154200) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069898670284) (lf 9372062982216054931510) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16174940336) (lf 7969660049559096819724) (lf 16174940336) (lf 16174940336))) (node (node (lf 10256524826167014998022) (lf 9328721964) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 123152148201500) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 1053965465221333064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 7969687075554907602964) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 1117009263874179083) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 1008898682353614888) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 1144034160576086106) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473717) (lf 972859989864153110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760533807327459983364) (lf 3391851) (lf 1071953475720249392) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 819738699897421848) (lf 1384489) (lf 1384489)) (node (lf 1495239061920055308) (lf 100062403821622) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411962027) (lf 7305649318299359805448) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 1008889885857349639) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 9150666008041444212760) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 1053958868151468090) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 7231817308207136849932) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 954863185889493046) (lf 2214797335) (lf 2214797335)) (node (lf 991257) (lf 954855485616783400) (lf 991257) (lf 991257)) (node (lf 136904298930329) (lf 1117024657037197384) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293455) (lf 7969732111551181389844) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 1117015862219309152) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 954863182198259756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778806339) (lf 9150666047623862812768) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 7010528444612839030810) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 909815092638990368) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1144050653250650119) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 6845693996) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909249589412) (lf 666609718919331852) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1400971) (lf 3375481) (lf 1400971) (lf 1400971)) (node (lf 7046766601) (lf 954846689523990552) (lf 7046766601) (lf 7046766601)) (node (lf 14027448523) (lf 9371900852629469298742) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735787) (lf 7969849198544423469064) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 119856096296988) (lf 12013707411) (lf 12013707411)) (node (lf 11879653521) (lf 1008906378532012060) (lf 11879653521) (lf 11879653521)) (node (lf 14967054547) (lf 1144042956669141050) (lf 14967054547) (lf 14967054547)) (node (lf 16712122584) (lf 7010528436916257636364) (lf 16712122584) (lf 16712122584))) (node (node (lf 119307817394313) (lf 136348502523962) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325175) (lf 1053934678895444008) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701903) (lf 9150566961834990714964) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 5903651740395191353366) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3440987) (lf 792723701350400036) (lf 872488965)) (node (lf 55528357437477) (lf 1116976278524887064) (lf 55528357437477) (lf 55528357437477)) (node (lf 50032947060803) (lf 123152148201516) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243913) (lf 5534689829625983565832) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 8265096191712208519192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192777) (lf 8855464076158700388406) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 5534689831825006821388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704425477) (lf 1008898684568207400) (lf 5704425477) (lf 5704425477)) (node (lf 169328146415636) (lf 128649974579228) (lf 169328146415636) (lf 169328146415636)) (node (lf 999917878626533526) (lf 1053958868151468104) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 115457101795695841518534718) (lf 5903633724897170210836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 119857170497674) (lf 136348502523976) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 8043735271623384268840) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 9371999948313946046548) (lf 17114587355) (lf 17114587355)) (node (lf 3440941) (lf 765694407004733462) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3457381) (lf 7305703380186586021930) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 819738698689380376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 1008906378532044854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487820840) (lf 6051225685288554807304) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1433735) (lf 819738698689216523) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 8855446045267516456984) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 123151745351738) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 100615582834835) (lf 131950724382764) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 1080989262411497500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210304249880) (lf 125351171489864) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1008926172627337306) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150469) (lf 1026913080863129640) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025179345) (lf 9150666044325327929434) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178809) (lf 7231844337501482516506) (lf 3178809) (lf 3178809)))) (node (node (node (lf 84122371432581) (lf 3539307) (lf 891820485338775620) (lf 84122371432581)) (node (lf 57727112241189) (lf 8264961083723387158552) (lf 57727112241189) (lf 57727112241189)) (node (lf 114362968260804) (lf 1144014369366540342) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139946) (lf 6272640657369000624136) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9731940489) (lf 1026904287253135384) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 92362869375004) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1053962166686400570) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 7969687071156861091852) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893719) (lf 1008906381418037302) (lf 5972893719) (lf 5972893719)) (node (lf 34638576050203) (lf 1116985074618040360) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 8855392030659290234956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 7969759133148945661972) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793629) (lf 1080989264223535204) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630279) (lf 100062403674156) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 1117018059967348836) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7969786158045244817434) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 7231871364596804927524) (lf 1335429)) (node (lf 11476967587) (lf 756688302966538264) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 139646433034284) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616135) (lf 90168208719908) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 24740957888517) (lf 3473785) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318121808009) (lf 83569729404952) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893198023) (lf 8634058111277509328950) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735727) (lf 7969876220142187741192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 123154631229468) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026295952) (lf 1080963973643681820) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14967054487) (lf 954875276826345544) (lf 14967054487) (lf 14967054487)) (node (lf 2040024) (lf 765688909446594572) (lf 2040024) (lf 2040024))) (node (node (lf 972861642219094152) (lf 116553870278663) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833759) (lf 981877083783888936) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913288357932668928030) (lf 8855446078252865290324) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195173) (lf 6493947550754970746902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 891802893152731172) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 756688304174596120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 1117018059967332396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273269289) (lf 7231790284410349322248) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (node (lf 1053937981793255562) (lf 8855392002071987912728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553901350691461298454544) (lf 1080963973644075062) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792661942320) (lf 6124985642184786214924) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 954846693886673028) (lf 1080956277062172683) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691307031) (lf 1117004865827602460) (lf 3691307031) (lf 3691307031)) (node (lf 1108007568218308758) (lf 1008926169741606984) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140204243271902) (lf 5903651739295679725588) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 15944730714125) (lf 1080976068271767559) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 8634031081983163662376) (lf 14161600707) (lf 14161600707)) (node (lf 17114587343) (lf 1008926170144309338) (lf 17114587343) (lf 17114587343)) (node (lf 3211569) (lf 792716004769005590) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3408231) (lf 8781505956480817807402) (lf 581639)) (node (lf 88859811120685952352403462) (lf 954846689523761176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1080963973643714614) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 7305604282303086018568) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1695919) (lf 83567715745799) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8855464059666025971736) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 131948912115770) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 7674521151578461880332) (lf 811091) (lf 811091))) (node (node (lf 12282175639) (lf 100064618299446) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220062870) (lf 139646433280028) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103972048137830297449857048) (lf 1144039658134208584) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293449) (lf 7674566191972782178324) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 1026943869671735392) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 1080956277062680616) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958062288) (lf 9150612004428334268512) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309881) (lf 7969714100451206758426) (lf 3309881) (lf 3309881)))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 972885278631592004) (lf 6198790635083801870468)) (node (lf 2751782921) (lf 8855256894083166552088) (lf 2751782921) (lf 2751782921)) (node (lf 114362968211596) (lf 918834386387435574) (lf 114362968211596) (lf 114362968211596)) (node (lf 1957999) (lf 6494019600652427411464) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 1080947482513244184) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 92365822165020) (lf 1450033) (lf 1450033)) (node (lf 1531272257522515988) (lf 123152148201530) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800631) (lf 7010483400919983849484) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797321) (lf 1053942377691824182) (lf 2214797321) (lf 2214797321)) (node (lf 11585104749883086422042) (lf 7527091329569755938856) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696388194831515674) (lf 9150566957436944203852) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 7305793440084505690132) (lf 3162395) (lf 3162395))) (node (node (lf 10625473221738958618640) (lf 128652189450342) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736546106405347334) (lf 1144014369366392876) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1053967672365564066) (lf 9150666049822886068324) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3211591) (lf 8191237158922709663770) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c8c1814e8ed7030c3b3876b114a22543ac880100de00241fc47fda1ea1ff2909c34f0741484607d920e88bb026422e520f80ca0bb4070520d80ea46cc101520983ae0234904520b86861eaa904c111240f0d0c8d852058d0235b2901c5c50b3d47fe2418059076647fa900c05923ff104c1fd51fda3fa030a40bc817097947f63b5875b00e11dc63b880c2a3f71cb41c851f980b205b40a751f78cc6110a8fac5cb219147ce3b380c2a35f030c3b388a5235d45768ae8258a3e305cc3d551ef80b209d401c806ca3db0ddc1c451eb8eb61f028f4c16d01d609ec16c87aaa3cf016401d842500dd45a62e584be8f5701648c788450f56095c008800722d1463e02c875f0ef6463a8c0d18104b91fc643d87f0a2db030c8b68202a2df005c061916f0e95479617886ae900f1fd440351e3843e09123b4c7690185432606184bf21921d9a8f0c2f10d8d477e8d981fea3bb014c10e8244a3b704440a642b786ee0ada8a7c065229d476645d87e3915a1f8a8ebd1850f2d475637b85951095467604980fb2339474e10785e6a3a31ca444c88ad11551d5e3ab8826a29f0bb48a751cf89b2174241ac8ad1069226e44e889a8edf1dbc0614821915a20823d7c7af21ea0c1a8e6c4c70d99472e0f583a0a3930dbc53e51c7864e0e0c1be48b7917222dc89851c5831a02128e1c49d01c1470625485c2a37f011c042475181ee1d428a9c0c9019e454a8dec0c322de1ec28ddc8a50f5d46e62eb853aa36f086c313825ea36b22543d351b38f2e1d6e44a875aa363016c061918302a946be3de830c8fc322e43f051ad81ba0e828d5c7b123160c2a8d4c6b50c4238123b1c8a70ec5469e8ab830aa1531b9439490a911191cce8d18732a34b44c48d1c729215222da8d0d09b10a1467e30491658dca4594428519d809e02b28cac8a70f6146068c087a6a2fb01748ca47a3879e439a3a8c093008a02b23a4c7a30f561d243a88759100a45f28cdc76b018545f68be8070a333225440051978f5621144025195843609628c9c3b3080146460b991548327011c0c94777822245fa3a6c05b01da0a440b980c30ece1dac3a4874d0eb21ddc8c7c06d000a05328c6c0a3060e1d8c8c5c8a70f7d462604c849701c1461e8c180c2a2ff45fc0615185912a1dda8c1c777230322543b5517f8eda43ac0a647c58ea21f128bec00907f51dce4528772a2f7016c01c80eb02da455603680c322aa1d623c1c87b0f0545e60ea814ca2ef01840405175914a1e8a03fc06100fd1e064538780a2e722943fe517181861e048b7c8a70ed145b68aa8792836b02540da516b822605923bcc77910f61ea28b4c14d00da459e3b988a50eb1459645c888c849f025c12750df8132437a8b1c7510f55458617c835ca2bf22ec437c8ad10dd45763d580c30ea21dba127c2f50581091e123801f049d06e604a81b8a2b7086c12b41b9823606e28acc30722af030c3de9155914a1d9a8a9c04d0159454606480cb0741453e10e8264810b0184042514d80ca0be410e8266910f1af43aac755110d452e37b8731213b427438a5149804200c41225147809642ea8a2c0950371450e367849d0d5d4506386815f065a0d6a425c54f096e193442550e3a1c61f8289fc5630e3544f611382290de51d5e3ab88a0a27701f40d0513983f6174289bc15f06b944d637c863b0e2944ce0d381c2a2631bdc89347cb915a1f2a897c32d006544a639485d3225222aa896d0e1006544ae37f8732a25322b442451278e421cca892c8b721c722e43e447cd8e52438c3e6488f911e1b92891c4cb0d9944863c58823913a208a88fc7030e81447640f8833917220ca88dc57b22331b9441b889d111d445e2ff86f2a22b1e2c889c89d0f99444618e831501c117fe016802f0bfd443e17a82bca21b0bcc15f47f987c611da1ecc4dd09c60f6400b87f9114a1d1a885c44f08ed2206390872f0d7622dc45c888090971c542e784d99136227442544cf899e033426c5109803a00bc1f65107843e0af2882c52f0a4e0492881c06102020a7c03f5101822e04f2862c3bd218943fe04c849f077a117287ec113027943ee87d8ead08223a9287dd0f11d5e105475150f9861643de3d190f5914a1ef23f6c8a50fd943ce06680dd042543c6213840f1d4d43a6874853aa1df019c202419380c203fc0c98080a1db200c875c87b0ef143a60f387090b85036606980d90065439e30790e58e522154871c89d115d438611082230de514de29b8067093e101286fc4a108b91c5e3828716a1a7018408390d2a1bb1b1c36782f121b712a407050d98dce1bb429c50d781fe078c0c68212a1ab03fc03090d3832e0202868c7030e35433e2ed849b09ad43360308101053e020a865c7fd2193229440b50c785e21ab2862c099093e115229ec53d0dd214da861d0c10a6d42c604c83b72161430624c90bf80ce0ed420250bd8932135a85dc0610206020a85cc1e70bb642de24d85c2a16b018424c8404a16701840818080a16311c424b8454a15f14a428b819ca15b1c9421c90ab8af21ca441990a9917222a2853c2f70581429611282bca1472264429c8ad10a54286166859b8e521ee444488b08b031c942cd8581091e1cba84fc725087215fa84ec897213722e445b50998ade1c6a0d9c1230365425e27484eb0065425611282f304d9424e25984b71b05) (ReplayFast.packedGroup 6 0x4a9638485ad0e854a8e0f88164a5431a8439f529f8bea184a94ec6970cf143f602390fca5371ea494cd0eb02a548be19d921aa377018c917477f86ee0b843bf91bb2532004415d529986ee075c0d5529785de07cc91250db83e6436a94ac10122ed4a4e1d783f8a5231a64070528f80ae0fb28efc1ef00c6477a946c04901054a2e00e9176a51300dc0de916aa50f49d41bd528584b200541fd527d895249f2941c33904b94a0616c86210d6a1a3a86dc2fd21b549fe2fa867aa1fb062487e527d8e7a49aa93dc33f22f149e6192837a8e9f43ac3a752778932134293ac7e1115149ce01883eea4df213c3b88759100e49ba938d2690ebd49be038800907f143e616c86210d6a43e412c526d84b21eb440383fc902f213c40b526b85fa1ab2934c7c50619499e33d85f50bfa0932932d0e10499498e3ad8070a4c3129c85f5201a4021eca92fc7090e7d49760898164a4b70bf48d5c4a701c10ae616b91ab05714966872860ca4af0cfc90d877922f1463641985788f5f0b1c16b808f231a001c3d7525580921db2929c36f11a149468b3806ca49f0eec1dc86f2a49b1c242d6873ea497468c3975237915e48a642685cea44f041c268521d902a22ba906c3cd09f948260249176a40346d490d51f982da45e28fbc0fd015947ce027924086bf1c341ac435786ae1bac1af51e984ba465c1fd51c78e260dca8dbc05924191ebe16b87aea31b022c8c651a5811648a28aec05d22b9460602e91808e671c8439943d989c20f628c9c04722ed1d2602f8748a2f7073c8bd516980ba48da15bc08f056d452e2439168a2570b6c18650f5812247da878c091243922e624a90f4916b0b9490448b380be46da458c48d232522b639091a482d3073c0b448ab80ce489a453c1cf23f122960e791e8913b121490048958e4e471a447c72122952226390912a90ff10a4878407180b201c2036c05900d901ce02c807280df0164037407580b201d2334c7230cd119ae391866a8ccf1c8c33346658e4619922bec7250af915e63928578835702340d5425780ba095a053c08b014d0ae604782b8835b02340d643fd80be0ff21fdc05f07f5028e04580a2887f024421f43f980be0fe2200c05f08010ffe02f83fe84b7017412d425f80ba097a12cc05d04b1097602e825c82ab016c0aa414f80b6053a0a8c05b02a1054e02d8152829b016c0a6443d812210f2220c0910881029604580a48153022c054487d896a11a215dc08f0575110e04884428e5f1c84397437b8e4e0dea2bfc7250afd15ee392857a86ff1c9c1bf437d8e4e0df2398c7210e611cde39087368e6b1c8439a487b913a223a430c89d10c11f5644e87d490ab227442a4879915a22aa408c8ad10211e26456878890cf2254433482b912a20aa3edc8950fb51e8644a87a0909f22948f94747914a1d1a3fbc8a510f11fae3fb87ea8fa71fdc3e947bb8fee1eea3c8c7f70f212136427884c9077213c41d4827909e209a40ac84f10291e3e427878e90e7222443948639112218a409c8891025215e44488568ea722e43a9486d917221b242ec8b910b91fd63fa887e90d71fd443548478fea211a418c7f5106120763fa881c908b211443e4869908a21a23efc8450fbd210643d8840905b21ec41647dd90f61f723ccc87b0f311d2e453874a8ff7229c3fd479f914e1e7a394c8b50e5122be4598728915722ac39448a991521ca2449c8b10e51224645787288dcb224c372488d91221b923a9c88d0dc9005e3a980168e9f1d3c00b474b8e96005a3a3c747002d45ae075805922d549261bb81d705c20e2290dc05d243545e6088805b22f144fe382913ea21b025c886510f812e443a880c0532201441e04b9106a17b040c85e50cf820e433a22ac09908a902ce04980b284cb019413244578132115a22dc09908b509b6032826c84d30194134426780ca099a135c06504d50af604b82bc857f025c15f42c1812e0b02852c09721490b0e04b82c282cb018c0b2408780c2021a057c093015d02c604980b0836702540d941b1812a06c20dbc095036d491e02590d4a12b019484a5245808a03dc8bb51df85fa470a8b5d1df00d9061e0f18063030e45aa906c5cd08524832921c5fb00651ee644487b8a48303e4056c09301593d7603181e3031a0592782cf05037a06ec7654f059e0a06fc7ae523f85b648f607883068f5f1ebc15c518b86761e9a3d8d18b0f61476e0eb805d0686476a202c023005e101291dc1e70bb2084a8adc27b22b548e62e191f189da163a8f6c6970e891fce42287f2a2b703b48f847a785ca01740eb91ed0f4e456a3d5c33f0f5548de17281d706ee456c1c887a78f4e22543f7480f8fea203a881c04922051dfe452877ea46b127423d5233811603a4165803f014505a60878169029948c604a81ed2449020e0308082a19b0124866522f83c603820abc157024948b610e8248a37b46f415d50a7812e429a915c04b216515de2bb90a8a4530b2c0749158a30701748c1476d81fe45da040c0610101030e3b680c2810315a404052278212126407052258212488e24d80e0a443023c8d8521fa2e61d628ebd1d7040548761d991f6a3034604061521b85be456a90cc1092429485e3ff880b914e202a90ac09705d6038222cc09908b1460e19d825e8ecf01640618767114a1d64038800722b943d639685a09003)) (q (ReplayFast.packedGroup 6 0x1e348f8940d2826069c1c087270132024c04b8717130e0c9c1c18a1d0e124a943a0867f283228544ae941b0566283450284d524fe27f423d862d283b12ac77ac8930eaa1aea26aca1513de034c0628093012a270c26a8ef4a8371c9c93a837ea83319fc4c383270d2e281450685f312ba505e159837f0cce505643987e6910f221c4495413a7ce24aaa08c98707062872a06d3e713b93bd625a80a11de93f4e44988570c0d3d0e0498097012a3ba47e981c11e85501e4398666a5c3122c970540585664c169828666a347468c39853ff91261d5435f53eb8ad24fd29f4c099012a4a1e27685b70b213f5604c809725393bfe39392869267024c04a8eff1fa91e36a0793ed004e033c0b293e9064a4fac0c785650ad21c9c0d3878d070250223c6c0d3018a0eac3c684d706320d9c1b689328f1b069c04c809308f60d9c4b7897712d225ac4a484b1079a04d43c653eba3e2501a9f4d1f127d6501a7abc20f27e93bfe9f48f57037e3bfa9f5c0cf004e50149a493ed02ca4ffc107836728193f569f58fd4a81b24444b781a7281a15244b453ffa80a4d249f68095281e069c1b3896f27fe04d47a7540f86ce2442a06c093012a3d3c7ef81c11ded502e2a78968a81349d41be5405a3e25014a03c36712e5501609393ed0e4e0d9c48881a712920c9445787290f1e1f4c3f581c7066e0b241bf540389ae11eaa00c5950af547c604c809523e14ffe4b7854512ed1d5e3ab84fea7fb07040dd8ef4a7f70264049847aa7f31d5444953f7a66a13f29fac5ad0bc14fce34b86cca7e31c5444c93ef90a621e436c8608a7db258c067802702ca4f9c1b3899aa7d73d140e08eeca7d306ec0de8ec49e1306fc78453e78e0a15ac38d53e585e608941334bbb85da087414c8266975f2eec5d783cf17394f8e0af84e50a1a14e429d84a5217d4f86390868b10f222ec9e7528785664a1a9efc22b045a1bca90bc48b0766100490b84428e8f017410b8746a7bb123c1d9862708014f6e31383fea7b3044440053d7a70611729eac091091a213a9e9c2e503be466a9e8c5c70b3d4f3e37e8730a79b04149e5c1e501c14f2608293c783ce03829e2c2eb220d4f069e08e9304fe41329e1c0ff009201fa9e0c29304f20a4473e53bf8c8e19046b153bd8c6a18ec3178d5aa7771a1c6b748b7916e225a1e0c4ef0a5a0f0437953b180c64ec29dcc5ed0c194ede23184611d8d4ed63aa889e815f02bc1fc41759d9e05d475b53b3901e005a9d8c0670a794ebe253873ea75b041c07c8ecca757121420992dd07fd4ea61e090eea74f198c15c53a5909a22ba9d1c6630d214e8604b82f501c1043e08781111d71200602d8800a73f015c019539d8926187c1fd539b81be03349ccc267272f007c04153958d6e0c329bbc49f26ed461e0e7918702a51e36050846f0f1a071a9c9c83b118220e443986830cca1b4c397505f85661a0c82f539189a6178a9c7c04701054e362f58608a71718ac42e8850a33f17ac8cf53898ba221344605387904622f29c2c7070e314e0e276858a828f04540d84141828e00740a053818d061cc29bfc7050e314df63c48848a6f7139c286537985ee441a9bbc3bd21dd4dd630383f590aa21c21f5c3eb00420fd29b9c8930eaa1b0a9b8c3b707d94dbe2a09348a6db16542e8536b89ce143a9b4c44f25914d9e41088530c0e1b7c27e536589ce144a9b1c67f0e5d4d86273935f87c6144a9aec8a910da19a29adc2a30bea0bec357535982be4d5e386853ea6ab1c341ad535386321b229a8c4e50a214d3e2cd82d0a69b224c439866aa6971bb430a861300ae0ee41f6534989ca143a9a3c4c7268b0c64367534390da1ed29a0c44f0b1d4cfe2c99130a67b0f8c30c533b898e179a99cc70d02be0d6a99bc4ff266b209c45753338bea19d2998c44f0b114cbe3c788aea65b17dc309532b878e1432994c70d02be159429c5327819206c2992c5f900654c8e2ca857ca64320a498fc791038d4c76046809125de4c6e26e9319906e208c27f5317896a11aa98ac5f90bee00ca989c4e70b114c460f581b0a61f13342f1530d8d3e0382985c2fd0d514c2609a81c6a60f0f1c23b530590e6224a981c12103614c063f08786a5ff0bd488352fd8bea18524c8c08d011e264497dc72711520c943f0837ea5f3474438a52f7864a0dfa97ac091011e4bc2979c49b099a0382978c5ed0cd54bbe26e857ea3970bd48e5478d90261e32976c05d100a46648b1919b25d7003412c52e98122123c42752e7812603e407052e5803a09121c8c37707214b8e22c845d076e11fa970c3b308324b7e1fd92dda43e01c296dc1e7020e488a458c05b116243b40aa52d9807603b414a842500e102be90f806e808b011405752d782363d7296ac5b525a713b42c4458583d2046c0d841b38b0a06ca968c6b30c3e1a3a967c7090e814b3619e814ca5971bcc87080330bee0932964c4ed0b461622963c1650a3e068a962c115258707840d852c1884e1c4c32e42b9858a086415c52bf81be134a900c2df04360ddc1a19200a48717f492152bd8686492295dc5ad0bbd4ae61e083bf0de54ade40383f8a37b023c17083772379476e1a191db0ef2095a95ad24f07d94ace24c90eea56313942865201a4020aea957c69d0e7d4a260e69288a55b129c87752ab8f9a0cda954c06303de0382953d175245d) (q (ReplayFast.packedGroup 6 0x50ae3f4883b0af520e64398838a84f4b8c23d541b834e505aa05c86d0f914fb626485e296834fb4518813116814fb6096813515714e4e0328267005203829bcca570142288a9baca7b0c5e29e29b8c89910a6181a88dc725064e069c88d515f8df21c52836c4e520c31c34379505f87a6413e2f68606a077057c3868fe8a03f1c2c1cb87429fd313b42c493770a7d3f161e786470c0d3ece27385db0bba162c962936a9f6307949d04faf8b2a3ebc36f86d50cca457c3974faf8b2a4e4c4884f978dee1c5279fc3d326cd13e636f84f90c193ca62fa927f26f219d2793c44f08f93bb640a88589dcf1854309805726e13b6e05089799126204c237496b8e1a14d24b1c683129317b49ba8664922316542bc487da43a21f23c6c6810be61992355c17f030a175226ac05101650fce42a8884826721e436d84fe813b02749bf899b06ce258a04ec4d502561354099809d01a60344067809712ba24ac1f98ff9142a1e344ee89151e86508c1d08a1d0d56417c506478d92ba24ac19381a70f1a4fb4506478d92ba026400d80970052025493f89fd13722814318824d047a3fa21f9c03d01a202640498097005202544e180a10f1a0acc506927f07e627740d3826d1dcd0fce4fe89c301a2033c049802b003624547a189d107e60e8450e83d507063c9a3c6c03d01a2033c0498097012a3ba476c81a7067a277478b8f43074113560998327013a00f404c809726fe2574488891513ba1e344e184d5141a0acc21c942b1f61135604e937f02660c9c488878d122a27744ae892b138600f406880cf0126025405081a71dae135419e8fd507423bb23c6c91513ba257406980c50132024c00d809700522524506927f0cf227f423d84d70d8a24ac12681a7047a1e324a4c95d056624544ee941b034e24aa488c09d26fe257409983270e4e00f44e88979122225245068a1513de034c06284d7012e25ac25b89b893071c044b7c5f32151252604c80970cf617a485487011409244604e937f129227bc099803d13a225e44ae80d10132025c01489b90a863b6c132891124fe28344c1896f12ee287415983270e4e209440f88730fc21d4c794837b0dea509a488c947137227444ae802b003600a44fe83f104920f4c4884edb8a86026404b93531db6209442b88731e52283493f867b13fa17a450283d30c62181a794c67f056625bc3334edb92f2260e04c809309fa0f1c23e49798132025426d84dd0b1e27724bbc32712e70e0c77f4949813a4dfc4ae8133007a25224b7c5f31409244611b891092d70c9c1598eff067a3eca4a4c9c313a227bc06980d1018a024c015801b012e00a44dc83ed09a212c41e6894920c23ca413282c7059241b414c903a929312c41e6904f067e3f12488cfaf067e407a461c3811dfd1da625986ba8e9f17ac8544685813202542c6443b88763b7c2308eda8877118c2328fc4886f3e5c0bf8e46865712dc77a4169896a48da099c09d130e04cc0b491f112e505a60b4891086534e942e8416992ee033c0628027003602540d3913f27ce25bc46c8213027e07ec0978f3e826702744c3812b8ace1c5a04ec03d01322524a058367122225dc4bc809d259225ca04ec96f11861c9c0498089012e02540d384dd0e5222a43c8883310da4bbc2bd809d12d6028421b8ee91dae071c0e282b1026604ac3a78168813b12340d388c30126022404b80951ff2260ca11897f056610ec7748f9d2836027404f81dd0dc20cac19486670e961a143b44979922a25cc0d38978a8630b240e349798e4e1ca43e98099012e0c941b7941b11b20acc2b6820f12fe067493f812712f208f419b542f841e0672a11c099012e49fc049802b0036508a82fc38320bd3b9e76b833f1dcd50ae19e8efe8dcb1b94a07c82709f9502ea0789490e4e00f4a15836712de1ca448a879112e6069ca05942f0b8a033c062809511b2084c0fd81c302d63e5aa17c093012e02542b28ef71fe60b1c1648ff71fce0ea486681a0a85b19fc398542b8a8a50944138099012a04d427f84db09ba0d9c2c78972a85319fca13c3810e81509639388ae92930d9c4a4542387e211f2a10c8570f9d507e05084391e1d50662b09348a82708f477254119ea606f475e540da81a24e4317893aa81b18f432489f2a63f4c7c3945409846a08f449c53ed8566506a7fcc0990126131c23d4fef8bda18227aac2b31df93d0e04c80950b4e163277ec0971e863bf40de81bf1ea93bf67a18093012e3b040dd8efc9dd7024c04b8095034e02843c68eeb058a3ba27f1c2b30ccd3f862a38f4589ba13fa48ac099012a156a474c915025a04d44744915919604c448a49338bda0acc21c866a8fab1f4c414478d8126025c04a8ee51fc20b1c7f1455b89ce163a01ec0d1019e4fb43c6940d007a0e8401393e90e4e05949f3892b130e277419381a728110d1e27285650a1d00f601380cf02ca024c04b809527ce24ac4c3832728223fbc776837d0fca1fa488987d5107600f4093895d05920cda072c5930e8500f604a8987004e033c0b28167029224cc7a2818f1eba3fec72e803d068e1b5437a86ff143a4fa43a189dd0b2615ea01ec093012a3bb4072803d01a600ac13f806d0eba20b409a855b082e43bc7fc5411834e47c44ee540d87021e349f68027019e0594a06851f0ad614943a19410a81b4fb4067802702ca) (ReplayFast.packedGroup 6 0x1862aafc6410d795576a24845caab717ac3168fd2aab3137499a8500aaaf12dc9d2555591061aea6d9c6fd0d0e1cba6d5cdb30d0e36aaaa9c6830d16358aaa8c2e50f55553e341868b1bc55536341868b1b5928e609a8131147143ee27886f290ff43ec43f511d89ba4bbc88e84fcaa9713c40b09356aa9337ac2ca8dd2902f03d440b5547a22620daaa2c4c32a87128c36655418a8a140aa9fc36f06da293aa9ec6811b61535ea6b8d68aa772d8c09a8db8aa7321ec43855378d0e4f3aa9ac367194d461e02d9186a69b1c8c9a655338e4254c643c88991f2d54be3688878aa5b150c2a28b3aaa57150c2a28d5caa53150c2a28d6aaa4f226438a5525826a2d82a91c36706de0db451e552183ea0eaaa8fc7030e85547609a951b939a0d9c4b65519a3b21cc2a8bc7230bda4d3298fc135263d4b1e0f892c6a37b075c8de51b781de46da8b5c17f22d54e2e316938aa9331bf4a4c546581de5192a31c2db28c51eae13f87aaa8a30b6ca28551581ea4e529e9c05d27a54f4624393d0a75703bc9d553e38aca4f8a458c1dd11610e461708390a5a3124c96851db85ca476a87cc27d21f11ebe07487aea2b70b648ad55138206464aa6cc4ab29b1527601f949ca9131064a444faf8d063ebaa27c1d9289d4f6e24993daa77f18bc9df53cd85de4f327abc5691ead4b360ed92cc856f0b8415b514b81e6452a895c0f12255544624790f4a1e3122c87848b983be22e2459c2e31165543e0cb94c4a98307b4a6054b783da52daa1bc709286d484e0f79212aa1b18b49c6550b85f609b20d9c1ed0365429617990a4aa130edc28955078c4e1d22a82c08d011e4bdaa81c4b50b9d54063908892a9ff1c9c44954fd847a0b42a7dc59b059d53e61cb9452a9ef0e04a2954f591061af2a79c633046e4e32a78c2ed04d51dae3b58003001e02baa77c84f001e0fe2a76c16d29051b063608714a9d71bc41ae514f8532453aa74c3af07f94b7e07e80b0a47f0b1491f4749a5be1d22a73c21704e6095aa72c4a903e61cf42e154478436511aa71c70909da16dc29a54e18b6e4e0aa6fc05302893f7e1ea93b8945728ac5138549146d3c26a598f091fbd537679b8e5102d6391271bcf3702ee05f60be8e36a9b7190c31b864d1bed536620994aca40b535c9028d66a9af1a1c3418d608c7318e431a864f174918e65d586391ac9522e31a8a9ea1f7522c87d487fa9163abc43f8eb0a92b34cc09a8b32a9175254a4554d587aa0f4c5cd4d8d9ace0f3c6c654d39b5e0f546c554d18c5a533e32186411ac94ef66ae93bd1aad533606080bf2536095aa65c4150c46096c3d487ad21d6201c0a980bf07fd03de10b82e504ad011607b8044a993139c2c554c783da051a84ec6f7213a1cba541ca8306ce2bc2886c225221952ae172833b23014086810827b2955531607f8086a987010c20e860507b5530625085870b852c262fd844d0ce92bf657e823504722c2257ecaf3047a2bf28b5c1d122d51a9e10e826c8d4b1a9406f86a6a71717ac9c686872715432616d80f50d724322a5fc05101593cf672281731e7952f60259176a8b7189ca2d54bb89ba13f2a5cc4db0a7d09c610b8270a74b4e942ea54b78b0e4512a5ac1cf01e22002a59c1c103763bdaa58c1dd029d52be23890b126d60fb2a56d4ad083e109484354ada0e610ac83b54ab84ea40c2a54c0d5004606c2a53c6ed0a2552962b894a389ca144aa44c411291152860118019028a15b409e549f86862292a4ec2cb014d1b069da86c0a937211c3be54998d0e18a2a4bc0ed04f60b6442788010eb200140365495882e104c20c908ea927086c8ae5491a842183a8bec2df22f94f8e38693e2a91f004c200427184e25182a46c171039e080a735c2c7059639aa754c2c91cfd38ce75484651c65522ea45842908564222a45d085085a421aa44c40b1d39521e37686e70a753a4e7498e7ca90b17ac303548385ca482a7eccebb1e07073c75b4ef19de23f640df8f029de307040dd8ef0a90313949af547f8dee1cba9ecc44f0ce939561a182e5230d10f61d9843c9c7707549ec4e39828a0662715ce291c76389c0de8e389c5338a471581bf1ca938a60e081bb1c5151f611e860ea5bf005400392dea8f71c0c38c54758e2e15ac4784e4180ce39047bfc413083e3dfa720c06700c238fe72084071c7d4126031806128e940868108287209151e6033806309ca14ea724c1771c9151d679b947502f251de0b78e36a8eb018c79b806128e739240b58e3a9e6f05fc0bd81731e6d51c612f877902a951be1d083aaa453449c91488c09d2709c4749546d80ca51b4148828b203951b603280611cf20a14734546b80ca018c1cb8356a8d3085c402916310d2096c1b3865aa8cf007c13254658eba200c20983f9001201baa31c2790619518616c915c8f5705cc3d547498e920962a2fc3af08120fe2a2ec21728b70b9c12c5263a4c62062a2cc04b0109515e06c90eea4270be49095455876e1152a29c70b0e815146149830ca89f15d40d651fb83be0ba48fd544d83aa04440aa544b80b607743b7544989de0f14379544785be097aa22c05507dd510e0ed8154a883111c96a543f87d2014c30c53ed84224fb2a1ec397254950ee251866d078a115aa1cc5850a7150de2d685610bbe139429a90c10a1950d60d284310b1950ce44988730cc9)))) (q (q (ReplayFast.packedGroup 6 0x5b2c454571da2ca5432b8dc3d31a595c661ea83d31a415bee31686812df55c5e26484c101c1427e1b78ad0907320e484f57158be6199a53cc36714f1326e1b38c9aab0b1164ac257138cca20e42be51a78d72469ab36c7232cd95c461ee8512ae1f1b8c2bd5707824e5c1a3cec81d0f395c361b79680ae1718bc9c6570985b603d48ac56b98b265ae2b83c3c70a295c16419857cae070d9c5c8570186461bfc43d51378e1a44dab7fc3d318e95bf62df873eadf721e445495a1110621b435e82c52dd1561eac396e8adf303d435b82dd234d5bde33f8666a1471c548518feeadeb5b2c3e44b79847a2de2b79c3d507a634aa8c6d18d10a15bc606188410b395b0e42a950caa9f553cb618df095970d9456556ef8b261cca9c4d389224d5bb636a857aadd712d49d256e98bda199ab19c7232c655b9e2a183d32975374639287231ba1501e44985ed280d5576251955cadcb20e433256e380ce46aab70c63127195b7e21c8468adbb493c1f756db8a7214ec25285c2adb3184cb6bc05704895b562a88d3aada7037426856d185ee4b3a22cc4a108b15b3e18286bcad9b13bc37956cb906615eab64d3e715455b1e25a84b11a715b161e693f6ad871a046f356c18e421c8c70941338b9e21244108132ad7f128422b56bdacaa4ed4ab756bb8956164c2e756b98cfe1cfa7f0c1311fc15ade26e84392d6b150c1e684b109fa11a44098824ad6713742bd56b18d061aeab57c01f00620fb26e0c7250e463702b56c5290de55aae36a93f69bab1c8c6ea540189ba5002b52d6a50c7618f45ce56a98486186ab4dd69b2d155a9e2a285490a9a2a6ab52cd350ca62ef26cac7250e463652b51c6fb0df2323ab50c5f904821862b4fc6ff0e615a761b38c66ad37151c2a58d52ad3312dcb4bc30526e5368e6d1854f1a795a5618282ccad2732bc2a18c74ad230d9c5c2568f830e430ab46cdc309ba3682a6ecc8b0a9231aa71bce3729b95a2e56c8aa50a862b02b44c49b088e11daa01c093013203140699402ad0f0d9c46a5685899611eab41c06300c2067a4bac36712e95a061b38a56acff1bdc37d86f9198559f603080650551576625084a32bb159ee2f986810ccd59e637d92f8acef0e041d5567583ea59ce17f83aaace31a0c84e566f89ca566aac2d0ff08b2561429f558fab1e11f2b36c8a91066427a4c4c367131159ae1b28904acd30f8cb33c3b708ad5996341947eacc70d9cb254faf88723eba535c36f14d559861b78a828eef016c3bb565f896a12c46a3565d8dee1a1c31a8880acb70d9c65056598a821452b2bc49d09ad595634386350d75594e1b38c88aca30d9c652564f86de29d2b26d0e10489592e1b78a769bab1c843928dd4ac93153c3269532ac8f1c94aff5645896a02842355643878a184ab20ce191db558fe11e90e6ac7b07ec194563b8df24be2b1cc1fb038558de36e8336ac6b0c4c150561f847a587ab19d0e5209d47968f286c6ac6308f411c8b70ac5f444cb16c6e1066d58ae07d86cca35b037c8d64a7986de29e2b14c36706da2e1ab13c4b10b9d5896323854f0c12588e8518714ac43109c210841520e5587e4489617a226215419b96170c1958662739618ac3b0d9c63e561b8bf2090430a56198a1a4dac1db9444ac2f0f1c0938512ac2b15945705613824e58462a0850eac1f0cec43888610c555836273805700a6144aa07d40f10b1582e4228804ac130d9c65d56078bd2184ab02c54307a613f2b01c127066d57e624b95f8ac031a2c37e872eabff13749fb55fd86ce2fcaafdc36717fd57e62638458abef0d9c5f555f5847a307aaf9c23d2b4156968f095a4abe321549c655ef90d220129dcc1352b7a4ee2adbd5b710b12de611c8b7888db1c8c23655ed8a824342992c61b0c2a0f9c99251e1a3c21b3a8f2d1e50d9d57ae276896aabd304c451355e786ce2c5aaf2c70d02be14e243ac78f10e9578e18c86ccabc3131c2f155df8a92191ca9955dd898e1b1aaedc31b06260382aecc7030e7d575e39f867f0cc957561b38c96aba7013c05955d186ce3232ae7c20f0bc13f7e33f935288db0f5445788912a2e205442a846d05923f7aae5c89310e6572aae6c36717d9572e2f9868b0cc95726050846cab8f50b436355c589561b3aae1c323066d57061f68618ab7f508419b55bd90b2216c3e988272b7356e419b55bb8c5e457aadcc6e30a0156de4138502ab6b12ac2ef55b3a6ae25ac0af85709ec73d447b181bd1da956c60d29382aa87125caa155af86ce3202ad6c49708ad56ae3e887d3104e1ca436d8500a66b4cd428155a9826a4cdaad3c3bd093e115aad2c4a30d5d568e37b86fd1bed568639185ed2b3f439430454338e4617b4a19559d88e2125c28684e909ce1172acdc7090de55666329863b17ad565e24b85deab2b069c599559386ce0db45c655918c82191c59c558f88ba125c23f558d83f64e92a84c099006604f4a84558b8a9e154c54e44d98ba2136438a558986ce32daac3c87110aa413a962d2c50bc1561606e8164ab070d94651558189de00caabfc50309fa0cd427c557d878a1172abdc367193d55e6280882710b155de1e283b70c2555d61b38c92aae715142a48d54aae315142a48d4eaadf18d48af556d8a8a15246a8556ba24a1cc2ab4c64d0e29559e1e38612aacb1a1c31a888eaac707a40dc55618462) (q (ReplayFast.packedGroup 6 0x250c482856503420ea4154492781ae1c34478806300c20d9c1b7897b11aa15940d093b103ea164c4b3891b8a9e473c89a48c180c2008c00c891a81af035c46089270e1a018c03080230032246cb43492786de230606b870d0e0a2614a3a96832cd5035e384870d0e0a1bd447880230032150449b8985140627344db80d7028a0d94482806500c601840cc8927026a3ce419e83a51ee1035e4c28365120a035c06a806700c60cfc19d88c107423f02460c9cd1432018c03080230032189c39888bb118220844268e3903ea1754493840712db04d4281493791e21504386836706de25ec46a8967226a22644508821109a25b40318061004600640a2890f033204d40fa95410baa0f1c72048f1a6fe27ac478870d12e923c69bf89eb11e21bc4032806306ba25d248dc145033d23c69bf89eb126e279c4f0806700c614ec29f854111e2164cab789c51132225c410909b1b6627c4a3489d309ba13fc09a891aa8d31c24033806309da547a478d37f11e227aa49bd469126e01940309514aa3f16dc29f551586320aa2478c56511e1527639383250ea523c61b788f0a8eb008c00c81448eaf1d5c38a546986da0daca3a89eaa5c757e4971546585ee4f7c15f538b8dfa4e2aa28c2dd2a290e460eb8390a2b70cfc8ad509981d2527267dc72119f5345e3908d168e0f1c1c84c49838e46260a2bbc7250aed395602e8e54a6bb0a34a34517f80b645fa906c72326b938ee19d80f692ff0b6c3b787c528a102be0b69465082643ac4538013000a02ba4bec08d1c75132626497d88bb316b42f144c98ace132209fd109027d132626485d90bcd1326bec8703241a320426484c112fe25f4be197db2a3d48362558c712fae3314906812b198d4836926867f2faa19342aa86bb11062214410889b2ad250dc36a920d19215f5e4bf97d7254a25f426697c2afb7175c38d57d9998e0dbcbea57d7893a4932beaca7d0bb24faabe9d1110d995f460938198af9f15042f357c98b66178a8e4c10723851766be485d9074a1d0a2ecd1c90bb25f2438d57cd84225f0abe5c56d0a1d5f2638191c9998e083c8e4530d8d3a4c32be3c63525f1448626e812f09fe448489957c585e24f22be1c39b07320382be0c56d2b9d55c62d385e29b3b55c469b854f1b3922de45b8f96948b0dbc1b68a44af7f165444457bd8126026423e57bb812a02642c757b9a6ee4acc23b57b7a2ee0aaabdac1610a765dec29c5239aeaa43ea342c0950132033c91c8684abcb057caf297b38de24d52bd8c2fb0d915ebe37486eb02495eb61f18612ad530f9cb5457ab8bee0f8430957a98c3618542fb83ec91eb0fa4b5448e391ea153c2a988e291eb23d42aa89aaaf4f1bbc373835aad27137428050278bea3b9c81354dda9ba5a4abd2d5b30de25e0aae0c5f92b815b3638696ccaf0f17cc7f15767848a087489b56b585664beaa05c69b2f321b3290ec5a3270541660298244a06b502c3334d178e4e1c8c68b4cfb8e4a1c9c67d503387c213a42895027aeee5e1a787cf0f20660b1c813502b89625ad423486db24393c8e25893a49e3b0264bb34f139e26416479182c920693c4e78982c505963c72789cf13058e40aabd1d75520c15e8622b85f71dcd5e7e329863b17c55e7617582c0a0c313b4830579baaee115abccc2eb05e219dabcbc2eb05795e56159837aada70324b695793aeb21b22bc8d7592ead5d7e2fa86152ebe015c3094ba1ad4a15142a48d4d0c7a2e82bc7c21f05855b6637782212db13cf679e817b02d63942bc6c1a102be07bc1d0578b83d2046c0b252e5805a4b92bc4c67f0d915d9e1db803299db5d9c66b854919d95d9e2a29766af0f5e1c99956b79b7a5adc6f957878bea5d8cae0c01f00625702b5bce131ae6364cb5b8dd8aee70db41b78a5487870f0c22a558180c6047cac054dda9ba153cbb957858cfe19dabc1c15f226e4d54bc0c2f904cd5dfe9bb96bf0a695df617e86aeaef712948775765aeca3132bbcc5410a795dde2fa93330cf6087cbb15775ad7e163abb9cc6718d6151463a57718c7a305ababc6cf2eae1b22bb7cbab17a612c45da576d9ace18f45d6576b85865d8c9995769864a3bfabb3c54f19a52f2e5e194bb17955d9670982b31a3943ee38690faaec719ec34d82bcaec3304c2a28c0eaebf17d433d91e30c295d561969754a25f552c897906caebb307461d8543185d5d6e0ac8198aeb3032c06686aeaeaf12742685755865e00caba9c49b09a15b5617d8266ad375a6c54b85531a615a6e2a685451535525e02e9496ad175a6cb4596d51b415d2638684f1065e1bcaab9d7491b4755cc6d157518e6a4f3c6e685951bc95d3e0af8356ae9b25acba5c70d0de20d62b49d69319295d266b98dbd0a8637caba3d67f0e295d1619886f28ed7017c3b5574382c64d5a9e0d3c1052e0a4c1408e78ae83045c08c86f2ae7f0cbc1ac573d864a0c8c62b51bd843646f2b9dc4b72cbe3482b9cc2f10e81111623d92e3088a437a55ecabd0a92153452d4abd981e155452f4aa1957a15242a68aa0957b34dc2aa8abcae6f1374b8f573586c65cce1b28a52ab9b08f4ae6573186ce3192b97c6f70df63332b96c23d18895cae11e823916ed5ca62f68664ae4f0aa490482a2ae4b18c470555c78dee22ecae357238e421c8c6db571b87aa5c6ab90c23d189555564299554ae3f) (ReplayFast.packedGroup 6 0x1784a6385c509ee027c7e5875d105a155c0de8fea813f027c0738045037a07d4a0c850b0bc2531c28480550b8a13dc730835303a2080c3cb882b0aad20be1d9848b07f5157e1c0952086a739741d18e5b1fda296c4a6894f06ce04e40d0836d17d62dac1a7834b06a64b2c150409f81ce01140de81f52832142c2f094c70b8a13dc04f81671fd6157c417882b105a1f143cb875d040602f40e88fcb1cba0e8c72d8fed183a0c1c383836317d53fb616382cb1cb24bfc72b4feb81ce398401b806f0eba1d7c3cc87c5040602f40e88ffb07463fdc1488fe7860e0b1c1658ff325fe3f9a7e5c03700dd027e2858055037a039c09e802d0226249c04f8fb5830205c4723409f89ee3ed452d855f07c6027c416938b153a1d7411e806f1cad249e0738e611f4a00dc0e7816d124e080a7e4c23d16a53efe2f4867a9f6f032406e84d29f6b2a540508a5a9f53125cb334e1d83ea38727d1c0a114d11d960d8801d0ec93e7e193837c9f3b0dbc5514f9b83da06c2771c17903ea3cdca3b4ee1869e0eaa022c1f5008a040c70ec5610bcd2d5e16e915728a11d9601783ee8ab33b1475b8eb91d7e480476041ab806200bc198924e8153073c8eb814c808b07d4a5e856d0bc201142c294c72fb901160fa94bd02ce3fac2b685e70b8a13dc9a48189008a1d940e682030f2e20ac0548ee10ab21c4c77140a983ea52f40b385c50eca0734101879b0f8a1e543b187810f2e20ac3c9856d0bce17842d190b12692062409385af27ea4f9c7f5914709560f1c27b81bd1c3a117c26383e301523fb40528001000a33ec0d58b571f362cec5ac864321cd3e6e7cd88930eaa3e74ac8864d16653e7636186bb06024ba27cdcfc90e263f2a5abcb3916ae2d8c19286472b7e51f270ec16704de126c03084d30d620c641d593a11c3a3ef46058fb49c3b15643898fb71f7e302e16b830c8ecb07d4a5e856d0bce01142f09349031216bc9fa81671fd6451c137849b0b2601842e284f71f4a387476b876509a61ac418c83ab1f3e0e049d08f9d05ae0b1c18687c11056156438888a90e661f844b88c0a8ecb07d4a5e856d269206240b38feb0bce011476b85e10b4642c47d191471f4a16bc24d804b00c2171427b845f098e0f8c3b28f99053643349c58fa71f360eac7cf8029043e436c7ce92671f52198c8d4476580c2029c3b2882b0ab21c4c7d3404588ea0112053d099007e3e7c053921505923e727f6c1bd007e02927f5c1f5039e171410187970f2646140a994bd029215b42f391472fba178424d806106725f7c1d5809d298e3f0486d82d505f23fac238935309a53fae02d814f02223fac974833f1fd93fae19f8feaafbf0ce48a3849b00c20c4404e85af01c15f762b6819cafb7040c04350b783e242dabeccf5d003a4712bebc22505e60992beac62128ba1eb44358658a6bb188c9ae83faafa34bb41fd9753801e00548ae56bf876e5afab84c4950912173aacbc4950d2955562d3858aaa830bec13555158b4a565c2c453f182be068225ec48309794e2e02b824c96a719045a6d3f10da61b44acf43c58dda162c2c783c52d7d2cf6250845495f71bc43758538917b1a0caaa8fee90c74e2c19d95148807218c57d8b2708062d4c45e937f16a92476309976308e2409a45ec23106ce0dbc58b8a2f11e2247c19286f7063259ac9a986cf0cfe127445e838107261cc48e480e11176040c3e582a9066e0d3cbe848bd8756472413195408807247c57d88f10d624dfc5aa836706de2c5c517891d117a2d34121970907025d4c13182992cd60eac5a7820d0c6a0384386933902be1bc437797550c26100c1ef8b310a7e133c59e84a909664242ba9cb5506de28bc1b3974f162d5c2637b88bf8e42468a45ec91d0dee08c432088bf07021cc445e8b30917f08c4ba7825127162d3a45ec8bb117a22fc429889b0eaa183c38a841b0d754f3e0af819e910b215ca7f486395f64dfc5aa93cf169a22145a9864110c60bfc5a9872110f2220c35e891d8d0e2d3a48cc44908f9218e9e78b4d15f64dfc4428b5305462d5432086f7123a24641288b4f0bd6218a442d37f16aa247c478836706de2c5cba98a2e90c74e2c343823d0c56218c43088bf110a36cca9b96550d7a121c0ef9708aea70c6436786c905460aac24e82fb02060384b35c2072bf30e541d553cf95f64dfc5aa86f70e56247c478935b16a657e4b35961b0c2a186c2f486ef0bea17dc5a786a50c6a41141b38335162e3e5402a803302260d741ad8251070218ac9e7968790c622fab35d37f16aa0d9c3868b16abf31a0c97e8b50a6b70c6436786c90c2a12749ad558d89e214eaaa0c3570756547e86b82a8aa2b54dc8d0950ca9870d9c5c4515981ea121c8ac547580ae3c72969c5b725a54ec6393958ca3fb01648fe522388c2530a8e7c49128bd46ce242945e9f83040c03081f324453dc604b82f301c13ce624583b307f108b616082bd045a19d2720c11b296d38e60ee81549433040c2eb9752940717d433b49f18d2e1b224f5c3a70331279e34b86768ba307d448d40e583ea0e9c07285d093c303b403849d386ca26124e6c1a102791dde2418776938b10c433a497b80ca018c1ab4975847a543246ac36706de23524b8c32506f924de1b38970924f46cc0374705881a41f206bc06500c60184382870d01ae249c4c2836306ca))) (q (ReplayFast.packedGroup 6 0x161429f4237846e3fba787c5b70e853c06273850f1ddf163ca6385889d674d9ca934eab803e49ca754c04d01653a5e39392f89d2703fc1094e9187c61432747d23900653a2e25497c49d0f1c242e0874284eb09d47498e7284eb3a1c13d8275206d3a1e8118287209939ee04f82871c3939c6b35839728a60eac106930c9cdf1394386815f0a7539ae2ca947e9ccb13949944e6189ba17b41ea86070872463272fd4190ac2397602a850c9cb70e0c193837a9caf0c6c1334e518c5a1a1c37e88809c9b0cec723c2e504b92f5e12e8a35a32e53a2519c6232fa128b631182e523d128a62499506944b1504389871f1769287e35286a909521d0a4e6c2f7057d25364a68293051a0a0480e494d929a09cc142904c929b40dc13c90228e5f165484d88332dda1cba493d7c30e8524861e78606922f177c08385e091931904b19482b8c46189c7ca47958f2a06fc0dd8f008f2b3bbc0e08fd68a1314247644793925624b4492965d12411d1e14e8ee08d1b3b3c7a781bd1ec1193e7a381bd1eb114267ad81bd1e9106e60dc85090c9e2f6431a8bd68c9f18bc3208bde8a1318f4324864f1be90816024964c837306e45d58bdb0c862f9a0dcc1b91ade192c6ff41b98ca218e2052c9fd047a257204fc0391055011614a80748003039c02294190a1606e401b8000807f1e643e1403782de05fc0c18e50800307d40738045013e50640dc85c5040a1e5c3ca87630d1a245c4a6850b0bce178424d87930eb6531c01f80a500aa049c3a3800104de06845128a21064a273419b92670f9228cc3f082b325ee4a2449340018e8e07d40738045013e50640dc85c5040a1e5c3ca87630d1a245c4a6850b0bce178424d87930eb6531c01f80a50a120b5446489cd014600dc00081cd1cad273604d8f13139a39b420b9030939b0b1c735841720492326285805503ea4b944e645098e8e07d40738045013e50640dc85c5040a1e5c3ca87630d1a245c4a6850b0bce178424d87930eb6531c01f80a50a12163c04d83ab00aa07cc0d08a2d027a232c4648a21005e4b94b8b8f0f14520fbc21c927f1465249e7438e83082a3a2a3a3c1f501ce011404f94190372171410287970f2a1d8c3468917129a142c2f385e109361e4c3ad94c7007e029402a87468003022c0008037109e39bc2458e708e8f06841d5813d040300b488740a58a16179c08485e10936049c1e380a509a60f8c0d08a25146a28c419283370c865242052c31903421c7c51b836d143d00fe01f80a3014a117c100810909a60c640d08235143d080601f80a32466022c7238201124e396c7488e8f214a04441d987471cf108061648231013608048528f13082e415a723cfbd1c9a105c7dd4afd80560fba4a6c1f52832142c86085e6922f039c0dc81f52832142c02281a1013e289a346c09f03ea506428585e10bce015404c847121620edc7d485a90b4e1a3446483ef093604f401684370756443c50190db099a49aa21bc5f5086d1a360fa94190a16039c0dc80450341080601f8fcb00da47bc8108417209506e60fa94190a1617842f38509013e039c02285c5037208143cb879523321d6c3b182010b4642c221bd7992449080628585e103e2142410081470b1d080628585e70bc207c408980630956142402a843707560bfc09e82010d1a19fc1789225122e249439293fe8d1b0eac100810903e214bc031849b0a62057c01e81ab244a483c019831121c2134c22f83e3014a2bf401b868c840307c4031849b0402444221bc50b0bc2044c29780630a12015404d83a3027a14c42ab8201086e0e4c17e82f9035600cc870894d006e01b48108fcb0146105c789494d924e1a363468e70924f00fc9198ea901451a367348e7527ba39ba21bd3f52f1908060af809c8373060c0fa85e70bc2044c0f881670b4642c49fa92a30e1a14bc073808b037205fc0fa85e70bc2126c2e28ea51d56017c1d9848b1cc2073421b82010cc21e5c3c99199109e100416a868d0d5e3aca21bc5c5039a08043c9884f05aa10dc743877fa7be0af221bc77f05be3a5c9098e7a860f1284a2a409f813e5062053c3bb07dd027e04f80e7008a06f405381f50a1617841d180550b8a531c21b852f022604f40b38307124e397a2abd3df221d0c1e0de80e7006e155c20b8ff5052201b43ae875f0f321f1410180bd060e0b1c1658ff125fe3f922abc037037a039c7fb829100da1d743af87990f8a080c05e8fe6886f531c02a81bd01ce07d40d08437027a00b4086910f0aae00dc4a68ff71fe60a4416382d700da38768f58306929b10dc2168fa7021a039c0e7894d2919155e21b80e71c8e398472d8e59015252347f682d70f361f141b18306886f3ed4730816d1f49029e04f8e1d037a039c02281f50b8a0eac084941900aa142c2f0849b298e16bc72e81d1124e399409e802d004e008c08681130aae22ac888831109a6091422f80a702de10da053c0e704061e5c3ca91850ec6053c0538f989ccb07d40d0852f1cc93976a638e5d1ff610b47fe4e65a006397c21690068aaf531c0de810d0226155c0b781cf01ce080c4a6c797230a053a493c927082e105473249279cc21064807482b850e01b22abce471f4a105c7d043538f32080a04fc1f52832142c2f0805501ce01142e294c7013e06f40b3813d02263ed4493409f81ce01140fa94190a16) (q (ReplayFast.packedGroup 6 0x4a26402875f273a00240385271a4e201c2939d1b524c71f0418650b383de498c0b2851f003a3b3c20784171d9a42cc7135263a1ae389c91cc1911d9e105476950d7882e419628f8ecea08f43341398ebca05f022435986b51d9a3b0c17788aaa03b189c1d784930801406e070930d255e126c3664fdb86361b3c7e8c10305553ebe7d78e9f082641ea7d7c407081a3ab267bc72319ed3eb6b458ab7ad365a9c2aa854f156d3de639886f72ea13dce15994069ed73dac7b982c51ef114b629085190de5149e293852d2279399e7d7826a9c93392473381731f5939260c28e489f5f1a9c1554f8ba6ea2a027b3ca3915853d5657d93549ea714cc3794f4baeaa4d52582cf4b025a04c45824f4b94be04d45104cf78e4a1c9c67b4f37a76e3e0a790cf211f1611947664f2188ce11847654f0981de498c25e4f0582da054a77ed38f03393bee0e781529de712142e6840f097d3bc601090ee9dd316c49574ee380aa051225ec461097939f602580829cf30b8c9d14e699cf2408c14b8e689cf30a2c1468e7c99c75b641234a0197e608f465349e389ba4c642bc42758b861a14070411184ea280408889e304ea28040888e6c940309d4144828f04ee39e24f1c27d1cd12766bcc869b0d9126c6390872719c525569c394ba92773cdc7719472926b104c2038ea09203107484248cb8752178a044c8cb120202241b6893a9203022431e88cb0c7624d2152c26d0549232e04e895513b226c418c86cf0956232c9a991a912021c942b980d31402407c1cb8593075607d4107815f26721bc43778613218243a489489e2940326c450089d89d1b1bdc8d149e38cfe407c2eb898d13c6279448f8e89864a17cca0d4e7f841e0eaa4aac08912aa18ec4a74a01a6a626d68d480d301a21aba4d8c9b1136a022431d8a0093b3022473f89ad0c7627ca4e5c7270e46264a4abc0a1026a0722480d1f10112276431d89a491db137409784fe91cb24944ab8efc91bb0acc04c8093012e02540508f191dd210e40d389928d1b3c2434648cb92020224013801b11ba2454465813d13963a244728e851de1239604488ed11ca10e447e91a91de1272e04c8093012a3c147468fdb03823bca465c08906de232a46ec8dd1df523ee47d854d13953bee044836f1de323dc31788fa91bb240400d8027028602248d4836f119623f44688f5511b93a3604c8093012a3c147a54e8587c65ef2480c0891d0a24044d8c0890c9a18d44d84e8986de0222480c36f12013a1606780c504263a24742801b00520934044940d018a006cbdb4e899d0a022418c8e890c920dbc47b4e8986de233a742c09d1d0a0ea48d480d301a21abc3644e85a03e176c741c3a90d9d39fe04486470c5e26c273bc593203d231e21c96e50af121de1d186c88d0b034c34240e985920b1c7b34089811200ac00d8029004e515a044c08901d2231c4ae899b064a01a400d8029140a39dc18c82ab046209348d49353141a19fc2f982b3282e199c438887722261eec4958337037e0b4273bc8c71de13966050846e9c5b1064a5640e9918e03a2504d4111e81253677d8fd1037e3d4a463d385013904461418295051e4072074c089052e251a044c0d100520274744808904ce4e144a38e811299022604e938514123a244ae8a0523522834463809d01a6034404c80930112025c04a899b05663c8473b8e591c5a3a147418e7f01d2187c2458e8d0d5e1aa408886b103ae25fa790ca091d1225748d48a0d013a266c1598a0501a6034404980971f5e0a6c80d86a9142a1a0482e8f21059640ba80dd35b0c2a186c367870b072e1bbc91583ab031a0d6a7d7ca091d1225748d48a0d013a266c15980d301a23ebc9a986cf0d5e407c1cb83ab06ae176c86b4faf940a28248d48a0d01a6034404b86a9142a1a047d790649d13027450491a901a6034404b8e89270a0c645068a0513361aa450a895d05661a047469065053a3ebe31190469de3281450a863713713a2604e9385141246a4506802901a2099c4cd895d056625744a3801b012e00a412282350502406a740c01b0052091273bce830c4639da284cef10a11392e75e86051d8d27fe50089e313fe281c4ec8faf1379044639583390132025c7428e811d1a122c1a7873d1c963a2408881d50aea1684a4d8e3894130274504923924cf4e144fe5239813a18c49c289b894134e1450249958132025c33d495792ae28241598994a4674ddc959847aa43f00c40178330a42704e40ac8565033d48061f194a7267947be3918878a3d700bc27991e98b1e3e6c2c451d7ac46413a2d2c4470b4a16228d4c097013249fa8cbc5b724bd463631a8886a2af0cfc054509d8b96074c10150998b26427282bc4490ce941361b38cb29ddb129c8dd4c35ac6230d411a8bcc8c1f11bc776860ea0970db45c0503186da2902812c36d1495408619a900fabe22242803d1650c0d400e952924d25764fd41cc839b23913ff690f80729ff717ac7e94209841216bc2f04ff7826a2cea7fac5bf255d3fc65aa81351b413fb66d3952b1bbd36662a48d989fd7352ca958d329b33153c6cc4fe78c6a2b7a7f2c23d15c13f5e0988b429f9705947dec02d04d93eee34f86c89f6b0c4c13182a89f4f3a2c3634b5781ea2d5a7d2c4392e253e861928f9985660dfa7cac6ff0e420e0c8d14f4faa8253c43644f498b22) (ReplayFast.packedGroup 6 0x434017802d029207ac04a82f900ca1b9c133826d04de0ce4bcc8ec1235605443bd87c5255a552c86d927d01c61ac472b8c0b1d8546ae75b817702de05cc7678ebb1c4e526c07f91ab0a7d5e660f5834905f2089415f866f20c243ec8a2578d8ee6425419c834f1d6e5d460b98152ae27106476951f5890e47d2b76c7ab1d7d5b9628e8ecead4f198415f569b8c423b4ab45c7a921d6599e19f8152acbb004c00a814f0ef20962b18c803100a43ac8b1814f00220962b11c6231da557c6030810101c1564620984171d9a175c767552783a20b6c427552183623ae2a66c671057d52f604782e12335486616c82df1d864864760539fa1920bf476a524fa49e4e7aa57c065013e01b475e8035043a00ec019924f1d8d41960c29064905b0fec9ce8623105a3b52a4dc19701fe48eaa0dc1cf2835524e1a78ebea91f466479c545f88223b4a9cbc1911d9d4d76a568ec301ea0a1c01c80710eb245cc9ae8ebf280e4e5a9aed4ad1d8603d4143803900e21d7c3e2875922e64d749cbced5271f128c79c8ecaa6bb3b0c14380f505ba4b2c35b93e506160b14760522d843a3af49cb852d8452089c29680ff0206040476182251d820b147678ecd1d76173429385e51da60a245b84881843a0a6c1334285850a2202864c491271e3b42440d0c91d7e05dc9ae8881016e02f406082d705ba054c7608ed521d61d7404f8e27245a3b342078f3929263b2a9aec0651006201c8758761289a3bec0a881531d723aec00280b503b6077404a806d1d8a3b4471382f901fe3f0486d8ed30caa3b32440d0c91d7e05dc4408e2701da105c04f87590ee605440a98013017e0fe2440c1771102121420780f507f2003c8c38ebb0aba3b4a440c06502ee3b3491680bf0926122c24881531daa3b2c768877b05f602649c787f30f8a1f7c96d8ec51d760e3c8958373238e1bdc440522d8a82517c763804b1da6105479c83f91d960eb4a5750c982ee0b6419f90c9042e539c76a94cd0f521eb48ba90eb100e1d64a268efb02a2054c75c8ebb0026001405a81db03ba02541fc806d1d8a3b44a568e2705fa3f0476652238022095a864c2dd09265144313833f04ba1ea43d690eb100e523c0a84659875e52b424283f90c0a010c1d787ff0ff6488c76588070ec2201443494ad2366389c32a883109463b0c35c90c90cb146ce0778070a193187c76a86231d7e0bec03288070ec24664044848500be03d496c949b1c4e03fc07081cb03ca466c16d8ec4906319542ae8ecf248e3b1c1d7819701fe52b424291031d7a392c9ae882d9d7e0a7403f801f2da919562ae8ecf248e3b1c1d781971daa4c643598ec3220620c475e455d81fe01842ae8ec7075e46cc32a8ec300923af44168ed50d6620c61469490905b3af476383af07ee150404494ad090a0bc474583f90ffe1fec9118ecb094646ec29e455d811203fca568061090a017c0258655001e0ecc765922d105a128ca5e86231d7e0bec8dd80e11d6e072c0f381e51da23b142e390c91d8654843be871302ee20c42ae54bda95a12141ff522d809652b42428ed50c3e0ffc98c8ec30d66187c32a801301fe200c40290eb10d24b041378281051a01fc8e28ebf1d7a059c75b914f0672054232ad4ad297a3b5430f939d0d66201443492c10e2609bc140828d0caa3afc75e8601245952f6a56848507f220b604480ff295a01842428803100a46648759163103220b4a908ec3297a53a2a90c0ff00c20bc474593cd01c246ec7688ec503c23adc087833d1c7120b68cc8819100a458c401882d01fe52b424284a91da2171ca748ec30e2615740b3910300fe3af4137829d1d7e38eca83c3a71d8953a607a86b9097d46ce98c8ed50d7252b407a91b309463b2c25e90cb1e7146ce98c8ed50d72022407f94ad00c203d424291b3100a46648b18819097e52f62e38ed103ce038416a82f705f63b0475f821b0c4609f412c54ad8826103c2038e27294f3b3c9238ec6a9370244765808f1d824c643118ed51d7e524e338910ca8cf519c04154918c3e3b1c725840b273a57bc32c548d852e01caa3bc3b11cfa3b1aa39c08f2925506e28f8eb6a823023c0488ec11d96125c9d05263a8a20b9c31384930092040c769899124c6102c20a91771d8e3b3c92381911d763adc07881cf067e4602931ced30d6a0124a2886270926498c0788ebb21a63b3c389865d10ca45cc8ba9410a4c73b4c35a82e728a2506c931545184fa3b4aa0dc627092646648da941187f60054a2d540da6323b4aa03c0f505ce09ec2098a289f5311c47d4537581e2074c9ba53ff80c2040c9fad0db27470224769538f891612147658ecd01323f029c3c4711d8d4a062978eb6a1ff4a04760917d0f5a1fd434786610cc63b2c2c390fea50312940f98061274203fc75d81cf0b0a3ada939c21504363b0417a82bea4e31ad413e808905b24a0424484951d9a3b44939800704363b0417a8fc124e2389a939c6b50c4209f416c927304b14dd635a862104fa0b649ba808f001a3b0412c82f50f5a0b043fa86610d1d4dd616c915d04e2086c75e92ffa5fe3b029b3ceb70ecf14bc76844838122120c3b3515ba2b63ada905ceb702ea482a720c3a51d8a075c0ed8eb91c823ada994c2871d794c6698c829328a14c6630f8411090a1f048cc83fea5973b0c16e86b704de03d42098ed324d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1439682e903b6016c769808901fe48b490782691d860ce435a91fb0d2239e41598ecb2df20ef485a8ecc84bb065c12e877b0fbe03dc91696d481ef065c32a8ec51da60a74761833d01ee3b3c32bc177238d1566a8781970caa036c9168f5504c909760cb86551d8a3b4c04480ff00c20bec25380e103c23ae419e944c832f065c2ac8ecf04ba3b2485e90d484bb1564767949b1da2491c763819704ba09bc75f8ed3011203fc030862308160ebc24883fb100a46648b1881922fa3b0417b86571d6e078c8dd91c909463b3476588311d8603d435c84bc8caf3afc12e826f1da6188c2ac8ecf248e3b1c20583af29363b4424883fb100a458c40190eb067e096c0088e388ab3065c12e826f1d7e3b4c04480ff00c2195c76384210ab23b3424e8bd71d920ebc51a8ec11f620bdc76292db23763b4475b8491068628b251acebf1da62f5c76486230cae3b1c210825d04de28d48be4559832e09741378ebf1da6022407f80610aba3b2425394e71d82495407091bb03ca078475b8ec51d7215641a191690cc21cac3575255832e09741378ebf1da60bf41788ec51d8603d435c833b28c643dc90d4bd7832e129c12e8ed3011203fc5eb8eb7031a46ec90482f105452f5e0cb80ff17ae45dc85ec02125592f5e75f819729ce3b04253825d04de3b4c044816724da3b0c92b82f11d720784af84657832e3b4c32b8ecd0aba498476446579da61c4c75f85410e3e43047648623082a35920cbced3032e491c7678657084e1054432cecd0cbb430476446579da6065c9238ecf105a1c4c75f818d1d6e0cfc12e816700963b54310826f0cae3af410b945d0f5a21aca65865d0cb63b2435886b30c020ed476683f1283242f2416c04b0ed9195e0cb92471d9e3b4c75f8ed50c420b9c12e826f053e3b0c35a8656832f3b4c75f8ed50c420b9c12e826f1d8e20b40cb8ecf08424f0c14f8ec30caf1c4c32e886522ea1fdc72682592fca3b14939866124e1065e76a882d1d8e3b4c75f862104ba09bc0cb8bd71d7a392c9e1945d083a1eb4766886b0bba195c38794a497af065c92a482d9d8e3b4c75f862104ba09bc07f86b10d661ad47668ec3053e3af4725945d0f5a201c43587ef1d9e065ca4d85dd1da242f424a8ec908160ebc41647ef88421c4c32d425d9d7e03fc5eb8ed5010e4b047618ed30c420b9c0cb818d1d9e3adc1408713067e09743d6886b294e451c3f78ecca94f188476384210cb6433472552c19da61884173827d0d6a543c76794c5031a3adc389833f04ba1eb443592c10cba3b3421091471d8d4f0e75e8e4b2fa92f5e75f80ff294e3b0ca878ecf17ae3b24a738ec1010e49b610d82d91da609f40b3818d1d6e0cfc12b87a90fba471a5ebced304fa543c76782d90aba188c20a8ecd228e3b1c936818d1d6e0cfc5eb526d9da609f4a878ecf0aba3b348a38ec7075e105431182d927863af410b926ca94f03fca538197010d529e1788ebf1da6022407f95ef074e0d5c77694a6abdf3b3c769871f074e3b1419d82810e262e3aa53c06106ae471400d8e8b2e99463e01080828cab03fcbf480832fd20be40f280ff00c209bc14d829d1d7a3b0c7698089231e03847648655093a3b3432cc6590aba529a32aced50caa187c35a8ecd21a6125c7678ecb0e26105479c95ef0cb95fa617c81e500c2006c024804b1d7a3b1cbf4826f053a3b0c769918f1d920ebc32c8ecd2fd7472476a86b529215fa617c801f04cd463e03080ff03ca022417c80e109323b342538ed50d66127c76584a51da212041d38ec30d960a4c07a918f1d9e491c7638479276e1074695518f8e26109c2e384bf1032219c32f86011102392c1da804b07e250646a847ef8d664b023d0d3771d951a262128153a1de0ed476340f783b60b6c07b8e2701da1eac0b982911d7e463c3f987c5071e0c3439586b1214a3b04047874d09021a2476a82fb0d5903de0ed80ff032e526c8bb8ed1004203dc3f797ea81ef461403381db00b651340a994431d72059c0b78173001600140088ebb1c4e526c92381e101fe3b4490480871d7a09bcbf487ef0fe61e848da80f71d7e0a747698ec31c960b6c11f82c51d823dc424084990ede03d476657e982e6389c0b78ebb01fe059c04391770042076cbf58ec3053a3afc17297e8afd70b6cbf4c38f0e5a4ab476a57e782ee054aa73c4a701fe018404b8fb105ee3b1407091bb05ca078475b8eb9068651343bd916329ce441c75e525b8112188c3108ec924b63b52945ceb71eba063494557e581e23aec13c80f51d9a02dc071806122fa097412c8ec1042e025c75e833b067e3b1475b8fb123be126476a92631d915f8e1bb81acafc3076c02d834328e2466c8d891b50022097aa38c00b001a51c2befc2d505da0bbc75f8ec504360d0c12f87792899205e35b8816afbb073c0e897c59d6e0d3c76257b78202389c01c81051d76042476680e30196073c0b697b71d7e5f74be2826704da09bc19c8f0580da459c78257dd81c6040471381051d765edc75f816d039e00e406597df1d925f74133826d04de0ce403687590ee6054abefc1051d76040471381091d9a038c05757dd8062033487757c5890a121c76485271da15ede0e782df0f555e660b3816d26bb059475b51ab83ba07640e98eb71d723aec96b935d1c4d054617c802d0242054487d826c82a3) (q (ReplayFast.packedGroup 6 0xa747698e2721a63bb402c8efb1d8a3b443ae875b0f32471475d80eb04061fec1ed85c51d6e3b340f48eb9011a473c3628ed501aa12548cd51cf81ba032426b51c583c60c247ae486590ca46ee07880ed231f3aec07b8e26a1a742f43b9814e90cb42f43b988650f821d6c77d8e2701ee0bfc0a783aa9ffb1ac426b4f5583e207b475b810f2599219617f886510863d547fe82ab043a542c76987df1da93ff643288431eaa03dc14d8ffd1d75053e0e581ef03d6053c75b50bd90ca210c7aa87590f7a3bec71380f7053a0a6c75d8ec31ffb3af484a8ec105ae0b1491e47ef9d8e392c3f747df85ba1f7a77dced310863d5477d8ec305323af401c909c9df7219406d80ed013e1a9c75e486590863bec7138ffd05323b0c76980ed217a1d6496c80451d8e10ac20c8864a17b210c7fe829906721dcc7ae95f89ffb3bec71383391eaa3af401c8ed3213a1d643b987ff1ff94276036807301de109420c8ecd0cbb19747634ffd9df63b4c19c87731eba3aec3fd81631d6d3d760f181e11d6e45e475c47ff83ca07bc0f58ebb0ffe3ada77dc84301ee0a74afc484390863bec7138f5d02b63ff252ac72d14a93ff606480869df7210c0f18ebb02fe3bec42181e31d7603ac02c81f11da207bc7628f550396032406d806d0ebe1d6c3e28ffd04ca5f5c10e8ec11d7a48fca5e8ec3092a121c18f8ed50d8a3b327fec16310853bee06d80391d7a08741334e17885a3b4a421c8431df52bde0b98e269087032400f808315ee210c75b4af79df63aec0f28ec503c23ae47aa8e17044a3b041bb8af7265e0722421ce271eaa03ac0b68efb043a3af401c806d0eb21dcc42181cb03d6053e087814e9ebb032406d94669eab3d54782429385263b0a7aac26f0192036c9cc4f059da60a5c7134efb81b6099a776c1f103e6079c75b87fb1d7539ee0f181831d7539e6420880297af05fc75d81e3146b05cc75b4a2d892612547648a258a3a3b424dfc7590ee64b32421c7fb1da520c624a829d1da63b0c16e86b501e249a4a2540d581aa3b4a3fdce27052e3b1419e8e2701d6072c3fd8ebd00723c123ffd1f91d711c767138ec505b603ac38e8ebd1cf60b1484a8ec08ff707d45dd83aa8fbf1ad418647b1a1823b1a38ec1f5229e0eaa06ac0dd0192035471380b705c60ba416e8ec11d8a3b0c7d881ef03d63aec75b810f02da4f1475e8039051e01b43ac8773114d120e17382830902129424c849f0d263b447668ecb085603bc2418599097d196630f84191ffa0ffa32bc0831c4d195614e855d85da099a2acc0390ab23b5430f93aa8ab300e421591b30eb245cc9c743db81de05fc84e438b8d663b4a142cec7075e5242134c41129d10976b11821704b609a43d441ff80be03dc75d81cf02de1214079825d1d7e0cf413482850ef646143f987df0f2e52f41b9820303fe3b042e58225056e023406182db05d23b0c76a829d2da90ade0e3878721361f8497b838907160ba4a3f428581ee3bec75d426981ee3aec0b781cf2531097619e821704e60b9412b87a9236a43ac8cd800b0299086614e83aa81ef3b4c0cb86551d8a03dc764821904ba0a6c75e86591d9a0adc1428ec71c96102c1348ecf21a6007430d8f5d18da0c2619e8eb684d3065c12e829b1d7a0a1476380f71d920adc10c8ed30cb23b3432a8ec5011203fc030928b067a09a2142c19704ba0a74761829b1d7a03dc76486551d8a491c4168ecf031a3adc19e8284856f03dc76482191da6065c12e829b1d7a196476686550112018413192db056e491caf2882c856f065c12e826301ee3b2410c8ed305363af432c8ecd053a3b0c04480611d8e0ebc15b8eb703c65faa15bc19704ba0a6c75e8ec7008603dc76483af1da6102c725806104321964766808904c64b6c76884910caa3b140ef8339053a3b0c16d80ff04d23b3c1fc85dd0ffe200c3fd87f107b60e3c22f872d09a2127476a425d9da603dc76482192a1e3b3c20a81970caa3b1412e97d91d6e0cf45be425d9da60864a878ecf0e2603dc764855d1d9a451c76381970caa3b1404480610672097475e82691d6e47141aa801f0e3a5b545f0861f1da909a60ed97e7050a1df4761880705da473c96d8ed084bb0ce407b8ec91da6543c767855d1d9a451c76383af082a065c32a8ec5009208748e28eb703b65f9c3be8807273a5b5476a40f781ee08661378ed301fe0a349468ebc81ef065c769808901fe03dc0f1818d105a3b1c10c8ec3053a0bb4907950f1156127c76784791e42289210cc0ff1da602240cb80f704d23b540c6882d0caa3b1435a82b70432097215bced31daa1ad416d82ff1d8e12042528499093e3b4476686cb1d9611e479081df083a02444df88168433065c14d8ebd0caa3b1416d81e31da6022407f806101c23dc41318ec125ae0b1410c8eb906121ec415b426985f63bb212ec0f7031a531207bc1970caa3b147698eb701ee3b44a4d8ecf04ba0cf432b425d832e526c76786551d8a1f5c3b981db067a5f9a07bc1970caa3b1475b81db04ba3b54174872d04d203dc3eb833d0fda0e3a134ceb704ba065c32a8ec51daa1cb42c981db01fe543c767855904d2210c9e88ecd0d23463c85a4269832e4f94760825d1daa125432a8ec50e5a3b4c42282690932127c7668ecb0d6639e2134c8450fe6065c9f28ec1011e097476a84950caa) (ReplayFast.packedGroup 6 0x3b2417d82f71d7e3b0406a862322fa147cb458eb683d3040c24d81cb1d9203dc75d806101523b4c044841501c207a476180f1047e4ffc17d82f71d8a3afc76081d101aa188c8be87a9236a1e643e08203181617147fe423f9d863b4c0818ec91daa1ad411f9147251a3af41448284847f3b4c7648ed50c3e3b0c0308103015208fc7b8829b1d823af41628c16847f3b2476a8ec31d7e498c15141e980c2126c08180a91da602240708ec9241e0bc475f882b01aa0c445d241e185f20eaa0e5ced32ef60ef41da8ec7039611e4790851d1d9a107407b8ebb1d9e17342f38d2283974a04bbd83b5077a072c081802122ee03dc0a4819c839711f450c419781520b5416e95f11d85053e1a1929b1c8d035613b827d1d7a433476140bba2c6511a054c1cb01aa3afc0a78ecd01de02ec0cb8e2701ee3aec0f48ed103e207cc0f68eb71d8a3ae408782e5068602340f0917f095a02a20f0c1e91da207c475b81971c4e03dc75d81e11d9205c4b7241e9832e389c05d814f1d9a03240f4816722ee012c763841d1da507a60a78ecd032e389c07b8ebb0b96121c07780d51d7e01740e5823f1d6e07bc0f48ec51d720b94046916c847f053c7668487032e389c07b8ebb01de078476480d51d7e08fc0f58ec505ca0d0c9bb8ecb0122461a11fc0d51d7e065c7138eb9029e3b3407b8ebb0b96121c0f08ec9039649ec3be884726ee3b2c2ba859c832f02ec0a78ecd01e710ac76940bb829e3b3405d84871da2078476496e501aa3afc0a78ecd0176121c76881f31d8a07c475b834303ce3aec0f6810f01de17340b880a88177053c76680ef01e63aec05d8ec503de3adc0b781f31da2172c0f5810f01aa455c75f40bb829e3b34077823f017603cc75d81e11d92035475f805d03960b940618799032e3adc0f88ed10b96080c2918e7b1d9d065e06a8ebf029e3b3407782e52fc102ee0a78ecd01de035475f808d01763ae40f481eb1d6e5f8476240f3829e3b3407780d51d7e072c0cb81e303ca389c75b95511d8903be07780f3231d08fe11f8e2701ee3aec0f08ec9029e3b3406a8ebf01ba0324877937700420ed41df8ecb08f245dc04893b702ce057475b8e551d8a07ac0f98eb90b223b442ba8d20847f078476480d51d7e072c06e823f21de4ddc1da8ecb1d8e024401d827f23f908fe06a8ebf05ca09541298ec5217a434c3ff41e181aa3afc0f08eb703de3b14172814f1d9a078c75d80f3047e389c209848504ba0d4e13f874884bb0354b118ebe847f035475f805d029e3b340f08eb703c63aec079848503d23ae404681cb03de3b14172919b2332032411f819122ee012c7638407252508fe0a78ecd03c23adc0f18ebb03e23b442e58ecf0bca08fc207815d153508fe76781e11cf63ada0f0c14f1d9a078475d80f3090a08fc76281eb1d7209740b7897c84bb035475f82d91d86053c76681e11d76121407980af1c4e035475f90cd1d7a09cc19f825c847f053c76681e11d76121407980d51d7e0b94b1197e083c3053c766848501aa3afc0cb81e103ca389c75c8ec501de22d20a7c0d51d7e3b4c1408353047e3b0c0a78e2701aa3afc3cf8eb703de3b1471d90cd1d791e7e3cf814f1c4e03dc1a9823f1d863b4c06a8ebf0192052419f819d22063af410b825b17ae00848bb479f86a608fc7618ed3029e389c06a8ebf01ba03248668ebd1c76085c76281ef1d6e0cfc12b825b05ce2f5c76a80210d8a020426b4353829e389c07b8ebb01aa3afc0e587a921d60d4c75b816f2ccd0d4e769814f1c4e035475f80c903de3b143cf8ecf06a62f5c010815d22ed1e7e06a8ebf03de3b140f48eb9029e389c06480db032245dc8c5801f057a3b021a9c7a90fba1eb4769814f1c4e035475f83532456059c19d91c686a7053c713823f1d86433443587ef1da508fe0a78e2701ee3aec0788ed301aa3afc13e81cb01ba03247aa84d70b8a08fc0b38efb06a61e7c76282030f2e1f6c19d8e4d0c6a0dca3cfc1670b8a03dc75d80f101aa3afc0f781eb1d6e043c8ab435382ce03dc75d80f103960d4c3d4423f81923d547db80d51d7e0b64769827d029e389c06d922b22ee4824725861b003e008401a8ebd042e2f5c12c87a50f3e08fc1628ec1057e11f43388ed50d6a37d25ebc62317ad3d563588efb81aa3afc0a78e271da609f47aa8efb05fe0a8a7aac0f71d7603c406a8ebf05b2072c064920902ce0c343e087c3230a46d43cc82031eaa3b442e48ecf03223adc19f922302993d560f98f551d893bee06a8ebf1da609f40a78e270192451c041928d1d8e392c010861b1746102c5ebd0b51d91053e76980d51d7e0a0c0a780eb1d76078c0f081e51d6e3ae4762834317ae3d748ed90eb000e1d7484e48658d8a135a0a7cefb01aa3afc14181cb10ca3b2431184192fa20b9476290bd029e434e8b3807490cb2f5c43250bd83ca07bc75d816d1d6d21969bb8ecb01aa3afc14188651da23bec85e91e70f6142f604880d51d7e1d643ad877327a63b140f781eb1d6e49ec75c4efb81aa3afc14180b910ca3b44248848d0f423b22432c0d51d7e072c0f881f303ce3adc4328ec49ddb53347654865a9da3aea3fdc48d0f41035606a87fb1d7603dc0f18a351c4d210e21284190cb91fee06a884303ea1fec713829d02de3adc0f783aa8ff705fc06ac843039642f43b988651d86))) (q (ReplayFast.packedGroup 6 0x2a41a08ec501da11060b083a0876302348c097d1067242ca076c027004602a400980e101c60d047628e3b1d7e017408d8eb9011a047c08e8201005e1cac39d873d0de63b440ec80ed1d9612341a9c575018621042d041f9804e004c71d8ebf068a3b4a076c66d1ee1004e71d8ebf072238ec75f801306a63b0410d848102363ae4046820101da3b2425284a71da23b540ec969b22b903b60768ecd1c763afc00983531d82120402e811b1d72023410081f91daa12a42518ed11d960764a2f948f233507e610d848102363ae4100801d28b6189c3d69473100e07642208ed10766128476540ed80260d4c7608481019a0d047628e3b1d7e046c75c8201004e12648ef849b1d923b54768862703b251ca009c3411d8a38ec75f811b023e03bc73c8ecd0936125c2c883910026389c07680eb1d860e9c75d40139d7203bc76684971d96126c76885751daa03dc75d80f11d863afc0778ecd09323b243138b47178e07e414f8ac900263af21c8d4511d8609fc8238e2686a7120471d8ebf02363ae4100839103b207347688ebb0952129424d80f71daa3b247668e270c4e52b41a94391890238ec75f805d02363ae404682010ede1dc4422880f07223b541d8849f092e3b2476685330cc24b447694533805a0afa220c481019a0fec44e840f1c4e4e5c8bb43b182363ae40468201090238ec75f805d0ee2203c1c8802d057e3b2c76a8481011a080402e8771101e466c8cc876f108a198499983b10aea3b44252849b1d923b3431383b30d1e0fec259843e87631204017801d088611041d8845f07de3b1a1c8c481005a129c25484a31d923b44765857507662f5a1a0ce3b1d7e017408d8eb9011a0804086802d03ae395473c87c30f060d0424084a70952128c3b88ec91da23b2c4078575289e0ecc1bb8e7b08850d16054827d05063b0caf88e268683009c01180a901c21f0c3c18e551cf2046c75c81d71c763afc08f811d021a00bc0168efb0a660d047658f55057e437c76085732fc50d060178e550a6639e408d8eb903ae38ec75f811d023e009c01180a901c23bec3e187f10f0604340168f53057e1abc760872b0e720ddc1c886f3035a0d141a085e90aed3d4e02e86610a621bcc3378f528a67395473c811b1d72023410081d71c763afc02e802f023a047c01380230152038477d8771101e1f0c3c1810d005a3b447de8ecb0aea513c1bb8ec1057e19bc33086f308860ecc2998ec89f7b3ae47aa8f718b1611727aac05d0cc219c47a9d1bd1d813bee77d8ed1092212347648ecb1087210c7a94efb8a5e3b242428ecd1df6122c7654efb9eaa132ca1d85310de51f0e72a8e7902363ae40eb8e3b1d7e01740468201005e030c77d8ed10f8612147aec52f1d911f0e017811d023e395408d8eb903ae02341008e3b1d7e017473c80c3004e008c054848101c23bec76887c31d9a48940818ec31c4e09ec18686b1255a3b242458ecb1eab1aa4356866d0e721bca77dc491255a3b2273cc023004e02a407180ef01c212747664e5582363ae471d8ebf0046009c0548ed51caa038c07780e11d9a126424d84971d923b4476585751cf139ee33082bf1d8139e69ee8e791171395676a811b1d72075c71d8ebf00ba02341008e550ede030c8cd91631082466473d8ec90c4e100400a91829cf7046c75c81d7005e14bc2918ed11d9e1cb49e892b31d99395e8668e269cab047408d849509263b448828ec89c971dbc3f992489c8f187c7694e3b82c23ef25ebd6a7088528663e287de93c303dc14e810300fa3aec7618ecd02de1ae42088aa286ab5c4c03a4201840202f405b82d5021a00b44f08339065e0d54762834f1d6e286476a82e305ba3b0476193c51d7a099c32a826f1c4e05cc01c92510299286675b84f102a204921aac32f06aa0ba41708ed51d8219bc87d49e184020b547de435584020d5476a82e3221a3b023f7c7ef02a90d5610082d5021a00b44f0849d094e12a42518ecd1d923b44765826d0672517c1aa8eb71c721fbe8768f3886ab00b410082d504da047c1aa834f1d8a51943f749e184020b540118027005a02a407082bf1d820b5c761897d9cae1aa2100cebf05ca3b1416f82011d8121ae1738ed50152127490c48478e7619bc3794843894619b49eb44838c420b9c14182590f5a20743fa84829057016c02e94931d6d1ffe75d80e31d8601a4085816d039e0ce405482910ffe0534875875d00ea210c76947ff821a06c408747ed84de02a476980890fda0c5c90747ef85c23b023f6c4a70ab23b2215bc75d0fba1e643ac87ed03b605b48b583db056e0dca037c0ef01e601ba3cfc48905d2466a3bec27b13c1105607b8ebb1d9e173425585930bca4ddc25584a71d9643bc1da8ec708f24edc20d8d22877f129c05482f1274657c2009cebf042e3b24a2d87a90f5a458c8758807002509de0778ebf1d92085ca2d87ad103a03dc75d838b1de5004e24982e70c4e059c02e80f71d7610041ff800f002609dc76881e91d9a03bc207876f28363b3a13bc167296248e475b425d85e2470a12ac0eb030201ba129c7ad22ea201c3ac83fb001201ca11fced30ab23af20f4c49b020607a476785d709ae01840548ed30112038411f83151d8508fe769823f0936040c0f48ecf0bae135c17f86c8847f018424d81030152022407081e91d9e03dc75d941b0396) (q (ReplayFast.packedGroup 6 0x46c17c80131d6e07740358eb902460484100810d005a06b48d8808f01223b04765910d04da19cc1a886f2835b0d4c7648e7904bd046e08f8ebf06a63b24011802701523b1408d81ad01c603bc8dd8ecd1d860974176825f9daa391c3c141ad9d8a04340098eb7023638e48c2811f1d7e07740358eb90242016c01694bd1d820bcc9aa826c823f195c0d68ec306a63b2412f8ed50c4e047c0098eb703ba0804086878328e246c208fc0131d6e043417582ef1d823b141a1811f1c71097e0d68ec300263adc0ee8201021a0bc473c85772362097c1a195071d7515de016808f01223bb4760425f835a3b0c1788e7900263adc0ee8201021a1ada0d6c0131d6e0774100810d237606b471380f71d76097c76a85770d6f05bc4004577805a023c0488ec11d9609c633889cc84bf46ec0098eb703ba0d4c76482010c4e514406141ada376004c75b820103ba1eaa061d2ed2ea61002035c0c300d63b543c08ebf00263adc0ea8201004e02a41788e79035a57c43d58e26835b01ac76a80131d6e075404683531d92016c1008481094612743b88ecb1d9a201c1d9945f07f1030e0098eb70f023afc19f8ec301861e0475f83531d92004c75b8023004e02a40d68ec504be120424290c901c24eb471388a51d75097e76191bb00261de475b41ad818646ec3c08ebf00263adc45a83531d92004c75b8023004e02a4240848501c23b3408193ad1c4e527c75d40c3a37601ac76a87811d7e004c0d297af1d6e07541a98ec9021a00bc05480df05fa0bdc7628ec106860ddc06186b7035a124424584850ae63b447658ecd08ba1a8c8e084f1237101ae3c08ebf00263adc0ea808d06a63b2410086270926097c3c28ec3237609c40358e27068615dc762478584be0d4c76487811d7e189c0098eb705d65f7c760425f86a63b243c08ebf0c4e004c75b825f067e1e0a12fc0131d6e1e0475f833f00d70d4c764849300263adc0ea8201011a016c3b888070ede458c3c08ebf0c4e04348bf918104be514400a82171d860fec75e806b1cad1e0e1a98ec900263adc0868023004e02a407180ef01c23b3424d84971da222c4765478186a63b240098eb7021a008c013802d01521e0407180ef23763b3476182ed241e0974912826d092e3b5476883391d963b4c30f88b08f031e040098eb70f060bcc17c8ec11d8a0cf435b4783811a004c75b81d504021e04086802d04da0ce48d8478186a63b240098eb70046009c01680a90902124c24884851daa3b4476682fb2392489413680e102061ffc713477983aa0804046810d23611ade0098eb7011a0754100805b1c951a3e24c8ecc8caf004c19f8eb68aef0bbc17a8ec31d8246ec13d947288830a0c76944059d8a4e8476043b180263adc011802701520ec21a9c02f06a643ba1d8d29702123b1490783431d7d0e3635886b724fa3b521a9c3530672004c75b802d01be09b419f8ebe86a710142528ed100263adc24081dd09323b34077810d0402127c765809122fe059c066801d22ee2bda1a0d1bb008a3b4a0ebc1d700e10c2613d877d03af001c12b411f8ef2511a08dc013061103b613683392899030e3c287f32579004e100810d005e046c08e811f1d72023400980ed01863b5417882fd05ee0bec7618ec51d823afc8dd837700ba075c764852f1da2210c765944f091a45c20ebc01301863b541788ec305f63afc13c82fd1d8a0bdc760922f0026030c76a82fb1d7e017408d8eb905fa3b1417b8ec106ee086c1788ec3237603b406f808d0402043401787a5236a46543c0919b057606b424586610681030e1a987a50026030c76182ed1d7e0bbc76282eb1d82075c764833b11650d4e08d8eb90026030c76182ef1d8a0bac760837705da3afc10d80ed01be0804086802f232a1e0415d81ad0cc2198c1a0c57308ba3b2a061c0c31d92075e00980df0809030e086811b1d72004c0eb8ebf05f23b141798ec106ee03b48dd808d04020d0471380590926030c3c181ad0ae61fc414882ff071a2d5c395872d1d9a0eac85c8ed08683004c0eb8ebf05f203dcb3941d78026032c00e81d704de09ec32b41d7a37603b400980df02363ae4046802f03ae3b4424a83411c4e09c48778ec884e346ec31382711d7a50349318ecc868303b402e811b1d720234100919b23321dbc8b183411d92189ca2d801508010d06076811b1d720234100801301be07e47698523085a3b3a0fcd1fd02a700ec0a941d783ae124c7ae41d780ba46ec076801302363ae404682010ede458c0eb8ec501da046c75c808d0a5e3b2431394aa83af0bd4760821b28b63d72076c01301be032c08d8eb90402008c01380b503b207340eb8ed11d763b1486d80f7279a0be476a8e271d863afc13d852f1d92435c5144013802603b42028ec881db0d4c76580ed1daa07e401380230152004c07080e306823b1471d8ebf00ba046c75c808d023e08040178627092615dc75d81cd0ede0ec48c088451ee20ce433086950e560e821a9c0ed1daa07e401380230152004c07080e31c763afc02e811b1d720234100802d091e110439583531d92189c2bb8ebb039a1dbca3988451d825a9c34a457781c603dc9d68533a95a28a4713435388821cac0768ed5091e009c01180a9002603840718e3b1d7e017408d8eb9011a047410091051da207641a9444181520d042208ec481db) (ReplayFast.packedGroup 6 0xa1c0828ec2831f089c1a6826c82e309ec16c91bb002602a43ad91b500ea0c240b3817502ab0ce40b24151a9d23b4a0a7cec7007610a413d838d1e121e820a4ceb703b6482a090c41708461972087c5f50c3103ae8ad8e268173018c03491bb1d8603bc76680b9016e038c054808900e6097445580bb1daa3b24402861f0832458c43480eb1d9e0a5c38986590cb600d400380390c02096475e8ebf043a0a6412540eb81d63aec0c7810e823f28d475b808923763b0c0778ecd015201a403988ab1d92106405c80b5016e047c76892250936019475f83450c465974b1883fa823f28d475b808923763b0c0778ecd015201a403988ab1d92106405c811f01760ffc03286231d7d047e20c8803100e43ac3b094b1000a5232087c08923763b0c0778ecd015201a403988ab1d9203ac75d80b901c60e9c7628297023e3afc032810f04ba489476a8ed10e8a295208fc2970832188c1298e4c80e7389c8dd8ec305e20bb41758ed51d7e3b04310828322fa1eb440380731d9210649ed40739c4e46ec76182ed1d7e0a0c1788ed50c420bac760917d22ea1d643d4884105de3b140758ebb01de3b3408f812102ce063c767842d00e600ec3d84121802602a40b2852f06723b4439688b922d215cc060411f9d6e46ec76182ed1d7e0a0c1788ed50c420bbc76280b502e6053a08dce27021e3afc04491bb1d8603bc76680e304de02a4031825d1daa188472687ad100e0c4405dc0a901c603bc766808923763b0c12e8ed511560384764849701760ecc765410f811246ec76180ef1d9a02dc07180a900ca0bb414e920f04ba48944558e27092e3b547688ec91d961cb430f83b30176201442295970cc2198c7608225057d04369888eb88183451475c40bb88324e72057c0a900ca1d7c3e2808901c2483c17d8ec31daa46ec14a87de80d7042412e405b9c4e02e405f80c100d64e8c054805b05e24892035c0652dd9016e75d8e271d86016c24080a901c201ac75f80af0ffe389c0b6871c815f3aec713806b1d7e016c0a4873d015e539405d94c11d96122c764851d0a4e09b4767819b26d64e147d640bb81521cf402d816d0172004c08788a7074243ac1a483510eba0a44a5740af81524bcc93e406b817202fc06087aa80b70bec17e8ebf293e3b12009c0a9004e008c01780131d6e0d4c764806b1d720484091805b0902124c248848b090a3b547688ecb1d9a161c22e84550cda1bcc39c90b929823aec2eb97171d9e0bec17882fd02e23afc7618ec503d2527c713405b80d63ae40098eb70402043401180270152046c76880bb02aa3b542bb84a901c2016c76693ad2462040c75d8ec31c4e05b4a5a405b8176046c76881551daa15dc08f80131d6e0804086805b1d76073c35b405b815e02ec0aa8ed50aee046c768811f02a23afc1a98ec900263adc02d82010046009c07b8e8b295a389c761926f035a201440391630ec20c240a58074835b0d4c76494ad02aa3b5408d8ed1015e03dc71380131d6e080402d80bb023e15dc9378f391c823b2a057c1551daa054475f811b1da2008c013826f015e3aec07b8e8b1c4e09ec76140af8176055476a857702363b4408f83531d92004c75b8201021a00740e780af035a20020aac11b1da202ec08f806b1d720d4c76480131d6e0804086801d0046009c05481551d8648c4766823f04de097c75d81cf015e389caf88101094201fc76581670122200212fc0bb02363b440aa8ec300263adc0a88ebf023e08041a98ec90c4e5f84a83423f8176046c768802300d63ae40aa8ec324623b341a98ec902a23afc313811f00263adc10080c3039e3aec07b853282ab0d4c76481511d7e189c08d8ed10176047c0098eb70402008c01394510186073c75d80f725b6389ca038ecc8177054475f83531d92004c75b8201047e02ec12f8ed50c4e5f8476282ef05ea3b0c7609451281a45f476687ad100e4f7480e8ecb21623b1a05dc0df02a23afc08d8ed106a63b240098eb7021a02d407791bb1d9a3b0c1d882f105d6055476a8ec10ef6189c05d425f82a23afc0098eb70402043417e82f71d8a3b040ed8343244108fe0a88ebf02363b440358eb900263adc100810d0b0e3b2c048823f04be3b5417e8ec503b6481a12fc23f00d63ae408d8ed10b0e3b2c2b981511d7e0d4c76480131d6e080431397e1242e3b1433182f51d8108fe06f811b1da2004c75b810d016a03bc8dd8ecd1d860ec417882eb02aa3b547608775101608fa0d6c167010a389a0a8c15105e63b04047820105da3b0c8dd80131d6e0be476281db021a06b435b8eba847f01ac75c83531d9215cc2c390f11d9506b607b8e2702a20bb476191bb00263adc17c8ec503b60bcc760808f0196046c7688201021a20040b3923b02e9054608d8ed100d63ae409180131d6e0804086802d023e06b476a857704da0ce48d881db02a23b120d6c1ad02363b4408f83531d92004c75b825f1c4e02bc75d825f1c4e0d4c7648023004e00b4133826f25962eec11f93c884bf0d4c764802d1da6195498c8ec2835b046c768811f00263adc011802701523b3496d849b1d7603840e781031c4e05b408d8ed100d63ae41a98ec900263adc100810d10021dac048840d1d963b1c2c390b0823f008c01380a901c603bc070849b1d99046e016811f1d7e046c17c81ad067209b20d6c11f1d7e)))) (q (q (ReplayFast.packedGroup 6 0xa7c75e829d1d7e02a4769808900c206440778ecd00d63b54310945d0f5a201c24b93dd1d95064601f8ec3053e3af414e8ebf042e04041378ed3011203dc75d806101520644af88481035a02f443582e705ca0b7c7668ed51d8a3b041df82b70952496c7648ecb1da210441d985cb07f6200c402884122c6096c19c859f0b3a1cac2ba91cb1d7106b67698089015200fc76181912be2120414e8ebf04de03dc75d8061035a3b5403583bf09523b347648ed10822188c0e997d0835b3b4c04480a9007e3b0c0c895f109020a7475f805d053e3af413780f71d761884a2e91b5035a466c0e98ed10936506c2528ecd04ee3b3a0d6ced31d7e18844c84191807e3b0c14e8ebf04de3b4c07b8ebb05aa0bc417782eb1daa3b14760862103a251cc2448495145a3b341a08ed0807f09bc769808900c202a48dd81911d9a040c01f849901c20b540d68ed503c20a6c75f805d0c420d4c0e587df1da21f043e28495236a4bac3b741e19da606b476a808900c206447668103015200fc24c80e105fe09bc07b8ebd03fe078475f41ff9da61ad416a91bb01ee3aec310821704b243e48da82c50f823b0489582f51d8906b6769808900c206447668103015200fc24c80e105fa3b1417d8ebf05ee3b0413780132316548201fc1911d9a040c8dd826f1da6022407b8ebb00c2004c0548ec903fe00fc76a849d01c20bec17b82fd1d7e3b04762808f04360744a30848b09223b2c76894b723163ae201fc1ad1d920644766826f1da603dc75d86b505ba08fc142922b02ce07a476881d3097e00fc1c5423f83223b3414d92631d7d06b60c88ecd1d9207fc8dd826f1da617140d6816724563b1c20583af047e3b543ef87fd273908fe76985c503fe040c8dd808900c202a424e80e105aa0bec17b8ebf1d8245f48da87c11ffa0c320ffc1031da6022403080a90c46187c75f8ed505f6470a0d6cec9035a3adc0c88ecd04de08fc4c881fe847f12440f48ed083ff03dc75d81ff1d8a0b6c02f810323763b4ca9387bd097e1f7c35896571da907fe02f810323763b4c04480f71d760184054941123be3b5430f86b505ba124c25f87bf0f7a202c3fb884f0d26074c0e6872b1da23ae485b849b298215cc9d08ecb21e23b020d6c2ff01ee0eac07b8ebb039e0644766810323760bfc1378ed300c202a4a0881ad1d7e0a8c4358623067e498c9cf9180835b02a40308103282209bc769808901ee3aec17c8fc101c23b4424e88311da9064613780f71d760e3475f81911d6e073c0b781ad03fe3b220d6ced30d7246ec07b8ebb047e080c3cd87c5181644ac0d68ec0847f03dc75d85cb076107fe1c68ebf01ee3aec0c88eb702de073c14d8ebd237609bc769808900c24c640ff8ed51d8a08fc2e58ed121b63f6c4f0423f88221214101879d29d1064607b8ebb071a3afc76986b904de004c05481d703220594bee834f1d8a0b6c895823f0f8e3b2440e848504d106460eb80f71d760e3475f829b1d7a3b4c35c91bb04de064476784270e2610547648ef31032206c43387c50cbe08f418744159da63b3c21384ab01ee3aec0e58ed10bca121c0e984151352269c28ccb571da90e3676986b904de03dc75d82d9071a3adc0eb83db1d9212fc3e3881d0a463b3c213914b0ecd12fe8dd830c87b70b6424284110c4653a440c9199236a4a121c6c2d9237609bc76980f71d76073c1c68ec9090a1044519438d81ee3aec0e782d900ba3b4c35c91bb04de0e341ed8ecf235e121c51243db871a03dc75d81cf05b2017476986b92376109c8fa83b183963b421c6c0910f410e2e8dd820286a703dc75d81d31da2506c1a0c1e90307060c76742b789460bc4af8423f9d7603bc25585230a5e3b3c76885e50306121c47988ef22d9075e07b8ebb0b96173411f41559d923afc16c805f01de1204a068ed5094612a47658ed101220ecca2f82b7002602a40e981dd1d763adc07b8e271e72201440391630ec201d40eb816702a9097e0e98eba844b0bfc76a84a31d9612a4768945f0766024402f80ef090208741128ebd1d820b5c12f82b7a33646641fc425f84ba46aa12acec30d7246ec253849f1daa3b2c12a821d044a3af47608289274d095624f8ecb0122129476884a71daa46ec009826d04ce09bc12e82551c4e03dc75d88310e8e3ada12ac42b04a909760ee81df2f89095602c809105ba120440b91fd276e00d41da80d882eb03b4768848701de2eec75e803902ea129c76a8ed308560a3c35980710eb21d843b9881d097e171c76785230a32148475b913d03ba09b419c975081db12940768175a746094a076c51d1d9e10a4252806500b202a4761852f0a4e3adc0ba83410eb21d6c3b9825501da3ae404a80e103363b4a12ac0ef05f20bcc17d8ec51d823b540ed808f0f3d094e054920f0403041475d817f17763af401c81051d760424766806901c6004c10094f1212a09bc3f68ec100da3b4c76a97b70ec210ac1c58eb7103a452c9638ed084033b4c0848ecd020a3aec19c8bbb1d7a038c147842b00ea1d743cc87dd04023adc8e383db047f3b3c28f8ed08403038c0848ecd08562eec75e828f00ea1d643b981051d760ce401c97b722f23b0415b81ad844a443c762419b9d860a540cd875d0fba01a406581851cce0ce48e3419b81c6066c75e8bbb1d860614022419b8072038c12a80711d76) (q (ReplayFast.packedGroup 6 0x3af415c80c10cc2198c3e08ecb0eb63ea496c8ec681ef01740778ed3015e00fc713829505f63b548dd93771d921f7c20c87c5251102be10e805d007e389c07782f31d820bec76a80df01a201940098ecb0cc602bc96c8ec700ae00cc1da83bb1d9219f420c861f1ac103be02e803f1c4e03bc764829101ed03be0778ecd00ca02a424c93a301c103de01f8e272e2603da08dc2dd0bba0c343588681099e117c21f40f781de3b340328ed300ba46ec01f8e2701520224070849d1daa286494440ef80ca01748dd82ff007e389c02c80a91da6022414a86b90856038424082551d924c6476a82250952128c1368ed11d960ce412e809101de3adc1a7897f1d8903be3f78f39000a201c3b080b881830b5c0c8405d9d86017476940b9882646ca03fc1d9018101cebcc8eba80bb00fc71380a9011201cc02e80b91d7e01941298bbb1d7a03bc764861f1daa01ac03f40ef85da00fc71381750d1d02e60398089015218843118ed51d920bc4b71407380e600fc71380671d9210644d74073807e389c14b8072816b059c0b24073811200fc71380a900e63afc12982ed17763af405c80b51d9222ac0ba8ecc817300fc71380a9023e02e40b38fcb030a0d3c3868ecf1d8a146c08d80d5a27a099a05ac03f1c4e00e49708ecb092e01fe2ac8ecc80e701fc76a8089007e389c05482e7016a48540708ec100e645f48ba875901aa3b2424980ba81ab00fc7138689007e389c0a98070816b0b9c044803f1c4e02a406f8481016a02ec76488ab1d9a1acc241821b1d824f1410b8ebc817710643a440b5807e389c00980a9023e02ec05c880502ce458c941816480ff022401f8e27015201ac1788ecd01c203bc24084a7094612a47648ecb1da247fc04888052332458c02e92e100723af45dd8ebf27a645f497f8ec480bb00fc7138283051e3afc5dd8ebc807f01747648ed3011203dc75d80d51d7e188c01f80cb019a038c0808103068a3b0c76683db05b2121420881d71e065f4201fc05d1d923b4c06a8ebf0c4602d476a808901ee3aec03080a9007e01fc761806b05e20adc76680e11d96121420884a907663b441fd90cb229501fe75f805d016a3b54769808900c202a413e807f01c212740aa8ecc80ff3b4c13e805d1d92188c05a8ed501ee3aec17b82fd1d823b148be90f7225500fe02e8ec91da6035475f8623016a3b5404480f700c202a401f8ec30d723b3424e80e105fa0eaa01fc05d1d9202d476a803f1da6022407b8ebb00c202a403582f1056e3b340708ecb01de121420884a907663b441fd81d30b96200c8cc87991032080c25d8167276e012c03f40d5816a3b5401f80f71d760becaa093e52daa2204bee8ec1003e3af4041808f00ba3b2402f8ed301c604040818ec31d9a0b5c1628289090a469a02ec0b51daa00fc02e81831d7a035475f852d2da9035676980b51daa0efc761805d02063b3435c80d483073b4c05a8ed5077e3b0c02e81031d9a1ae406588811d7e035616c827d01aa206c3e284be81ab3b4c05a8ed5077e3b0c02e81031d9a1ae48dd84a721de0ed41de8ec71d96107425e405d816a3b542538ed30112018405480e101ee3aec05a8ed505fa3b140e882f71d82023c1df8ec31da60bec75f827d00ba0b548dd803f01aa3b3435c912b0f821ef48da884f2436121c1a19366816b00fc76980b50c42187c75f8ec9032e3af444080cb0305065e76980b50c3e3b243108ebf007e065c065852d04cd065e769803f016a187c764862103063afa0c8c2c50615060e041939b1de103560818690816f0b748cd40b5816e3b3476980b51d9200fc8a38ec7081600fc0818ed3251a3af41468ba4816f02d47648ed326323b0c08086b3007e433473e8ebd051a0a1205ac0b51da602dc01f80d527363afa05bc0f71d76129476884991d9a172c01f85e3179d02d676980b5052602d476980890152040490780d51d7d02d67698089015202d475f80b71d86040490740b7807e02d475f922d01ee3aec05b8ed103063b140e881971d9a12240c84197807e040c043816703d1064676986b505fe19fc01f8ecd0d9624fc49e8b5683073b4c35a82ff0cfe00fc04480f71d760be47e082651d9a1b2cbee882b0912060a05bced30d6a0bfc04481970cfe00fc07b8ebb00c202a424a81d3016e3b1417c80e104ca040c4158ecd0d96060e49f8b56816f1254396912b0d261fdc3de40b59da602240cb80f71d7602d476881d303063b140c88ec323761ad405b912a832302d476881831d8a1cb407b8ebb03a612547698089032e01840548101242a3b048be94730f521eb407788410fea3b3434986b12406135a0c1c4951da6022407b8ebb01524dd476182ef2be102d67698089032e03dc75d80a9016a02fc0e881cd1d8a3ae481790fe816b3b4c0448197016a3b0c8dd86b5097e02de02e8ed30112018400987c10f7a46d4974825928ba3b2c10a8ebd077a012401940b59da6022403080a902024854af88ec105de3b1419d917d0f4a202c080803f002602a43d38eb9228a15cc2c38ecb091e51dc87a403f9da6022407b8ebb00c202a4137803f1d860a7c080829d1d7a3afc0c880b7016a03bc766806b1daa1884a2e87a90fe206b424c88ab05de0c4c26b8ec506760e3c3968ed103d2175c0c141ad807e3b0c0548ed3011206b418895f0835b3b24137803f1d86) (ReplayFast.packedGroup 6 0x1c00481051d76042476680cb007e389cbcb877f042a146c12b8ecf017a46da00ac03f1c4e001c1008008801f0024003803f1c4e003c054801302ca001c0048105007e00540069173000e00240848ecd007e389c20984852c460ffa00ac1a30a463b22006c007001200fc713800d001f080475f400d8eb200fc713827f000e00240828ebb02123b34071803f1c4e003476785231d92104c0bf8074801b10a40c080748013002476485231d9e00fc7138e1700123b242978ed10a463b3c01f8e271d86003c75f81710f2e20640068ecd090e171c0a8400d80123b242978ed10a463b3c761803f1c4e001c0838ebb0302074c2e4838a80133b0c0078ebf05b200fc713827b00121d648b99175001a588c12c801507f9003600487591d86003c75f82d9007e389c20b8ecf2c46147c0068ed0801300fc7138ec3001e3afc13d800701c6004c054800902ca059c1aa4009807e389c761800f1d7e09ec00380e306720024768851f1d9e105c075807480130b6401f8e2704f6001c248803b03a63aec9d694ad01720c2400492b70f5900ee00380e30185003e761800701c6031401f8e2700b2004c054800f02ca1c341a7834d1d8a0b6c148803b1d9201143ac94af20ca05fc7688ebb092209749d694ad24de000c05c404580763b2401f8e271d8602a4009800f02ca0d3c76282db000e038c02c91731da610640cd8ecf0a3e3b44248825d29dd00ee0548013001e05941a6870d000e033495c90ee801f057c01f80070196399a006c49122e6001c071803f1c4e01641ff84010826003c9d6825f109d001e00680af1d92001c2528ed103ba011475b400780763b1400680071d9a02bc764803f1c4e01740388ebf008a3adc0ee8ed10a3a3b3c85f814e808b001c7668045015e3b240388ebf00ba00fc71385230a5e3b3c76884290b8e05c440c815080770034057811f1d9100360038ecd008a02bc764806700ba01c475f82d9007e389c13d91bb015202d476080bb1d8e00ec20f807f23fa1d64048800d22ea3b2c12b849f27420cec76240bb815e3b241da80af1d9243bc01f8e2700b201748dd80711d7e0b640578ec9093e3b2c13d84a51da24f543de80071d9a129c9ca8ed4816b001c7668045015e3b2402e80711d7e0b6401f8e2704f646ec02c808f23361d6c03f8ec7076a4ab428c407f8076107c8d94007808a02bc764806700ba01c475f82d9007e389c8dd8059015212640038ed30112038417b8ec1011e01fc8cd875b017501fe00380af1d92019c24c80a91da6022407082fd0291001e0578ec90932019c01f8e2700ba01c475f827b237602a4003814927423b048608ec7007601fc406875b236a01b4060921a80ff02bc764849921de0eb407b8ecb1daa02a4033800702924e847608663008a004ca88843f0ae6117c93b80b500fe3b4205ac52f0bb63f62003c0f71d9602440578ec909320114033805d00e23afc16c803f1c4e09ec8dd80a9016a51cc0038404816b01740388ebf05b246ec07b8ecb012200fc7138059008a1dc44078ed525d21ef40578ec9093209ec0fc90c121de048476383ad1d9e00ec29191551d6e05b408d8eba800f011402e80711d7e0b6401f8e2704f646ec02c8013015245748c0800706720d0c8aa80b51d6d0526762811f83b6077c9b340f7815e03be9bb8ec881d700fc0c28e26808b02bc76480451daa123c3d0404581de3b4402e80711d7e0b648dd803f1c4e09ec02280eb02923b140578ec900ce4fd2077c05d00e23afc16c91bb007e389c13d804501d6052476280af1d92019c0548487092a12347668ed51d960bf48c440eb815e3b2407587fb1da103ae057851d1d9101160578ec900ce00fc713805d00e23afc13d8013015201140b283390a5e3b442438495091a3b3476a8ecb1da6462417b8ec1243645d43ac80bba5b21ec2022c0af1d92019c01f8e2700ba01c475f827b237602a40b385230a5e3b3c7688487092a12347668ed51d963b4c9d19189085a01148ef82f70eb23b149538ec0815f02ec05f80ae81830ce400980a902ce052c9ae40bb807e389c02e91bb00e23afc16c827b2c4602ec76940af8182018c075848b09223b2c0578ed081d701740388ebf05b200fc713827b2376030eb1180c2815f02bc766849b007e389c054918901d61034ac8938709a103ae02e80711d7e0b6401f8e2704f646ec5148ed51da60bdc3118ec122fa1eb48ba88070eb20ff4004877c818301740388ebf007e03aa057c3f700ba01c475f82d9007e389c13d91bb0152501c0aa8413090a3b540578ec1012e0bdc07080631d6e03bc46280c081df076c07b8ec4815f01c475f803f1c4e017413d82d9090a104ca038ed507ee055410d80af1d8a0bf407780f71d6e4aa404a80991d723b2c0ec83b31da21cf428f977d02e219843d9880d057606a422140f785fa02a40ea8eb9012a52a407040ef80e23afc0478485007e389c209805d05b209ec8dd80c180b249ba057c0711d7e086c242803f1c4e104c02e80711d7e0b6413d80af04ae1eb48ba87590efa002495b40af80e20cec75f407180ba03bc17d8ed501823b34038940d1d9101c6077805d01823b341798ec105aa46ec01f8e271da610ac0388ebd26ee02ba076c0ed1da101c601c8287058a387403840c181de0bcc76082fb1daa01748dd803f1c4e3b4c14a86b501ee))) (q (ReplayFast.packedGroup 6 0x98c35442b7834e5c7a14dc0a907dd0a4e2b495ce801b12740064215842a1432146c3eb1f090a2e31885eb21ca2482028c47b00a24902142c5690a790a0e1d486cc850313a4054971084fb0f1c76d427b81f6111213bc5b30b62444439e930d04220eaa03ac075210909a648b84d30bbd099609a81c284bf08f49c6425d8c125084101425b84b6382c3458e1084b71a0c3438e0684b3383c70a86811c25095e24e886484ab02842cd82d2823b047419842538bd636ccb439498847f19ec33a82f70d5901ce3438072844b3e9c367421b8b0a14da10cd2e529bd08562ef968f0bc104fe02a850b027d080e192833684030e5c1ad40d586b60d7417c80d483ff0be413641f9887220e433241e9a27a5b520f0c3810b2657920eec383181102f60af9149017a5d54bb341db8b6e0766276933083af171c6d941d5847a214c3e5962d0c11073e2f486d3285a19da082c5470262041409892aa820b1b8c99b40f781ee04120e6d6f31a720f3c6bb41cb89ce113c77785128077113c77740398bea00ec0878f27043e013c01c41adaf863a1c98641a9a262066e45d87e3106a5c3c1be4197836206dc0f6858883233a742318e9a830710ec7e141818302060c5d8418d805a00c4b57932507e1060e5d78181079a2e8a0c0d4d5175d05f607c80b082eb1c9c43c41718d2e53e20b6c18d06ad059607f8fb082ab4b7479c4153856659ea0a8c21906ad053e106913a829b098c1c9974e8297199ca0a837a8293184c94f85f72b1d04869979132823f3c2c232901482371a5c967410dae76597c6be40f7850239a2003c00729b603dc323863b1be903dea6d80f71bfd0416734827f04e639ca07bc60129b65c92079c031057a0b0c17b8b0881e3113c94e40ef8a8a4be2024c049010903b625a86ba81d71a5c3a040c786263eea061c69b252103061ea8606817f1b543689336817b014c024819e816b02d437b86f91b9d02ee25585e4817312cc77a40b7825e4cda05ac6f90df63274a1e8dbe815f1704ba140a9805e008409e40a7989630ec25a8c28813f026425093c6801300247928f15058a3c7a03fc07f1e7605ec727407f82d605cc72140759f5e107c75240738c5a17ac35d83f30c0d01c699980a70ce9003e032800e80df00dc724406d864a08f47d082b329fa06fc19b406989ca3a4202ec0a1269d016e37085e907c64cf428982312c05016633f8a02808b0acc72d403f80d210ba01dc44f0cf500e605680cb01fa442c15f40158e4a5cda009c6ef0dce0d62008cf3d02ee06140be400d85fa4f2a005c0f1016d0026004905b059240da004c2cb058e40b2003d3bd277e53446b740058d4a1ab4251867a8007003400580031d7e001c01f82011c4d000e001801305ca3b1408680091d6e000c00380c710d63b34006803f1c4e001475d816d01c649ec875875d01e601d2006c03f1e0900160018007007e389c0828ec305b23afc0028007020a002e761800305b63b1416b8ec105b23afc05e80091d6e001c07180c5007e389c009909506920d440b994af2f1a1d62001c0091d6e001c071803f1c4e000c05f800b00224eb2005c003007e0054003810b00163b2c00680ee8017002475b803f091e12340054005800a4ca200ac003017e002475b800701c600fc71381091d9a0046b76800d1d9200fc713848701d900360048eb7000e00fc242849309223b349d6800b9daa016c7684005800e032c10e826f04cd000e01f8e2700063afc002826f05220a2c7618ebd043a1572002c0091d6e00fc7138173000a002475b81d51d72002c0099310800b002c0018ebf001a002475b800701c600fc713805922aa001401c917f1d7a0ce4038400d802602340864003807e389c0048eb702e6002c00180150eb1000e1c8800701c600fc713806d0022000c00640158ee6002475b801324f60432008c00700123adc0e78ebb275a077476880e3007e389c03a94ad08525b94764400d801a3b0c0048eb7007e525c713400d80123adc00380e3007e389c0828ebb039e1eaa005c0091d6e001c071803f1c4e3b140ed80111d86041475d816d00163afc22094828017002475b803f1c4e001c0088ec3020a3aec0b6800d1d8a038c8a78ebd007200548bd806d001626fa00ac03f1c4e453c75e8039000e002475b81051d7605b40848ecd03b6038c02c826f2fae3b04a5e875b00dd0046006803f1c4e0044143827b008a3af410e8ebe8023001c071803f1c4e01640048eb71d8a076c00a919b236a461401d8ebf0686017400894428077003401f8e27007600e475e8071843a001c065826c8077002475b8ec503b600fc7138059000e038c8c88015801a3b140048eb7000e031c01f8e270026023c048800300163b0476580151d7a087ca3a8ec7008a00ec3ac877302e64b3202ec34304ad011600380cb007e389c137827b04ca3afa01dc00701c600fc7138013015201fc03693ad00e50056762803f1c4e002475b8173007e389c00580091d6e076c00380e3067a0052006c00d1d8900560a69167013d0036006808d1d72004c05481b0801b002475b81db007e389c19c800d0e9a3b0a007c21d249d003600380e3007e389c02c80091d6e076c8cd91850672004c05481051d7647e4a904009800e00fc7138009020a3aec0bf80151d7e00fc713827f002a3afc0069175001e0ce490d8ec10e1a) (q (ReplayFast.packedGroup 6 0x19e39290aa80cb0f74286406386de2f6a012c109241d008e0c88e2e8033008c09580188047006406b8718803300640118025027a1204012806700ca018c1b788d528d60c4c38680e50a8214ea072c06500c603941ab8381032a0c6401287ec89030094482819500ca018c82483a706ae274a072c0250ff5018636886db0ead00960118019004a5a0c3e587fc804b150407280250e4e265a012c0e5004a250c0328061054e08c444891130902049c1018996890303940308063033226dc0ca802512860c6450881f5041e555c47840e589021f0c3f88541032a1f7c07280d711e2546c3fa89890dee0d9c0ca80251262259c18c87f71301039606b88f1032a51aca8d87ff01ca212441087f50b0d1ffea35951b004a018c0308199024e161c41487d300ca01841b3893112be0a9c11882028b0f51a4a358587126d065601288012cfa250c240806300c206540cc836712620e944bd4195832a1ffa3e1d4a10f852006032806105521fee01287fa8fff018c030802300320664a5087fd8fe205123fdc7fb1285120603188c10f9612022e9c1f50ba51fee1b788cc8fef153c03380630c9a212c3ab859329711fd61b3951d121d1f0e0318061041e0662012c36d04de00941b187c30fbe26123f8c56509011fbea8196b901d91fb648288ff1216559447c47df874625ea012c019004a0912347c54d025e1a3a3e1c7c304fe51b23eec2b32b0d1f2e0318061041e06823e3d34b26ad121624283f88f8b1c9444847c380c251b413982791cd91efe34086ba8f7b4f6437693308f6717ac31686068f630d9c587470590a2216c3f087bb0fa601b2319c7050c6637dc3258d648c6718fc3198d5c8e0b2eac5ed863117c10efe1df8eaf0e0a421a3d6c6f90df62e223bfc6750cf60bdc3bf43bfa9b20efc75347ab86de298a3d4c5f9043a18521cfc39f1d0d06b60d697c3259d0fd61fa97288383070450441bb837606fc0de8f5e8377000c0dd8f068f4f069c97d47a58f3e191c32087a186ce31ca3cfd5890c9a1e761b38c6c838325340e081bb1dc91e6e396975c8f3337bcab68d9e8f2f0284001478581924972205c40b12011e0e83f9089080e423a222c96d026a11123c0d55d08f5160e2c184a107851df649189250d0624b23bdc70d0a76521c3788778823f047c80b4779ad9a3a3a279c3db0a2110ee27a84f30065060e21d81831dba119c7e347758232537a3b9c5e703ce177a3b8c5f5047d1dae3a185e1001a177a3b3d4df1dc618623b0c7251ff51d7e1018d028ebb1334366475b8e421c9c68e47598e4e0c223a6d54f1bd117f62fd85fd07b51d2688596bb26611d1e31786f923ad147628e90d88e5b15242a28c128e3b06bc2dc93828a7313b429c42c780063ddc1638f7c8d9703a400146b797fa0d9453446b38e823a2c3a146938212135a12cc25b04b11a4626386cf08f603ec344468f87aa56dc06040738a8201cc255840f0bca164c12941b38366531c287468988f652fc23b465f8cba17ac8b2465d8c6217ac49044698b2656d4234465b80fa0a8232cce910dda4cf20abc32f02ad195e2fe822e8cab1bf42ca91268c47208c2a08f448c431f547a2454783f6151c8904123836e06d4ab18123005e0374877853e8c3f11ec218911c8b9b07b40da42658fca1fa4411878f10763d1413285c92d65172e26e81a70e4e005499b85c9024116ee25b93b08b3f049c1a3459d856e1b5497c459b8e120ed41fd90ee8b0f15147a24577836e048c01781b501ba07b487797428abb5d5401985fd20d90c36323830c8ab3006c57e4537866a2d4a299c595035114b651c8f67025a2d12293c6831de914860178021028904960b081248a3b5deca434519834e1374a158f9e8353069c0d4450baf660be418944bd81a25d5425e4503961a04d462942098ad2082225fd1091dc512f638691611e9512ee85c84e521861432253c4a7025a3f5a253cac1026a28da202c561080a5062252d2751129127e43c8849079a12c42a193350baa07044bc4499a606445c0d84497a48a5164bed847e892b131c367444389da16dc8cb94e108861624251858527524d5a249c3bb04374b242d1821a891713b42db94e10e1250e2244c5932b61120e0d28593112a4764444448181ae51e210dc4ed04364e0a231d43b0b11112e28187d5040511163ea8336888713b42db94e10e121d0cacd844183d64c0a21fc4151fd110f690e85a32586178a20ac51f0b0a4e0a209c58526ee14f2202d21d0b464b12200c5b729c21c241ffc5851fd10ff634b919687f716fc9d743f3870622221edc139027600ca006c1070019094e3168252877f104449a43bb889647aa1d8c7212e010ebe245843c84af042412b416580c205921d6c5c501690e460499210871f1594737438d8e123fd21c5c4e51cbd0dee39196fa86ab0e64b68435386ce5cd21a2c6472b310d0e029912c868304f40a0805526f50cfe10383aa8677161c86f43138dd253aa03ac0751f5e105c20784091d3901d603a83130846106c7514313a0e610a474c407580ea41d2135c2f904d50c3e1ea85451d650c3644892f910aa1b4c7e2430bad5603ba184c6f92f8d0bce43c84b710923bd4b5c85ce85d7099c5dd85f90c290b9e31792f885bf16ec95742d9a5f21c5436c937085af1cf41ac42d5834a163a165c5e90c0d0aee09381208573) (ReplayFast.packedGroup 6 0x4aea00bd47b002d0de60e682f5045a0f0c2ab41cda53a161c4f34017839a005c6908cd11a3e0c9426e8d251a5a349c2f586f906f234a41e4867f29f25cc21e4c0d710f621c4b7482b318190de66968d270df234942f584dd02e231941bc859322362caa1bcc69724bd0b8e4f886250d8d005e0e6801705c5085e19386fb10f5005e00c8379002e26946978d491a8617ac31786f9061e34fc1c681ad0b5a133410885e5165e15a43478a98802f0de433984331a6e34ec69a862f0df2005ca7c8c67064e4b3c1c08eff181d005e69b85ed0872267c4d0867f0ce25ca41e483d710e22154430938d0c5218ac10b846909c6005c40383f909223e940d38b2c88d3035c23488c68867035c26e846d1ad635942f684330cfa19fc30e94f918ea30741939539126519f62f6843901ae231cb94859310e2407c63a83270e0221ea219c5ed09ba0f5406b904f0866214437a870b0ea60c9c63a446d8cfa18bc6b0843908da305a33ec4dd0cfa1c24219467d87aa035c6b085eb0df2401c18783271a9e50f4638467382e219ccb4e8d3a8ce705c434b80d707aa13743398d6518ea17ac1938701200e4d4c319467382e21a5c33986490c5e4d4c5d2467389ba19cc63786fb061e49346a6467387aa035c2f586f9200e0c3c193924d18d50de66a08d3306f235646ab843909ba357406b85f30df219cc33f94f918da0c9c44688730cd60acc60a46738872035c46386650b2621c480f887b064e31b21bccd410d2e35746ab83790c7a4d4c5d143799aba05c463686fb1a66035c1bc80ef1a950de60b88c6d1a661a5c1bc8d5d0ce60da45d1467380321a5c69989ad0632578c3ae84c52f8603ac8f686e70b2619d4218949513c519c621c894886f354ac1bc462580321c2ca2992970e7d0de69268d4a85c7073466c8ce119aa334c1ea837919ba10e4b2382e328650de666a8cd30d2e0de2311c2392b4111a643d8593064e407c63341f9ad8e34c20e6d47b01ae19f40e681f91a5e334c69b8d330872545c1598c0e83f307340fc443388720f5473096b912910b8e33f82e283f3001c21981f907aa11a46a38d691ade358c21c8747129255b42bac67f249911a61ea88031ac223246b241f99a8235646ad8d5709ba1a042f9959503f110ce66e8cd919aa337c66d843907aa1a044a441cda8f607321bac38106f907360e681a5000e0dd46908d2d1a3e349c37c80d72e6e4be4077846886eb07341ba81a501ae22a43f0832506fa0e0474381b486eb001c66c8cd30d2a33520e6c43306ea07321bcd64705c7493467641cd839a001c1718d2d1a3e349c37c8019133a1ba406b80ef25f20de469185410b5a1daa171c007039a0b8c2ba8d331a7634d437c84db01ae0c943a74583834e02840e343c38dd20f0c2c192a08aeb073400382e307d61ff41ea900101ae15d47fd8d628aeb035caad8d43034e2cd2171c3eb19b2334c66a8ce119b60f5437c880d061e15d466b83c30d4249320e6c2e3039a10ccaec8455004200c43118d2f19a6303c6998b2d0166093405081a72825188e06b86230ffe3502311c6232bb21154010802f182a2ccca4a814501661e5a0e6c2e3086207346908d2d1a56347c69286410c4a1be4693462589ba035c077806725f211a61bc8d230b261504350826886f3035c077924d1a45073617190c501ae200406b81cd1a72189469941cd8ce2001c1f580d709ba11a466f8d6f1ac6356c0e686f90bd640048318379200d11a626e843101ae1ff41ea887d10063534457964700ce20542a084688ce3001c06b82ad0ce219cc3818d391a6634d439488932ab61eec42b950d0462429460794f3173a0a8c17f937308ce0b3a381c00701ae13743818d6f1ac6356c0e685eb0df2401c190959a8e07001c1f587fd07aa400483b9083214a41443138cdb034e202a34ac3d510090b8e1718375086734ac6068d27086634921bac0d710020dd43118d39181e34d4219c0d70865188e1ea95ed2c8d0dd660a8d3319b21c0ca4a8b330142069c984871b0c461e2a171c37501ae0b8c33ecd211a5a334468f8d251a4e13742f586f9064a42a2171c3eb01ae200406b80070ffa0b8c69c86259a6a303c219c89310ae25d2171c6610e56035c26e83d520c615d48009079086620341bb837920e21cf433e90830bd217ec17190072ef641dc3128695105d20366708cdb0df20c3c2d68cd68ffb006400380d7135a34cc6ae8d5b1aae1be418480ef0a82400c6a543758ffa0dd4381911f27be1a8c15e480381ae556a1bac7fd01ae001c1ba8d2d1a3e349c37c80ef254a348a1bac7fd01ae200400383eb06ea200c4068cd3181e069c050900120123be423092df201520361ea9001034e20121bac3eb000e200c59684dd07aa41c4800880b06e91a56b05869486eb035c66f8d6f1ac60dd437c85eb200d202e06b955b166920163b08cda9007001c06b8d331aba355c37c80ef254a352a400cd411a5e1ffe6a38d432e32556a2bad08120f215d480047fd85ea0af4116822b108d1fee1f4943f0a251fde05984d5009e043a3abc1350ead1fd669d971b1ab91fc611e8a9c8fdb08f459947df8032490a3e5c0190b4e3d0c3b587188f873fdc69d47198b4e1cfa2c3c5fb167913d6156805889031a5c9a9419586ce313a0c8d3b501d9039622793310b1a13d40d840d793621c9c392840119a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b46a242dfa03e16dc60841cd9316335416f81cc87b320d40b88b3716062cd44898b2f0fda18bc37c82df10ca428a15ac0430b0e005c0ca836705690dd621882d4856b035c6348beb09ce0c94b0f85eb18dd073666b8a850aa61242021c587106a035c45c81cd02e2407ca7c85930cfe0dd40d388a911260adc41987e110ae1b7c371857d06fe024402194171ac208f4b8540438dbe252c60c8c17056a3e94317948507b2010c3044375906a53e433f817101ae2c0c7b98b36839b22e445a8587106a02743d881a706ce035c4608325035a22a418e820d0fc20dd41d5411b8d2e1c24272811b0e7e155c0e648c181ae31ac537855310f22264add8c6e9173161c41a819502e2337466d862f2be6300245ad437002d161e2c3883485bf1c2c80f82df0b7a14dc40548b3824e4d42458c63d1aad22ae3848f0e914f0accb7448a58862163a1bcc0eb06f21cfa41ac017227e20d244ec23d040522360d38c4e90d30c5c18880e0906b21a441a80d70e521f4c66f8325183608f419b80072042358a434c01710d220d406b87290fa62234670882b0b3e080a446c367002e20d4434888d0c82035c449875506da22741cb901f29f219fc254955f05fe0cfc1d5820d041e229445580e10d46229c5d28ba706f62daa455c029003624544a789a528060934775899c914f0e5c1d594f905f6547c1ab48a59316300407095f30d46337244ec64101ae224c42b87290fa6313c5f5823d28fa080c5a983c7024e5962446c0d71126215c581823d2a1a2cd2434c8691f3a35ba434c83501ae21a439487d3111a2a94096882b04063382446c0d71126215c1b78a5b047a543454f488186de29ba435ca1f0e8121a659d836f144d219e428886d2dd120d66ad8d5d106a035c1b3836d18da2e8c1cb901f29f219fc254886705fe46346ab4867935a0cfc1d5820d029a03823b5c76b0e7d219659d8a270aa62cc2423cd5d2b16352a422c0cb257d210e2df80e08d670e9c359446786ca2df2011c18302e6008c719846108ce38c2420c397013a201241cceb102e63f3a41acd5d10630dbc54e482f854e0a8c0259294905708f460e4829826a57a2324c6490c5e2e920d6c38d03591dee07d80b0803300643bd443b803210ea3b5c0190ed51de600c877889e7006427945fd803217f22aec0190ab90d0e00c83428d67006435943db80320f6a25ec019097902f600c80bc801b006400642258032089240ec0192bb5027e00c809e831b00640c640c38032030a0d6c0190359206e00c924e90330064a3a406b803201aa40bc0191e95203e00c901a901b006498a4275803209d2405c0191ce1201e00c8926886f006421b480580325f0a401c0192f99200600c91c88fff0064be947fd80324c323f8c0191e391f2e00c97a28f370064897478b80325c5a3a9c0192ea91d1e00c93248e370064a84470380324e82374c01925cd1a3e00c92f28cfb006496d46738032436a29bc019222111b600c90dc81c300640704033803200ca1e4c019212d0c3e1ea8a9481e31a5c22780f127b208b437382f501d5005e200801684ef4b7cb1580b084d308f412e421791222154411957e820b169c3e582690dd25452028c3d5061e1b4c36a940f0c0d005ea3d8051002e34ec00c89a306de0d9c1b68a9718ce19f45ce40178032005c028810504ee14dc3cd8217071a11b42a2952d1a9226e40d381ad09960c74366867f0d2e0f246b5446d803209dc1c68d3f13562cc40d681a709960c74366867f0d2e353c1e4c5ed064a505a13bc0190a823fe4801421799da3382082c0d7020a35046a48891113656ec6a141058ce60f24028867304ee13742c3810506ce085a082c01901ae2c0c4898b31047a04143d8836d08da39c418c8af88b0f26b4347421781ae21e410b82b711321a5c2c995bb0b0d09de00b80510ce6131c13b8d4118222cbc11e8135064a111410183c70fa211fc3c7809b039207d42d695e084ef19cc13b83c99aba30743e1823d079109de00b805104ee0d9c06b8629161d1a561c092a484ef00647fc901f04ee53e2347c01906de0d9c1b68a9d18da2e8c33ec3191ce119ce06b8cd5164a18a626e95a88c4b0e044b8421781ae085c73b82b6842f035c448889b2b7631bc6b085ed042d18761b7836714dd161e39f870b18dd14dea958d4a825f23b409793208923035c448889b2b76336a028d47b00a111b652d8a270fe20fe609a83c98c42080a028c0511a5e334c69c8d331a765a7432080d7203e164c607823d165a224415b88550dbe1822028c00707920fe40288d491ade13741928c1d047a161c248846d0e85124626e849118ea08f41c085368b0f035c37a8d650bd65c7229bcb3b0f86069c10190e31f3d124611e901f08db164c59d87c3034e11b2028c01707920fe40288d4709ba0d9c639901f0b26306c59c823d034e04d4236c57b2a8e080a028c0d700a2304411e8b2f08d3224409a8067a226080a028c0d709ba224c3aa8469072e407ca7c85930cfe019c77a86bd086212ac17f83ab00a211da234c0d70e521f4c449885706ce10ce5f5823d28fa2d4c27d820287f3035c66a8cdf19c213741fc86fb189e0e5c9528ced0a6e4cda1fcc0191316035c07792f919ae150480143c99aba356c1b38c6d29f219fc1e486f91aad0f5e639864118e90f2606b80ef25f23bd46a585410956) (ReplayFast.packedGroup 6 0x25ea14cc3df0c25088e14c800d0446022429596a906321b3c26591771f6a130c1ca816306c114ae11182990a5624121b0c70d0112147430983df07ce1d4c1b084328a57003403481410e1e3eb4386808912fe058c0b0898100925b644b383c71036184400790e120c20d7c26d852b2ac60e041c984c30d9e571c43f919d074e208434684fd1659259e4c080890c2617e4406895f009e004c1c98966930302243a3c61b07be1d1a4bfc70d0a3a25ec1aed6d90c290a66111870f001a02242b897ab07c61394a40870d0c36184cbdc8053220220340b0954b01aa1c341ad81f3011212f41ae84c305321b3a4bdc35d06b61ea4bc04967898611fa4b2c4c30d9d257eb6a8bbb0d91253604497ab07c6520430985f907b5252e2b2806886c31ea41b0451d8bee1472111c22300192526bc189438f5244da261c4cb0986038249fc6530c762f3a482d79f2ed9088e11183e707be057c04489050ea6205c26191370d9e1ea418c97808447057c30d8613253e088c37797a72f060e4c18c914326a52416044875302be4ce425e839501c2132c482493d899a1b3a49bca31155a028453249358872572a498d5dd098e569434842e381121a5c171492d818e02241cf838d103a038426586ce924f191c00b45ff8bfe5d22490c381267d231e1b78aea91630c6404486cf26a61274463483581120c6436486cf075639fc24e810704160384418c2fb2e4d00360068921106a18ec41847b18e4e1ec23bac67d075506de1b78a4c801b22c40db8775124e0e4c1ca864906321b3c044849d001a03840818fdb05520d3c130819902760932493c8b1036e192418c966b0756249c7da82fb02d91dd60db8649063259ac458870d02be05343678089093a200407081031fb60664029877524c9249e04486cf10020eaa492c4e50a7d2486317864706de2a7a250d4c90942240248bc36d179922c60db86c9063219261a28649068a22c45d1422d845a19e2023c19d0342011c85d490f89a2489c08483aa921715b48e94905811214dc3674765a6ca1d94a64490189ce3bba47fc4ed0b725d0a47ccb5b188202846c448f1819203342e140638e1e40941b88063149523be27386f291ab069cb3648cd86da2f720adc15b06ad0d36378834d0a7d2326464850f0a1a0f741ed48c989d20f241ed83e50a29231e26680e084f709ec24a43ef87160fba462ce5d0a1d0fbe1f792b091830d0c289482b89ce20aa0dbc70f000d045608a81b691730dbc57348b5a03e12a4a7c476b8b5a1daa444c5a32bd5220618b83aa90cb0dbc55c483586de2b72415d60d24c91fb61b68bd88f871c843918dfc8f631c8c683479d8702052a398c3812711161e0a780e088671d4c3bc43d786ce537205dc593017507e60fc8d1e85770d9c6374195896a3b6a021c01701ae010c6b98c7519c22cec15d8d53032a161c0cdc3832f7e16540d3819a832b010c63a8ce1064e06546ae42bb9676338400b8d731aba0aec1eb84331a910f5e0d388950fd20b9e3c781c3a8321584958812703850aee193819581ae1f0c41592aa80870d9c021801701ae31dc6368c4f161e065463583d706da2df418c82e70a821c4c15d8c6926f62fac1e3963e8577035c2998381075607d415d934885cf1bdc06b82e718dd18160fa832887af2c3c6278c7701ae319ca6e81352a66224499a91130c0a080a0cac017161e313c63680430e621e741eb859318da313c587801718ee1cc4440836d041e06545be8c69063259dc0d4479d98da313c587873111022c3c627820f0ada5f040ca933b0bce06cc6348beb18ca4b7c0d380a11ded1cc663380d7064a04d45f5823d25551b8e2c9821589ca08522e3c3c70b3315849584215a832158410a4597841e4cea0e1c1c30002071a25dc5a30a710f5e2a097c10bc2177c1058fb326de497425d4043802e035c1eb80431ae631d46708b3b0922161e6a4855b85ba22a2219c19503990b761c1909b0fc222242c982dd1f3d0dfe2ca873285bb0694a64419589ce0b72021c19506ce010a16ed7c1041e15b40d985e70b1e5864227959c832b0f5c1b381950f3a005c06b8c7718e60b741c0888106fe31aca9981751122150445d885509ca10cc634936b26f63bbc1e39619089e413c63844338b2a36cc637437f98e6035c107856d0bce0eac25582ff26e50b7663b836d064a31cc37b8b0f12ca035c1bf8541110210cc093855b18d605d43998729110622ec2cb85990b92171c3c887d30d861cc40e4833705ba46922add7c10b26449c5f581d5117512460d384a4886731dc587936b18d206a42ca941918d50f5e00b84912d3a06543ce836701ae31cc1eb872911261f4c42b8432892335cc6b78c7519c23e543438d6487b305d444c437faa6631da021c3d718d9005e00b913f00850b0e075839907361a5c15a83a3101d046e9ef82c28087010c6ae8835002e338460e8b3b10560c9408d837f1ad617b415987050c1218cc9a9867f282e5ba40d388711a92139cb0b437f93720b7e34b81ad056b0c74891411b99c22cec60e8d2d056a35ac08d84011a91046e2b9811a856b0c9405085ed05660b4415a87b506fe21b40d281a70cd63524218855a856b17b43f287e710aa1ee4439860d29fa119433541cd86ca2a92021c587106a035c45a8043056a05c480f83d91152224c44887e10f72444c0e682df0b6e)) (q (ReplayFast.packedGroup 6 0xd9c5be44638282000a20cd2a50b5a4fb440243b58e46127a1cfc36719050e76050834f826a000a1a5c6db09f90d266448c5317de2c4c64881a72d690b8e387804285af0034142c70f0c8e010a0aac2632e4d043637685a708c61c62057c7750d9d01be501927f0d42115201ac00f06b1004637780d4801b003401a83b900220554037808907d20f843a9906d0c224f8c171806f001a05541f4808900220f843a9906d0c2200d41cf838d00323f6c070406f801a00d4008870b0112055403792a50b5a166caa580af0482252440d84ef06964d5a057c0af2a9626043e3834f105d02be0af828480df05541e3800d006a0ee4008870f011201bc0578fad0ae20b5c12182410c221de43a983b507be043216bc70f0ae20f1c00682d70c2a17dc1a4410da9c604321a4c70f0ae23eb400683b900221c2c9a5977f25a604364cb84cf0e4a37040868e2085c722d41cb92cf057220ba16bc3df1302080627883c4815f0554006803500221c3c04482010486090430887790de21d4c1da95b3015e16fc1a44201801a00440af8615072e5e9a037c155006a0044385800d0e1e02241cf838d003224b4b0d881d01c244243678103040215c40378fdb1036063c154420180220e341cf80890032038401a800d125a4d2c38781550b3656cc40e86c90e7a1b3c91385b702060ee40af81991fb64ce40938231064233dc9554155801a186c30986ef006a17dc044894900221c2c0b0820080cf019c4484035806a4f8c49a4035802250f40088639073a166cb52838d073e022400c80e101c60b8c006870f17420b5cb5797a12dae1854bd486ef006a015402597830ae225fc0988f8d1c8a3e247b7828f0832055216bc0110c720e742cd838d073e022400c80e105c6003438583e707be130c3a986cf0d8e0bac07d82d70c221f2c3c042d7811200641cf84c30d8e1c2c4c082d72a950e7600686130bf21bbcbc1893480330e7434f945280230044326863500320dbc9f18a9e80230dbc008483589d62522008c01900224f8c41a8ae691130acc7d094350cd120d631d8aa280330dbc00688350772222432680192915222641a800d00220ee400c88b90c763e72219d2c92b4e22221dcc70d011217d497e929f0a76586c4a4881907721dfa00cc835001a2554120824302be02244bd85690a3a006430983b5086525ee008800d02be25ec6ea8997078e184cbd383811312264431a864d1a9a350c2ca8d66932f265c31a864d1a9a350c69a85452c8d265e4cb8d471aa234e426e854527ed265e31d8de31b5a372c2a795fe92f700440af870d12f65e9c1c089890b263fa24c4c9890c6a19344568d669313265c4568e0c92f713b441a800d12aa0904121870f01121f2c3bc8613076a56cc47f85b5069302240a680e100fa0c5c106888106920aa24aac835001a586c30a85f70112057cbd3851d0a8215a44bd80330c361c3437792b50e1e0e041e38989132218d432692051ace34d46a189551ef126460088991132f18ec6b493e11ae126467028d0f2ed2310a4c4c00d02be20d430a86ef226e098cbd3808928821c74070807d07460aaa4bdc61b00f601544f582aa9293586c1218032920b0f2402448c18982178a41ac0110c711e6606d80c9063d18e63cc870f0c722ea431e8d628f33194c326863b17bd1a662a7879880930f6cbe54011802220d4008800d120a1a6436386cf1216012446084a911952306367831d23c25eac04491e501c25d7c10584550b5316a42f1452b803a0fa4460898480930f8c024852a920b004441a8011098e00342558699120a1c844a483c70c364b944604949929225ec4c48edb2ee22daa4c4cb9b0c7a349a4bdcaf90c7a2cd2460d7ab0112184c37686e711811a6600888350d31259e25485e292bf3ed40704835a6a620d417e839511612526329863b16e62bfc76d8bb2927f133426292a88d331a640af893586de25fa34cc00d00221a64363852b24c224d497e870d2db225ea49ac69923ca24c42d587c68d331c3426384c5269601bc2eb935721de4304996453b8bea5d22282c6d50df24fdc6d84351a7ca5b5433b42238d3251520adc39502b501260249480802300341118351002101be9a5851d0a76184c1da806e878b1c34bda435186324d4c9ad86cf2eae1274913810311025d6415485f5253e3ca4813834906a223bca2a406f8c264a3c30a4049822604f4029898480230034111894912fe1414008804900de1bb41e281130a1d0f1600685f90dce1bbc3768089130a206c4c4406f8c2a5b648364049809201bc87992271d050046111895f2d5e5b5c111895f2d5e00344a4897f0a0a004402489050c2a4bf437786e712ce0e041a780f70b0a0f1449f893492bf0034111894912fe141400880490c264a7c30d86ef0dce17e44b3895f0b0a0e0448283c5127e0e8c9e08934802301240a080108a0b252438785710e1a139400697ab011214140b0851f0a4626144c480570c221e6a4c4c00d2f56022446089848a0b25ecb6c850486c31bbc1b049499292003249ac72117362e945d38935173d24fe329863b127e2e5457f8533178d2616044861b0c2a0fa440645058c36185428286ef0dce03524a4c94906bb1bbc1ae40498092516430d497f92fe18f43298a9e92ff290431d8a4c92cf0d6443fc2672daa0c54364452b8c36184cb6c83618dce) (q (ReplayFast.packedGroup 6 0x30821e0d37726260f04bbd4cf5a882113c11f4cdf8b2619fc3de40c187aa55e40604ab5956a2b0c0288ada99bb0284a7d4cdb805a47a262dcaed15de1a0c5784c4195c20f4c5604783a6ee31040188782952f433462d493da412433449e430f952e0c3c54e41af835e162a572d04f290a2b9266cd78b0a3e532266bcba70bc10b6636882d899ab342c1598c3e99a717d46084cd1aa2611fa644cae90d0e2bc2151c26d05452cae6da8b2b19e1103e207954d1b5513e6449933527ee215c27c4c0f8bf603ce0798c0e8f0717ec60d44119fd636647f6440f9b7654f46db440b8e42492a204c40b2c42102483e840f20ed102e3c1840b20f6104483a4409883610248434c5d98ba32246d3421b8ad2086a176cd97034e2d0a153c2ab05da0a9a65ec89110aa439c9c68d8c85ef19ec17b867499130f341e98d8698bb0f3c1e98d789607424c5814c5b80fa5d5a316c62d15dd314e0308ac89563314c558411f830605bc08f4c538c9a191c56f4c43ac322402620d0ef255a4ddc06f822c98432b84ac58ad098375d8c33a4995805e265260cc7090d425bf260bc7250e4e33e260ac7250e4e33d24bfc72112fd1a161dd86850065304615e8004932b114c8f44779932a1de2503c6f9140d303e226867a9803114496a4bf78e4e3432203c40721052f5e25b8c82978f0f3c1e98c20975f0acc594418b8a7e062c29a4ba78936134a22dd585005e116a59bc0df019a0c7a216c0a105a5109e2d785ab0a6d108e59b8be488434ddc23c441d884610742168421084e3a724d4d24d093a26a2515ca2b0a9615545a14b738ce61b32284cbc10a96294a0dec5091c5610343ca800316e606f47a34ba1a6ee4ab49994b9fa8aa08fa5cecf7f1f0610347c34b979c7e390a5cacf211e6e3e025b9cf59081a3d6a211c41d16e6108c20d8eae96e73a84214907c965f2af4617854b14d110ae23b9377077d10962128a530a9e2922212c5550aa22f4a20ec42b084a107420f8eb0884b3ab4212908e960735bc69684b51aa52a562fc861890732a8c54a84b51535061641c818502ee394a4c5c98b15ae12cc5554ab195de190c57049a5968e0eaa4cecb2f1605262e25884b715610016002867685ef0bdc15e442ba0fe41ec2158e9e929f1a347898a20922708443fe48dd936626744c5894f122623744d24b5781ce45b25a3c0cb01b6084a13fc27f20a90fd61fa8fee965f481459749359d5a05dc72743bf926a0efa59cc49b0bc12cde5da843917912cd61598a10966718c4598c3d32b6e417a597d5531ae12cae1598c2e964b12c46c84b1b85e21aa2586c4b3079a3962584c89310ae0f4c30386df27ed2c0ea6b8d6c8d3355b434c8d3895ff1c8c5644afd901a1d4c8364af7a4020f8c819958f009e02b406680fd08ba1fe2039c07308363942516c4e7145a0edc2c74ac9817e4be255cc5e92ac129962a4953294ab08c416842fb85f61d02525ce8524024cf409c813b101928f61e38a309473181c51ac6df0a0128ce2f486189463159495847698ad21922236c8830d061da213dc27b08d928b62739775299128a64f08aa2944b2fbc7a28bf090870284259846e8ed710c496945c18b82210a375c0171a790bb6176826c869b1bac1a646498e121daa028c54500a118ce3248632831b00a40c6497b8dd625ea1fdc70907f5286600b8d5e853317dc14c42b78e4e0ada508c72326090c2e2a2830a82431c9c090497d85f625f2396c3cd20550bae17682ea831b007c0c644a189425d7221bd1a9086d1286bb0872d0a9e30b222bc90108ae03740a384a092f71bc44bd955494130f4c1e78aa893d715242aa8ac293c75e7415146998e1e1a624f0c5490aaa2afa2dfd2cf0b7e20124e9c36f14e12736393872318b926fe1068198930326042a2855314e526de093936493630d9c26449af801a32dc3178cbe935b083c0d149ab83f617524d4d2a5261649324d3c1a3022606824d1c6fb0df232ca4d0ce670551267e74387fd259d265e3938723172d26461b3800d06da2e224c0ca770a9a322a4bfc7232e4615146f6453d86320aac15497b10d4d07be0f981ef0a7916a610585a8929b1b7c30648018e421c8c664465386ce2d9a31ec7230e510aeeb6988008093012415d89908a57168c10a42bb86ce012415d863d001a31c45f58b7d0be600340248c7101ae00349a98c4f0cfe501215dc2bb009325fc4c0894d06ce14acbd5863b0ca600340448b892c360f24024836f14f525364c0897f06ce5eac31d8653001a022458d8ca9171232f45fb88f52c361c8c457836f0066205453d8139129a31fc25880a11db611ac1e3843926ca327215dc00d0575260631d8647001a4132086c6e7021925fe4c0897f13230d9c0068c6f0c6a31ca4bfc98112fe0d9c00680d718e22fac627899118dd26063898980932317cc1598fdf2609260631d864d12fe00341b389809313031c136498198b6323c65f8b1b197a2fdc39382b3026a53fc99b88730dbe5bdc9a9497f92fe0d9c0068b7d0c7a31ba4bfc00d0ca618eca6143efa83202a41f7497b8b4e11043a1495586ce0dbc53f49359c5a522474c841d1d4523262b288c8925b0f6c1a3490f8566028478c47c786ce1f1a417c3190d9e5d5cb699353093a032c1d0890e8f8f0dbc51e478189ca16242c788ef0b724c0a2cbc56d0b2d1dd626686728e33) (ReplayFast.packedGroup 6 0x1b8e8e884c88a0b0aacbd4804b0c3510f697c95330a0910ce7ed975680131c3c6c6808725fa10cc386861b26960d8425f84d50236057c004857108790d861b086148d1f5704bc186ef0c2910ce219861a8aeb057c2b4851c887b2c147c84433a5fa10cc043943d097e44246c6843f1a2e10f44764433a5fa021ca1e84331baa12fc9ad8d8d2a625dcc21fc20f0ad2057c0ce44338e1a10cc2d1843e82db05b41d544c99f2e457c463446d8a823eb425f93ce883754ccbb943b5948a0eb62a6854920610e7e38696ad26a90e761b68a50862b54cc66640b58e4a1c9c62a4087816a021c1b3904b06ce02d46c6831506da1f1c5c587ad0e4603bc1858f57172254cc2a48b7c862b021c1b380b5021e12fc26a836d15ea2dfc1ce8b6686170db4b4841f181423c4205dc36d06ce02ea043c0b5010e548c1b68367170a2dfc57a8b6716fa12c45bd8727147a3b6a0d4d5fd0a9e57da05dcb850a9e2df2043c0bb016a021c1b6839f0f8e0c54be0890b0ada083c023809d03e21a3a043c0b506da1f1cbe0820f0b260eaca1b852b07020d9c5c18af5172206a45bd40838202021c73e80830ada0c2a1cfc36717190c2e09d8514854b08d4a0f42a38416244a086c6cd0bce1dcc082c211018502ee05d86b112163edcbe0849b09a6032c084820f075650dc1d040bbaa4602d605a80bb0c361854ae0935b0632031c2fb82a500960fb205dc0b50e1e04341eb810d016a02ecaba85490f4102ee08692fd016a363408285410546035c1b388790e5231dc6388b0f18ca319c5f588bb0f221a0c4ab96651dea07d405d42a38a925c8c1b38879192e31e42368c90820b150408282a306ce31e42a48c6485470a8c1b384c918d2319c58784dd111a59b2151c549096636542ba8ef4821b4bf405a8d8d021a0a8c3d0839f06ce33146498cad076a2c7a151c2a32a66204497c83670daa325cad48b2285470a8c1b38b1118f2320409a8afe85470c2c06b836705462c3a185c3ad06ce2c5c5898b1d079a1c8c18543ad86ce0a8c3918c91026a0182151d2f910f21b5437a87ef2b52322a086d2fd1b1a226c05a92fd1b1a0a8c4bd810d1a9d0a8e1d6836725f20a8c36a8c792b522c421d6c7250da21b6c3918d950eae2d22151d2f9112626c436986d50dea0eb443990ad0872164caeb40b5816a4d6c18c80c72c360a8a05ac0b50dc6106c1b38843995a153c639441b8dc602d42a092fd1b3e0e7c6e8889306ce204c6628b1f17f631cc6508843014210e420d846a8dc702d497e8d8d19d21b8c56580b50a82363497e8ce90dc623549b5937b07c2115a371c5411b3e37545fc95af10f20d9c45d86e3190d367e273936b2a2a4decb34890097f337545fc836710f222ec6cf86e318ed367e259836711263bd440986831646367c5ff4bf986ce31c4259836711262fe458e88131b3d1b8e37196649b3f16641e38e5899d302d497e943708022354565d61d0a9e5cc246ac8d50e46224c4398acb08721e345a2c3671952153c6374acb86ce32642a78c6891ab0d9c655854f18e102d605a92fd1b1a226eba3889910f220461b38800816b02d46c688110e2a457c37d8cbe902302d497e84011132374443c40b59b1a02d440887152ade1bec63f481191324bf443c81750e4633a205ac40110224bf46c6889b0e2a1b4436a86f50df621e43f780b519562c5c46a8c5691374bf444d889923de1f14abd4843ab92396421c84ab1942242c5654811a86e363497e852b2cfe375497c44fd9042204443c95330db6035c27e8c31168a210c6bd4d998e1e598221ed21d087a3edc0d84d71840e08346b84d399cfa03fc0ce4a298a92035a1a5c34b10f1278651489e10a9a34e24f5c9eb1a7a15345534d8da5fa01226becd79014230ba6b8d1a90d4135b605980b1003a4c9a6b4c17d25be179a5f7cacd08722aca5bac56526a12dc624e849b0e892db65808bb501422dda433cb6d16ea03b45b843b390ce3fba1d7c3b327660eba350c6a30d420382527c3271f31291e1598a439dfe50a450847ef9092220c3f7436986d22fba499ca3b149e290c4998a46978b076c1fdc70909da16dc8cb874305fa1aa41fd84a31e912ede5db80ef1789358e1568d61886249fa6afc3d51ff50c266ed83091bb92bde9b08af69ab702846bf44d182121342602c7250e4e30126acd29f00910d561aa91069aaf209c7a2412f834e04ba545c7250e4e2a2a23dc78b08f5353e276959a9a8f150c99a4d45ad8622426a1d13d03fd35061f386188b7715442dd4d3f877e005a69bcd931ae60a2c70747f598ba1fd25cfcc1101be2e7a698c26104c63042396cd911b7235bc3968dee99ab33546fd4d2f8cf619d435191068f2b18c46f2464f985e35e40508b4285f71e54327800283ff09b40ff82fa8cef1c9c3918d14849f429c127874083cb07943a145fb8cee19e42fd8454931706d40f581ed0e8520e64c5883888ef563c02691f7015a11dc066957c96bf177c2c9840a87e3006c1f8431b8636341a3efc0c30ced0fc601583f12f7903ce3ef80f30065196e32d80e085eb0bf417a867691db54cc44892f910461be46e78aeb1b6223b45af43ff8e1a168c1ff921c9a5717a417b4d298bd618aa692c4a9047d336e66d82f69a43164cada43798d2e1c241fe83789a1f1a5c1bc4d07aeb21d72610c7210e4a3762423c8470aaa)))) (q (q (ReplayFast.packedGroup 6 0xc3c21f852d13d62b0c0309334887f1c84a99963f15790c3e504830e87df083c2b4843f27e200bc03d814484e715841f7403f84e600fc00487a48bcb152417145df8dee1c84399937307020bfc73f4555862e0c4407084d30b51148687383cf05c513a6ad5963721cd0c562a0864884e709cca918009062a15b46b4836d06ce194c5bf8b8715ea0d0611e80a11e29030636d80c0862b09cc004836d06ce2d9c5c08b7f17122e1c11e8e1f1abd09ce01f8009062a13a4290827285974dac9bd8341078e0b2cba044e9862a00fc274852192165f040c08ba689d350dc2744315862a150401f800905c60fac2aa854909fa06042ef820f08121794bbd852f0a4250ba2efc20f0a82335a27ec36714e513a6a998d98862b00fc00483151eae05042749043066a3e42274c009007e0c5438485ad254a0e6c04e84e90bc608441d39727055607fc00f90d489d349344d4806b1fa21a8218ad53305c659fc38a889905460c5427e888709d236a218acd7b1e7e3622151c3670629060603e83170555051e08184d2807f00fc004870f0086191c31d904c807f00fc0a3869d04ee548c107809d03021b14be485368303083c0c0427786320274151818190060eaa0a3c1472a4600fcaa082770a8215b40c04277841e09dc36285e50ee612a44ce4277841e0eac2f3809d05fa24fc0234147863200fc0a382771cfe242cbe0809d0ee909de0a380091b3254cc139c54107dd051e18c967f007e19fc00481471cfe0bf410483a0828f1c3c6cc8a790e4254cc2a0840b0b2626542ef403f807e21dc0a3418180120faca91856920fe410c82982730301051ea91820f013a0eac36384c5041214da01fc319007e01c637587450756176c366403f86320024515820f1cfe0e0413b875d0d9a12ac01f85410bc2164c0f983a105f258d403d8b1d028e33ec2cc83c7216201c4456889110aa2bf447c89791b112c7638780430a9222b46188cf31b5208f4381c727197900fe18c8e7f070246b401f856d2f82164c0f988b70e063c4cafd403f863239fc1c08009163a582400491ad0e1e010c59c8809041215a41d0870305f23c4cb1a8bc7007d2ce679f95d4963b22dc554c593052528ae0048d992a6615041f783190e42002453c870f0d9a265602184ab0a9215543878b2f1456282476d8aa890071a7439e809d1082200c987429b8a1e231414d850c8dd71d7436684c5108113a630086ea8403139c4ca402f805e0802032c4e900c92c6e393849096271c943144aff8e4a5c7a161cfd505851dc606f877084cb04d4132497d819a25f257ed04f290a38223b2c20d0755051e27383190d9a051c2eb8c430a1d051ea6481470ec92b2e387804906f206e2550cbcf17be03b45d94a1f9bb637d40768d84938b05d468d49b187520432028cc3d1856014461846eb87aa0f3c37549a58a9e589a1b4d4f306d12676367809d0a6d25fe90f944892f71dec96f86ce910f15241e6868e90d72ce42f347c78cfe271222bd1a9021e14ec22b43b58aca0ed2279c4e50aca13ca3bbd3e30a09088e2fa867b0446280a347c34b11321c5436896aa869720841a545758e4e1c8c677449b881e15244ce43c3878619d2008c6ed002110f64358b1b134910ce0a281a2810f1a2c009c5f316690026387808725fa002407a839729f222d421e8013086615041da80a888673eb48a0974f05725b52009c08701ea53e4385839725fa004c21e808700121504387843301521c3c0438009087a10cc2a083b488673eb4219868e887b021ca1e80f4802710f400943c589ca0f841e2845688db0f8430d445787d20f8457e43b79e024dac9bd83b708ad0ed62728e65071e5dec160c3e10a1903d607a80090a82021c9f180a881eb03d417f800925fa36341608aa113d61c8c24d89e106320ed2160c00925fa03d417f8541010e363438782c11b3a25fcab9815f0a3a126c34c8319063a11b2160c2c1010d126e3418886858315d421f84bf0c2d03d607a80090a82021c16080a8870f082cafc42c181ea4f8c04340f5a5fa002404383390e1e345c3e3935b0d4a126c6ce8fad2ae612846768699099e1ca4454816702be053419282b30d061fac43682c11dfe4bec8348fb90cd24174a828385070e03d43bb449ba6b6021c004854125fa363424d8aa113d6278437b868311373bd4690840a8937083c2f385e10936134c081814f1dc20a823e3c70f010e4bf400485410f8e36747d684a119da057c192851d1dfe0e041d5820d08db186473e846c8f8f021c0048541076a083c44d85e6887b0bc418c8a1e88375d043b3400980124bf4043841b087a0e5c38594f905e221aa21ed2fd087a1f1a20dc009010e0c6420d83970025244e48a8415102d106e004843d0835004e30a82eb002510f604393e30c36021c97e80092d5e244c21e441b8632363420d4913872e1c2ca7c82f1143e0c64b6a80130c2910f61e392fd1b1a345c21e48ed82be066246ac9150ddd231e2b6890b1137057c023488d878e186a3abc5e30a2e179a004c00925fa021c3ab888d072e1c2c80f83ab0a0a2d1c43584330152147c9aa8357065a099a446d2fd0eae1f1e6c68d170dc51e0638684e5082a00443c04757810e4f8c00446ef89ca1594386815f2db502a62729349118a02a2282d419071613942b080a981520f1409e416d82da0a82004c5050011) (q (ReplayFast.packedGroup 6 0x304565816d29f219fc1b6836f032209443938e1f047a2da2128c89110f22154441886704be2a820c8d4f9072e1a5c00c8997115221b42218267126628fa0b6c09f007e03040048acb06da0d9c5b3823d01762d32060c09f007e002438780c104a206e40c8836d061e05b42a7854504a6215c449872116f2387a129c2b91cca0e3c2c983f717522e9412986e084cf5d3c8a08266859702eca994251813e00fc0048191001a0db4187816d0a9e094215ccbbd04be2dba128cb6b15f22e6c4bd834082db05b45ea88572a0107e61b69702832300fc04f819101760c3a0c8c62f1321030604f803f0012030400697730e4254cc448885502da154c1b68a3b04be29320b6cc35271a0db45e740c1aa46027e01f80090182014416581f903220c2404f84431829027e00494f90cfe22d480f8397001a224443c88611106287c37c809f05fe0c5c18886bd13ee170204fc67f02da0eac1288263214a0ae4106862b013e3efa184c3191016005c2a789de832353e433f800d0c0a0c2430787270da2342467381910e29183e97c88790df2220c50f430986121c9c67e4605a03e164c1cb831902e2202c1d587b10c0a277a0fcc009018200fc02881f90ab3005c26cc54f2a6907e600480c1134615640fc84d88ab321dc16544d9a5f21c9c1b38c58859700fc00480c10e1e211c0288559203e164c01f80090182183c84f82cb06de2b7c26c8a8e8c1f014480f8593072e00fc00480c1063205c41d587b103ea0ca484f45598182002453c42cb86de2ab20c0c36714d90306028800901820124320837906ce26ba060c18100a200242ac80c0831f049c5ba40c1807e03046118d810c1e3392060c03f0302063c16586490a821c0c61b8b07180e1be439383250e9e03047fd84db265630b2381c05129f219fc80f8593072e06042a0803f047a1c449f787030e4e567c87386df0bd60f1c1ea8b4f1b364dec15b8dbe8e07220c42f8d0119fe1af42f5862b05fe09440b64649807e0b66afe823d06ce32a416c8c568ba3049c0d381c68597063c0c0854100a200fc2e8870b29f219fc38185450aa60b2c5578a5d150e183e2f5823d0c1d0b2e32484b501da3bd444187271516214c1658a888c9319244428a908e0700fc3d5823d06de2b4c16c8a8c8c1f1c9cacf45d1acc6154cb40823d06ce29b453d82d98e4e403a0c7c18100a200fc00483190ba2005c2a78549031e202c4a8891f1376263477589d7122a271a0c7c5d1030200240288319002e153c01f870f013a579c0c7961d079e0b620c7c3190a82128438481ad09ca032c03e814f0a1a0a840c788c52db917460c08541007e17440548ab68ba3060402880090ab200fcb3145598a9e005a0d4c36713a506060288009124e01440048181169a08f40d48c27184a55bc44c8175180506a616b8016830315640c0805100120c6400b82d703520e5c80f880b0756164c2e889bc8353005c16b81a88ab3156401f830d187230dc3ac8c068ab30604028803f063215644dd880b2c3915660048017007e0f3c2ac880b0c1d15660498951123e1564375460f879e579cafe82d9847a0284a3e860f09564fcc1b38cab0e0a315a0d4d5cd16990606028803f035206040f8901f0b260b645a6823d06de299c52c84d98e4e05a20d4c051063206a40f88397203e0eac2c981f506521b4426c42d9969a0dbc11e8a5c83e32d3411e970c8353014401f80092cc653e40b8867f002e06a41e781f0835306a41b78a6315aa2a343828ae483532d4459387dd160d06065a6823d0f550146028800d00121e94028800d007e00240d4818114f1014601f8009035201446f082d90a9e286216cc00917ee4be437c8df880a300fc00481a900a254cc387884705b2153c1b393e318d90b66387884706ce4f8c65341a985b21c4c0d446e181ae57d465e41a98dc200fc16c87030aa6153c06b81a9047a32f2381cc3d047a1c0c68246e185b21b843cf854f0e42303411e959f0bd6349a3cfc6e100a200fc0f8836727c631f2370c2d906de1e7c2a786e10353014401f81a927c6296a3cfc03f0e421b8461b828b18251b86390889310ae1ca43e982d90a82014411e947d2b3e0f1c37088b3066d1dd62a782e285b30b64323800d00120b8a16cd53305b230ac186c23d16990b66a998b4d047a307c16bc30d079e0b620f8c36f15550146004880300a207c40fcc00d0f3d07c6028803f00121c3c2088051001254cc5ad8da9026a314a028c00905ae0142060c5eb1abe04d40604051807e01440f8870f0e4255ca0f8c80306ce014401f877503e207e46ba854f1a3d07e62a485451a4507c601f889310ae1c3c47c8541099e1284a6e815f047a51f40a783cf01622cb40fc81f091f31c3c1ea947d0941014601f805090ef00fc0c043d78e1e0f5a401c03f03021dd2028d533169a08f4028418186320604bab47758eea003401f80090e1e3eb4401836f2a662b8a401c775001a00fc1b7953315691dd600487750e1e0d9c1b78f8a8eeb00fc6cc8367130254ca187d53316f22d3201fc775061e00fc023c20f02be15a402391d28eeb0c3c01f87738eee0fba375c23d01423c32187c03f287a0c3a362c3252c3d194e10888808c932b9c12f8a66887f0f1c7fd430f801200fc006827302820c3c5a0836f126e2b8c001953302fa4b7cbe7430f807e0024139800d06de) (ReplayFast.packedGroup 6 0x57c0a693f11f8205420d4c3970032099a038c5b927c6003418785390c9233ec03888a910660a1445d871106da177c5db83352b42439cacf84fb0bd21b7c5df81a9177101c61b680708a73057c38687110a821804123803f001a14e42c9862b0e42102c45688930cfe0e0442b97a727b20db42ef869116de04d4579469186da177ca3e95f309f62efa187c5b9001a0c3c324d4f9072e4504b6a974e8c8f08f410d464180a60932307c14d0c1d16e6302854127c6190439585b900f6049c390800d0e1e148610d823d094101ee15c815f279e067403d82070a4116e62a0814f8e1a057c0a68539029e16d42dc80e08c8315040af814d029e368c2e0901e8c57110c6d14605801a54cc9f1800d029a1814307c397203e170410688808c0b2d341868605066a02fc6184605861a018461845e7847a439c2f2d7070435177e300836d043630d411e854516dd160642981d528fa049c1e394a526910ae619682b8824b13c409241b786da06da2a9c15f1dfa4fc2290c70d005e5b6c277803289fb209cb02419f9a72067a215c42b002d1136b6a8bbb0d990e761b7839c849700a400d824a887f0dbc486442f8d5610ba1fdc00d2a650e1606d80dd0d5d07ce34b93f301d61cfc0f984c280c34be45a6833500c10bd6bdd85a501c10b66692867484ef1134019421b912258bcacf41058b86470482b407383e60bd41d0406d80da191c30082e280e32f0c2a28bd480db0d9c10d8601020a01b4039827700e2150418a80b50c0228c417183c70a9e0b6218ac44f1e0109de3ba843e80e7086c1eb806d820a0c5403680b525f20fec449406d843601cc30082e304ee10fc1c289cd25f2224c44887290dea1ee488987eb05e6317c58f8cc500da2fea21fc6011956315c58b8a0101822fca1c2c07304ee27341c292f885871c241614073862a04140398c630e4e53fc97c83fb90ae1b4c51e8606862b0c5405a8b4d1122208c11e833514490c56038831503b62734300919725a619fc21882e328662c2464843858dea180404e94e1035a13b40648498862b01cc151cb2318c6325c39381f1826a2b22082c21b2c9604140f8427783b601c210dc07304ee0a8c10793eb04ee150403982a3041e17842c9821b07f50a8e1b788d9062909de0398277070a083c9f5807100e609dc1c2820f0ada4cec151427780e6086c05a843f041e09da21fd2f90daa0dbc27e95a914450fee05a8b2318c62ffc65282b7047a1b7cacf4315862a3662151c07305463f245ff4385a86e366213bd3eb1646325c5898ca4843701cc13b8071070a01c41dd821a870b36642d38f4327da06b41fd43118ada179a039c36700e50b6650090e680e70c44039953305b21c845a2843f14610b66039964b2a6604162a7855314dd01ce1b3953300e20b642a0820f267601cc188890b095604141c28c9f17e2328411e88bc85b30c44082852080e70d9c03883112a66150404e82d9020a1804290820f2f820b8c2c98073070b242c25597c10b261c842ef8729163e317c3c8838480e732840398c9c8a43593c39087290f220dbc5118a6d070b069c0e1437d8e4222bc41d87290fd61e4443c88bb034e0adc090837d0b02071c0ef838516ad0c46a9983d706ce1804038953306220dbc2a084c723a6179427e4447834e5002188c31106de150439086010e521f4c22391d305260b8c25585932bbe177c649444794e629b452b8a2306d30c9411e8135066d0c467cb8899050a04161888367020a180422383692a661504780937b05c6210c21883c70a9e258c65544478a4201c21b4c70f29ba54ca188c0712a660b2e2a0849284ef4da4038410580e20414a9182cb098e09dc10791d30cfe178c2a09098820b0d9c08283110c020b8c30086f70e42224c97c88570a9e32ac5008fee86230c6424a8070820b0d9c0388447020a0c2c37b872101de0c4442b889f01763e5a188c0710622323c1b48b80888f0d9c22345a9911e337c45b444780e21cac18c84470a431bdc390870f11264be442b831129b9111e04e84c704ee16a404f869b28dd0fde25b89aa86eb0dd4978434198321062188c4e7089e072c8f483c7005a34ac30342d9898e26c499d428590f24fbc11e8c0484ef131c2d48ff9056a1b3434484470a6d06a673587c712210416227869080e31804038409f84160412038c367013e01c401f8c7d046231fc37c85eb2c4a319204fc09f00e218bc1b38c7e81831c147f7409f80e200fc11881a906ce31fc62886f90bd64e3412e8851024e030404f4251878e2dd2038c285062200fc123827700e20b8c12882d880e33d5c01f823100e20dbc1b3895516a615041a08a6c80e30c640384277807e08c413b43418e4e0c9444890e722260f1c1ea83cf068109de1b3870f18c61c9c3d1804280e309dc03843c39d564e2a1a0c337024e145463343118e4200fc118852086131bb41e142d78e422fda15cc261226d097e34b924c84a70f5428040c1a93a136cbe5409f962204d463c403f86da0304004809f04a600fc5e68bb105722f6425a825f0e4e2e4a12fc00d1dea097c33f94f917b90ae604f80090182094c031803f1272097c5ee839729f2202c0b8899f2e9e45044be425f979a0034a99854f1745094e04f8009018258a2128c54f05ad075e45d888303ae59520c8c721112105b61b6836716fd030604f803f0012))) (q (ReplayFast.packedGroup 6 0x5c43ad83191122444c0cb86cf26a612ac26593a5018607d4afc447fa6824cc42c281ed26060d6a206c04d00f605040308601270a129c206443d973a2e5a215c891266a444c1e98368881b3eb42b8860487e353e41cb869111021a82146c7f50519013689f804c856b56fca864079a00a3ffc2068e62809b01e403d804d06320ad41f28397116a407c00c83ab03ce19f43748401284d0f9618c833b07260e5425d433b89ca0a0418c83ab168e43cc25d90ef03ce5d0a15ac31901b60e5c80f8019015d036e18c979126a5013603c807b00c21c3418a82b50152150430080070cee0964457884d0bfe036c19d963328660f1c21894a3027a013423e433b9bd62bb4709954922722d8206dc60104b20ad400386a50bfe19dc43c88bb0152139438683bb082a47a406d811b1fd210c419d906b0b2650cc808873506ee345215ac2b50e160c56a7c8397116a10f215ac60107e1036e6268e131c2a0dec707407980f601843158079072a036c18c95f90f06079c0f197b32e85036e03c839501b61c34272816304c25e9c7438c10832f30ec11e875e80f3065c18a831902e2303c3c182b507260e9426186e100f223c4aa5855c856b303c0b883ab168e43cc10986e9020e170c15a968508fe19b41f2879a862b065c60b83150746180411694a3000e049c10d82310556491466843158c020c54a7c901f181e1a8405488810a3e03fc083842b07ca205a18ac197182e1804607822d2946001c093821b0462182c38684e504c2528c0b090fd00660aac026891910d108b630083c709f5065e2739331268207b422783150402065c0ed89010b0a00743ad8913097a1f2c60083a504ea17a411696850ea224ec54986c514d108b6935822c8c5718ac03086d90cae0c641cb838100c2305c36d46e181c2030caa1822c8db721e469b88bb2f123de232bcc170cad1b66030807b0c56305c32b8319075643cc91386ce8d3710c43bf462b8c56037410090ef11fd1a462de901e8c5718ac1c98c0101c21c341cb80610eb618044158fdb0caf1804074c00701d118ae600886900f60eac10980ff01520804489960d0555182e1ab97a71a6101e603c80ab02151306066844909821a22302c0071f210986196826121c24f7c32b42699b9a33e461985eb04d110be25b842e8667137437294bb0666209442b860a890b069c89c812d26fa58e203dc07b011202640498027003600a404a80610c021214383820f133624ac052824d03820c9409381451202097419b97c113ba1b7c3e48593034e5b2a242d3e700f601844cd8727011200ac013801b005226e4a2b838f090a274203dc77300f514861c9878a818308f40604501983a18c462242d9a1ce224419a8855104628e20a7c5eb0c62180a03dc06127c601ec9c2831910160b640a7448587a63fec58485431bc90f2e2f5825c85b31d6c31587290fa60da41e9863105b10da66708c1d06d22cea10bc1350405053e0a6831910164e143ad966b1b7a36bc69d8da10dfa0a2c6bc86050986578c33f840a80f701840b3826f06720dcc3eb917327c618049f3860f0eb6001c3488217079615040a7807b024e14821e5c8a910ba1804003850116120f2c6b98d650bca17ac2429498842f01849f386911c1637bc10b8d6e8d2318040038dbd1b5e36e469d8da1096e179210bc63107a6085a315cde51aca5cb41e9854309f118162c985952076365a301c23d2b3d179639086871de9177e8d087b28b53224ca7f872119e514e6227877e89f313e436c86db281e1832296c1a704ca25c227ec5932075085e2a18217290a1b6c27e88588a03224c4488857104614b43d985008a5b55fc6dc4501aafe36ba0a8c56d02a113ee00382d88977130c25d97590d8d12ee26180e12a8a1a221f8c6a5099e001c12c909106e32c0c6f78b251add03a616c80e91126215c16c938d047a30a41e78c1c861f1c8470f823d18990b66b1f8ffb188909263ca8d5282874cc422782d881d335941e78d8a80e32c0c9b940618c02018401480970036009c04980c501a201c41f8824906e212eca048143061e00fc4748ff900063d9418f80e886e324bc1b888d0897712ec187c0610c020fc4038800d061e50244718b4c87e30fc4a1e806100e2494c006843f0a02180400d8029049a00fca99942313960dbc27d450187e212ee038850487e301840388601003600a412680cf018a003401f821311c654cc21f839707560c64a01430d8c921bba133c7210c8d01c69f180610c02006c014824d07e200fa030c36f04ce01841868071097650f4388800d0a5a1c844578891104e13ec5308b0514be137410d85010666180c43d44fb9126215c006823d2c7e086c9c684fb157514b6535852d159e08f4392821a8977018413385410e1a48742c284ba80c30184186c26700e21412142c00d1f2e228442685a90e920c541c083e51225099e0388267156e099c030c071001a0dbc1868a5f160a02fc030426780e2099c2a080a884cf099c142901f0b2601c4006836f15160c3497c8a2114c2296436a82b684cf099c142807106de14e41b78541001a08f42f287210bbd179611e8541159e1c942efc5e52c7d16e6a998ada8a73298c2a78a5a850b110c142430f86da0dbc51d428584ce150403880a884cf0034a998071001a0c34535407180e2011c03886050a82054610785e123a6) (q (ReplayFast.packedGroup 6 0x4e9433f82ff03ea280c1d588c31c110e562a7800d096e1be489a884b25f2227c45085930eaa213435d86c30baa19fc17f81f507560e4c1ca400ba70a0e443ad84b70d62002c2a18551074e18dc77a8c8904b20ae40a68cd2874f2ba41da8dae80174e141c8875b096e0ce41d38a1b1c1e285c31b923710f24e941ec8ef526e621240e983732e121f6c00543a7896e4e141d38593076616540e0903b1b990f6625b86b110f24e9477a9373101221240fa867f04b20bfc2178a0307560f1cb50910e8767164c2ca8721096e22449d2872922261fac0e08c4515d237340bc84ed0b124ddc68893832b66080c0d282311f42115c70341c1896e07021d3c721246d0e5668b8cfb14061ef4883800880cb019432c88351d210e469c2839129f219fc25b86b10002001c2218c151de90e469c28001072a0e449f1841087230e447018df91a1a0f6489a439587160e463588007096e59242f28df687172b8c1b78e0284ff17d49ec4279a7f25b3a125c7210e4a372211bc595246d080610e8350838318dc2f241a389ce17d44778201028b1fec3a9406187be0f9c3a940418d4a096482a827f04f23ad48668040809b131ca1340418d4a09648374001a70a013403086010002025400d80270126251c125836b04722424020820f1256070446381448083018402693850002251c1b589091336251c11c8601049602240d1895d046e05c40208a0c846f266c393894704720224094838a834726e44f7808901a6031450a84d7096e41020b1cea9034502163cc966a800301349c280850001010611b82b310a20ecc3f0867f29ee49e2000c04100024e1402680610352058c1c5d72b0eb6086cacf85eb04a10da65b081351b6909466d7813516b9058e0d4972b0eb604a207bc1a50c490106030804d270a5cac07b800102ce0ce40b194f90cfe01049f7888306d25b3c68c953b04a10da6604815504a31c9c10d416380c24e1402681670672058a0eac1351781058eb95875b04360104ad088932b3e1ee42f481552a765a540b195251655058e44987550f725a54182816282ab30bc09a8b0a81ef01849c2804d0c02091c00080f702a9061668c8b63056e375a07bd72b1c3e191c07b963e82ab5cac60487270253086c87380f7824e0942020d72b06e625044a28b7717322c043ec87272c7e086cacf8041025217bc2f8874a810b18043194083824e5062000c04d270a00040308083010a0dac3258aa4810b294c5bb8b01047a04b40428be929f205c433f8be5173217b415990350405021639087290fa6080c5cc4083800201349c2806101060dac11c8a69010a2bc40b8815515250216390959f0bd62ba2041ca5316ee2c04096826717d205c45f280c117310006041938500c201341ab86450472180412380010282129c70d821a800301849c2808306ae00049c2836b00c229a4322808515e253e433f8368810b191439085e681074e14026806114a60004300824716ee08f40418bc1026205047b785091755020e0268061270a294c0008601010650641c58085027a06e40b0818481074e14026806116ee08f4300824700024e1402680610c0206e45d5842520850006000839500c24e142a0836b04722b04549832506660f4c012c445146d00060309385072a075419983570c8a0134300836b0472091c5348305206e020c3cc8b371ce603dc1c8920f004a3c5410890412026107c000903c872b4e140268601037201349c280610c02091c5bb823d1c3e294c580812d0c8d07569c281d50ae10e16390872517d2110c5e4436986d629a45498305061f05d4a7a41d580c24e140ea82690666013430081b9061e110c60b822486af0dac577433386d62a92187c061009a18049c2824703720c3c0ea822504d30dac56c422586d62bbcb4c8a6883ab4e14026806117ce2f4c5d584b714a618040dc824716ee08f482097db0b0239cc42486aa82c70ab4bc286bc814b4fdc36f8fd280f70e540b18356809b0184300807b009a006c01393851212266c495813d025a024c00d809700520254052895d049a07047b28f410d960ddc1d38f68821b23f44f28993136616ec491404d80f601349c28061021a1414253415595da030451b410da70a018403d804d287a1d6c08688af1122209c889840d270a08941b4826907a656e2086c15500c201340869385181250f468e8319070e10ac6888ce107020e4c37e86310dc2075410884cd0eba22ec33f85e30b261cda134d385047a30742808c2f18922cbc598410d82aa4e14030807b009a50f43ad8319070e10ac1c083930dc20844266875d116204342f1867f0a82164c28283ff04d20ccc101838504ba1f2436984ba866708f4b968c4d183a30bc2f586fd07a60cca25dd09b0e6d10ae3c18319070e194c1d580c30dc21b3413185dd0bb65d3216cc1a712e105560aa806100f6013416c81272832129a16cc15500c21804026807b287a10343ad88912226089416c842b06d2152c55842d980c22244889822506d20f4c16c440d809a01ec28243859a3a0f2c707415582560136026807b00c210349c284a7028212ec300815505190896678889d185d055618c8155072e407c00c83ab03ce130c112415586324d4c36783852eb2055426144bb809a01ec030840d270a18040a084a709760a367d68571051912f60d8934089774e1425393851f5a) (ReplayFast.packedGroup 6 0x2c019826f1c2a0d5c6eb80851b72150c68c8db916c654ec020d31b088d00ce020844300824e14000803317b62fa43908b01010e2f042a1870d09da127c5da8b77173202bc5f282b3115256a497d886d0dbe0694452866a815f17d429c4087a70a2fa40008bdb16ee0104386838508ae2f845f28087173100ce02080af0066038cb0d870d06324d6c9a986cf048612740a180db2efa1abc34282632e7d050e2fa891c81c74e14057800b1896385470580e309da1c342fa81430d361cb20a6d0a70cde09c4bb54033808202bc0ab814d11ea5eacb0d875300661f2c1e081610e3a552cbd385b52efa2074364414d80164e140a68e1482af1c3427385f508ae14ec3bf8453129105367058c4b01c7384412d85f3166a3462057d385000202bc2a8841127c62b82057d3850002380c05793850002002c6ff84ed270a00046fb95a302ae1e0c07188ff26b205342c985b501c2083444083810e65038e9c280011b4e2b8409880e282af33546fd85f30d162842071c571005e13b43c1814111fe12f414640af80164e140008dff00024f8c570870d1c06568c273872116b202a40fd84151e463fa46c3859307ca1cc423f404180164e1402080af17ce2ddc5e48be129f205c433f8b9916023a245f240af8082038c00cc01906320e5c057901e81c74e1400580e31bae1c2c68c8b630c1e2bbc18a85470bea14ec6dc966f09ca0cb43fd871b0efd038e0008c3f1b8e37fc00094f902e2342c33f8b591bee3a246fd4041a70a01045808be91792165407181570a864f8c5e04157979230849f186291781038e2128a53227207ec09688490f1244cc5cc404180164e14020818501c615042a1815706324d4cb3586cf093a057c0a6858682af0ed46dc40e3a70a002c020818501c638546ec8b6506324d6cb358d1d046206d40ab83f91b79055e12182412f560f6c1e481571291038e9c2800b00820ce40b38373030a1f5c6108891222607f418c935b2cd6038c11885950dde2d2c67c82171b2d07f643c88bb1092283c5098dd716c616549b68e0b246e07f40fb86fd0caa12b442782e90815061661080011c0637fc18c966b030a1bbc20841858002371c6ff83190b2a038e43c8329246e22ec0fa84ab030901069c28c2100160ce402082250a8215447d6837315de29a403287db06324d6cbab8ab30f8228dc11880e304aa302c02e4305a6c64cca112c2251c2a37645788b6526b607ec0968d1d046244cc88a8202844b30844489113044a375c5668b4b26b604b41c8422590f222ec424859526da48dc0fa84ab030a0c64577913916c506161d583810e661cd436a867f2bc60612020c0011b8e2b8470185510b2a342c2428b588017002c1b6804083470f149bd4085810a1bba020c00b0ca24e1400080410346377c61d8235060a110c6f9872104490c1611a8da11b865a343928225203e2d542c98d03026a069cb7a875e844b0c146f990a110f20ab444196cf0cfe1a0c5018dea8347002c9c281a3088619441128c4d0e420fc2112c75b2d31068e25b9385001619440d194f90cfe305c77a41a3a70a002c0208c21096e1944b4c8c21189a128411b8c3280e30dac53440418016194413786b1270a000411282691bbe30ec11a807109ce010438583851a06068c5258deb02360dc426782b3205101069c282690002377c61d83051be61c8402040718d620c32020c6b1008201c21c2c4e707090896005938507b24f8c11243f18ca25a6462681c11889010613783e314960104a4042258ca21ac4221875b04490f66005826f0d620f64186c08506190f6600586b1270a000438684e5072a0f6480f83150bea1dfc94f97ad060d0f669c2800b0eb61944358822480834a7c8ee8040872b0dac57042bd9f2e226443787e32ce21a0c2c988888017002c9c28001057a2f4c5e6836f14921924180c15f001a2f54a9985410a9202f428e8bb9267a03d215ec00b06020e549c2836f001a0f641f882bd203e183c2218593145e2adc5628a8b0b3a2a3215ec00d0d62103415c814d02be0af420f85410a9233b428e8d9b0b5221cc0a980051b39107ea998de71a0a1be474b440d956e16e21f8c00d14c61284307953318790f6600693e315a60ecc56d901f0886164c0548a2f158a2a2c54685410b390ece35895330bca15040328838872b00349c2800106de2b443078389a7c6378420895328603002c9c280011bbe1ac43868301072e407c45a860f08863a1c2c98d0316aa2b6418a8dc310d2069c09685f507560e7c0fa86f122661dfc3c384312e090c0661d89ed13d21ac419c875b1be621e44548de5110622ec43686370bca1a1c35e8db32a6e0dc425c84af0602164c1c081df0ede1fcc1c481531bd617d429d8c0f1a6225245d0974b08ae56ca1c2d60d2c99002e25b83850a9e002c80f85930b9e212ca978848801700040058385001a153c1d99649072a2f8a1d9d53317b90e1600584b7270a0e1443c8883076653e41cb901f0cfe164c35f967522510ece5f481c117c10e9e607803312920f9c087400b8016407c2c994f90cfe12dc9c283a7001a212c3688ef4874f12dc1d3863716ba34442dd860f15d10e9e80f859329f219fc35d8ef5111619dc60b884d0ba60fc21c8c231040633e2005c39100160dbcb24854f001a12dc1ca8c4715d60ae40a682bd1a261c9c1928ef526e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fa41b58af080430e545ed400b8042002c9c28001010a0034019836f2062021c03193e3005e54ca042d3850016008406b8bab183a0ccc11a8ce1064a4f8c03ccd3b167604d4955406386da2eb2019c36d174500860198021001600040428d4a80670084019800b1aa20dbc54d8d4d0df2183c6aa868701ae0fec746840b0a820782010c0790032002c031938500f21c2c1cb901f116a183c2218e870b260c5443485f50a760eac1cf80d703ea1bc4196877f074e2cf4010871b1f5a0ca203cc06300c200cc006800b01ae01e46b386f906de2a9c07793e31a7901e6031803300160dbc03c8aa327c61a641fd407980f20fec2a28ced1a6a05d40eb4079801a4f8c1d98a9e80c70004005803306de2a7450c86f701ae003407793e31a6500ce00593851aa600cc00c803300c2018a019d385001600cc3078aa50886338459d8d49025a07ec090403380164e146b98d6f183a00cc6b280791ad633842f98687166901e61dc85f51ae6359437e8d6f0d0e102c2f2859506e233d46a440779c265d9405e8e0e80c74e14005803380023572005c001001600cc031807700f2245c05781a906da0c02057c36d06de292203cc36d17a101de03b8079010b0064030407980c601dc18c8033001a4e14000836f15a2202c1c4407780c600cc00580011bba0dbc56b860f1bc630e40068df127c6340434c915f1132225c437909b023637a43a6978680c701e403b80330a9e00340318171035254fc0db87232c75018e03b839700c601e4019800b010a0e72031c07900ee00cc005800100c606a43f6407980ee00cc0058397203e22d400c85930c1e3a1c43483ab03ea246c45c40778066153c006807901aa01dc68b92f90df2056a03bc0d500f200cc0719773000223349f1938502be153c00685f50a761d9c3c18077015e055cad986f106265e0c1008a95078e056c8af889910420db45e5415b86da2f8a0a2d61b25fa14ecbbb8819253d046e15c815f0bea304469887710a165d3c9bb892126b101e603c806101c700cc2a7800d00160354706915f138a226206dc44f23d101e603c800105ae00cc00680d51bf236a437c80ee81ab00cc2a783fa80f3000403c83190e1a00cc2a7800d270a4f8c26488971142426c426838b01b6014441580d481b700041c5800d0992228442688972136139418c870d01520a0406a82852882105419d90ef1242249206ac36f158e2b749b6855f0ca901e6019800d0016000470087210dee0dbc56f93e301de3692019c00b270a00cc6f7807900324e145e981a904d101e69c280010066377c0058def187637cc5aa870d1bca036c06a8bd300f209a411a8da1005e057c09a80111a061d7cba487cf0fa21d9c439882700ee13fc6f586df0d163f8a06dd3851b8600046ef8b55187603545e98269046a0ed46d0802f026a3d143ea875e81ab4e140008ddf00c31c3418c935b26a61b3c24e80612aee13bc2fb82990efe036a030c2430e1a25243a9853b02c25df41ad403380c2110c01940bd8be6284203cc4ed0e1a068c3c084152aee00443fd87ca80674e1403c80bd006601841b5814504de13b4386815b02be004406a974906421d9c03b811b01c608d40c28b652eca36f409a83371eca1f3c10287b91c7a0a441664185846a1c3413784ed02be0354190875b10f2224445d9113066e09441b484fd2c01038e9c2803304de018403c80bd06d605140ad870d02be0044ba4876700ee31340aa8c49188a1c3413784ed02be035419080e3207608c42c98337224a580203bc70d09da057c06a832d00221e0c3bf835111fe114c228974f0a6e1f2c1c983a50dc201dc476415ba70a00cc13780bd00c20dac0a2802f0ae2129c0a08ae90c7e3e420a2c70d270a09bc0d193e3070a01c4578878115d2115c549843115da0acc345920c817b00cc9c28001187e08d41ca8e030e42342c9f18da708d22d6203cc03300164e1470a835718961c8411a8d1927c654ec0334061801600cc030807906d609bc9c281a929f205c40388acd146e2ba433f8a931d122bb203cc07904de4e141ab8087872e02161ae933880f309bc9c28001072a06a46ff4061a70a021c019826f00f20184017c5411f5a02f40af851d005e18643b3819e80c300cc1378085270a021c03c836b1842061403080af2d6e056c2ca8b4b1afe127c6cb40af8bea02bc0a295c1021e0c1c60d415b98425adc91b84b11afe35e459f804119d5051605787832b825e92030c033270a0214043807906d609bc0c2815f02ae038c8a48061028a056c89b974f06261d4c1c995b3009e130c21040e384de038a0abc15f11e2055c07191490432018494690df033242e48f98478830b2b345608af1146e010454941578bea04140f395f905d601ea0a2d14d043a113499c92b3069901861f3806112860912071c15f06c101e6019836b270a021c13793e300f20dac6108071159a2bc451b8903120e2a4c55982350b2a069c258805d04aa22a415b91291db60ac4157830310661cbc27084e303ee0f44991848f22dd01e6272870d07c6252c034828129022b345788a3715265ee48df81150b2a069c03c851f0022051406a40af8bea4524bbb820108aa056c06f80cd220e1f7a043c001270a00cc1378dc7072a380c1b580871b4e10446858b59008304d402040878002585473286ef11e2079c2a94085a70a) (q (ReplayFast.packedGroup 6 0x1b201cc0391996113c03d8c95012e32e413f927f029a00b427680da812f2ff401c8ccb01e2333c3908cc10bd608f4b7f925880f72ff401c8ccb01e2333c3908cc103960f1c1f18cb90bd608f492c40398072076c6674039889e13b499880390b260f1c04b82ad2682069403d4097a4fe32e466085df1b6500e69a0933103da164c0d2844f130e5a2401c910b1e4e32e425580fd01c233047288ccf0d4619e4156807ba5f63182031c2ad24fd014693f8771220d011e53482b3152500d69a4812700d2377c01a885b0fa6065a01ac4e50a1a0f1c0348ddf18760924a3e402786c632ba010d78f13c5004e7f28a68801700b400e824c80030084000800b01a6034406780c52726057c9f380472e9e0c4c1cb803504ea0142000c77327ce002c06980d1000246a44e5815f002653e41cb901f27d21aa499c97a72f66164c18c86cf0642185430983ab04620f1c86081f521d20e3c2a08329138e111448f401382be46a406980d10d5e4d4c00989cb23e2006c013802b0052515c04480d3019e170cbbc92f92a66281a009ca051336283450e895d04b6004a000c00b013200a4000898f13e6057c03194f9072e254c33f97a705ee004c4fa4063801600049f389fd13be27cc37c898f0e4e022401a80ef139100d606788d48043002c0109385006a0db41b5890880a300ac013801b0052515cad94035919e0dbc4a340218016025401091a901a603449c280350d5e4d4c028921d0a0a23a4013801b027a46a406980c5005600a48bb945700c6134c46e83ed0879018e4748027003604f48d480890126025c9fd84ab00f602a42f083a900c6494c21f82c711f600bc4f0406380c62852054c4ab01a603443578093012a164c867879311ca3d8c346849b00c501ee2558027003604f404485410bba23940319533087d018e0448a050bca2872028c00b004e006c09e803500424e1400580d32352034435793532352034c06886af00a23eb42b880cf018a024c04a821311d21a343be8f9280a3006c013802b0052515c8d480d3019e3a1448a84e50b8625ac2a089ff1396022406780c50426239443c810d110622643df84c906e100d600580212352034c06880cf018a53e41cb901f0d520c6436783ab0bb6084a010c001001623dc1b79266802306ec7ee81bb27fa3d32007c56d120a0f24160400d8ada0192005c00d0016011c006877300150036005943d0022003cbb986f70e42003401092f8805f1c8437b92f90a8221e445d85e51a4236ca010c541001e00441d680a914890046005800f00220c641c3802100a21b3c49e84cd0235008600593470023002c1ff8cfb001e002c28280110042014400686e30a821c444f589e110f20dbc45d802f0936226a017c70d0482090c2fa853b0ef22e7c60889490de2032c06f8771077a134c29a84090b2636cc54f402180a2574c006870f00020e2ca99827310ca05045a0854d126e000a008c01107fe002a008c01109ee003c0058cfb001a171437187110a9227ac2a6882911c22a6446f8a27150a1374192837c80230044007800b0042038c1b78abe8043002c0088cfb001e003428280d5081e3bd443c84ab113213242a0871116be27aa008c00f001600042828864801f002ca1e80af0016011c00580af004214140a0800f005e0044386815107fe01ec0a084a700c60214058803480f70c742668d070eae178c2fa877f2aee2cf2008c70d098e4cecaf0875707fe16bc2d5851f036a14dc3ff8011024a125c1d586f30726055cbbe832d021602ac079402f801614140a08151094e02bc0318021042200bc0be8085006b000c1b58034805f0844263812f0d120ffcabb845d0752550a007c00b0a0a05040a884a7015e008401780b70a0a05041ff8577024a1d1c671800f0292184c027880c801f1c3440d800f21c201ec1ac85210ead00d658080a1176900be0578151001600bc2828021006a0844042836b017100d6105850502821c341ff81b5074a04943a391f319c600d40a44125865e04920abc0e1098a2dcc2f140b98e422f845f38bb501722eaa0a8c12b00150086057800b000204ac0238020828b5df41d5412f898e027c14140e38ac201a2057c00b015e50f40718319028a4d6c1c386cf0eee0fbc18d9209023713144af40e3825650f43bb83ef094e050409780b78eb6038c1ff80b681c72cec5ae8b6316ca2cfc05cc6370d0e02e205bc0b700061fdc6b682590d4a046c0718f50816f35f405b84dd1ab630ca05bc151014234b405b8ab282a329a460e80b78a9602da097c77707de050409584a7287a1d6c1ff80d504b21a942bb8f510236038c5ae8b2916ca2d0c5b086fd064a13744b7411b84b2374c6e68c33002633e2071c1a719c22a4c67888af0a96355a06ad43d0e1a17d429d84c11a62303c1d3823f00f6252419696a104c208bc43482a106be11c40b28756815f0004005812b16b202bc61f80d5063212546c380a1025600046858d5d1b4e2d641f783ff15c2371c2a5812e81ab04ac000943d1c061c845ac80af1b4e04d443c8883117604ac000943d1c061c846ff88af104e369c6ae89f913f617146fb800707de1a1ca9b8db30bca1af457082db03be121c25c854b1e8a5bc2057c1510a09021e3a8877b2ba60aaa042ca691566050425380b10f2e28da038c2031525018e0388b7680671d440be8162805f) (ReplayFast.packedGroup 6 0x19c1b1812b14a50206387800100ce0d9c040803f14e2574c9bc8149150650dc5118141069e29ca0a4c36700ce00040408a71007e4de41188a230e42052453a921d0a56069498f8a7282931c84457878f1122444c1b3800114da080c0d38135038629ca040c06700020d9c51188d711a601b4092870f03ba17149a38a6d064a020454186f7029229d40718a7309ba04d41be414994da295c53f818514fa012416582bc81030004033836711b21c3c0ee806d024a058400e961b010229d421d85a70b4a056c9f6884105ea21a441887448103019c000836714ae29b451188d9034e4bec159834114f9019e1b7800102561adc04e80d103c204b41b28c6100ce1d440bb80a1190a07b465c816101c600740a681f10292168c24993ed010105260a48ca3078e48ac0d3861e83e304ac2a5811c82ef000463081e1000607a487e82150a5615842e68ca3034e3bdc0bb8ed680cf0004095836518c21c9c0f0812d0d6e03440f68cb92c360a9c118806683db1c9c11e806683d3129c23140d186d60004a9180d083cf00041018c6083c30d94000836f16410776000952306a62a020ebc3c71ab107360009592839700044aa41bb9e9e4f020d7cb37035d06de6668cc30d0233220dac00119164dfc1b38da0835f0c7c40297388353584c5e040f385660c9c07941a3822207a40d181a91d6a0a1c82241a9852a0a2473a41a3a0de3a541479038804f009c5e9419f8b7e497a0ccc57308b9065e0cb8fe715c1065e317862c830b4bf4227805082c70004036962882c30a644a4874682b716f40d7405f80be02441d74157889248d49994119aad60cda078c6ff07060dfa074c001198231145ae81571bca04640748161030a362c688832702b637dc0cb8e0f01e237340d381631c0e17b406094171fbe18ca0b1c11901d206146c58d1116ba000466081571bca05840cb8e0f140a0b7a0adc119030a058c6c540f182b603c47034197833622a416e8dcc830b117c0748157000233041b18be102cb0c643679757020614f2074c165030a37dc0b080e8830b00046608b5d188a055c6f28e0b02ca362c050836515d212d42678185078e1354b20418582ca055c267800119820c8c7058de51b1612d46228b5d0142046430d82312ba638644489113031e0cda0b2c119000233040b28df702c208b41b28a3115d1059608c8163800233041b2894b15d10466128800119820c8c6d781571bca058c6fb81191c0e1c8c4489113066e08c46b28543111a4cd208cc1631bee09446d78b5d02ae379462285f502ca362c3fb80a100061d9c08b81192b36383c390849f1ac9060e2fa844f09da336a0b2c165000233041918891222605f619b817184624bf20b1c25100023304191972d02c60cdc6c587d30c7a381c39481658e421c9470781db1b99058e22f8daf04a2534c19b95bd0fa218344138a3482af058c6e681571a222d740d3800119823d5c1498e0f0b260e0c44a85190fd20b9c6d741578002055c6604163800233042d1829302ad05863938d1081bf1bfc06f415b988a0acc19184e70bda5cb4b0b87e510e20dd45274061855a35842bf40198632006424a806082af0d94574415180020d945c8414d80020d9464a413d964204d464a412f826a13a2092c00114f1043684584072121042e000809c81af332c0368cb680f321a432d406b80d6259a031d72b17b608d461f402f821a00049bf811d01b600bc03182e306ce00245f58c650482090c1188b0f12d2035c050805d04aa224c409875500f212ac25a86b918d6003c8e98c670a8207c203cc2ad08d610c493f804918e2198c35d4063a6fe307403c802f26fe34b40008c75021a035c031833d024a133c6a98371115e1e3c08583ab03ea05f4b758b3b0a82028476d89571dbe0f1c69d81870a29042e06b810d005e4dfc031812511261d541b8807905fe1afc33f810b259e35ca085d37f0215049603c937f1372000463a802f01b604741078e7f062e33841c18d73024a134cbe48868824b2dc42d888ca80c701e4092810d005e4dfc696800118ea0c8c4dc80db023a035c6708b3b0142224c4548eff10261f846b592791f3e018c15681a70862280c6a493170946354c2aa8e7e80f30494086802f26fe34b40008c750646035c1c080791aa6307459d88af1152028440a87e1262e10c467080639dfe49e40318d6a80f34dfc08e838100f23d5c6b94079a6fe0474092810d000231d419180d70dfe04bc03c91a304621a0c09e412fadde5f0203cc0d700f104969bf8001008500be9bf8001008600040978367005e1be4637402f824a0004097836718ce2c3c09a810d26fe047406b88912226313c10182311b1a03bc6378c6b1eae00bc63b412fa6fe3074092937f1a762cec09a800118ea0c8c08680d71122444c19b82311aca04bc09ed2fd1ad504be191813501ae22448898337112621cc4c1967b0f1a136c26e82c90862352416a931e824b4dfc4a5811d8002187400081cd18e9046e000811b06d6119a08dc00114de0d8c520410d821a35bc00087a0821b5b24000836518e5042e9dd8d6481e70e0c0a540df808a0e0ca8c40db81b6035600080d481b70db4000871881ab31d41b18baa81a35ccc5c740cf86c6321205ccb1701422fca05bc1dd17f902be110811c81574f1436440a9ab5a3ea4b214097972a05ac0c1407b8002))) (q (ReplayFast.packedGroup 6 0xeac2f191510ce5081e1b2820680434434010420782ce00da01dc03b2889026604c8276840330643848807033e1a8c2e041fd8e4e33c20fcc55107ed07de11e82b483e304d458c4197832e2b9ca678adc83cb16cc0f297c883db1ff4070874105de1b320f1c05724c907860008cb882bf057c05795810de507762f5860283874dfc0c041938c6204720c0ca930002060208ed37f023906161c1969e83074dfc068400d9d0a00320bfc00103f101fe0008d98803b007403f40659d0a01920bdc08b16ad048e2e6812282f30004ac4417782ee29449f381cd17cd05de1b280011719046e0bb80db0ad6046a0bbc71f01b505be0b7826f06da03549f3811a82df00bc000816f12d22df401b935302ee05ce29e807d02e505de0b78001005e25a45be8177189e0c9401b801b161e31d4b0d8c6b18ee4d6c118817918ce5eac49641798a8a04d42228337078e1f4c6ac88a31f2d05de9f3803682df0d9c1b2816f14824f9c06a416fa6fe00bc00d836506ce0c8c00089b9154a4d4c18c8ce10a7a01f4bab816f02e7020410387fc82df2cec60e801b1aa635cc0cd89731a92060c6b540ab81564bf20b5c0010615059645394292f2905867ab83a082b700041b18cca82a3000462b815106ce340a0a8d3e702a10146773805082a32a34000836518ad03fe07f8bfc825b4cf400440ad8e1e034200dc01b02a20534056812d25921314bcd41458002056a085c36d0f5903d61b18ca2819f2fbc576401b80ce006c1494093819e2ed200dc01b0d921b3c266810b0ce605341d5401b8632006c056814d0b5616b421381450d91006e0a880ad08b204ac2d68093003600a412280f513ba270c506894712560a944ae415b97ca0d8c66341578e7a0eaa0a8c14d098e0544ab897c92bc23fe4056827a82a302b4498414d841e019a0a4c5f70c31047e0008cc681a303440ee40ada352047c26380ad02920ea4056c14d0bea047c0a8919d01f618641f380ac82a3047caf084c70bea502c8d4815702a216bc0704151863a053624a811e8293027c366413f95663e8c51b412d8b46178a08fc5f50c2617d430a825f0bea047c2d1840509da053208fc5f513b2441c11140ab8156280a07fc23d197103be464828081a3059c068409785660c9c38085f30d02054cb07814a81030c641d586cf0d920e6c17e873b0206203a03fc03700ce4dfc1b2804b8002598c56c403780ce0004040803706de4dfc6574037a6fe007600e805500022ff4000801d197203a42f580370e4208f4acf8631023900de000937f003a015403f86b7009600dc18c8c6113e2331c65c823d010203a408e96e10e0a078203fc01d00024dfc02a8cb900960204665811d0aa2190c074807f02b6197438488530fdd01fe0008bfd047a0dec6638d4500721c946514055800201b453c404b80023664667403781020344a3d836b02a1008e64384b5199900769bf801d0102019c00080d102ca020400e815b00ce0004267802f0aa203bc0118037009601fc7c7812d00aa49740bf80c922ee3ab203fc17b02f23ab4416901880970344033813f09aa012c000978b03c200440f1821280970004bc580670196032418b81e100223a4c4d0403780ce000494f80370096491420e8523077d012e025907b1e5e1194846404b80ce000429183bf294a1e148c94037ab4e10242b8851b0a4a336422d4023805e019c267808102b6008c9228037253e012c04b95a7294a1022025d29f248a00bc03384cf010200040c99193019a5e6c0a4811e806f012c8bb80ff006e04fc03f8fab02d63d7a03fc16f02f23cea01bcfcd02de4062011c067099e02040ad807f024e008c09f80370259008e0178067099e020494f83bf2b4e3aa4011415b80020dbc642412d800240647c7818703263f340b9893481df12c45eb401d81024dfc068806701de500c0b0801d010200bc2a88299000207840fd812d29025eb41f184eb02261b9c2fa97b90a7e11dc2c985b7100258f20a4cd5901d218dc665412d810207840338001028204b42b88f61168e0ea43b689a081df0204000937f01a20c64b5486cf0996056a040c08100022a04537806714ee03bc0ba8a6c81df153c44c913514f5020689f806700024dfc2b88a8114e629dc5378543010218ec53d40819502389407786f914f5019e0008067010205240958a80829b16243098ee708e2169499891e4829302040338149025628da0a4c12b00ce02040a68ae102922acc0ee93470646004c0bb943714d22bc43908ae1064622448898855066e049c5528ab128fa0f1c9b28acd09222a4a0bbc08100ce07749a38aef094e0cdc3e788572a1a03a20a6c00100ce02040a48ab303ba4d1c191814d150629a40c28aed0d2a05da0c2c909068105de04080671dfe2a4a0a6ca930e4e2bbc534872b0dfe0e0c2488acd030a2bb4bca91d9270105260408067029204ac534414988be020403380a10292021c09581e9029a2bbc0bb8ae10632117c55283cf03861b3c266922b24121baa0e1c2ab078616620bbc3190142020422f808703d2000436788f5099a056e8bb853c829b0524050808108be021c09581e900ce0534118801325fa2a9425985c715da1c8c76d414d814202040f48067064603a40a68127066e1f3c3e487d10f72426c3c7842d03920bfc0fa83ab070250dca9b8af0829b50640f441498102) (q (ReplayFast.packedGroup 6 0x35401994dd09ca01a46428b2109622ff49958eda80670db40a787170002048413781090262056c0238bfd01aa00cc4a58141002a0b0c1c08c612ed2331a019c71700022ff411a81210e4a321425888911e4648dc8898595199e1c2409181e7164200cca59404786da00bc090814f04de1c5c08481310e4a000409f804682b71c5c137816301aa1c5c0008cb90c96056c09393490279056e3928001197208e410d410984de053c38b807502c600040908cb904720354325872502b6506409e810882b701d438b81270213058c000821b197101d6107801b005e573c2d785ab02b626b40d089a70a5e01d408484d312963b8ca6f861a8213083c00080cb021205841d5407586223b8c03a415ba3a6040c8a3928d0c35053e9f3812104de0d8c2b4813100020db41b1826f0a82159464a814f002a0e04630852d1641053e1b1836d04de05060008ccf192a2c84020805e827f194425b969717f904c6000816b195d04861b1800102420db465141218002081c9f38a7481eb02340b7801681a30c9452340cf8002596a055c697015502d6000836d06ce2e0a046c0b51bb24f9c04640b580025942046c207159d007600e8367002501c60b18b8e802b00542c98070810b02145e44015802a01c63848742802b51ec046805f1156305c00092a5004e01c40fa80b517922c040d382b70242005419484db035102d660b8001010a0d8c59082b702420ca426d81272c2204f2038d47b115603442e6808d00be305c000809d00e2011c1d582ff0f322cdc967867f0e720bc40d795f101f602d4000836317fa2c8411a889104f2444c14b8e2903cd02d660b8bc916022ddc19281a7002a0c3c15b8bc109b61b7c2b2850d0a1e587c90981ab17b60d0c4c2408da54a023204fc00129850236455836d00e2073438487430b26024c04686351321024e00080ba811b00041b38b8315ea2dec05a859c80e351ec0688001013a01c40d64085800203d202dcb0116ee016c2118145121e2e62038c31d0ec9017e0008c6106c62e6202dc0010125011e0ad8176804b2bd41b38b00803f081c009c06715b2011c5778013156600945768723112621cc02f8c5b003e10c443e94330cca0f1cb038ae0803f0094023805f15e2316c00f805b2626164c046840a80bf016c3b5813080b7019c56c804715de004c559802515da1c8c0678893102604fc98b4047946e0094576809f004a2bb4534804700262acc0128aed0e46017450882350cfe4d4c5294013804a2bb40098af101d217cc34580471421004e00f802515da1c8c534801315ee01a428381c3008e224438483252226016c521401395c2004c534802515da065caf94013803e29a40128aed1212070c51b805f15c2004c3828fef032603a202fc281080206b41c6845d09961fe200fc02515da29a400f845f146e0504253813100ce2b04391872911221f4c4118071046608ec2b88fad2b523d144b684df159a017c1e383bb2f723e2200fca69156605042538a3702620094050808503d2032c07d84d525be574c059801f057e3dac2308f6d1ef60b147ba4131804a2bb4023802515da4d3404fc5f301d1023ea128815262d00960e1813104620094253814f040500960988231146e070c393808f15c20094577809f156629a409f806715b2509402e8815055a358498b414f8fa6070c39387288263023c97e8ae0811f06040008a8101d21c040128601032e1c9c1918aef00260ad48cf8127094e136c28983c721cd023637f808c804b023c57080251566070c39380e905162a92047c08f15b20094559811d096203442fa802515664d4c3098697078e2bc409f872112f10096012801302e20096012809f813e2b842fa97ac813f29a40e1872701d2053c08e402583860c9408e808f15823eb401283c7253e3102047c0d1268e006c009801b15c22acc0478acd01d2034408e865d10a21f8412f8af10e421bf42f5800115020c8c31883cf200e136c18c81c304ba22540d2809f0b16129c2eb829a811f000412f8af10e42006c54086ff064603a45598ae1023a197c26d84dd1582158414d408d80022a02045c00101160234047836725f62582048c87914520d2a045c131025624a41098a0b0122273c391808d01164c7a048c92912b6084c505821113f60234048808b011e26647d087e70f72204c439820b05a22ae433542118426282c108895a842724a44ad808d0116023c4cc95050fce1fa43dc88130f1e53f498489fb139e082c52a810e8423022c04792f5268653f2098c2110262084c4cc8091011a0844098821313b6085c4e792ef107a1faca824217842204c4109808d011624a410c81c50f0e1f8410b42198262084410989db040e241c10e8a1b011a024404782190afe15f426d85930b92159438487431316155c7f94219842204c41098218843b0844098821313b602340489323043320f43f58217aa0a2662109c71727ce084c10b82070ac6239a10bc091011a4bbc41e87eb106e208c7f0950511b5084e9f3820711d504c610889ed13aa1c5c2a0856327ce06d44798131263908469bf89290422286c390808d0116256c39488af263e1e443dd8815139e071c10589b684230234045947b133254143f387e90f72204c3c789292612071c4e7812726ca256c105c3c70122022c04794fd13f657241f189c0813f02749f986cd013e) (ReplayFast.packedGroup 6 0xd9400989dd01663084021836309622f2476d935b04820f1cbd584f2816b004404680b5019e0d9c00d8b1519322fc40838c7a816b033c008808d0dee1c8400d8043016a0d9c02481119932153c97c40b5816a042e2fa97ad0151041e083804302131c842588edb03ae54ca083c54f0085040e1b38b1481fb106c00140758ad201d2078c6370c9a03a206dc417008503062148042815f07c4646407b80f65c82056c3d30085018e0b1806281171a1c37e8191117e21e477a840b10c2220c0ef8d290d7a0b940454043823a4f9c02140a98bea1854120935302864d1200bc0a928f6180400b83d3002237ac1b495291a2a112c11e8c4881530044a3d8db48123090c08b40818a920422037c4c71ff2100412f85d90dd24b8c23d40698c62030202dcdff1a325c841e5402f847a342a00ad47b009e0834000809d040100460008015013a016c01780bb002a027402d802f002201242008cf7004e1eb497c405b883216b495283a5118100be01780a9002a1004384801100d2033404887f919ee0f5c983805a80d300bc00a809d08020044384819f00d21a2202dc04900b65aacb51406989460242017c015013a011c0179657033d00be0178103062e032c35382a8805f02a43848015002201a4017841b0206041c07e8317019a032c04e8047049e10044c586a90e7e0a840ff913d0a52145c8578e37156e253a034c709015217e40ff8103062e0aa2023d345099606b2017c12d15ee019412097410a0e5d12008c00101524bf4054802f0482042c05491a9005e10043848047002a0d042fa841b043e280c33f80ab048218e4697898b0cc21c3c01380ad02d607346b880db0176184c25b86c108e211cc8338f3100221eba023c0a90bea5eb400a402f815217d40178d2f09e22064309402f802a303c05491a90bea1c2438786f3066202bc972974117424d7c1a082012b1a15c4106807d01e10056017839b07320054000816100cd00be9528015800202a4034804700120054120809d005e002438785f70c2213cc027402f8e1202a400480150482090c0348047013a0f2437983312e8202cc2008cf7005e4dbc43c8849001202bc02492f90df601bc04089a505e6164c0e5856515f5020637d86d302a22fcc0688caa80df320c1798c7c80d31004054800906aa1c242fa8d2f00de00044bf4047880202a400482310e12012467b8081000200bc43c8849008e19fc39f859300d206d42a789a505e635da034c0490a92221c97c86d70df631ec0348b10808f33dc024811125f21b4c36a86fb008e4cdcb62850317da03446404047808e324a088c6990a92011a049c9a70865020600a8709000202740918080802b02a400a8401015200241aa914900de33dc0248709000205ac0b681cd012621e43f741018e8612a43a040a981523d5c02a4081810214f2054c00100da268c00b80a905fe156407081010e2a058c44f83190eaa05e425b86c282031c3c003831906890386036953481530004036801709b2000403689a30152100460a92f881531c3c02489f1000d02464bf845c8017002c0d8405b8e2a226497c80910ae9015e00a817326a5013e103801c804b0c8c2f9898301a2137467c4015804a00541ae8121000202cc0558709049e02740d680cb01920c743678965015203f495a92d300ae0444004947b00b5009600a80010036186c3098e8125ca452437686e7101a3fd4098804f0202038408d90ef077e132c2689227036206f4a3d81bb0049040606481ac81c33fd407087fd0d920bbc3a04015802a184c373813e802b451c36786c70d3a04044208014827f186c30986ed040904863d4887e81671c2409083e307d202ac2728001071a44fcb34824f080202740d6831d0d921b3c33f81030a7a02ccb2681a30012016a091c6b30d921b3c34f82ba8243048400084e5013a06b418e94a30c361b3c8708103024504c6029964c824714f482c41218dce184a08bcd41001104262a781b4813343840f186410a2100de01b8f57021100de38489d1006e06b4065831d013207cc1bc4099806e36d46788b2b01321f9c4398117072e32541b18bc101d236d408b8381064a17cc7ef814a822f4b3c33f971501d1026619297951f420e0445582ec806f07f46dc88a910da00dc6da811719e100de01b8db903fa4bf46d3823d1a8a03a2023c32b036900de6dc8cf102ea00040138207117632545e08013013236f401b804707e612246cb4099846233c439387290fa6080c09381b529fe21cc08b8db5284a20544e880e91a8a369c12082430bea34bc2188b432c8a35e404c820102b201f44df411782a603a2084c207158103c608b975a8117022c8ac40d5abc219cc8e640618fc220cc0d3806125ed010e000816f008501a609a8621066d017e2d18292808f1c8425240399c062d646ef819b1a1500de6de81b501e233c2019c56f0e2d009e019836d004d00ce9f38363006d009e000836317fa0004013836306d600cc540402784de00041b1823500be009c09e8068804f0d8c0008b2104de03541b1805f0002009c65c82390c96188c66380390f463212013c26f000214ac01380d506c6017c27381090a260f1c023410984de042402fc72700bd04261b1800117fa08d409380699122444c0f3404787c632142588edb17f900ce1b1814f0e2e0484392826f00020424098815b06da)))) (q (q (ReplayFast.packedGroup 6 0x380c1c180650b12120c2c740518096000465c8039001a01446d38b591c06010c6ef8721093e361a032cd0b0096380c2278dfb12ee30fa028cd0b0096380c390855a80972d644fe804b1bbe1da4011404b80a2342c3938c3f00ca37fc0258879115e2244424878f2226010c0fc8ae100eb0d1c2b2848b024e003410181a728624bea028cd87187e2d6405080231a1601946ff8f571bbe01440478da7086204d496985cb0019019603280738e1201b61fe82c31a1d01966fd8d0b16b21984032800d034e5ad461f406593fa06b4064838d0e1213b42db844309324a1c4bf93d680ab017c01140519bfe361c393805100aa10c49898f010b2615040b440558e4e22bc40a9645187d01466ff87271b0e1ca43c884b5001a069c0288edb187d01461e38051014230fa028c1c5038e07ec093961526a1012e5ac8da7026a342c2e58bc500190126a70800c8083331c68a83831c2500fe2b390d080771004006402380aa007a007c31d2f25002601d8043007e002400d800f0a8202040328022801f1c3c01f803b0012013c007894b004702cc008c01b105d003e02083672a660044151400980460044b3f80090082003c97c400980760024011803f008615042a7854900ca06d41b384930691003e00888108013012401f803b00120904121809d001e008c02480111a2e010402184cf0096153c1b38843195631f465884b30a4d012e0088d172cf24be4a99972f00fe321c2b284b3211d012601180110082010c02480811a2e4be4a9986fb0095012601d803f0012090c0088041008601cc1078049004600ec01f800900860104008807300a21a9430885f7041e01f414f8e7f070246b40a3939121de474c08685930a8222dc1b381b680a3010c020803b007e00240088073041e0904121861307da12fc0158569033a0a4c298815e809315a40494023807600fc8d485f500460124004806d002217d40284073840e01fc1b38a6514e501b61208091001f003c0334049804600ec0718041002201240368367054501b602185492ba9012601d8011004617d40208207008654cc2a0854906ce29cc8e98293041210dc0398e7e80470d9c0248041007e00ec02180230a82153c040806518fa133c05c84b30fee3cc2025cc97110e321a011c023007600442fa80412a66325cab3868e8047012401d82070e1e010c011894b009629ec00884b72d7a01fa011c03b0082133ca99801117fe32c4643807f00461fdc59180a10aca3cba024c03b0bea010402183671086184c008972f0e2a22644108367078e0124649896d163d01261b38cad002233341f180488083010c326863b00820d9c65f404997f6320c0848b1e808300ec024870f009e363401f801b0a7a042c54b403f807e009c02180410c76027a01fc03b007e02ea020c0112a6605fa01fc075030500ee0368125002201b40468041010e139c01f834714620f741b3803b197601243e19530811b0104043806d0086153c2029534810f0104021808700be0202043c367008201b401f8011008632ec64680af06da2e1c0438319011a164c06b804918a5035e22780e50b1a07ac19f408d80da0db45c3803f008602349a38ca6811b0c64008806d197602341c083ab03ea246c659408d8dee5714914404180da0044021800d011a035c04080e12c120d9c58c8c8d0082316206bc06d011a00fc021820f0ad24cec06b85492ba10236008806d011a092c1b3800d1632316445781a705cd035e008806d06ce021c65d408d807e01b4008800d0e1e010c1a38565011a54d41b38cbb23aa035a046c06d09b2045404e806d002200341b38bf5163232ec62c8ca70a66069c2ca83812d6a058c8068cb5063217f419f8104810f1c3ca9983670c9a035a01fc06d008600fc1e18087011a15241b38599191902361b3806d00220232043c06d0022010c0438367011b32ec39086f725f218ec659408780da136402140858c6e010a02cc3cf0085011e3218042804b1a1c07440218966010a006c001008600349bf80211b8e011c32182070026009451e937f001a00846e38c33047a305c8734025801a4dfc0108dc71696365c02380430c860f4c097823d186500869bf800d010a00349bf801f26fe00340108d7f1866328c5a5894b1b2e04d467c8059011a1c2460b83231122444c19b823125fa03a40128dd280b30c8c0c88973222605f46e94021801a4dfc6198b4b008e1ac422f80a100b2370c25a8c17099e3b6c1e38cf918664a7c04380211ba60acc78d4059a6fe00345a580471866016461088af102a560c00980691b2e02d6586804280d3242c2cc84ab04f901669bf800d2b063d5c009400d808e0034008808d0dee1c8443c8899008655a42a49652801b00440468047001a010c37b87210c9a0d9c088400d8086040c05a8011011a011c1b38bf100b20dbc1b68a75001a2e0a02cc64d0e4200fc63d823110f212cc02e88832d621aec1568059193d011e9bf804700d2375c0368dc4819f0f544a6825280d301a402380b580da326a034c04726fe371c9bf8c33047a2d2c0428069011a540442b80e92dc2010a034cc330902374c39580f519f201a40744047a6fe02d46eb80cf26fe30cc6518047011a02149a9810b0cfe374c06f8cf8808f27740238084819f4dfc00d8dc319462d2c6bf80cf1b2e305c24f8042819f006c6e18c331afe) (q (ReplayFast.packedGroup 6 0x1bfc15688bf0cfe280c01c80ad047a073c306400b826a02e2004c08300660354082872100be002c18c88930f720bfc0718159037e002402a90c682b3020c39087290fd62254093c001027900260aa94fb05a60ab4004823d140600e206ac0831eae05c2005c08302e23d5c04180e3020a002c0bf8001027a02c60128f948017020c0b88e7f001600048a8400b810605c40aa801b007208f473f805f02b2049c06a819f01620fac0bc82fb1e1a07ac00540338106060c019802702ef06740a140b7816e0462057c0af01263b6c0a14043810a010c0bb417581d2027c01c4017a6fe00a40b980d30bea006c047802d015e064c0cb801706ca25e40348a3d003900b607782f701f602040168f9a802f02bc0c98197002d05ae02c8eda82cb3fec0744157811a164ca81854103661434b5f80fa808718fc021414b8a86010a006c58b001903ee2c7800c81f3164400640ef889e0032075c5a30019034e276800c80e30004038406b85f20e8202ac0dd00d500ae015805481a300a49ad406b81a601aa063c319048902ce25b80428157076c006407d817a03a2039ca03002501b608783c71a8e010a02bc031066d00fe08281250706038a014c00128f600a403980128053010c02b80e1007e0274036802901ea03a42f9807d078e28c4027407d816600e407486310632181c42d87d306ca00741a38127040608c4150807d0359015e018803f016600e4074823d00ae010cb70885b0fa6167c19b4057807e02cc011403f809e00fc04e80e9008602ac02b803881571c2411e86312dc221443f0886d0156038c07780d681570c940b2403f807e0274074811f015600e402184a102aa2cca055c057009d00c6192832301c900a6014909500da031c136822913ce004c055803901d200fc01880d1001a0c6436784ab008605e431881a281a301b4063826d0452089c6a74031806201b2014c06d005200c6063826d0452089cb37402980da031c13680ab0d4e1c247fa80290062031c877818d01d6130c1cd80d081d71b3c14e8d3e81a3132c4cf40abac362622036c06d2a8209ac967406d81d203440558697048e018c03686e70cea4ddc319903f2046189c82240d1802603a42f98709004e02ec068809280df1cfc3a1867f0f3901362db800c807f100412f803f098e3fe43848ee903ca01340f680f901f657840ab91cc807f50dc01f806f0296006c01c825f0026052411e814102d64ee2037c40108be1c24774806f0d2e0c2407585570bf501be01f8401001a004c21c803f0026006c01c924d008601bc074867f0c620fd2037c01300861804200924d286e003433f80e90c6201bc0ba8671035308f40a4406fa49a1a7c384838d098e0794037404b88be10c421c800d1202012a0d1d04f10b2205441396df02965b9c0a240ef87a604ba02ac03101dd00260048054834300247f84039801200e2012c0090049016e004805a805f00240174037801200da0cfc0090c9d067600481d481ff002407f419b8012079a09ec009027902de00480b681d30024074419780125dba0c9c00916d900d6004803480ef002403b4155801205520c0c0092e5505fe004953a82fb00241b8417980121fd20bac00918b905ce004875a82e30024253416f80120962053c009014d05b6004976482d70024b8d41638012270a0b0c0091255057e004895882b700244f44159801227420a7c0091429052e0048d78829300246144147801236420a2c0091b05050e0048b008283002459f413f80122d52098c00916c504b60048b0a824b002464a412380122f4a090c00917d1047e0048c2e823b0024625411b801230ea08cc0091899045e004895c822b00246f74111801232ba086c0091c29042e0048d928213002468e4107801237ca082c0091b79040e0048cea81eb002460440f180123462072c00918c1038e0048cf081c300245fe40df8012332a06bc009165102ee0048b98817300245b240af80122ed2049c00916ed023e0048b8e80eb0024590406980122f0202fc009168501060048db8802f01944bc4013801200046638017004634546248039047a01045b080131c262c6c028c05f001901060048b61064a004c70996c11bd61ca445487d300020cdc66383690336014200bc009009e34540098e13002e05d400088bb198e2aa41f94017801201a41b48d15064a004c7098deb0002331c02080170dfe05149ad9353046219fc08c40698012013c034801b1bd6010c4a5800916c2312468a80132d82363c05084b10e523b6c3c88565078e0edc5ba85d1001901a6004804f16c2345462480132d8238444a58d8f014201a46f5808f08620d1c4808092802f00240098e131c22010c0e080e88027002468a800916c21c9c1038013002e3124a1288910f1e444c03a4017801236d400f80171c221c243938deb008654a407882f2802f002400082070026005c5068056803f00247ab801e802f005c7ab8022802f002468a80090e4e31245b08039002e5094448878f222601d4011409f8c62010a049c0091bd600347098b610336047a048c3df02910236273800c810f0764006400980020022040c589001901fe2f4860880cb0f34021405582aa2cac09a8baf06d1012e5169364807300e40068b591a16012c7018b1b03c100e602a803880a30b7400640398096000465c8039001a13b40288d0b0096) (ReplayFast.packedGroup 6 0xb4a7f8873002a004c03680150026000c0168043000a1714014872b0292047c0538046802b010c3938003000a224488980150e12306401b811f022e055410382010b96080c00e8001004e032c06480d30462024c6a18078806f010c3938003000a22448898325006e04d4101823d005600e2016c01500860c940028029028e05fc08e80410142012c0098055005a00e2025c029002a0474002804100860c9438482b30002037c07487270e0217cc0378593009a069c0384015809600540a0404b805204c200ac043000a1c9c00188a90fc2017c0968161004e050c0258013002a0804440838112e2069402d80488097010ca7f887300e5011e39388a90fc2224441188931026016c0a580652dd605a499a896d10fa11bc9fb81d301ce164c09b8431086a168426d883f01f21d8c0d28fa10145001e02380a4800700a40018115254a0e040a3803b0086002408e813105b24c042c14003840e00747ab80430002001c02e8013028a046cb9e81110566021c03f813f0142000c16887b70f6a444c3f0886d04064bdc33481a1034a012a001c0a100260acc1188335011a0bfcbce877b059e3c5c00187b5067a21b476c86690cce161408985e90c2e012c771408d875607d407481c910ea054a043c05d0026010c1c097950fce21cc036407f8d0203a2039c04300db054c074400780720174009804300520004074800729a2044404b811a80bb007c021813f02361c9c014805d007205140be816a80bb001402e406b810a3bd202ec11b028a04fc05081a100a901664ba803880ab1c242fa87f701f900ce02e80332c89010e103801d00863d5c0a84043807603d4081802901e2010c02a867f00b2035c45788152c8a337412a8439055a01cc017405980aa19fc01480f100761f1442a8103008622bc40a80f50d6a035cb2284310872004c02e8039005e01fc33a40558086040c01480f111261d544578815007603d407680d72c8a10e4009805d29a200e2029c103115e205406b96450862065442680590072017405a80e3011a055c04040438e4a00ea01ac7290fa600040b8402d847a0f5419b95bd0fa2209c067402b9122444c19b823100d9008e3928723009a021c0094021810e03bc2c983048017002c08240118526013a002c005227e05d489f8181000a00840148011046200e40b98128804344fc0108005002208c401c818101d217acacf859f02b1008689f80050022139438480990aca008a008c011095644fc0158021030100ae485804e804344fc01080110956010c0be4021802212ac029805480230044015913f0042001401c8001030215945188347078e11d4238802d0b2e132c04e9633002617f4919867504ae030c0f7833e805b44fc00280072806232489f8565006a28c41e38347000a00e400084e52c66004c2fe867b045659bc0164011804200442678055a27e0014014803900aa0f1c02c810b0292008c0c7826680ab00a401c817302c90046000821501d61c940028599078e44fc00840218042014e002913f0086008a016c0392c66004c0b9802d0e5221e487387eb117603fc01e97bf01720b640844043868e001451883c709ca44fc01c963300264fec2fe802d0ec203a201ec039047a02da010d041227e001401c81a9227e001401c8059227e388c002801182ca00e2002d13f000a15940274005800a4d22007c029001e031cbab4005a27e013c272913f007a014c4a5813914620f8400880210c22574c1ae91e32cde01ac94680cb019a001435680e902de010c02a8f3480d700f451884e5227e014c4a5813907c2004401095d30aca03a402180551c6a3ccc06080db1e624acc7954021848225243f880d92ba6045c04a80c52352058c0b0814f09a603ec00980a1004210e47964011929600040148011227e252c00d802914620f1c0b980ae807b44fc01e8207003a159428e8614807b044c00084e508da00f41f18a4b021e5e2c92e92a322a603747b8847c807b044c4c2846d000200f40c384e5027606042b2815d07b61614068817900d6242cbe0886b108a14c489e807882f344fc392804902e501ae89f8181146205f41e38001007a0f6c0ae8189030e13940358531227a0aa41d18869020205e2035d13f146215940be83c70002139403581790e12166c29a4179a35a0eac17f817880d7000427290ef10d2062c15483ab0e1201aa0c0d13f009d04ee0c0813b03050606000803d0226203430a40af804e065c0574179915e4dcc40a8147023a3964098408f81c208d40474171866e009c191808e82bf00e403d95c301bd056639086dd023207dc086414d9f42004a05ec0e9017a004a012c0250309017644992fd102608c4b228d6300b904ae06b813501c5016e032805a824f1c940a58236817b05bc05e409f813e567a06ac8bf0219022e0a580370941020e26e8037023d01c626e91192d65016e0a5964680ab009c0c94007800e06e407480390012060402a4007800e00e4074805b010608f403881190e42057c137808b0071020e03385eb00124e3412e885b0fa63d5c004810910c6066a02dc00900b501c67ab806680ab4e3442d87d3004e018c19b832300e100ce21c801280130534095808302e23d5c004800b026a035c390808302aa1ca43f580330026011409340338106055439087290fd621e445d889310ae000409e83831cb6))) (q (ReplayFast.packedGroup 5 0x2e00481a0800f013c003802d0e4e22bc3c788a90fc220cc0278167000606d40ad813f09ba44cc3d381a705b22bfc2bf81d105c24c7c246817a800f1c9c38488a90fc20052001c04f0e4e003439487d3064a1ac40018007020a002c08c8337047a00e4015816d0179001e001872710f222ec0038001001d001e000800d000e004e0588074800f1c9c006889310e6000400380130d063e5403680e0800f00341928727026a00ac00340038e121c9c45487e1002a005c2c9870900061c9c00688a90fc220cc44988570b8a1ac4041857b0af20adc218812d004e050c00c838106ee04043a0867f003600e400e807d002500766b883ab11021a4c344401b92ea03a200cc32524f23bfc156801324fe016407440178e121c9c006873f0cfe03a4059806a8023003435880e902de01dc04285e4801f00340828025024900360078039001a0044118802902e603a42f5809e801f003400b93530cfe0044121961b003608c401480a9002603a44da800f0be60064018801d066e0554005812b01e604f200ec1730f99005e0068011046200a40b987cd007500460138011001a081c00e80d1007200a40b98035015a005c2a080370012083c2f0955901d500de0a58039015a003401484a12ae6100c11e8175025d00d6006802902e600e408f80e902ea077200bc00d01a200e4056802902e64cd40aa823d09f10046006802900d2048404987210176004400d8123028605dc39485cb006a1fac0008017011e01140094011801a00a4090872100c605dc01a400d806e03c402081310022045439388a91066111c43c88bb0e521fac00080df01a60fcc0068894806f03c4192810d0e1204c400881150082047401b80130566011c0d382651f41011e026804901a601bc3a184410bd2566a01bc10d02fe04c40788011022a00dc02085cb0155004601b801101e2047400480410262081c00e820f00a2069c02187870f92207c98482031e8a5a4c04d82310a820f1c23e8091021e21ac0cc40438fc213740d380610299004602080f1064a00e4098801101d602b4021807b0a821112008c04101e2137402385930021011e09881a7001215ec41b80012226057a01bc041028e000c08687210e521f4c03280f1008e00e403d84f90406002401b40478006011c078800101be043437f87210e521fac1c18e5b09ea0352023c0130006043439087290fd60474001810d0002037c02280f0800f00e40a580ad000d00360d285930019010e069800d0826020201dc001004e05dc0b840238046000a01bc11502960102016c029007615a492687250ed24aec33f8089283a053a00ac04d009203dc3a140038086) (q (ReplayFast.packedGroup 3 0x6889800100ad001e001800702a2003406b802f001204240b995011026002c081803300a5002e00180e3000e0544095800d001204240b98879117600bc059814b024e02fc01080108013000c0038151001a038c0958709011602cc09980e90b26021439f867f00463bd2003c01f0002000c07a80030212000c07181911046444c004800300ce014401880e509ba5a4c19b83b1078e08c4519802e80070034001800b000e000400780130171003e027800f0e4e1ca43e983250006002c0008007002a00fc05b88a9066e00f40218050802b003c39388a90fc2013c16c8050801f000c0058001000e003408380b10221) (ReplayFast.packedGroup 1 0x137f000a000400180f48003001c0048023000604ac00088908013000c09581090322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39889 : (runProg 6 (evenMask 217) (s39889,get4 s39889 0) p39889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h94 h96 h100 h107 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7375 u116 116),(R u1 Z3 1)⟩,⟨(R Z782 u32 32),(R Z4700 u115 115),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1791 u43 43),(R (R (R Z5223 u86 86) u93 93) u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2560,Z5861,Z2560,Z2560⟩⟩,⟨⟨(R Z189 u100 100),Z3826,(R Z7815 u116 116),(R Z189 u100 100)⟩,⟨(R u28 Z979 28),Z4811,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1977,Z5460,Z1977,Z1977⟩,⟨Z2826,Z6820,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),Z4040,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1186,(R Z4919 u78 78),Z1186,Z1186⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5569 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6938,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,Z4358,Z564,Z564⟩,⟨Z1553,Z5092,Z1553,Z1553⟩,⟨Z2321,(R Z5733 u115 115),Z2321,Z2321⟩,⟨Z3443,Z7146,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3708,Z7494,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z4734 u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,(R Z5258 u86 86),Z1832,Z1832⟩,⟨Z2620,Z6675,Z2620,Z2620⟩⟩,⟨⟨Z267,Z3863,Z267,Z267⟩,⟨(R Z1017 u92 92),(R Z4845 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2018 71),Z5485,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2865,(R Z6861 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4104 u78 78) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z4964 u78 78),Z1235,Z1235⟩,⟨(R u107 Z2223 107),(R Z5655 u100 100),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6981,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4475 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1605 u93 93),(R Z5131 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2427 u43 43),Z5772,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3491,Z7181,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R Z7559 u116 116),(R u1 Z44 1)⟩,⟨Z894,(R Z4756 u100 100),Z894,Z894⟩,⟨Z1895,(R Z5302 u86 86),Z1895,Z1895⟩,⟨Z2677,Z6741,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4866,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2058,(R Z5501 u115 115),Z2058,Z2058⟩,⟨(R Z2903 u64 64),Z6889,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4181,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1352,(R Z5015 u78 78),Z1352,Z1352⟩,⟨Z2242,(R Z5681 u100 100),Z2242,Z2242⟩,⟨(R (R Z3259 u125 125) u128 128),Z7054,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z663,Z4547,Z663,Z663⟩,⟨(R u65 Z1701 65),Z5155,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2446 107),Z5819,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3547,Z7258,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,Z7662,(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,(R Z4776 u86 86),Z945,Z945⟩,⟨Z1925,(R Z5429 u93 93),Z1925,Z1925⟩,⟨Z2719,Z6775,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),(R Z4003 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z4892,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),(R (R Z5530 u93 93) u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),Z6913,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4315 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1393,(R Z5052 u78 78),Z1393,Z1393⟩,⟨(R u107 Z2269 107),(R (R Z5698 u100 100) u115 115),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3359,Z7078,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z733 71),(R Z4654 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,(R Z5185 u115 115),Z1746,Z1746⟩,⟨(R (R Z2503 u110 110) u128 128),Z5842,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3589,Z7308,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R Z7386 u116 116),(R u1 Z7 1)⟩,⟨Z791,Z4712,Z791,Z791⟩,⟨Z1820,(R (R Z5233 u86 86) u93 93),Z1820,Z1820⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5865 u115 115),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z194,Z3830,(R Z7828 u116 116),Z194⟩,⟨Z983,(R Z4816 u93 93),Z983,Z983⟩,⟨(R u7 Z1987 7),Z5465,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2833,Z6826,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z370 71),Z4044,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1204 u32 32),(R (R Z4931 u78 78) u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2171,(R Z5574 u93 93),Z2171,Z2171⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6942,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z574,Z4366,Z574,Z574⟩,⟨(R Z1574 u32 32),(R Z5097 u115 115),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5742,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3452,Z7154,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,Z7507,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4740 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R Z5266 u86 86),Z1836,Z1836⟩,⟨Z2634,Z6715,Z2634,Z2634⟩⟩,⟨⟨Z271,Z3873,Z271,Z271⟩,⟨(R (R Z1021 u92 92) u116 116),Z4849,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2023 71),(R Z5489 u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2874 u115 115),Z6869,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4115 u78 78),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 Z1253 57),(R (R Z4977 u78 78) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2228 107),(R Z5659 u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7011,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z615,(R Z4487 u100 100),Z615,Z615⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5135 u100 100),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2431,Z5778,Z2431,Z2431⟩,⟨Z3503,Z7187,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7581,(R u65 Z64 65)⟩,⟨(R Z913 u86 86),Z4761,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1900,(R Z5308 u86 86),Z1900,Z1900⟩,⟨Z2681,Z6749,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),(R Z3974 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R Z4878 u115 115),Z1082,Z1082⟩,⟨Z2071,Z5505,Z2071,Z2071⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6894,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z493,(R Z4196 u86 86),Z493,Z493⟩,⟨Z1378,(R Z5032 u78 78),Z1378,Z1378⟩,⟨Z2256,(R Z5685 u100 100),Z2256,Z2256⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4568,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1718,Z5170,Z1718,Z1718⟩,⟨Z2461,Z5827,Z2461,Z2461⟩,⟨Z3563,Z7279,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z7681,Z141⟩,⟨(R Z967 u115 115),(R Z4782 u86 86),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5446 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2743 u54 54),Z6793,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4012,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z4896 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5538 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,(R Z4324 u100 100),Z547,Z547⟩,⟨(R u28 Z1403 28),(R (R Z5059 u86 86) u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u107 Z2275 107),(R Z5702 u100 100),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3384,Z7086,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),Z4665,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z5192,Z1758,Z1758⟩,⟨Z2507,Z5847,Z2507,Z2507⟩,⟨Z3595,(R Z7318 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R Z7397 u116 116),(R u1 Z15 1)⟩,⟨(R u96 Z804 96),Z4722,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1824,(R (R Z5250 u86 86) u100 100),Z1824,Z1824⟩,⟨Z2596,Z5869,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,(R Z7848 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z987 28),(R Z4823 u93 93),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),Z5469,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,Z6833,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z398 1),(R Z4064 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1213 96),(R Z4955 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2186 u122 122),(R (R Z5579 u93 93) u115 115),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u28 Z3081 28),Z6954,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z581,(R (R Z4403 u93 93) u115 115),Z581,Z581⟩,⟨Z1579,Z5101,Z1579,Z1579⟩,⟨(R Z2347 u125 125),Z5750,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3458,(R Z7168 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,Z7515,(R u65 Z33 65)⟩,⟨Z864,(R Z4745 u78 78),Z864,Z864⟩,⟨Z1871,(R Z5276 u86 86),Z1871,Z1871⟩,⟨Z2669,Z6725,Z2669,Z2669⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3877,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1028,Z4856,Z1028,Z1028⟩,⟨Z2041,Z5493,Z2041,Z2041⟩,⟨Z2878,(R Z6879 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u26 Z456 26),Z4130,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z4995 u78 78) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2234 107),(R Z5665 u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3233 u64 64),(R Z7029 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4496 u100 100) u115 115),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1666 1),Z5142,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2435,(R Z5782 u115 115),Z2435,Z2435⟩,⟨Z3519,Z7232,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R Z7610 u116 116),(R u65 Z68 65)⟩,⟨Z917,Z4765,Z917,Z917⟩,⟨Z1911,(R Z5420 u93 93),Z1911,Z1911⟩,⟨Z2685,Z6760,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z325 71),(R Z3984 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4883,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),(R (R Z5521 u93 93) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2938 57),Z6898,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4228 u86 86),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1385,(R Z5038 u78 78),Z1385,Z1385⟩,⟨Z2260,(R Z5690 u100 100),Z2260,Z2260⟩,⟨Z3326,Z7067,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),Z4584,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1725,Z5175,Z1725,Z1725⟩,⟨(R (R Z2477 u46 46) u64 64),Z5832,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3569,Z7293,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z164,Z3805,(R Z7774 u116 116),Z164⟩,⟨Z971,Z4802,Z971,Z971⟩,⟨Z1951,(R Z5450 u100 100),Z1951,Z1951⟩,⟨Z2761,Z6800,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),Z4022,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z4903,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5549 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,Z4338,Z553,Z553⟩,⟨(R u28 Z1414 28),(R Z5066 u86 86),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2294 u100 100),(R Z5706 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3390,Z7098,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),Z4670,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u100 100),(R Z5214 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2516 57),Z5851,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,Z7336,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7479,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4730,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R (R Z5254 u86 86) u100 100),Z1828,Z1828⟩,⟨(R (R Z2611 u118 118) u122 122),Z6083,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z997,(R Z4841 u100 100),Z997,Z997⟩,⟨(R u71 Z2010 71),Z5481,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,Z6856,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z422 65),(R Z4093 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1226 96),(R Z4960 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2217 107),(R Z5584 u93 93),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6976,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4415 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1588 96),(R Z5113 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2411,Z5768,Z2411,Z2411⟩,⟨Z3472,Z7174,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7521,(R u1 Z38 1)⟩,⟨(R u26 Z879 26),(R Z4750 u78 78),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1879,(R Z5295 u86 86),Z1879,Z1879⟩,⟨Z2673,Z6732,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z4862,Z1046,Z1046⟩,⟨Z2049,Z5497,Z2049,Z2049⟩,⟨Z2897,Z6885,Z2897,Z2897⟩⟩,⟨⟨Z470,Z4168,Z470,Z470⟩,⟨Z1341,(R (R Z4999 u78 78) u100 100),Z1341,Z1341⟩,⟨(R u107 Z2238 107),(R Z5669 u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3254,Z7040,Z3254,Z3254⟩⟩,⟨⟨(R Z651 u93 93),(R Z4508 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z5150,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2440 107),Z5786,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3531,Z7237,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,Z7639,(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R (R Z4770 u86 86) u93 93),Z940,Z940⟩,⟨Z1921,(R Z5425 u93 93),Z1921,Z1921⟩,⟨Z2689,Z6767,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z329 71),Z3992,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z4887,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),(R (R Z5526 u93 93) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2942 57),Z6905,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4245 u86 86),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1389 u92 92),(R Z5045 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2265 u43 43),(R Z5694 u100 100),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3351,Z7074,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R Z4632 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z5180,Z1734,Z1734⟩,⟨Z2487,Z5837,Z2487,Z2487⟩,⟨Z3582,Z7300,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z179,Z3818,(R Z7806 u116 116),Z179⟩,⟨(R u28 Z975 28),Z4807,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1973 u118 118),Z5454,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6807,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4030 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R Z4909 u78 78) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R Z5564 u93 93),Z2145,Z2145⟩,⟨(R u57 Z3020 57),(R Z6930 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4348,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1464,(R Z5072 u86 86),Z1464,Z1464⟩,⟨(R Z2316 u46 46),Z5715,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,Z7120,Z3427,Z3427⟩⟩,⟨⟨Z769,Z4685,Z769,Z769⟩,⟨(R Z1787 u43 43),(R Z5218 u86 86),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),(R Z5856 u115 115),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7363,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7379,(R u1 Z4 1)⟩,⟨(R Z783 u32 32),(R Z4702 u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u107 Z1802 107),(R (R Z5224 u86 86) u93 93),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2570,Z5862,Z2570,Z2570⟩⟩,⟨⟨(R Z190 u100 100),Z3827,(R Z7817 u116 116),(R Z190 u100 100)⟩,⟨Z980,Z4812,Z980,Z980⟩,⟨(R u7 Z1981 7),Z5461,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,Z6822,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1194,(R (R (R Z4925 u78 78) u86 86) u100 100),Z1194,Z1194⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5570 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z6939,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4360,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1566,Z5094,Z1566,Z1566⟩,⟨Z2332,Z5736,Z2332,Z2332⟩,⟨Z3446,Z7147,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7499 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4736 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R Z5261 u86 86),Z1833,Z1833⟩,⟨Z2623,(R Z6683 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z268,Z3864,Z268,Z268⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z4846 u100 100),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z5486,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2866,Z6864,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z431 65),(R Z4108 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4965 u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2224 107),(R Z5656 u100 100),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6988,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4476 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5132 u100 100),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u107 Z2428 107),Z5773,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3498,Z7182,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3755,(R Z7562 u116 116),(R u1 Z45 1)⟩,⟨Z906,Z4757,Z906,Z906⟩,⟨Z1897,(R (R Z5304 u86 86) u115 115),Z1897,Z1897⟩,⟨Z2678,Z6743,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z317 7),Z3914,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4867,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2059,(R Z5502 u115 115),Z2059,Z2059⟩,⟨(R (R Z2904 u54 54) u64 64),Z6890,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4182,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1358,(R Z5019 u78 78),Z1358,Z1358⟩,⟨Z2253,(R (R Z5682 u100 100) u115 115),Z2253,Z2253⟩,⟨(R (R Z3260 u125 125) u128 128),Z7056,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4548,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5156,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2451,Z5821,Z2451,Z2451⟩,⟨Z3548,Z7266,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R Z7665 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,(R Z4777 u86 86),Z948,Z948⟩,⟨Z1928,(R Z5430 u93 93),Z1928,Z1928⟩,⟨Z2735,Z6776,Z2735,Z2735⟩⟩,⟨⟨Z334,(R Z4004 u100 100),Z334,Z334⟩,⟨(R u7 Z1145 7),Z4893,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R (R Z5531 u93 93) u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),(R Z6915 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4316 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5054 u78 78),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u107 Z2271 107),(R (R Z5699 u100 100) u115 115),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3373,Z7081,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),(R Z4656 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R Z5186 u115 115),Z1755,Z1755⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5844 u115 115),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3591,Z7309,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7390 u116 116),(R u1 Z12 1)⟩,⟨(R u96 Z794 96),Z4715,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1821,(R (R Z5234 u86 86) u93 93),Z1821,Z1821⟩,⟨(R Z2584 u58 58),(R Z5866 u115 115),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3831,(R Z7832 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z984 28),(R Z4818 u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,(R Z6827 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z386,Z4046,Z386,Z386⟩,⟨Z1205,(R (R Z4935 u78 78) u86 86),Z1205,Z1205⟩,⟨Z2177,(R Z5575 u93 93),Z2177,Z2177⟩,⟨(R u121 Z3057 121),(R Z6944 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z576,(R (R Z4376 u93 93) u100 100),Z576,Z576⟩,⟨(R Z1576 u32 32),Z5098,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5745 u115 115),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3454,Z7158,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,Z7508,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4741 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,(R Z5267 u86 86),Z1837,Z1837⟩,⟨Z2635,Z6716,Z2635,Z2635⟩⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,⟨(R (R Z1022 u92 92) u116 116),Z4852,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2030,Z5490,Z2030,Z2030⟩,⟨Z2875,Z6870,Z2875,Z2875⟩⟩,⟨⟨Z447,(R Z4116 u78 78),Z447,Z447⟩,⟨(R u57 Z1254 57),(R (R Z4991 u78 78) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2230 107),(R Z5660 u100 100),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,(R Z7020 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z620,(R Z4488 u100 100),Z620,Z620⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5136 u100 100),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u107 Z2432 107),(R Z5779 u115 115),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,Z7197,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,Z7584,(R u65 Z65 65)⟩,⟨(R Z914 u90 90),Z4762,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1902,(R Z5310 u86 86),Z1902,Z1902⟩,⟨Z2682,Z6752,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z321 71),(R Z3976 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,Z4880,Z1088,Z1088⟩,⟨Z2072,Z5506,Z2072,Z2072⟩,⟨(R (R Z2927 u116 116) u118 118),Z6895,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z499,(R (R Z4205 u86 86) u100 100),Z499,Z499⟩,⟨Z1379,(R Z5034 u78 78),Z1379,Z1379⟩,⟨Z2257,(R Z5687 u100 100),Z2257,Z2257⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4572 u115 115),Z705,Z705⟩,⟨Z1720,Z5171,Z1720,Z1720⟩,⟨Z2463,(R Z5829 u115 115),Z2463,Z2463⟩,⟨Z3564,(R Z7281 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z161,Z3800,(R Z7687 u116 116),Z161⟩,⟨(R Z968 u115 115),(R Z4783 u86 86),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5447 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2744 u54 54),Z6794,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4019,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z4897 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5540 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6921,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4328,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R (R Z5061 u86 86) u100 100),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R u107 Z2278 107),(R Z5703 u100 100),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3385,Z7087,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),Z4666,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u100 100),(R (R Z5210 u86 86) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2509 57),Z5848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R Z7409 u116 116),(R u1 Z16 1)⟩,⟨(R Z806 u78 78),Z4723,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1825,(R (R Z5251 u86 86) u100 100),Z1825,Z1825⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5871,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z988 28),(R Z4824 u93 93),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1996 7),Z5470,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,(R Z6837 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4076 u78 78) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1215,(R Z4956 u78 78),Z1215,Z1215⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5580 u93 93) u115 115),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u28 Z3091 28),Z6955,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z583,(R Z4408 u93 93),Z583,Z583⟩,⟨(R u96 Z1584 96),(R Z5109 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2401,Z5752,Z2401,Z2401⟩,⟨Z3469,Z7169,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7516,(R u65 Z34 65)⟩,⟨(R u26 Z869 26),(R Z4747 u78 78),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1873,(R Z5290 u86 86),Z1873,Z1873⟩,⟨Z2670,Z6726,Z2670,Z2670⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3878,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1032,Z4857,Z1032,Z1032⟩,⟨Z2042,(R Z5494 u115 115),Z2042,Z2042⟩,⟨Z2884,Z6880,Z2884,Z2884⟩⟩,⟨⟨Z458,Z4132,Z458,Z458⟩,⟨(R u28 (R u26 Z1290 26) 28),(R (R Z4996 u78 78) u100 100),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R u107 Z2235 107),(R Z5666 u100 100),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3234 u64 64),(R Z7032 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4500 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5143 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2437,Z5783,Z2437,Z2437⟩,⟨Z3521,Z7233,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R Z7628 u116 116),(R u65 Z69 65)⟩,⟨Z924,Z4766,Z924,Z924⟩,⟨Z1914,(R Z5421 u93 93),Z1914,Z1914⟩,⟨Z2686,(R Z6762 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z326 71),Z3989,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4884 u115 115),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),(R (R Z5522 u93 93) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2939 57),(R Z6899 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4232 u86 86),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,(R Z5039 u78 78),Z1386,Z1386⟩,⟨Z2261,(R Z5691 u100 100),Z2261,Z2261⟩,⟨Z3327,Z7068,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z714 7),Z4622,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z5176,Z1726,Z1726⟩,⟨(R (R Z2478 u46 46) u64 64),Z5833,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3570,Z7295,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z165,Z3806,Z7798,Z165⟩,⟨(R u28 Z972 28),Z4803,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,(R Z5451 u100 100),Z1957,Z1957⟩,⟨Z2764,(R Z6804 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),Z4023,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R Z4904 u78 78) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5550 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6926,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z554 28),Z4340,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5068 u86 86) u115 115),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2295,(R Z5707 u100 100),Z2295,Z2295⟩,⟨Z3422,Z7110,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R Z4676 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R Z5215 u86 86),Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z5852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7339,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,Z7489,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4731,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R (R Z5255 u86 86) u100 100),Z1829,Z1829⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6115,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z999,(R Z4842 u100 100),Z999,Z999⟩,⟨(R u71 Z2012 71),Z5482,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,Z6857,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z424 65),(R Z4094 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1227,(R (R Z4961 u78 78) u115 115),Z1227,Z1227⟩,⟨(R u107 Z2219 107),(R Z5585 u93 93),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6977,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z594,(R Z4416 u93 93),Z594,Z594⟩,⟨(R u96 Z1589 96),(R Z5127 u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2415,(R Z5769 u115 115),Z2415,Z2415⟩,⟨Z3473,Z7175,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7541,(R u1 Z39 1)⟩,⟨(R u26 Z881 26),(R Z4751 u86 86),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1888,(R Z5296 u86 86),Z1888,Z1888⟩,⟨Z2674,Z6733,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z309 7),Z3882,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z4863 u115 115),Z1049,Z1049⟩,⟨Z2052,Z5498,Z2052,Z2052⟩,⟨(R (R Z2899 u54 54) u64 64),Z6886,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z481,(R Z4172 u115 115),Z481,Z481⟩,⟨(R u28 Z1346 28),(R (R Z5000 u78 78) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 Z2239 107),(R Z5670 u100 100),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3255,Z7048,Z3255,Z3255⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨(R u65 Z1695 65),Z5151,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z5787,Z2441,Z2441⟩,⟨Z3534,Z7241,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R Z7641 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,(R (R Z4772 u86 86) u100 100),Z941,Z941⟩,⟨Z1922,(R (R Z5426 u93 93) u115 115),Z1922,Z1922⟩,⟨Z2690,Z6768,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z330 71),(R Z3995 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z4888,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R (R Z5527 u93 93) u100 100) u115 115),Z2083,Z2083⟩,⟨(R u57 Z2943 57),Z6909,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z525,(R Z4247 u86 86),Z525,Z525⟩,⟨(R Z1390 u92 92),(R Z5046 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2266 u43 43),(R Z5695 u100 100),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),Z4643,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z5181,Z1735,Z1735⟩,⟨Z2489,(R Z5838 u115 115),Z2489,Z2489⟩,⟨Z3583,Z7301,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z181,Z3823,Z7808,Z181⟩,⟨Z976,(R Z4808 u115 115),Z976,Z976⟩,⟨(R (R Z1974 u110 110) u118 118),Z5456,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6814,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4032 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z4914 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z5565 u93 93),Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z6932,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4350 u115 115),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1469 u30 30),(R Z5088 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),Z5716,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,Z7123,Z3428,Z3428⟩⟩,⟨⟨Z771,Z4687,Z771,Z771⟩,⟨Z1788,(R Z5219 u86 86),Z1788,Z1788⟩,⟨(R u121 Z2550 121),Z5858,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3633,Z7366,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7380,(R u1 Z5 1)⟩,⟨(R Z784 u32 32),(R Z4704 u115 115),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5227 u86 86) u93 93),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2576,(R Z5863 u115 115),Z2576,Z2576⟩⟩,⟨⟨(R Z191 u100 100),Z3828,Z7823,(R Z191 u100 100)⟩,⟨(R u28 Z981 28),(R (R Z4814 u93 93) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),Z5462,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2829,Z6823,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R (R Z4927 u78 78) u86 86),Z1195,Z1195⟩,⟨Z2164,(R Z5571 u93 93),Z2164,Z2164⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6940,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4362,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1568,Z5095,Z1568,Z1568⟩,⟨Z2334,(R Z5738 u115 115),Z2334,Z2334⟩,⟨Z3447,Z7148,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,Z7505,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4737 u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R (R Z5263 u86 86) u115 115),Z1834,Z1834⟩,⟨Z2630,(R Z6695 u116 116),Z2630,Z2630⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨(R Z1019 u116 116),(R Z4847 u100 100),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2021 71),Z5487,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2872 u115 115),Z6865,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z436,(R Z4112 u78 78),Z436,Z436⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2225 107),(R Z5657 u100 100),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6990 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,(R Z4484 u100 100),Z599,Z599⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5133 u100 100) u115 115),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2429,Z5776,Z2429,Z2429⟩,⟨Z3500,Z7184,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7566 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4758,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1898,(R (R Z5305 u86 86) u115 115),Z1898,Z1898⟩,⟨Z2679,Z6744,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z318 71),(R Z3927 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z4876,Z1077,Z1077⟩,⟨Z2064,Z5503,Z2064,Z2064⟩,⟨Z2914,Z6892,Z2914,Z2914⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4183,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1359,(R Z5020 u78 78),Z1359,Z1359⟩,⟨Z2254,(R Z5683 u100 100),Z2254,Z2254⟩,⟨(R (R Z3261 u125 125) u128 128),Z7059,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4562,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5165,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z5825,Z2454,Z2454⟩,⟨Z3550,Z7267,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3793,Z7672,(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,(R Z4778 u86 86),Z964,Z964⟩,⟨Z1931,(R Z5443 u100 100),Z1931,Z1931⟩,⟨(R Z2740 u54 54),(R Z6777 u116 116),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z335 7),Z4008,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z4894 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5535 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6918,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z540,(R Z4321 u100 100),Z540,Z540⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5056 u78 78),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u107 Z2272 107),(R (R Z5700 u100 100) u115 115),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3375,Z7083,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),Z4660,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,Z5188,Z1756,Z1756⟩,⟨(R Z2505 u128 128),(R Z5845 u115 115),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3593,Z7313,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,Z7392,(R u1 Z13 1)⟩,⟨(R u96 Z801 96),Z4716,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1822,(R (R Z5247 u86 86) u100 100),Z1822,Z1822⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5867 u115 115),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,Z7833,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z985 28),(R Z4819 u93 93),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1992 7),Z5467,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,Z6828,Z2838,Z2838⟩⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,⟨(R Z1207 u32 32),(R (R Z4952 u78 78) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5576 u93 93),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6951,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z577,(R Z4396 u93 93),Z577,Z577⟩,⟨(R Z1577 u32 32),Z5099,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5746 u115 115),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3455,Z7159,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R Z7510 u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4743 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R Z5270 u86 86),Z1838,Z1838⟩,⟨Z2667,Z6719,Z2667,Z2667⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3875,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨Z2035,Z5491,Z2035,Z2035⟩,⟨(R Z2876 u115 115),Z6874,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4120 u78 78),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 Z1276 121),(R (R Z4992 u78 78) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2232 107),(R Z5661 u100 100),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3231,Z7022,Z3231,Z3231⟩⟩,⟨⟨Z625,(R Z4492 u100 100),Z625,Z625⟩,⟨Z1659,(R Z5137 u100 100),Z1659,Z1659⟩,⟨(R u107 Z2433 107),(R Z5780 u115 115),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3506,Z7198,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7586 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4763 u115 115),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1903,(R Z5312 u86 86),Z1903,Z1903⟩,⟨Z2683,Z6753,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z322 71),Z3978,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4881,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2076,Z5507,Z2076,Z2076⟩,⟨(R (R Z2928 u118 118) u128 128),Z6896,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z514,(R (R Z4206 u86 86) u100 100),Z514,Z514⟩,⟨Z1381,(R Z5036 u78 78),Z1381,Z1381⟩,⟨Z2258,(R (R Z5688 u100 100) u115 115),Z2258,Z2258⟩,⟨Z3322,Z7063,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),Z4582,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5172,Z1723,Z1723⟩,⟨Z2472,(R Z5830 u115 115),Z2472,Z2472⟩,⟨Z3566,Z7283,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z162,Z3801,Z7707,Z162⟩,⟨(R Z969 u115 115),(R Z4799 u93 93),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5448 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2757,Z6795,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),Z4020,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z4899,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5544 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2961 121),Z6923,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,Z4330,Z551,Z551⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5062 u86 86),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2281,(R Z5704 u100 100),Z2281,Z2281⟩,⟨Z3386,Z7090,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),Z4667,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u100 100),(R Z5211 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2512 57),Z5849,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,Z7331,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,(R Z7466 u116 116),(R u1 Z17 1)⟩,⟨Z811,Z4724,Z811,Z811⟩,⟨Z1826,(R (R Z5252 u86 86) u100 100),Z1826,Z1826⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5872,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z989,(R Z4838 u100 100),Z989,Z989⟩,⟨(R u7 Z1997 7),Z5471,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6838,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z418 65),(R Z4084 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),(R Z4958 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5582 u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6957 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z585,(R Z4412 u93 93),Z585,Z585⟩,⟨(R u96 Z1585 96),(R (R Z5110 u93 93) u115 115),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2404,Z5764,Z2404,Z2404⟩,⟨Z3470,(R Z7172 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7518,Z35⟩,⟨(R u26 Z875 26),(R Z4748 u78 78),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1874,(R Z5292 u86 86),Z1874,Z1874⟩,⟨Z2671,(R Z6729 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1041,Z4858,Z1041,Z1041⟩,⟨Z2044,Z5495,Z2044,Z2044⟩,⟨Z2885,(R Z6883 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u26 Z459 26),(R Z4144 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R (R Z4997 u78 78) u100 100) u115 115),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u107 Z2236 107),(R (R Z5667 u100 100) u115 115),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3235 u64 64),(R Z7036 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4504 u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),Z5146,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z5784,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3527,Z7234,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R Z7632 u116 116),(R u65 Z70 65)⟩,⟨Z935,Z4767,Z935,Z935⟩,⟨Z1919,(R Z5423 u93 93),Z1919,Z1919⟩,⟨Z2687,Z6764,Z2687,Z2687⟩⟩,⟨⟨(R u71 Z327 71),Z3990,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z4885,Z1129,Z1129⟩,⟨Z2080,(R (R Z5524 u93 93) u100 100),Z2080,Z2080⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4236 u86 86) u115 115),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1387,(R Z5040 u78 78),Z1387,Z1387⟩,⟨Z2262,(R Z5692 u100 100),Z2262,Z2262⟩,⟨Z3335,Z7070,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),Z4623,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z5177,Z1729,Z1729⟩,⟨(R (R Z2480 u46 46) u64 64),Z5834,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3575,Z7298,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z166,Z3808,Z7799,Z166⟩,⟨Z973,Z4805,Z973,Z973⟩,⟨Z1963,(R Z5452 u100 100),Z1963,Z1963⟩,⟨(R (R Z2766 u118 118) u125 125),Z6805,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4024,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z4906 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z5560 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6927,Z3018,Z3018⟩⟩,⟨⟨Z555,Z4342,Z555,Z555⟩,⟨Z1459,(R Z5070 u86 86),Z1459,Z1459⟩,⟨Z2310,Z5710,Z2310,Z2310⟩,⟨Z3424,Z7113,Z3424,Z3424⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨(R Z1764 u100 100),(R Z5216 u86 86),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2538 121),(R Z5854 u115 115),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z7346,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7490,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,(R (R Z5256 u86 86) u100 100),Z1830,Z1830⟩,⟨Z2618,Z6171,Z2618,Z2618⟩⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨Z1002,(R Z4843 u100 100),Z1002,Z1002⟩,⟨(R u71 Z2013 71),(R Z5483 u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2859,Z6858,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R Z4095 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1228 96),(R Z4962 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2220 107),(R Z5586 u93 93),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z6978,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4472 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1597,(R Z5128 u100 100),Z1597,Z1597⟩,⟨(R Z2423 u43 43),Z5770,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3475,Z7176,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R Z7544 u116 116),(R u1 Z40 1)⟩,⟨(R u26 Z882 26),Z4753,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,(R Z5297 u86 86),Z1893,Z1893⟩,⟨Z2675,Z6736,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4864,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2053,(R Z5499 u115 115),Z2053,Z2053⟩,⟨(R (R Z2900 u54 54) u64 64),Z6887,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4177,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1347 28),(R Z5005 u78 78),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u107 Z2240 107),(R Z5671 u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3257,Z7049,Z3257,Z3257⟩⟩,⟨⟨Z654,(R Z4536 u115 115),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5152 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z5788,Z2443,Z2443⟩,⟨Z3545,Z7244,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,Z7642,(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z4773 u86 86),Z942,Z942⟩,⟨Z1923,(R Z5427 u93 93),Z1923,Z1923⟩,⟨Z2691,Z6770,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z331 71),(R Z3996 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z4889 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5528 u93 93) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2944 57),Z6911,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4248 u86 86),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1391 u92 92),(R (R Z5049 u78 78) u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2267 u43 43),(R Z5696 u100 100),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3355,Z7076,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),Z4644,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z5182,Z1743,Z1743⟩,⟨Z2498,Z5840,Z2498,Z2498⟩,⟨Z3585,Z7302,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z184,Z3824,(R Z7810 u116 116),Z184⟩,⟨Z977,Z4809,Z977,Z977⟩,⟨(R (R Z1975 u110 110) u118 118),Z5457,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),(R Z6816 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4036,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z4915 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5566 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6934,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4354,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1470 u30 30),(R Z5090 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),Z5729,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3430,Z7124,Z3430,Z3430⟩⟩,⟨⟨Z773,Z4688,Z773,Z773⟩,⟨(R Z1789 u43 43),(R Z5220 u86 86),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2551 121),Z5859,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,(R Z7368 u116 116),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7381 u116 116),(R u1 Z6 1)⟩,⟨(R u96 Z790 96),(R Z4708 u115 115),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1819,(R (R Z5228 u86 86) u93 93),Z1819,Z1819⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5864 u115 115),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z192 u100 100),Z3829,(R Z7825 u116 116),(R Z192 u100 100)⟩,⟨Z982,(R Z4815 u93 93),Z982,Z982⟩,⟨(R u7 Z1986 7),Z5463,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z6825,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),(R (R Z4930 u78 78) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2166,(R Z5573 u93 93),Z2166,Z2166⟩,⟨(R u121 Z3048 121),Z6941,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z573,Z4364,Z573,Z573⟩,⟨Z1569,Z5096,Z1569,Z1569⟩,⟨Z2336,Z5741,Z2336,Z2336⟩,⟨Z3451,Z7153,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,Z7506,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z4739 u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,(R Z5265 u86 86),Z1835,Z1835⟩,⟨Z2632,Z6713,Z2632,Z2632⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4848 u100 100),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2022 71),Z5488,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2873 u115 115),(R Z6867 u116 116),(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z440,(R Z4114 u78 78),Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z4972 u78 78) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2226 107),(R (R Z5658 u100 100) u115 115),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7001,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z609,(R Z4485 u100 100),Z609,Z609⟩,⟨(R u96 Z1640 96),(R Z5134 u100 100),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2430,Z5777,Z2430,Z2430⟩,⟨Z3501,(R Z7186 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,Z7577,(R u65 Z63 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4760,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1899,(R (R Z5306 u86 86) u115 115),Z1899,Z1899⟩,⟨Z2680,Z6748,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z319 71),Z3966,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z4877,Z1079,Z1079⟩,⟨Z2070,Z5504,Z2070,Z2070⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6893,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4184,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1367,(R (R Z5031 u78 78) u115 115),Z1367,Z1367⟩,⟨Z2255,(R Z5684 u100 100),Z2255,Z2255⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4564,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,(R Z5167 u115 115),Z1712,Z1712⟩,⟨Z2459,Z5826,Z2459,Z2459⟩,⟨Z3551,Z7278,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3795,(R Z7680 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u115 115),(R Z4781 u86 86),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1937,(R Z5444 u100 100),Z1937,Z1937⟩,⟨(R Z2741 u54 54),Z6789,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4011,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z4895 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z5536 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,(R Z4322 u100 100),Z546,Z546⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5058 u86 86),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u107 Z2274 107),(R (R Z5701 u100 100) u115 115),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3382,Z7084,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),Z4662,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z5190,Z1757,Z1757⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5846 u115 115),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3594,Z7316,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R Z7393 u116 116),(R u1 Z14 1)⟩,⟨(R u96 Z803 96),Z4721,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1823,(R (R Z5248 u86 86) u100 100),Z1823,Z1823⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5868 u115 115),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R Z7844 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z986,(R Z4820 u93 93),Z986,Z986⟩,⟨(R u7 Z1993 7),(R Z5468 u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6832,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R Z4062 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R (R Z4954 u78 78) u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5578 u93 93) u115 115),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3071,Z6953,Z3071,Z3071⟩⟩,⟨⟨Z579,(R Z4400 u93 93),Z579,Z579⟩,⟨(R Z1578 u32 32),Z5100,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5748,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3456,Z7163,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,Z7511,(R u65 Z32 65)⟩,⟨Z859,(R Z4744 u78 78),Z859,Z859⟩,⟨Z1844,(R Z5275 u86 86),Z1844,Z1844⟩,⟨Z2668,Z6723,Z2668,Z2668⟩⟩,⟨⟨(R Z295 u78 78),Z3876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1025,(R Z4854 u115 115),Z1025,Z1025⟩,⟨Z2036,Z5492,Z2036,Z2036⟩,⟨(R Z2877 u115 115),(R Z6876 u116 116),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z453,(R Z4124 u86 86),Z453,Z453⟩,⟨(R u121 Z1277 121),(R (R Z4994 u78 78) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),(R Z5664 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3232 u64 64),Z7027,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z638,(R (R Z4494 u100 100) u115 115),Z638,Z638⟩,⟨(R u1 Z1663 1),Z5138,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2434 107),(R Z5781 u115 115),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,Z7207,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7607,(R u65 Z67 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4764,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1905,(R (R Z5419 u93 93) u100 100),Z1905,Z1905⟩,⟨Z2684,Z6759,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z324 71),Z3980,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4882,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),Z5508,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6897,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4208 u86 86) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,(R (R Z5037 u78 78) u115 115),Z1384,Z1384⟩,⟨Z2259,(R Z5689 u100 100),Z2259,Z2259⟩,⟨Z3323,Z7064,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),Z4583,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R Z5173 u115 115),Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5831 u115 115),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3568,(R Z7288 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z163,Z3803,(R Z7732 u116 116),Z163⟩,⟨Z970,(R Z4801 u100 100),Z970,Z970⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5449 u100 100) u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2758,Z6799,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),Z4021,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z4901,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5547 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2962 121),Z6924,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4332,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5063 u86 86),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2287,(R Z5705 u100 100),Z2287,Z2287⟩,⟨Z3388,Z7091,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),Z4668,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u100 100),(R Z5212 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2515 57),Z5850,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,Z7334,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7477 u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4729,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R (R (R Z5253 u86 86) u100 100) u115 115),Z1827,Z1827⟩,⟨(R (R Z2610 u116 116) u122 122),Z6031,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z990 28),(R Z4839 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2007 71),Z5472,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2853,Z6852,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z421 65),(R Z4092 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1225 96),(R Z4959 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2216 107),(R Z5583 u93 93),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6973,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z590,(R Z4414 u93 93),Z590,Z590⟩,⟨(R u96 Z1586 96),(R Z5111 u93 93),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2409,Z5766,Z2409,Z2409⟩,⟨Z3471,Z7173,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R Z7520 u116 116),(R u1 Z36 1)⟩,⟨Z877,(R Z4749 u78 78),Z877,Z877⟩,⟨Z1876,(R (R Z5293 u86 86) u115 115),Z1876,Z1876⟩,⟨Z2672,Z6731,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,Z4861,Z1044,Z1044⟩,⟨Z2047,Z5496,Z2047,Z2047⟩,⟨Z2888,Z6884,Z2888,Z2888⟩⟩,⟨⟨(R u26 Z460 26),Z4162,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R Z4998 u78 78) u100 100),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u107 Z2237 107),(R Z5668 u100 100),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3237,Z7038,Z3237,Z3237⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4506 u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),Z5149,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2439 107),Z5785,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3530,(R Z7236 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,Z7636,(R u65 Z71 65)⟩,⟨Z938,(R Z4769 u86 86),Z938,Z938⟩,⟨Z1920,(R Z5424 u93 93),Z1920,Z1920⟩,⟨Z2688,Z6765,Z2688,Z2688⟩⟩,⟨⟨(R u71 Z328 71),Z3991,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z4886,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),(R (R Z5525 u93 93) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2941 57),Z6901,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z522,(R Z4244 u86 86),Z522,Z522⟩,⟨(R Z1388 u92 92),(R Z5044 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2264 u43 43),(R (R Z5693 u100 100) u115 115),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3337,Z7073,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4624,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1731,(R Z5178 u115 115),Z1731,Z1731⟩,⟨Z2485,Z5835,Z2485,Z2485⟩,⟨Z3581,Z7299,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z178,Z3809,(R Z7801 u116 116),Z178⟩,⟨Z974,Z4806,Z974,Z974⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5453 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6806,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4028,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z4907 u78 78) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z5562 u93 93),Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z6928,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4344,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1461,(R Z5071 u86 86),Z1461,Z1461⟩,⟨Z2313,Z5714,Z2313,Z2313⟩,⟨Z3425,Z7114,Z3425,Z3425⟩⟩,⟨⟨Z762,Z4684,Z762,Z762⟩,⟨Z1765,(R (R Z5217 u86 86) u115 115),Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R Z5855 u115 115),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7349,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7493,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4733 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R (R Z5257 u86 86) u100 100),Z1831,Z1831⟩,⟨Z2619,(R Z6395 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z264,Z3862,Z264,Z264⟩,⟨Z1008,(R (R Z4844 u100 100) u115 115),Z1008,Z1008⟩,⟨(R u71 Z2016 71),Z5484,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2860,Z6859,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z428 65),(R Z4096 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u86 86),(R Z4963 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 Z2222 107),(R Z5653 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z6980 u116 116),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4473 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1598,(R Z5130 u100 100),Z1598,Z1598⟩,⟨(R Z2426 u43 43),Z5771,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3489,Z7177,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R Z7550 u116 116),(R u1 Z41 1)⟩,⟨Z887,(R Z4754 u93 93),Z887,Z887⟩,⟨Z1894,(R Z5301 u86 86),Z1894,Z1894⟩,⟨Z2676,Z6740,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u86 86),Z4865,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2055,(R Z5500 u115 115),Z2055,Z2055⟩,⟨(R (R Z2902 u54 54) u64 64),Z6888,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4179,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1349 28),(R Z5010 u78 78),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u107 Z2241 107),(R Z5680 u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7053,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4541,Z657,Z657⟩,⟨(R u65 Z1700 65),Z5153,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2444 107),(R Z5818 u115 115),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3546,(R Z7246 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,Z7659,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z4774 u86 86),Z943,Z943⟩,⟨Z1924,(R Z5428 u93 93),Z1924,Z1924⟩,⟨Z2692,Z6772,Z2692,Z2692⟩⟩,⟨⟨(R u71 Z332 71),(R Z4001 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z4891,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R (R Z5529 u93 93) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z6912,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4314 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1392 u92 92),(R (R Z5050 u78 78) u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2268,(R Z5697 u100 100),Z2268,Z2268⟩,⟨Z3357,Z7077,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),Z4652,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R Z5184 u115 115),Z1744,Z1744⟩,⟨(R (R Z2501 u110 110) u128 128),Z5841,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3586,Z7303,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z188,Z3825,(R Z7813 u116 116),Z188⟩,⟨(R u28 Z978 28),Z4810,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5459 u115 115),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2825,Z6818,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),Z4038,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R (R Z4916 u78 78) u115 115),Z1182,Z1182⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5567 u93 93) u115 115),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6937,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4356,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1472 u30 30),Z5091,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2320 u46 46),Z5730,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,Z7145,Z3441,Z3441⟩⟩,⟨⟨(R Z779 u32 32),(R Z4696 u115 115),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1790 u43 43),(R Z5221 u86 86),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2556 u115 115),Z5860,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3644,Z7374,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39889 ok39889)
