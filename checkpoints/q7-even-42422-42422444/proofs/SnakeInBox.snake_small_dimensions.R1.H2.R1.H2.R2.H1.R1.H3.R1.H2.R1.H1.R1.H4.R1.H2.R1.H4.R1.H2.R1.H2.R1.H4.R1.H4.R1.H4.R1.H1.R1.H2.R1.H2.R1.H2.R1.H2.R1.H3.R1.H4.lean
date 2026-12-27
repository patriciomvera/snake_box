import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s25008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954846689658306584) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 1080980466318360660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14295916739) (lf 3211535)) (node (node (lf 614411) (lf 116559507521608) (lf 614411) (lf 614411)) (node (lf 1369155862660481040) (lf 8560226073697495678984) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 17114554527) (lf 3178833)) (node (node (lf 1220629) (lf 1080976068271767596) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 7674566193072293806102) (lf 5033746499) (lf 5033746499)) (lf 1621361844068098148) (lf 1053925885017407512)) (node (node (lf 18143888236557) (lf 8855446061760190873654) (lf 18143888236557) (lf 18143888236557)) (lf 120410282221763) (lf 62129856913457) (lf 1080976070084001868))) (node (node (node (lf 1335431) (lf 112155286667292) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 1117024657037197398) (lf 128104984289445) (lf 128104984289445)) (lf 47834326425623) (lf 3440925)) (node (node (lf 81605370723245044590002182) (lf 1117009267095699540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328146415636) (lf 8781316788803793485836) (lf 169328146415636) (lf 169328146415636)) (lf 123709555343520) (lf 3539291)) (node (node (lf 47832447000599) (lf 1080983764853276716) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907840311491) (lf 7969930276531855818784) (lf 125907840311491) (lf 125907840311491)) (lf 1925227) (lf 100066833522742)) (node (node (lf 10671579287) (lf 1117018059967332410) (lf 10671579287) (lf 10671579287)) (lf 936861435992506508) (lf 2023651) (lf 1144037459715145824))) (node (node (node (lf 11074084997) (lf 1080989262411497500) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 9372063007504822370404) (lf 26941055131685) (lf 26941055131685)) (lf 53332287332377) (lf 3309873)) (node (node (lf 1187857) (lf 1144050656069271672) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 7969786150348663422988) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 128108474179749) (lf 3359091)) (node (node (lf 48930482233367) (lf 1053942375476838454) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027664488512367419398) (lf 7969930297422576746566) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 925773) (lf 125353654517804)) (node (node (lf 15100813457) (lf 123151745466440) (lf 15100813457) (lf 15100813457)) (lf 13893198023) (lf 2089207) (lf 1116985076766146584))) (node (node (node (lf 1122313) (lf 136350717116460) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 6272568599774962565128) (lf 7449600047) (lf 7449600047)) (lf 1117015867454554264) (lf 3244351)) (node (node (lf 14027202705) (lf 131948912001068) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070564040734) (lf 7010483405318030360596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15235342503) (lf 3506559)) (node (node (lf 119307817394313) (lf 9371864823832450269238) (lf 119307817394313) (lf 119307817394313)) (lf 57730333745221) (lf 16175194319) (lf 9328836666)) (node (node (lf 6778363941) (lf 1117024657037197384) (lf 6778363941) (lf 6778363941)) (lf 132505178595533) (lf 140204310388927) (lf 7822239225953552613400)))) (node (node (node (node (lf 155659) (lf 9150566928849641881624) (lf 155659) (lf 155659)) (node (lf 12282306727) (lf 9150593983432754987092) (lf 12282306727) (lf 12282306727)) (lf 981901281160872082) (lf 3326223)) (node (node (lf 1663115) (lf 125355600674888) (lf 1663115) (lf 1663115)) (node (lf 11879653521) (lf 5903624713299868942348) (lf 11879653521) (lf 11879653521)) (lf 1144037465285836958) (lf 3342673)) (node (node (lf 5704491029) (lf 1008922871206674476) (lf 5704491029) (lf 5704491029)) (node (lf 15235326147) (lf 7010528442413815775254) (lf 15235326147) (lf 15235326147)) (lf 13282196226605860028488) (lf 2953019399)) (node (node (lf 1279038238836817932) (lf 9150611981338590085174) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 129207314768067) (lf 132507192074449) (lf 1053958870366240852))) (node (node (node (lf 1597579) (lf 131948911886364) (lf 1597579) (lf 1597579)) (node (lf 1044931881915957412) (lf 9150639022727563657306) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1777753) (lf 3195173)) (node (node (lf 1433745) (lf 1026940573083009114) (lf 1433745) (lf 1433745)) (node (lf 3691307031) (lf 7453160222693544607756) (lf 3691307031) (lf 3691307031)) (lf 15772459235) (lf 3440993)) (node (node (lf 84023517546408279848181766) (lf 1117015860944044076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125907840311429) (lf 7674701309857208188966) (lf 125907840311429) (lf 125907840311429)) (lf 131407411765419) (lf 123156577706080)) (node (node (lf 1302679) (lf 981896874993221704) (lf 1302679) (lf 1302679)) (lf 114362968211596) (lf 1859763) (lf 1080992562758418538))) (node (node (node (lf 13221601413) (lf 1144046255204073500) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 9372063014101892137072) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769417) (lf 3424565)) (node (node (lf 3288604689) (lf 954863182198259756) (lf 3288604689) (lf 3288604689)) (node (lf 991257) (lf 8560262104693537964044) (lf 991257) (lf 991257)) (lf 125909249589412) (lf 3375481)) (node (node (lf 2214797333) (lf 100061330079798) (lf 2214797333) (lf 2214797333)) (node (lf 48933166964805) (lf 8560262142076933308496) (lf 48933166964805) (lf 48933166964805)) (lf 630829) (lf 136348770959404)) (node (node (lf 2885984291) (lf 136347495612488) (lf 2885984291) (lf 2885984291)) (lf 16040714439) (lf 8121032793) (lf 918817891967926296))) (node (node (node (lf 9740205143286557491204) (lf 918834390816620598) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468655) (lf 7969714090555602108424) (lf 16040468655) (lf 16040468655)) (lf 1558295504352788506) (lf 3547567)) (node (node (lf 1812127763) (lf 5771952172) (lf 1812127763) (lf 1812127763)) (node (lf 17114325175) (lf 8781397857995132813332) (lf 17114325175) (lf 17114325175)) (lf 16577519783) (lf 92369178386456)) (node (node (lf 972861642219094152) (lf 8855392018564662329398) (lf 972861642219094152) (lf 972861642219094152)) (lf 48933703852041) (lf 17114718443) (lf 116557561364552)) (node (node (lf 125905424130181) (lf 9150566957436944203852) (lf 125905424130181) (lf 125905424130181)) (lf 132505178579089) (lf 3187075) (lf 8855256894083166552088)))) (node (node (node (node (lf 548883) (lf 9150666008041444212760) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 9150639019429028773972) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 119311307530437) (lf 3277079)) (node (node (lf 112159649513604) (lf 139649252048968) (lf 112159649513604) (lf 112159649513604)) (node (lf 1080961229026295952) (lf 6493920523659648335884) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 53332287299617) (lf 3490133)) (node (node (lf 954846693886673028) (lf 1117009263874179116) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161633475) (lf 7674728322658879438870) (lf 14161633475) (lf 14161633475)) (lf 16712081641) (lf 9328721948)) (node (node (lf 4228128799) (lf 9371999931821271629878) (lf 4228128799) (lf 4228128799)) (lf 8634058124478159274122) (lf 132507124957392) (lf 123154362794070))) (node (node (node (lf 7158066364012550996100) (lf 1053942375476805660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 8855464099248444571744) (lf 58827831877675) (lf 58827831877675)) (lf 48934106603545) (lf 3260711)) (node (node (lf 1695883) (lf 1080987067146436704) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 7010456379322219577356) (lf 100617327796375) (lf 100617327796375)) (lf 1859779) (lf 3178857)) (node (node (lf 6715326495144419672198) (lf 1144039658134208556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1026932878448541828) (lf 7969786166841337839658) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 130857655943338) (lf 131952670728304)) (node (node (lf 10625473221738958618640) (lf 1080976068271767624) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 7449747535) (lf 8121147479) (lf 1144050654123114616))) (node (node (node (lf 73735) (lf 112161460944940) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 7674476113383164837896) (lf 3288719399) (lf 3288719399)) (lf 136904298930389) (lf 3277113)) (node (node (lf 10805715085) (lf 1026920777309929516) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629402) (lf 7231799298206673846292) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15638225063) (lf 3506553)) (node (node (lf 5972959257) (lf 1080963973643829302) (lf 5972959257) (lf 5972959257)) (lf 57729796874311) (lf 69826438324303) (lf 981884783653765174)) (node (node (lf 12013838499) (lf 1080987063388209224) (lf 12013838499) (lf 12013838499)) (lf 53331750395977) (lf 16712122584) (lf 1008889885857513496))) (node (node (node (lf 92919001391241) (lf 1008906383364194358) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226791) (lf 7674728314962298044424) (lf 12819226791) (lf 12819226791)) (lf 120410684874907) (lf 3227975)) (node (node (lf 12013707411) (lf 131948912115756) (lf 12013707411) (lf 12013707411)) (node (lf 1564849) (lf 7674728321559367811092) (lf 1564849) (lf 1564849)) (lf 1108013066850189478) (lf 819738704125280280)) (node (node (lf 50031738724379) (lf 1116992771199778870) (lf 50031738724379) (lf 50031738724379)) (lf 58829979623499) (lf 140203773485231) (lf 128652189450312)) (node (node (lf 1026913085091496068) (lf 8855464088253328293964) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1080978823360118928) (lf 3514795) (lf 954846689523990552)))) (node (node (node (node (lf 1204357) (lf 136350717116444) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 1080989262411497558) (lf 97318121824393) (lf 97318121824393)) (lf 118761551708308) (lf 3277083)) (node (node (lf 253963) (lf 1144026466813460556) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 7453151215494289850380) (lf 12282388643) (lf 12282388643)) (lf 15101272273) (lf 3359067)) (node (node (lf 116558434312324) (lf 131948912230444) (lf 116558434312324) (lf 116558434312324)) (node (lf 55531042054213) (lf 6125039693076896153626) (lf 55531042054213) (lf 55531042054213)) (lf 132506789388457) (lf 125353654517788)) (node (node (lf 10805829787) (lf 125351037042746) (lf 10805829787) (lf 10805829787)) (lf 42336231399437) (lf 132506722107568) (lf 1053962168901124186))) (node (node (node (lf 2483101701) (lf 131948912115740) (lf 2483101701) (lf 2483101701)) (node (lf 95668988559498) (lf 8855491123045232099428) (lf 95668988559498) (lf 95668988559498)) (lf 48934106505241) (lf 3195179)) (node (node (lf 1433759) (lf 1080992564704575594) (lf 1433759) (lf 1433759)) (node (lf 135801968320663) (lf 7969714092754625363980) (lf 135801968320663) (lf 135801968320663)) (lf 57731139264549) (lf 3162479)) (node (node (lf 1253401) (lf 1117024657037197356) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 8560181070686570725444) (lf 1630279) (lf 1630279)) (lf 876645) (lf 100064886702124)) (node (node (lf 15100813471) (lf 1026937269984591944) (lf 15100813471) (lf 15100813471)) (lf 14027448523) (lf 7986667575) (lf 819747501359153176))) (node (node (node (lf 1122439) (lf 123156577386540) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 7305577260705321746440) (lf 4228243499) (lf 4228243499)) (lf 136354476007636) (lf 3440955)) (node (node (lf 11879456905) (lf 1144014369366392876) (lf 11879456905) (lf 11879456905)) (node (lf 69823216705583) (lf 6272586620770541846548) (lf 69823216705583) (lf 69823216705583)) (lf 16577798343) (lf 3359103)) (node (node (lf 119307817394327) (lf 8265060179407863906358) (lf 119307817394327) (lf 119307817394327)) (lf 57729259986953) (lf 140203907735787) (lf 1080963975187660854)) (node (node (lf 15235080355) (lf 1117018059967332424) (lf 15235080355) (lf 15235080355)) (lf 101553310987325458780586000) (lf 210015244697710) (lf 1116976278525018136))) (node (node (node (lf 756688309476966532) (lf 1116992774421282870) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369121227842879504) (lf 7969885227341442498568) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15101288607) (lf 3162443)) (node (node (lf 14161207443) (lf 981896874993221676) (lf 14161207443) (lf 14161207443)) (node (lf 12752126112) (lf 7969903248337021779988) (lf 12752126112) (lf 12752126112)) (lf 66528037642341) (lf 954846692946640920)) (node (node (lf 981871590588432522) (lf 9150566945342316298294) (lf 981871590588432522) (lf 981871590588432522)) (lf 99740291233317385788735498) (lf 1974385) (lf 136348770959432)) (node (node (lf 10846928735012479320070) (lf 9150666036628746534988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5839167571) (lf 3260681) (lf 1080947480969412632))))) (node (node (node (node (node (lf 155653) (lf 9150539907251877609496) (lf 155653) (lf 155653)) (node (lf 100616656707747) (lf 1117009263874195540) (lf 100616656707747) (lf 100616656707747)) (lf 14295916691) (lf 3244303)) (node (node (lf 1155211) (lf 11274993736) (lf 1155211) (lf 1155211)) (node (lf 11879702697) (lf 8560262102494514708488) (lf 11879702697) (lf 11879702697)) (lf 139653010899150) (lf 3211601)) (node (node (lf 1946361877) (lf 1117004865827602476) (lf 1946361877) (lf 1946361877)) (node (lf 13356277955) (lf 7969714098252183502870) (lf 13356277955) (lf 13356277955)) (lf 1621357445551784008) (lf 1116976279532273688)) (node (node (lf 15944730714125) (lf 9150593966940080570422) (lf 15944730714125) (lf 15944730714125)) (lf 129206375243971) (lf 62129856716849) (lf 1117004867103031372))) (node (node (node (lf 1597575) (lf 116553870049308) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 1144046255204073558) (lf 128104447385737) (lf 128104447385737)) (lf 65426780905495) (lf 3178785)) (node (node (lf 1187979) (lf 131952670539862) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 5682272791614206427148) (lf 1499191) (lf 1499191)) (lf 1859683) (lf 3318163)) (node (node (lf 84022336846697872777953286) (lf 1117012562409111596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 7969759141945038684196) (lf 125908377182403) (lf 125908377182403)) (lf 61030076604459) (lf 11275427898)) (node (node (lf 12819095707) (lf 1117021358502264890) (lf 12819095707) (lf 12819095707)) (lf 936861435992506508) (lf 2023635) (lf 1053967666459263076))) (node (node (node (lf 13221568645) (lf 1117018059967332380) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 9150666053121420951658) (lf 26941055131661) (lf 26941055131661)) (lf 66526426865737) (lf 3326257)) (node (node (lf 2214731785) (lf 100059450884140) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220062870) (lf 7231979437793722482700) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 127558718603460) (lf 3424627)) (node (node (lf 1677910025) (lf 1116992771199549494) (lf 1677910025) (lf 1677910025)) (node (lf 12027664488512300269574) (lf 8560226107782356140102) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 925741) (lf 128652189450284)) (node (node (lf 1008894837821472912) (lf 125351037157448) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1695947) (lf 17114783927) (lf 819738698689380376))) (node (node (node (lf 9739988966106397196292) (lf 139649252048940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 7231799291609604079624) (lf 11879702699) (lf 11879702699)) (lf 1794139) (lf 3277119)) (node (node (lf 7674638256168252833928) (lf 136347495383084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96114251522628260181950494) (lf 7674566191972782178324) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16577847495) (lf 3539327)) (node (node (lf 720660063086346376) (lf 954863182332723254) (lf 720660063086346376) (lf 720660063086346376)) (lf 48933166948361) (lf 16175194287) (lf 128652189450298)) (node (node (lf 6778298373) (lf 1144046255204073544) (lf 6778298373) (lf 6778298373)) (lf 132506252353743) (lf 17114783935) (lf 8264961083723387158552)))) (node (node (node (node (lf 286731) (lf 9150593950447406153752) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 8855464092651374805076) (lf 11745419427) (lf 11745419427)) (lf 1531272257522516036) (lf 3162391)) (node (node (lf 42334217805837) (lf 128654135607368) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 6051198665889813790732) (lf 16174686377) (lf 16174686377)) (lf 139653010800798) (lf 3375445)) (node (node (lf 117108257235091) (lf 1026937269984591916) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624729795) (lf 7674701301061115166742) (lf 13624729795) (lf 13624729795)) (lf 16175145189) (lf 2953019403)) (node (node (lf 1302559) (lf 9371972910223507357750) (lf 1302559) (lf 1302559)) (lf 8043708269824413548682) (lf 132507192074417) (lf 1117009265149542484))) (node (node (node (lf 1335443) (lf 136347495268380) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957384) (lf 9150666044325327929434) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 53332287348821) (lf 3162407)) (node (node (lf 1695889) (lf 1117012565630582874) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 7674521151578461880332) (lf 34638307581975) (lf 34638307581975)) (lf 15369789635) (lf 3490145)) (node (node (lf 84023517546408279781031942) (lf 1053967664244621356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182341) (lf 8560145025396877279270) (lf 125908377182341) (lf 125908377182341)) (lf 129207851638955) (lf 125355600994404)) (node (node (lf 1564831) (lf 1008918473160097864) (lf 1564831) (lf 1564831)) (lf 1695823) (lf 1728691) (lf 1117021359777448042))) (node (node (node (lf 11074183301) (lf 100066832859180) (lf 11074183301) (lf 11074183301)) (node (lf 3288702989) (lf 5460866824533992112136) (lf 3288702989) (lf 3288702989)) (lf 53332287234073) (lf 3522869)) (node (node (lf 5436088337) (lf 100061329932332) (lf 5436088337) (lf 5436088337)) (node (lf 171531867439128) (lf 5682272796012252938260) (lf 171531867439128) (lf 171531867439128)) (lf 127558718357668) (lf 3408249)) (node (node (lf 1677893641) (lf 1008906378532159542) (lf 1677893641) (lf 1677893641)) (lf 57729259987013) (lf 1957999) (lf 100064886734902)) (node (node (lf 2886000675) (lf 1080983764853276744) (lf 2886000675) (lf 2886000675)) (lf 1958095) (lf 1693419988264484952) (lf 954846689523761176))) (node (node (node (lf 9740205143287027277830) (lf 954863187835650102) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452199) (lf 7674593206973476683784) (lf 11745452199) (lf 11745452199)) (lf 14698569931) (lf 3195205)) (node (node (lf 3422740499) (lf 123151745351724) (lf 3422740499) (lf 3422740499)) (node (lf 17114325167) (lf 7969759133148945661972) (lf 17114325167) (lf 17114325167)) (lf 1108016365787955398) (lf 92369178419224)) (node (node (lf 972865490711134344) (lf 9150539923744552026166) (lf 972865490711134344) (lf 972865490711134344)) (lf 57729796874249) (lf 16040943823) (lf 119856096297032)) (node (node (lf 92370051022980) (lf 8855446073854818779212) (lf 92370051022980) (lf 92370051022980)) (lf 132506252353681) (lf 3252619) (lf 9150404799263056248856)))) (node (node (node (node (lf 548899) (lf 11274649628) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 9150666041026793046100) (lf 97318121824421) (lf 97318121824421)) (lf 117112149942421) (lf 3293463)) (node (node (lf 253969) (lf 1026932876501614668) (lf 253969) (lf 253969)) (node (lf 450611) (lf 7010429357724455305228) (lf 450611) (lf 450611)) (lf 193520556769360) (lf 3539285)) (node (node (lf 116558434312338) (lf 1144030862041055276) (lf 116558434312338) (lf 116558434312338)) (node (lf 15235375299) (lf 7674737329858134196246) (lf 15235375299) (lf 15235375299)) (lf 16175145129) (lf 116557292929052)) (node (node (lf 2080595991) (lf 9150666024534118629430) (lf 2080595991) (lf 2080595991)) (lf 1679437) (lf 132507124957360) (lf 128652189450326))) (node (node (node (lf 1089541) (lf 1080963973643681820) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 9150612004428334268512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 53332287348809) (lf 3309863)) (node (node (lf 1302663) (lf 1053967668405420132) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 7969687071156861091852) (lf 105015642742935) (lf 105015642742935)) (lf 1859747) (lf 3228009)) (node (node (lf 711652314142883974) (lf 1080992560946429996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1026937276495052932) (lf 8560262124484747264048) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 129207784521898) (lf 131952670539787)) (node (node (lf 10625756950164884619280) (lf 1117004865827602504) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 5302214727) (lf 8121147447) (lf 83565836730392))) (node (node (node (lf 188423) (lf 116559507521580) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 5534689829625983565832) (lf 4228259887) (lf 4228259887)) (lf 123709622493337) (lf 3309881)) (node (node (lf 11879456909) (lf 1053942375476805676) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 7674521155976508391444) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16577847529) (lf 3187075)) (node (node (lf 5972893705) (lf 1116992771199664182) (lf 5972893705) (lf 5972893705)) (lf 44535120453641) (lf 13503521126143666798638) (lf 1008906381149601846)) (node (node (lf 15235063971) (lf 1117015860944044104) (lf 15235063971) (lf 15235063971)) (lf 62127843418185) (lf 136905708339416) (lf 1026904284635430936))) (node (node (node (lf 6198790635083801870468) (lf 1026920781873709110) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 7969876220142187741192) (lf 16040452263) (lf 16040452263)) (lf 120410617757850) (lf 3260743)) (node (node (lf 14161191059) (lf 136347495497772) (lf 14161191059) (lf 14161191059)) (node (lf 1564833) (lf 7674737328758622568468) (lf 1564833) (lf 1564833)) (lf 1108016365787725990) (lf 819738704393715736)) (node (node (lf 50031738740763) (lf 8412697182392592056374) (lf 50031738740763) (lf 50031738740763)) (lf 99739700883462732043010058) (lf 17114718415) (lf 131948912115719)) (node (node (lf 125355399856260) (lf 9150611993433217990732) (lf 125355399856260) (lf 125355399856260)) (lf 1080987069898670224) (lf 3178761) (lf 83568655663128)))) (node (node (node (node (lf 1335429) (lf 139649252048924) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 1117018059967332438) (lf 128104984289447) (lf 128104984289447)) (lf 117112082825364) (lf 3293467)) (node (node (lf 385055) (lf 116559507538004) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 7674512144379207122956) (lf 12282388627) (lf 12282388627)) (lf 15101272225) (lf 3391835)) (node (node (lf 1237015) (lf 136347495612460) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 6272613645666841002010) (lf 55531042086981) (lf 55531042086981)) (lf 136904835899561) (lf 128652189450268)) (node (node (lf 10805829783) (lf 131948912115770) (lf 10805829783) (lf 10805829783)) (lf 44535388872717) (lf 811091) (lf 1117012563684425818))) (node (node (node (lf 4630585349) (lf 136347495497756) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 9150639028225121796196) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 66526426882073) (lf 3178801)) (node (node (lf 1695903) (lf 1117021361723605098) (lf 1695903) (lf 1695903)) (node (lf 855784546461073558) (lf 7969732107153134878732) (lf 855784546461073558) (lf 855784546461073558)) (lf 57731139018789) (lf 3285391)) (node (node (lf 1677910037) (lf 1144046255204073516) (lf 1677910037) (lf 1677910037)) (node (lf 98530627489893313900199942) (lf 7969930296323065118788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 876621) (lf 112159514787884)) (node (node (lf 10805780625) (lf 1053958868151468104) (lf 10805780625) (lf 10805780625)) (lf 14027448519) (lf 17114800375) (lf 92369177870360))) (node (node (node (lf 1237127) (lf 125355600674860) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 7674512142180183867400) (lf 7449468971) (lf 7449468971)) (lf 123159866671256) (lf 3506491)) (node (node (lf 14026940553) (lf 4832313388) (lf 14026940553) (lf 14026940553)) (node (lf 11732412989545260630046) (lf 7010456383720266088468) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15637995687) (lf 3383707)) (node (node (lf 119307280507017) (lf 8412634131997808754742) (lf 119307280507017) (lf 119307280507017)) (lf 48933703852101) (lf 132507192090831) (lf 1116992772206690358)) (node (node (lf 12013887651) (lf 1144039658134208584) (lf 12013887651) (lf 12013887651)) (lf 101553901283135817486237712) (lf 1720444884563640382) (lf 1143997876691894296))) (node (node (node (lf 756688309946753158) (lf 1144014372185554998) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1369155862660497452) (lf 8560181037701221892104) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 17114603727) (lf 3195211)) (node (node (lf 12013756563) (lf 1008918473160097836) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 7969930269934786052116) (lf 1597507) (lf 1597507)) (lf 62129454227529) (lf 83571944112152)) (node (node (lf 119857170497674) (lf 9371927874227233570870) (lf 119857170497674) (lf 119857170497674)) (lf 113813212455107) (lf 7584211049) (lf 981896878281670732)) (node (node (lf 1324083581831888902) (lf 1008922871206690900) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 6107603027) (lf 3293449) (lf 1116976278525247512))))) (node (node (node (node (node (lf 286725) (lf 1008889885857857560) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 8634085149367948017748) (lf 100617059377319) (lf 100617059377319)) (lf 14698569923) (lf 3260687)) (node (node (lf 1269899) (lf 119858042454088) (lf 1269899) (lf 1269899)) (node (lf 132503030849705) (lf 5534689831825006821388) (lf 132503030849705) (lf 132503030849705)) (lf 123159933730974) (lf 3244369)) (node (node (lf 46731190542357) (lf 1144026463994478636) (lf 46731190542357) (lf 46731190542357)) (node (lf 13624713411) (lf 7674593214670058078230) (lf 13624713411) (lf 13624713411)) (lf 1621361843598295112) (lf 1143997877296545816)) (node (node (lf 18143888187405) (lf 8634103147273783115830) (lf 18143888187405) (lf 18143888187405)) (lf 129207314784459) (lf 7584161873) (lf 116557292945492))) (node (node (node (lf 1204363) (lf 5771722780) (lf 1204363) (lf 1204363)) (node (lf 128104984289417) (lf 8855464095949909688410) (lf 128104984289417) (lf 128104984289417)) (lf 12618104419557713788998) (lf 3244321)) (node (node (lf 1187975) (lf 136350717116502) (lf 1187975) (lf 1187975)) (node (lf 4228309031) (lf 6272568601973985820684) (lf 4228309031) (lf 4228309031)) (lf 7181475939) (lf 3375457)) (node (node (lf 84023517438318590189256710) (lf 1026943867054456876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377247941) (lf 7969786163542802956324) (lf 125908377247941) (lf 125908377247941)) (lf 131407411962059) (lf 11275395144)) (node (node (lf 1302683) (lf 1144046255204073530) (lf 1302683) (lf 1302683)) (lf 114362968260748) (lf 2023603) (lf 1080989264223535204))) (node (node (node (lf 10000375941) (lf 1117021358502264860) (lf 10000375941) (lf 10000375941)) (node (lf 3288703019) (lf 9372026982006338224234) (lf 3288703019) (lf 3288703019)) (lf 48933972287513) (lf 3375413)) (node (node (lf 3288473609) (lf 100060390408236) (lf 3288473609) (lf 3288473609)) (node (lf 450585) (lf 7969930265536739541004) (lf 450585) (lf 450585)) (lf 127558718603428) (lf 3506547)) (node (node (lf 48929945346057) (lf 918834384642572342) (lf 48929945346057) (lf 48929945346057)) (node (lf 113263053914246) (lf 8560262136579375169606) (lf 113263053914246) (lf 113263053914246)) (lf 827469) (lf 131950724382764)) (node (node (lf 1335331) (lf 128649974693960) (lf 1335331) (lf 1335331)) (lf 16040714443) (lf 2023607) (lf 83566776385560))) (node (node (node (lf 79791760533807327459983364) (lf 100066832891958) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 7674521149379438624776) (lf 11879702695) (lf 11879702695)) (lf 190221619183690) (lf 3309887)) (node (node (lf 1204243) (lf 112155286896684) (lf 1204243) (lf 1204243)) (node (lf 12819292335) (lf 7969714097152671875092) (lf 12819292335) (lf 12819292335)) (lf 16577847463) (lf 83571943637016)) (node (node (lf 7969714099905612644488) (lf 8265096208204882935862) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 57729259970569) (lf 140203907735759) (lf 136348770959418)) (node (node (lf 10773348923200854310916) (lf 1144050653250650184) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 132506252353741) (lf 17114718399) (lf 8412535036313332006936)))) (node (node (node (node (lf 548875) (lf 8855464059666025971736) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 9150611997831264501844) (lf 12282290339) (lf 12282290339)) (lf 1531272257522515988) (lf 3211543)) (node (node (lf 79174300680324) (lf 131952670539848) (lf 79174300680324) (lf 79174300680324)) (node (lf 132503030800529) (lf 6124985642184786214924) (lf 132503030800529) (lf 132503030800529)) (lf 139652608147614) (lf 3391829)) (node (node (lf 117108257235077) (lf 1053958868151468076) (lf 117108257235077) (lf 117108257235077)) (node (lf 14161600707) (lf 8560145016600784257046) (lf 14161600707) (lf 14161600707)) (lf 16712016101) (lf 9328492572)) (node (node (lf 2214846491) (lf 8855491097756464660534) (lf 2214846491) (lf 2214846491)) (lf 8634004080183119200394) (lf 132507191877809) (lf 1144030862913814612))) (node (node (node (lf 1597587) (lf 1008906378532012060) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 9372026973210245202010) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 48934106603593) (lf 3211559)) (node (node (lf 1302667) (lf 1144034163394855002) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 6125012663782550487052) (lf 105015642841255) (lf 105015642841255)) (lf 15369789603) (lf 3514795)) (node (node (lf 100615582834835) (lf 1080989262411497516) (lf 100615582834835) (lf 100615582834835)) (node (lf 1026937276964839618) (lf 7674728331454972461094) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130857656139978) (lf 128654135877738)) (node (node (lf 1318945) (lf 1026932871938015304) (lf 1318945) (lf 1318945)) (lf 5436465227) (lf 135255098540210) (lf 1117024658043895920))) (node (node (node (lf 13221666949) (lf 11274764332) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 7231754255613330292744) (lf 1433647) (lf 1433647)) (lf 66526963769369) (lf 3178809)) (node (node (lf 5436219409) (lf 981884780365135916) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 5903633724897170210836) (lf 34638576050203) (lf 34638576050203)) (lf 16040927459) (lf 3424633)) (node (node (lf 5972893717) (lf 1026920777310076982) (lf 5972893717) (lf 5972893717)) (lf 40136939708425) (lf 69826572574827) (lf 100064618414134)) (node (node (lf 11208532131) (lf 1026943867054456904) (lf 11208532131) (lf 11208532131)) (lf 1712209) (lf 136905708339416) (lf 83568655433752))) (node (node (node (lf 92918464454789) (lf 100066833121334) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819226795) (lf 7305793433487435923464) (lf 12819226795) (lf 12819226795)) (lf 14698569883) (lf 3162439)) (node (node (lf 10134659219) (lf 125351037042732) (lf 10134659219) (lf 10134659219)) (node (lf 17114325151) (lf 7969786154746709934100) (lf 17114325151) (lf 17114325151)) (lf 1108016365787955366) (lf 83571943768088)) (node (node (lf 972865490711117960) (lf 1008906378532274230) (lf 972865490711117960) (lf 972865490711117960)) (lf 57730333745161) (lf 16040943791) (lf 123154362794056)) (node (node (lf 125355601207458) (lf 9150593979034708475980) (lf 125355601207458) (lf 125355601207458)) (lf 1080987069898670284) (lf 3318163) (lf 1116976278525132824)))) (node (node (node (node (lf 1106053) (lf 100066832859164) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 1080987063388209238) (lf 92919941079177) (lf 92919941079177)) (lf 119311307415701) (lf 3326231)) (node (node (lf 385041) (lf 1080976072030158924) (lf 385041) (lf 385041)) (node (lf 483379) (lf 7231790286609372577804) (lf 483379) (lf 483379)) (lf 193520556769312) (lf 3359063)) (node (node (lf 954846693886673028) (lf 123151745466412) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1613893) (lf 7674755344256643710998) (lf 1613893) (lf 1613893)) (lf 16712016041) (lf 116557561364508)) (node (node (lf 4228112411) (lf 9372026953419035902006) (lf 4228112411) (lf 4228112411)) (lf 44535388921925) (lf 1085498367650955440) (lf 136348502523990))) (node (node (node (lf 872488965) (lf 1116992771199516700) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 9150639026026098540640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526963769431) (lf 3326247)) (node (node (lf 1433735) (lf 1080989266169692260) (lf 1433735) (lf 1433735)) (node (lf 135802505322663) (lf 6272613637970259607564) (lf 135802505322663) (lf 135802505322663)) (lf 15772442819) (lf 3309929)) (node (node (lf 819742003801809030) (lf 1117021358502264876) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8412670172895966150788) (lf 7674737355146901635140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1071985919098699946) (lf 136350717239416)) (node (node (lf 10805829785) (lf 116554004594760) (lf 10805829785) (lf 10805829785)) (lf 7449731147) (lf 8523800663) (lf 1116976278524887064))) (node (node (node (lf 319495) (lf 11274993708) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 5903624711100845686792) (lf 7449485359) (lf 7449485359)) (lf 136903762026649) (lf 3359035)) (node (node (lf 14026940557) (lf 1080963973643681836) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 7969669061156398088212) (lf 1564735) (lf 1564735)) (lf 16040927431) (lf 3219847)) (node (node (lf 88520954929301) (lf 1144014369366540342) (lf 88520954929301) (lf 88520954929301)) (lf 57730333745223) (lf 13503584177088541343790) (lf 1026920779927552054)) (node (node (lf 11476983971) (lf 1053967664244621384) (lf 11476983971) (lf 11476983971)) (lf 62128917192781) (lf 16712007896) (lf 1053925882802307096))) (node (node (node (lf 684626317392527492) (lf 1053942379637981238) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040583343) (lf 8560172030501967134728) (lf 16040583343) (lf 16040583343)) (lf 15101288655) (lf 3293511)) (node (node (lf 10403111059) (lf 139646433034284) (lf 10403111059) (lf 10403111059)) (node (lf 12819243169) (lf 7969885233938512265236) (lf 12819243169) (lf 12819243169)) (lf 1108016365385072806) (lf 83572212318232)) (node (node (lf 85232590957989897410068490) (lf 8634058111277509328950) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 99740291179273090748661770) (lf 17114718383) (lf 131948912115723)) (node (node (lf 125355601207428) (lf 8855491109851092566092) (lf 125355601207428) (lf 125355601207428)) (lf 1080987069898653840) (lf 3211529) (lf 1008889885857742872)))) (node (node (node (node (lf 1597573) (lf 100059182366748) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 1080992560946430038) (lf 128104447402121) (lf 128104447402121)) (lf 118761551593620) (lf 3375389)) (node (node (lf 647199) (lf 1008922876038611028) (lf 647199) (lf 647199)) (node (lf 100067571941522) (lf 7969660049559096819724) (lf 100067571941522) (lf 100067571941522)) (lf 15101206689) (lf 3440987)) (node (node (lf 30238650343447) (lf 139646433148972) (lf 30238650343447) (lf 30238650343447)) (node (lf 97926681115941660810297348) (lf 7010483408616565243930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905372803241) (lf 136348770959388)) (node (node (lf 12819112095) (lf 1117012562409111610) (lf 12819112095) (lf 12819112095)) (lf 114912724082885) (lf 679987) (lf 1144034161448697946))) (node (node (node (lf 9463472261) (lf 139646433034268) (lf 9463472261) (lf 9463472261)) (node (lf 128654538793098) (lf 9150666049822886068324) (lf 128654538793098) (lf 128654538793098)) (lf 53332287332425) (lf 3211569)) (node (node (lf 1695919) (lf 1117024660258488432) (lf 1695919) (lf 1695919)) (node (lf 1107989974220161190) (lf 7010528436916257636364) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 13134550210374361710628) (lf 3309935)) (node (node (lf 18143619768329) (lf 1144050653250650156) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027628456416746422278) (lf 8560226106682844512324) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 876589) (lf 116557561364524)) (node (node (lf 123705863905425) (lf 1080980466318344264) (lf 123705863905425) (lf 123705863905425)) (lf 1712335) (lf 2040055) (lf 1026913084218572824))) (node (node (node (lf 1368199) (lf 128654135607340) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 7969660047360073564168) (lf 4228243495) (lf 4228243495)) (lf 136354006204568) (lf 3522875)) (node (node (lf 11879587985) (lf 123151745237036) (lf 11879587985) (lf 11879587985)) (node (lf 11732696719070832541726) (lf 7969687075554907602964) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 16040878279) (lf 3408255)) (node (node (lf 88520954912905) (lf 8855355989767643299894) (lf 88520954912905) (lf 88520954912905)) (lf 57729796874309) (lf 132507192090799) (lf 1116992772475125814)) (node (node (lf 15235113123) (lf 1080992560946430024) (lf 15235113123) (lf 15235113123)) (lf 101553901350691461298454544) (lf 210015244697662) (lf 819738699897421848))) (node (node (node (lf 221195) (lf 128654135607354) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 7674755336560062316552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 17114603679) (lf 3244363)) (node (node (lf 14161240211) (lf 1026932871938015276) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 8560262109091584475156) (lf 4765294659) (lf 4765294659)) (lf 66527500738633) (lf 981868290979348504)) (node (node (lf 981871590588432522) (lf 8412724203990356328502) (lf 981871590588432522) (lf 981871590588432522)) (lf 120410416455883) (lf 7584211025) (lf 1026932874555457612)) (node (node (lf 1324087979878400006) (lf 1026937269984608340) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 6107619411) (lf 3326217) (lf 8412634115505134338072))))) (node (node (node (node (node (lf 548869) (lf 1116976278525362200) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 8855446078252865290324) (lf 11745435815) (lf 11745435815)) (lf 14698569875) (lf 3293455)) (node (node (lf 1400971) (lf 123156577386568) (lf 1400971) (lf 1400971)) (node (lf 16174686383) (lf 5682263784414951669772) (lf 16174686383) (lf 16174686383)) (lf 139653010899102) (lf 3293521)) (node (node (lf 5704458261) (lf 116554004594732) (lf 5704458261) (lf 5704458261)) (node (lf 14161584323) (lf 8560036930209727168534) (lf 14161584323) (lf 14161584323)) (lf 1621361844068098120) (lf 1143997877564981272)) (node (node (lf 1279039888305635348) (lf 8855464076158700388406) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 129207314800843) (lf 62129454063665) (lf 981901276328181844))) (node (node (node (lf 1335435) (lf 123151745122332) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 9150612001129799385178) (lf 792726454291169416) (lf 792726454291169416)) (lf 12618104419557713788950) (lf 3277089)) (node (node (lf 1302673) (lf 139649252048982) (lf 1302673) (lf 1302673)) (node (lf 4228309015) (lf 7231799293808627335180) (lf 4228309015) (lf 4228309015)) (lf 1876195) (lf 3408225)) (node (node (lf 84023517546404981246148614) (lf 1080987063388209196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 117111747289221) (lf 7010528451209908797478) (lf 117111747289221) (lf 117111747289221)) (lf 131407411962027) (lf 11275427912)) (node (node (lf 12819095703) (lf 954875276826345544) (lf 12819095703) (lf 12819095703)) (lf 112713499443340) (lf 1859795) (lf 1117018061242564708))) (node (node (node (lf 11074117765) (lf 1117024657037197340) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9372063010803357253738) (lf 24741897609229) (lf 24741897609229)) (lf 66526426865689) (lf 3391797)) (node (node (lf 5435957257) (lf 918834384642424876) (lf 5435957257) (lf 5435957257)) (node (lf 991287) (lf 8560226075896518934540) (lf 991287) (lf 991287)) (lf 1044961022799544484) (lf 3252619)) (node (node (lf 5972893719) (lf 954863182198407222) (lf 5972893719) (lf 5972893719)) (node (lf 44535120453701) (lf 7969930299621600002122) (lf 44535120453701) (lf 44535120453701)) (lf 827437) (lf 136348502523948)) (node (node (lf 2617548835) (lf 131948912230472) (lf 2617548835) (lf 2617548835)) (lf 1695943) (lf 2039929) (lf 83567715909656))) (node (node (node (lf 9740205138888510980100) (lf 100066833006646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 7969669054559328321544) (lf 12819243183) (lf 12819243183)) (lf 190221619183642) (lf 3350935)) (node (node (lf 1543675923) (lf 116553870278700) (lf 1543675923) (lf 1543675923)) (node (lf 12819292319) (lf 7969732111551181389844) (lf 12819292319) (lf 12819292319)) (lf 16040648871) (lf 83572212072472)) (node (node (lf 972865490711134356) (lf 8634031089679745056822) (lf 972865490711134356) (lf 972865490711134356)) (lf 57730333810761) (lf 140203907735727) (lf 112155286896647)) (node (node (lf 125905424130211) (lf 8412670172889455689804) (lf 125905424130211) (lf 125905424130211)) (lf 123709085556881) (lf 140204243271870) (lf 8633895965198249279512)))) (node (node (node (node (lf 286739) (lf 9150638986443679940632) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 8855491114249139077204) (lf 12282355879) (lf 12282355879)) (lf 1531272257522401300) (lf 3227927)) (node (node (lf 112159850864778) (lf 136350717116488) (lf 112159850864778) (lf 112159850864778)) (node (lf 16174686353) (lf 6272559594774731063308) (lf 16174686353) (lf 16174686353)) (lf 1843297) (lf 3424597)) (node (node (lf 83572884127876) (lf 1080980466318344236) (lf 83572884127876) (lf 83572884127876)) (node (lf 15235342531) (lf 7453367393773962166294) (lf 15235342531) (lf 15235342531)) (lf 15638241449) (lf 9328607260)) (node (node (lf 2214846487) (lf 9150639002936354357302) (lf 2214846487) (lf 2214846487)) (lf 8634058124478226456714) (lf 132506789224625) (lf 119856096297046))) (node (node (node (lf 1597603) (lf 1026920777309929500) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 9372063002007264231514) (lf 1400875) (lf 1400875)) (lf 66526426882133) (lf 3227943)) (node (node (lf 1433739) (lf 1026943871617892448) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 6272586616372495335436) (lf 105015642841239) (lf 105015642841239)) (lf 1925347) (lf 3391845)) (node (node (lf 100615985504407) (lf 1117018059967332396) (lf 100615985504407) (lf 100615985504407)) (node (lf 954875284410613892) (lf 7674737338654227218470) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857656139946) (lf 131952670539783)) (node (node (lf 53328528777241) (lf 1053954470104891464) (lf 53328528777241) (lf 53328528777241)) (lf 5436465223) (lf 8523817079) (lf 1117024658312331376))) (node (node (node (lf 13221798021) (lf 11274879020) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 7453115184498247565320) (lf 3288719403) (lf 3288719403)) (lf 66526426767385) (lf 3227961)) (node (node (lf 9731940489) (lf 1008906378532012076) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629418) (lf 6272568606372032331796) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15638225095) (lf 3449251)) (node (node (lf 2214797321) (lf 1053942375476953142) (lf 2214797321) (lf 2214797321)) (lf 48933703852103) (lf 69826572574799) (lf 100064618528822)) (node (node (lf 11476967587) (lf 1053965465221333064) (lf 11476967587) (lf 11476967587)) (lf 62128917192783) (lf 16712122600) (lf 981868287690637336))) (node (node (node (lf 92919001325701) (lf 981884785599922230) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040452267) (lf 7453367386077380771848) (lf 16040452267) (lf 16040452267)) (lf 14698504347) (lf 3211591)) (node (node (lf 10403094675) (lf 128649974579244) (lf 10403094675) (lf 10403094675)) (node (lf 1144019320927797406) (lf 7305793440084505690132) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1071984269831225510) (lf 83572212203544)) (node (node (lf 1269787) (lf 1026920777310191670) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 140203773485263) (lf 125353654517832)) (node (node (lf 1026913085091496068) (lf 8634103159368411021388) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1008921229322190992) (lf 3350935) (lf 918817891968155672)))) (node (node (node (node (lf 1138821) (lf 131952670539804) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 1117015860944044118) (lf 128104447402149) (lf 128104447402149)) (lf 118761551708356) (lf 3195163)) (node (node (lf 647185) (lf 1117004869049188428) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 7305577262904345001996) (lf 3959873587) (lf 3959873587)) (lf 1585320401054597152) (lf 3490135)) (node (node (lf 116558232961156) (lf 125351037157420) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505183301) (lf 7969930271034297679894) (lf 55530505183301) (lf 55530505183301)) (lf 136905372803301) (lf 9328836636)) (node (node (lf 4228112407) (lf 112155286896698) (lf 4228112407) (lf 4228112407)) (lf 44535388921869) (lf 132507124760752) (lf 139647305891926))) (node (node (node (lf 1409359877) (lf 112155286896668) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 9150666047623862812768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 66526426882121) (lf 3162411)) (node (node (lf 1695879) (lf 1117018063188721764) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 7010483400919983849484) (lf 135802505322647) (lf 135802505322647)) (lf 1876069) (lf 3342697)) (node (node (lf 819742003734659206) (lf 1144042956669141036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026937276964839556) (lf 7969885260326791331908) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 925803) (lf 136350717272184)) (node (node (lf 123705863954585) (lf 1008922871206674504) (lf 123705863954585) (lf 123705863954585)) (lf 7449731143) (lf 8523800631) (lf 92369177640984))) (node (node (node (lf 581639) (lf 119858042454060) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 7231790284410349322248) (lf 3154468903) (lf 3154468903)) (lf 136904298930329) (lf 3391803)) (node (node (lf 10805715081) (lf 1116992771199516716) (lf 10805715081) (lf 10805715081)) (node (lf 69823216705591) (lf 6125012668180596998164) (lf 69823216705591) (lf 69823216705591)) (lf 16040927399) (lf 3416479)) (node (node (lf 88520954929289) (lf 8043699250522946633782) (lf 88520954929289) (lf 88520954929289)) (lf 48933166964745) (lf 16175194347) (lf 1053942377691824182)) (node (node (lf 12013854883) (lf 1080989262411497544) (lf 12013854883) (lf 12013854883)) (lf 62128917192777) (lf 2089087) (lf 1080947480969183256))) (node (node (node (lf 756683911430455428) (lf 1080963977402253366) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1450033) (lf 7674737322161552801800) (lf 1450033) (lf 1450033)) (lf 17114603739) (lf 3342663)) (node (node (lf 12013723795) (lf 954875276826345516) (lf 12013723795) (lf 12013723795)) (node (lf 1450145) (lf 7674755343157132083220) (lf 1450145) (lf 1450145)) (lf 1908841) (lf 83571943997464)) (node (node (lf 86871821664394) (lf 8855419040162426601526) (lf 86871821664394) (lf 86871821664394)) (lf 99740291233317385855918090) (lf 9372026984762365821102) (lf 131950724382792)) (node (node (lf 1368103) (lf 9150639015030982262860) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 3227913) (lf 1026904284635660312)))) (node (node (node (node (lf 1204359) (lf 3892674588) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 1117021358502264918) (lf 97318121808009) (lf 97318121808009)) (lf 48934106488855) (lf 3391773)) (node (node (lf 647215) (lf 1080980470076670036) (lf 647215) (lf 647215)) (node (lf 303125) (lf 8559955859918876213260) (lf 303125) (lf 303125)) (lf 123709622460577) (lf 3490139)) (node (node (lf 47830836387863) (lf 1008926169741606956) (lf 47830836387863) (lf 47830836387863)) (node (lf 117111747289283) (lf 7969714100451206758426) (lf 117111747289283) (lf 117111747289283)) (lf 1117024664621449384) (lf 139647305891868)) (node (node (lf 1319071) (lf 1080989262411497530) (lf 1319071) (lf 1319071)) (lf 114362968260804) (lf 1666396739890462770) (lf 1117015861950873696))) (node (node (node (lf 10000343173) (lf 1117009263874179100) (lf 10000343173) (lf 10000343173)) (node (lf 128654337392778) (lf 9372026978707803340900) (lf 128654337392778) (lf 128654337392778)) (lf 66526963769429) (lf 3244337)) (node (node (lf 7600842271574581133446) (lf 1144046258022760560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974220161174) (lf 7969759128750899150860) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 128108474425541) (lf 3342703)) (node (node (lf 2214797335) (lf 1026920777309962294) (lf 2214797335) (lf 2214797335)) (node (lf 12027664485213765386246) (lf 8560262135479863541828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 925797) (lf 9328836652)) (node (node (lf 15100813465) (lf 1117009263874179144) (lf 15100813465) (lf 15100813465)) (lf 16040730831) (lf 16712130743) (lf 1080956279747117080))) (node (node (node (lf 1630343) (lf 131952670539820) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 5903633718300100444168) (lf 7449468967) (lf 7449468967)) (lf 136354476007576) (lf 3162431)) (node (node (lf 14027071633) (lf 125351036928044) (lf 14027071633) (lf 14027071633)) (node (lf 11732696719070832476190) (lf 6272613642368306118676) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 16040878247) (lf 3441023)) (node (node (lf 119307817394325) (lf 9150503894947532996662) (lf 119307817394325) (lf 119307817394325)) (lf 44535120437257) (lf 17114734831) (lf 116557561364538)) (node (node (lf 1351717) (lf 1117021358502264904) (lf 1351717) (lf 1351717)) (lf 123709085573325) (lf 17114783983) (lf 7527091320773662916632))) (node (node (node (lf 352267) (lf 112161460944968) (lf 352267) (lf 352267)) (node (lf 1369155862660497424) (lf 7969930263337716285448) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 17114554575) (lf 3342667)) (node (node (lf 7748434236364146507923) (lf 1053954470104891436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 5903651740395191353366) (lf 5033730115) (lf 5033730115)) (lf 66528037642313) (lf 1026904287253135384)) (node (node (lf 18143888236565) (lf 8634085132875273601078) (lf 18143888236565) (lf 18143888236565)) (lf 129206509478091) (lf 62129856913489) (lf 1053954472319729740)) (node (node (lf 1324087980348203014) (lf 1053958868151484500) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 14698586323) (lf 3162383) (lf 9150503878454858579992))))))
set_option maxRecDepth 524288 in
private def p25008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2241c5409181060242108c05d04210e36044838c8473021c11c423b810e08ea11ec08704792d560438b54847f021c11f413180b604c209ac05b026904de02d813680f7016403d408f8106023a099c05b026505e6042817882ef02140bb417b810a05ea5d3c5bd174d2df61858b7c98eb036c5b14b6f80862dba639c03d019e01d25ebc275180d05560cd805b02aa2f5a046c083011931c602d819b02ae04c2637c2531863032413c46378c6e08d231ec2a50c5d18e631e8638983b065402a82ab183930b60cf849b03851996351866498470314618462f84ba01540ca8c2d0c5e2f2a319cc230c652f561548bd48c5f18bc36386608cff199c33f4b8f80822e3a636c085034a318203bc05900ed2d960208b6498d7066c05f4c698796312a633c1cd03dd2d5e0438b5698cb010c5ae460581ae01d2050c6050141318e07083bb017d31860708c5f877a02fa62ec22500ed316e0288bc698b3160c1ed4c5780fe300262ac66d0be517b602880810bda310260bcc170365314e1808c3a83f301440a78063000a07e2315c62b0141314612b8bca989f03845f3466f8cde19ee36a867a97cf021c13180be871f02241c745ff80a202842ff86d30be6019c0028c328ce302845f381248c0702842ff86030da61b1c2f9867100ca001c19d4c4d85660bba1c8c0890721312e02e8265017d31261de848c988f0aac5ea4c458556300261cc0c5076630e2620c3ad00a20c046204c4380a231061a9833c987b30f40504c3f8d020f6a5e7cbcf014130f630185f700cd182630480a09877148c1bc4c3986b217ae02885ea986f17fc0504c35814217fc3698bfe986707d40fd4c3182862f52617c0510072018a616c2cd05b530ae2fb863e985304f4061825117ab01445f786a30c6607e4007800517a92fbe02885fb0c262fba315c62b03fd198e35d8662984f163c1484c2580b606a409946778cce19da611c6a30c3530860e781ea8c0318040504c1f839a07aa60ec0e9024508ce166823298370ff42334bc180ba2f0260cc6dd0caf1b5c32b4c1797d218925f2c08301a62f9260ac1bf0941304e13282108be317c43484bc184ca2f02608c6dd0d371b5c34d46078c0e02825c1c6970d5a1b82346c6d70d1918de31b8b8304f1303e2da85dc981b068c1774c0b85921f9a36cc6db0db22eca604c15700f1301e1df80be978b029c0568bc4980b1b4c31b4b8d80822e32601c6c70c5d17de36385f69803014c0508be702552ffe31d827e8cab1b6c32a4bfd8c7218f413e4bf3979209f25f2c04701192f8636a86388c572f9431745ef80aa2fca2f6c677014217bc30445e98c5618cc2f485ed0be619d45f04bfb8c0602822f5c0a10bfe180c2f485eb0be619c45f0cbe100cd2fe6363867097ef18cc351867497eb0f0c2464bf3839607ea5f8c143178d057601f815c8c1f014c0628143014217fc30185e90bd617cc3078bef80c6000c0914b6380822d8a31ec6d50c792fb604483b9017d2fae5f380a097c72f8c0504be98d8e183a5f3c60f17cb1b1c3014be38c0a136409146418bda19025f0c0070679182e369860a97bf014c01c80c3027a2f1e03180a1178e17ca30cc6bb0c312f465e8862a97bb064c091407580b201d25edc6d30c5501ce02c80728c2f1b5430b466d8da619b25e7cbcf0c0d2f660d880a1178e188a5ebc0ed0261184630886bb0c612f56091806317a7182c5e8c6d30be52dee0448b7a979f07e45e6c5ed0c6507d631980a10bda181a0f6c1ed003607d20bec08502f92f2e0e581f882fb03d40be4bc9814218ec5e3c6d30bfd2f16022808c9787029c05482ee97830734108407980b201e25dfc5af0bb62d4e5a985ca977b007401781ea9777010c5b04bb9810a05f25dbc55f0bcd2ed622483d709fe1b320ecc1d703b216b22f8c5f10da12ece2d785dc8c8f1b5c3234bb183a200c25d7c5b70bb9191636c86db0c891b0e361859e975b0fa42cb468f8d9e1a3a5d5c5bb0bcd2ea6288869f8b7a173a32dc69f0d5a196a34cc6db0d312e9e28885cc974b119c2cf869d0d9e1b0a5d1c68b0d2b1b6c34a46498d9e19225d0c28f050e02fa5cfc26d04712e76135823a97370c941cf4b99870a0e7a366c5cb0d53124c1fac6cd0d9e1aa21f6c3ed01560fd25cbc42d172b0fe42054b93803200b41974b91839e08e25c7c05901b2087c0394b8d80b2088c03c4b5b86162d6a5c5c08907820c2c1c84b89971229fc1a88a7897132dfc540835514ed2e1e13e8b858c562e0e369863a8cbf1b4c32f4b81815602ec0e14b7f86ce0d3c53d434580be0d120aec05901ae057403a44d98d7618420e9c4cf09b216b20e8c1d103a616b25bec05f07820d125bdc3c307212db602c80df16d92de62c8859916ef09a45bac3cb017d2dce0cf848496e316f42e94b6f81ae01645b6c16100e92dae2dd85d096d312741de83f296cf16f42e84b6580b2036410f807696c70164111807696b702241e0838a890f02241828b5a8907121c05d848296c3016406d807696bf067c24e83bd09112d7602c80db00e92d6e1ce83b907152d661dd834496af09bc11e4b5583aa08e2357c6d70d5d2d4e3648b518db61b6250ac4570ba105e607e8178940f2d44503842f14292d4621a843f14012d3e200840300612d361fe846492db2d2c4a4844912d92d2e21a8437129527b61e983d713d9) (q (ReplayFast.packedGroup 6 0x21c64d80830052005c55b4aad95460aa4556477d8a921df257fc5a10a652b7e57f8ade9aaf0a2c58dc5570b252bfe163875695bf0b1c39c4ab786660e9a3a0c089010e151429d874119361d0a0c1c183156e0b34041808516362ada55ac18515fd1e76044808307ca0e920c1c0870f3a2ad40c0818315bd2ad63ce8083010e2a3c0bf8ab49aab13dc262477d8112021c29e85470ef9354e1fd840c9a9302240428d489aa30fe4218840c974716e40908431020a109c5d1840c9a9b192c3494d4987fe11ca58dcad705562b2c57f818515452c6626685ac95af020c0428b1915ae06145564ad989f61de23cec083010e02145578b1b030a2b623a8c79d05ae1d42677c3b319dd1dfe04480870a6e150429f877d8efe326c3be4b1d8112021c65f4ae195b61ea42a1874295b714dc29e87448f471e8c29f85390f511e8e3d185370f492ade041808515b635245708183156d2b6e56d8b1c8eaf0224043853d0a8e35343ab4d4f87e60e926a6cc9b0ea9352e2ac8596999702b46654adb95b606145584d4982fe06045494ab983062ae26a3cbd3024535160ed81dd0b5919be1d98301068619bc1bc4d438936122a6a0c3b506020d0a69fc0dd033a02fa69ec0dd1a77067c05f4d3984c62e4269bc0d7008201ca36cc6d90d9134d61cb83951529338e671833a828b2a740a28a849823304423340d181be034454d4ae984a209545744d33810e09b405f40e781ce03a4543467180a619c2698c04f006134be2e285ac9a5b02ac05485e50aed08d612781c9048208d2695c3b7067934a600d80769a4f160c13f4d25834203d409b4beb831e2fac0944d2384ca086414846df87f210ac206411987f210ac607840d0d1e1b7a077c0ef02ed044e08c8019022534861ff8416866f09bc5c8432d865a007419b4d1f860a0cba68ec3ff0831346e1ff841a9a2b16bc25483851a2a14b268cc3ff064a106a68bc28b0b2534562a585d8860f169c26284c3009e0c1c1974d1387ca344614585989a1f0e142394d0d864a1322685c3e509413426254852c9a0f12b40184d05895a12ac0184d03834605da680c567017d33fe07d817699fb09b45c84cfb8952131267cc29505a530361368c0c99ef015433a8bf9179a2fec00581fa99eb02041da86ac99e7020c06880be99e300640f542e3859a0b8a1c7c38f07220c141d44cef86020d64676c33d18aa019a675c19f01be317a674c03b018a0d940334ce7895e14b2672c03b069a0cf4671cc5500c9338607a8c7099bf068407a817682f311b40bc4cdd8afe154a66dc221184d3366153812299a303640218cd099af13041984cd586ce17242834bfd848207245fe4bcf852202f41f844e380fa015412e8195179d137626e84e30b590c3e1558c76861b0c3c18685ac99a72f440fd4cbd855632f460e4cd1844a01da667c3fb08c933360e38c2f17a20802665c025026d33261818b58998f016c0d380be998b15e42a94cc3802e01da660c4a9098532fe2ac8530997b184c5e68200997709a42c5829099730a946284c6b80b631aa65bc2670356318264ec1ab193932d62bb8cb3895e14ca658c49107b1156e2ad80be81db03b409b4bd7834e016c5eb4caf826632b601683449957010403b4ca998a60cca653c1a70265329600c8074994707ec009833c99430f1c6484c9f84a216042a94c9d84ea2dd264dc4a90a65326625784f0992f0f1c1a24c9585522f72649c295059d32461818344991f0c0c1974c8d805e0cc25c3c6ad0c1217cc33b8b869917321c2fd4c8986d201aa5c3c067000e0cea335c2510b022e1c0fd431d83f618b431a866b0cee1adc18e833f085e141261fc6ad187d321e320827e990b0a8c09b4c8383a207ca640c5f700cd31fe17e833c98fb03b40984bfd849e2ff411a4c7b98061a1263cc2a918a218445ee4c6389820cca067c0cf00ed18de03f82410c6d317602086048c6f072431b4c5386120c1c2d64c4380c62f4c5ee4c3b8d56124a61cc0df07dd30de0208074986704f45ee4c2981aa023215dc2bb0b4a0b0a5efcbf706792f2e2e482ca8c6f093c31b4b8980aa30ca315c0550c5507e606181f896ff020461c45ed876617b22f4c0570bd11b6e0c78bde846701fc11946d784a609fa36ac08118751b4e0408c528d9f015c5e546c789ee2e22362c05f18b91b0e02f8c628d83063c61446bf875e310a35ec36916fd019e028806680c70144031406980a201a2032c05100c901ae028806a846b01fc11a417580fa05d219fc057067d0cf602b833c86eb02041ba433b80ae0cea1a1c05706850d0602b834083fb01540fe420180aa08020fdc05503f507fe02a81fe8257014c095412580a60492093c053024d04a602981288247014c091437381020dca1bbc08106ed08de03f823686f302041bc46b98d9e1b0a30fc6d70c3d1ace36386b28c9f1b1c32746ad8da630da33cc6d30d7119a636986788cbb19a432e464b8cd2192a355c6ad0d551a5e35686968d231ab434846bb8db61b02333c6670d7d1ade33386b68d13199c34446a38d461af235ac6a30d69194e35186528ca31aec32846278d76189a335c6d50cd518a636a86288b3f1b142cf46c18d82167a63bc2cd032a096416d4c5180aa31425eec0e900a62f72609c05d18252e760438b9c973f021c5cf4b91810e2e425acc05f16b12da606f8b688717) (ReplayFast.packedGroup 6 0xb0260fc041183d2f061098bc09adf0bf419f4d6d826a03b40b64d6b848231ba3afca6b0ebd359e0a18068963f071c1004489879606ac2f284889573012c08b4a5394a62ae42a0853f13dd2ae65298a390a8a27d2529c5370a7614e44f8490d921a150c5074185830a2ae458f414d829a294a57fc4fb1acd2b5e1a98b268d8f2b5c36346bd95ae2a0435e8a8295af2bfc56b4119821204626b4c8891acf13fc45b47058e0a2efc3814d65813e027410086110251358e1aa81fd0c6218d426c86771ac304a404e83409abf071c12e820083df088426081cf03dd35460d280ee9a3f12cc0184b538b5e2d4c2ec4ce585fe0e541b94b9d83aa2e72669c25d054a18aa665c0fd08e22ee2640c0d700f5318e0a780c300c531361e1846f0911311e25a83830a5930ee024808c95ab29740a18ad497b3010c03a478781b21e1a5eac01d06892ede1fd840a974b071c3b24ba389322cbe2318484965b11bc5dc4ab3831e03243384185830a05fc5594b29873a121c68e832e964f2c9c1af836516852c9e59a836b16712c4e2618b118b4e106a568c35115a12c2e00f8015022e114c0874b0985561b02582c4a7098517c62f885ca95ff0d5c1a9835916912bbe0e58b8895bf095c2f74a7d80220d0a2e6c5bb0b99294653e839914a12b5e56b836906d62d1256bcb4106da2d0a568c34b14e12b3e25384c4959b147c25384c8959719ec31644f384ba311a277c4f30b4213ba561c18f15092af6011801518c52ade3058122956316bc2ec4aaf870a14b2387c5c10e1d2a9e14f84bc94d7004c0028cec94b316ec2e74a5780be295c1a9835f15dd295e02f805914b20d1c52b473180b6016453542c38d3e2a9c39882c2954f145439447318a2a144439283d70e612a9617e8ce485870b0c5b34a5f828e297a161c0b701660b0c2454a6b94c629ac0a48aa3827e294a535c05b14c6016452aca5f02762952531c14f0296050c5664a618402184409547b18bba1e6661d86e08f2f16fc2e7470f80be01742af84f28dcb1c3c37242c385861e5c2dd85150b9d1e5e3c5878f8e420b1437442c388aa0b0a3c6c4a709e10b0e2dd85cf016e0294161851107e50b0e2dd85cf05862eac3c782e90f191e3e2dd85cf00be017402c8023002a1e5c5978a6b0a2a1e3c392479780be016c02c8023002a0aa45328b130a1a0ccc588834d0a2a1c923c6c5150e410b0e2dd85cf00ba016c2f282c30a2a1e34390478f869a2cb428683328f1b01743c682a705522ca23c6c05d00b62c141528b0a8f17017402d82e905751e260e38675179a1ad40fe82c70a091e1e112807a8f07006c108477b8a5214ac275476584a22e223b0c14317a91d7e2f481fa8eaf056c099475185fa0d2419d474b838e1d2612f81fa8e833204342473d808601e239dc4af0a691ce61388c4c8e470c141c5471f83222f6238dc5c30bcd07660ec82108e33064c074812a8e2f0c4c2d64715809a0cc2389c38f07491c460b782d08dcb1b9408486f88e1f040c08387128e1b016c0998025017d1c1e14b817117491bf60ce8d328deb16bc2e543378952326c19b852c8ddf0e141d346e7898a130c0278d1e8cb3114c68e43a18092024219ac4550ba1060e6698066820b04140c18765058e1d2a0c1c10503061d5c2e785150e450c6e34a842683071d2c387876116ce114422b875f03061bd2082c73907420c6c082873f16ce1c3422884570e7a1bbc0c1c3f91745041639d8ccb015e02b404381050e2e060c38d82310cb217442dd82ef0e3e0b5c19a46598146009400b808708a2115c08886e700ea0484567814b14c1060e38b80a3011200a40128017010e326c0c187190ba2114422b871502221b9c38880750666048418c8ad10296298a082c73b199602c4056810508c605c432c85d10b76123232cc025002e114422b811109362a9a082c73b19961c1c32c82310e82060c2e88451156e04120c1c089010e2bfa082cccb0106009400b84570222060c3c787870ef61bf4045810502422a120c1cccb015e02b423b82ef0936060a3a0c089010a1e643c98d4908e61e241fb85a31746174422b87008e0f0b5c3a487410112021423b84730f2e1e341fb85a31746174422b87068e9335242288b6b0ea11d0616a873b005200943a884090b761d0424d85d08cb31cec14b8ccb015e02b404382cf0cb21a3c19a82ef0b7611dc2e8878f08a2115c3c386fd0e3b04146a84335964e0aa4584431b87421ce456f87490e3a0c6c3a4879d0a861eba18dcccb015e02b40448083010e02143c1808b154a08c43d58c9b06361e6c0b88aa3054e12bc55885350ad20bba18dc7a70f0602bc05680830052005c6a484770f160cd417787b106360b5c5614aa5999602bc0568083010e02145578aa502e20a9c3cd8abd08ee0bba1d0cadf07421d24659853d0f552ad62e08bb6955b144c1084aab9a9202c40568484954f02140418aad15ae0aa455a8aca8efb1df45558395154d1df61cb839916211cee39d869e8e83009400b82f90306045c08784550baa05ac6688416874302c405683a109091cee05780270a2a08421d0cd490eae173c1d0877d0e821cea3bec5cf0efa0e8605880a30112020c01480170a2214341f9833307411d5e05880ad0b76122a39cc7570e7135762288b669ab702c4056848c9ab306fc0b34cb38112021c6594ab78112))) (q (ReplayFast.packedGroup 6 0x397a55dce4d1b6d09260448e50848f09245988ac1048e2c92124cabb0482092455f4abb9576090c5914e63877a122a730c5a31bdd397e5be84ee9cbb098c134852e9cb712a46da85571a7214ba72cc263047138860538e209caf06840994c21895213146108e55809e130a58dc50b16352b5656a814b0276299a729c1a3177133c60158cf09ca30c140184db79a1212a471e801b005e36da727c12500121ab2188c3110715391e07c8136994f0b0465382bc93f727ec2248e469c63029c71849c1938211ca726c4a91a1214cc0e78e3c9c970e246844e499c3211ca723c947129610fc4a94cf38b3233cc2c94e458b8a280c2d64e439b0e058a402c23f1c7a34223fac8050fe939061608e3f81f216b271ec5330aba08e2473c8eb087e239a610c4a90a6630842624a038532280a71dc8f3125210f44884d4f835205aa679c3bf07dd280e14d803093ff0ef41f749078b560af2301cd4f12d5122602b86028873122421c40f181e203cc2d6480185360af2222c19f19e510e60d482ba886309a42f3438f887238ec222843113910dee1d2838f06f62dea227c443089e2002474c907088610bc4744907920e10dc47349c5938a26ec21b89fe8873280c4018439137d38ee3fd842d100d1f0616287c0944716bc2d88a229c7316bc2d989949c6f168c20b4e35845630dc1144e3389fa13e44464c118b6a0ff460885d89c6302ac2464de587ce0f7c05f4d1f858e37924b9c2c712e52e0e2588d1e884f2e0c2134e2f889210d4474459d8b3a119a716c11b05750c6e18d86c890f70b1c43d4e2b8a8e14e449a4e298abe164c65b85909c4f13dc34f492b925614dc29e8539125936e65168c1b14452eae1e58baa93df36e44f74e258986013c0f54e238156122a710c0bb07dd371635386dd1b89387e22d85d49c3b1a743478bb69b8b16d46e24e1b8d6a141270cc3c307192e5e16389628be316c42f88b969c2f129c2634e15803600bc1974d2f894e34ba709c3fb08cd384628c81e90995243648685370a7a243a706c4ad03ce13226c5c2c7128d353e4c1843d12a521ae163886a942f0b1c43849fb92ca110c4a549c18786122a4dbc0830112028c0588d4e8d8f26dc6c586c71c1926de4db89c1142d26de4fd8a09086e26da4e0c42f08862702707c34509dd285e4e9842d142d38365018433137d382e02c805d0455382616a82f89c0f09dc17c4e058a9a2d4a402c44d086a11243f947f58fea10ec22789c08feb1fd421b88049c0702ac2424da59b4a0e9a700c75b058a1c0a6ffc2c7181537f61928dfb860a0e32522c2c7148927d64fa853d0a6e24ea3edc2c90fb523fe47f853b0a7a14dc4804a39947214f429b89389bf337dc29d853d120537de49a854913ed37d629e853711a937ce21a8799156137c62e28209094e143c2764977858e25da6f7c4f109da37b61e4834492f70b1c4bd4deb886a2d4a6f4c1d103d5291616487e29473290c2a1893493eb29142a189369267146c52c48ff91fe27d42a4893291ff15042a188fe925728e42a1853f125528e651c85471265379e2e284b30b5937762d385a31bb9379616487e49bc70b1c4394de18a32130a6efc3d10925377610684f49bb70d9c1b08355166937561ff8dd49bb312b40f384c49baf129c28584c29bab105c68e83050e29374e1ff804f0096106a354c6a90de936b66d685ca955b13ac55684f49b8b17646e284929ba30b1c466471f81961c7a6e7c6b50ce92e965d28a8c9a0f006c6094697899613141948d068d2314642cc44258d561a5c34885b507f210926e6c5c5058136866d082a09b970a2c2cb4dc98b7e36fa6e3c28d050a02fa6e2c3cd0a9616426e1c3f908191c5e18887169b83145c2c84dbf8a3a173a6dec5c509d536e629c8db89b770f342cc49ef93de151c2a288fe93df24ac2a489ee9b7314f429d88fc9b6f0cbc2644db5894e142c2624db387720e324e2c42f088627126d8c30b07820e326d7c39d0772105c20083ff072136b6365869b169936ae05583909b530b1c43b4da7858e21d26d2c39107720ea21fac49507ea172a32dc2c7130d0b4e32d82d29b47170427a49cf86260c142614645887e110c4e745db8c8a176a0bec1a102f936862ce840c9b3f037c1f94d9d8a1a1a7a6cdc5bd09d51b1e21a8449136910962058425068e124a35ec6c70d79366602783328c93192434e4d9787c20f142cb4d6d9ada05aa6cac437177d364e08d84269b2310b44ef4847908e04245094beb80a62faa6c7c2c70f730b243dc4d8d835a0be26c5c43d087e10ac4e44c199832176a6c4ca430a7e28ea66bc04f19ad361e0d481369acf0d346b34d27819a349a171c25905c533761db8cdc997b097465e4c2384a2308a2f6c0c70bd92b5e1e68ad695a30d645684d3f84ce34fa6a1c19f1a85336e0708cda99b3065c66c423384b208ca6c2c0c90dad1b4e1d986d28d9f096c3674c1f842a307a0f7c04f03dd33961d68ce49a4705846404c4d834a3132596c1a516591ce60d387388d8b036469140cf81b21b1201ec03d019d05e60d2817896ab09ac5aa4d83808e07ca6c0c3cb04de02fa6bfc5b50bb135f628a869e99c70ba438d46038c0600040068ce29af729ac0fe4d798b5213c26bbc13d09e5359e17e803b0552359c2f9866d17b60cf404f81fe9aeb07fc5e880629ae70aa43a64d718b56) (q (ReplayFast.packedGroup 6 0x3a9618283329547155c7524a638a8a239252aca6315462952796c353068e29d23d4c35d16811e962ab85908eef0bdc3984743893217520c2c1851e5a1d0a3aec1bf05f11d0e0c2875d010e14e42a38ac10e851d7639581850eba005c01384f7051607cc7688f32830b06143bb47818f0214ec3d447778eee1d7427e84ff0f491dde3ae877709f21dba799c2c70ea932ce24c8e6295c30fe4217840c830b3c8c5704181830a06023d1ccb30f453cc619280829e5f077c74c4f2d89ee04140148017004e129c6da8e5103d53cae55a855f05e2164a3aec75d1e5302c401483448e770224043873a9e4f16942d484ea9c4f08241154b2789ee0d64593475d820a1d7427b84a713f608243cb87369af336d400b802703d5356e2d28d7899872a2c25d8a94974f028c661475d9ab61d745d380af015a022404284f708e6168c2d384f105de08242e787369ab71d746ad4ba79c4e2e9a782cbf906792e9e27b81050b8a1cdc3d7c20909e216a415e475d89ee29643d38ba70eba1ebc6714ba78546041256cc5c1095e3c123d7c55f15b21eba2e6c0b1015e17345d38576853b00bc016829c96230c945888d0c9e4b00b42028ed39da611ca791c0870112326a60bc2a9182d3c861e48c6a9e3f11bc5b94f1d8be6018a41dc109107520fe083883e850b0a14102822a9e3739bc2c84f198886220a78bc56301bd3c562b18592979303345e44f13895e3c462b4852e9e1f200461241d989ea076415685ac83b309c40ec4f0d81e200c2785c2bd0582069c72081329e130ffc20c8f079aa211ca782c56909d5323600d8c8c808b01140484f038a222962780c56919c53bfe19284169cf3157c2858e790b2139be1e58e6e9dfb0f2c1e18ce69df717042b484ec985703142c38ec88e3730ac61746cd9d3e0ba438d82f9037615922eec5b10d99109e2da84270bb90b3e0268416852f0b5c14b82ce958312bc5604ef98aae339a77bc2a51de53bd6043826f01bd3bce12e81fe9de307fc5fb8d6e920f168c4834eef876e1d7a776c42909ee17242ea88969dd709bc11d4ed1841208a228ec51d0ba932660d48ed1091a0b9438d4add993215da4ddc0db16b200a400e80bf00ee0b944dd4181953a2b740c08ae49dd32a545468a97076e071c17e834917bd1dc629187709dcf02fc013821094cf00e40324151827e053c0a88a669dcb00ac5cf4ee383523b8609c81329a8b351411c4edf86ae0d6457e4eaf89823aba615cc2b04f13b76257852e9db7189c0d94d8d85aa363276cc5430a7e23b276bc0a701760fc276ac45302d937ee1dc8dfa9d9b00647664ed3834a05da768c1a902692a8e0a481ad14c62a8a767c2b305f12f2612a8bc918453b3601683309d970a646f34c17831e305c0914ec9849e09fa763c5e51d8b338c0824ec398e23b0600c8c089d7f075413582109caf03d472b4ebd81c2086403b4ebb8e9618d435b85028f131e2419e4eb999ee0cf475bc00d00262e22658c34f19613ad61828e189d670ec42494e99894e3a62754c1a702692cc671389031d522144713890309ee239427e88fd1bae129c16388c71ca212ac5984eb1875a0f6a757c04f03e53ab610681ea9d5715842764ea9920213fc47243138b4e11cc1898e189d4f0f0c1c54e3d84120aea55dc4c31c7a0e7455d4ea5895e13b2751c4af19ce2df427a4ea196fa39b274fc1b51d3b0b9c17c4e9b851614642c94e998a1e131274bc04f049131660668c58987b014461e4e95842a317e0e682108f5b0aa4628479f875e107c3a8479581b601640d58c5e8eb3021c13580be847b0ecc180833a83bb08f411c81dd0a591d3607a8b2c8e8f036c24c89fe8e5312a429742c385861ca439a874d0e8d1d3e28781f28e8f0b0c39487ad05861ca42a187468e9b017402c801500421e52394c79f05861d3c39482c70b62017402c801500421e2c390874d176a1d643cac28b044e08ac28c81f28e9f1e54163874e9d2711545b5475b8f3e1e2c378875b058a0b0c381475b85861d6a3a7c78b0e9d3a4606280669d1f0b143ad4711852e1c426cac52f045e33e23d0c3b7038e2f7a3cfc0b70166122a3c8c05d00b60aea378c2c705921bc23b6c34d16791d4e084840e8e531e44394879f00be017402d8e8f0ea6171415d8e8d05aa27ec27a878b09ee152c3d08d950ed93a3e39482c70f3d3a3602e805b0b5216841604e8b803e005408b47299afa1ca2744c68d1729349e0d582ee9847095469342e3832a0b8a50ac2a9184516fe2df8a149ac7107c6b14be380a62f8a743c2a51abd3a1612986070c821b5a741cd4117ee07fa5efcbdf0e913a061af803b00c939fe00281fa82232e4c0884e7d8b8215d42f34e7b87fa05c42334e798abe2ad42858cb70b2539de7148ab49ceb2e842cb4e73809a0cba06fc0df180d39c628c84c49a03114c20c45658aca3402737c2691a79281617682eb017d26ee14182f88c8b19144dd844914091b6636c86f49cdb14bc5aa84f48107020c04483a69cd7021404484729cd304b41604e678b46169407f4e65864a130a708c3291c2139462e282091bdd12ae2558323098539361958e109c3b0aec10984c51b6f16a42d082be991f13942d64abb89521b9c55d4b318a3236d4253820913f607a464749fb8b8a13c2301c9fb0c052c9670e8cce96470c8c200841a9583155c2974abf96aa) (ReplayFast.packedGroup 6 0x2a6a3cfcbd9151a035c6918f33153a2a54128814705522fdc5458c7515361e7c339867509b22f347a0400f801e08025fbc2a9028e071c58f8d650c6a19dc3a84bd987ba2ba626b8aa087bb152c7b583dd150a2f645488ae9027229f4546821d1ed6152c1ee8a8517b22a44574813914fa2a340b08a9d076e035c7998a9506921d443398bf909b21a145fb82a3054e2a4c138878297ef0164093812901ce062c0cb8085152609c43ca80bf15360f0c79d8c5894fb09541db82a903fe18c431a84d90cee29f40934bd99ed60edc6688225152a348c54e87510ce619d426c8bcd17b204e45fb8a8d04be0aa47a0c201001e049a5fbc0d717ee0a8c6654bf78252065c7b74bd9844a3202574c0d715d22d740398f4115352ba606b8bd9152a3dac0208a8b15d22a3410e807a95d32c0c33a8bcd0e950f765508f6b01ae055c5ec8a9507ba2a6c63a8b5d151601ec00c8225043a31c45488a8d15d20a8c5818bf7163d0f760ab83dd0f0e2a421eecaa1076e3dac06b815717b22a5417e8f6906762fe4342819b0b0603341ee848f03853dae7b58f7315093dae20f8f71153a05843c383bd15223dac54d4f7381ae066c0ab813300322d740398a9b1e8208945484ec18336055c76081328e1b0f2c7b88a8503361c327b8c41f153a05845b7849b16e6346c22d470d81ae055c0998e57026a1c3400c8a87054609a413a826f04e62d745488a93151e2a3454d80cd0396138a3c4c2fd1ed20ebc3c484bb1522161c5c74e1b81ae016469d4d07818e019a5c7cd0706791e260098a9d16de2a5417e816109ee3da41d78b8f1516330c3c48a8d0432385c19e87bd0cea0b2470d45ef80262a745b78a9505fa05845508cdd0afe2a445c78dce8027004c54a82fd1ee1004e0c28f71001a004c1808a991ee617bc1e280d71ed201641d78341083e2a140cd81571cae1c347378c9d150e09cc5488a93032a2a3406687649ee7010c27b8f69075e0ce45508cdd15223dcc1a0841f150a30247bac21909dd3dc67b48f71154234ac7b9c57f0cea1ad466a4f719ed20ebc19e85ef830a035c02c8675179a0f2c2f74f6f85ea2a4a7b6c0cd0b0e0f722f7c19f017e09341378273151e17bc5464f6b99ba2a7c7a08d229ed30d4c1a7834714963d0e54e8b6f15293d067a08f4314953d9e2948b9c9e7b090413e47838f0601da6e7ca9519860d2c6958d079b9e140a665c2191a0e01da577c13f17b9178e15182e705ea2a24665818f027e039c09142ff85fe3ccc54a446d80fe2bba0e8c04f031606440c7818d15262a1454383bd0932016c04280f50916121469285e308da0abc0e88f3c9e3b07fc3158bdb00023c727b1c54b03ee0ce463a84ee9ebf3d7c7b18f658c7e308a7b1c3b717f2300c19e8f6180261d227afccdd153e3d7452582230082097c1a78079153a056c54282a918462e140ff4f5d819a097c7adc3531ddd3d6654a8dfb873a37ea65ac1ab077a016406d8d3304ea179464e8089030a2a7c2c48cb49eaf0ecc1d78a99153602243ca4f53873a2a525c5cf53151e2b7c31a86670aa614842918a9908de2e2a7a9c3c70356016469980d71512063c66f8a848627024c56f86350cce322c291831315313cfe0e281cb151e09b411d4c8b8b0206141288c9f07622a6c79f800503962a3c13687951916292a79fc58104a23cfc0fd431386262dc61858b588627160404e818b04a22a6c66e8a9700be0f041858b711ea62a4c1898d33151e2b7c31a86890cce3d5662c8553072614841c64f53832a11bc5434b7186160f042c08b5b07220e4c29083db193e1a8c34343139536337454b830b00be152c13b84f70b2a160404e818b030a09440fb846f150e06340c98a89150a11ac5b88133026a00641518e4503fe12bc31a83130d120e4c62c4b7181ae05640de822b16e22a7468e8a07117917fe54d8251030617fc1d78f5196fa2a5a0c1c0010016060a7a5c19f078e017c27384d5151a2a7c12881851e9633ac05f8a9b01ae292c1b58f4d1e9f2df454c4f4d81020eb42ff4a15942a2a127a5c4d5153e139c546827504de158c5498a8f15be300c31f8b691536161c36b474d8e9a2a1a7a4c2f3152606540cb8a870e9a2a127a3ca9305e62a227a2cb55151d3376611835104aa0ebc31f863b0c862fe433c86891a56337462c82fb060214841c98e191531321e54882550b0603341a98c870cea17ec695800700cd3d0e12a80cd06a63bbc5468583042e2a2c01c8c8b9916019a7a0c2550b06033410e8223151a2a2c3a58f3f980618fc13f44bf834e04d40b781a700b612fc525815b153a0d3c1a4835515362a5454f80db17760ef4699821d151e2b7c54644bf834e0d5c1a6835306b22a7454a8a9b153e0ef424c8d870916121400c802d01ee03e42f185ad097e0cc41ce84729e7b314c0184b19830a15fc2c08a9b1522099c3614b0385fa0edc1a14739973a2b6439c44d389a62c62146c0bf0aca0ef42cb422d851a166406d822c94d329a45398353167529a61a3834d14fd297e3e987fd8a921ff2482c5470a8a24123e4c5450f91208e4118a6902862c0a411c15314bd041e79e8103020e208a79ec7cb02121eca57bcf3b15ee0e6454d4f3b87360e5454c4741818e1d047584ebd96b2007475e4f39831e107c0944f37875e12441a783dc9e6b013408b4eb1872a3ac2799c04300ed)))) (q (q (ReplayFast.packedGroup 6 0xaa45498a850dfa2f5c1dd8aa11ec62a5a7a9cf5307e1300605e80b90bae122c247849d09322a2454e8141036529861358a8f00fe099454882731542014c12680bd017203341d885830c12180433386170aa6155429185d715321234231846f150e039c1668174801f065c02982ab14c22fec6008c03001d2986004800b14c13e0e2c180cd049a09c41368a8d151e3d7c5458adf170a3cf27c0c07f03961d9238cc24d04ca099c5468a9303960aac10086110e3134962bc85830beb0fcc54d4305831e064454282b3152509f603f84e7152e015c26b8a9f018202ac05380a901460c1452580db01ae3dc454d8a8915220ebc2c3824f04822fcc13e86430d1219f479b8a9c860b07240ef84e7152e135c54f80c1015600e41ac806719de17cc2fa85fb1532301469286290c822a441278241046a079413e85211986161c1828a9b073a0e32692c0e1153634947bfc3af07622a5c7bec4e71541349606e8a8901c22a6c06080ab014e00e403f8f7d152e0d4c68385f90c4e349404d825904b62a4c55084df09ca38fc542813d0bca122c24781b29c7f0acc09b80f71c7d349602886db0d5a2a140c68191150e2a4c1598d249efb038454d80ab0072136c54f836b1a0e077c2f985fb17b61ad47bd8a8d09ce136c5508a9f06d615fc2818c9119853dee0e4825703f53de609c813d02622a127bbc66d09ce2a5c26b834106b22a7a7b9c7611519393e342868117d2393a7b8c05901b202fa577c2a305662bbc5424f6b86a60d5c54d8f6789322a727a0c07d1a613cee060806a98ab018406e816303f204e40708a9b018202ac3348c91152e31041a98c5498cf1304633466981c22a6c06080ab014e2a5469a8e8106be17cc2fe86690d1233941ec8463091e121279cc19104a61ab2782ca91035a0184071816d027203046318c2f0066001454581d109821d9454681cd042e07c26bac359067a315662a806a971b0acc549827305620ae40fc812d025e016c1518089078a02fc0608b8d153a05645448d751deb3d9c5474d75832201fc12c80a10cc631dc698c177150d34b6294823a97a301fc12c8bfa971b03040448139171a17e43288bcb0cc3135c54f41f9825e016c09c82a307560abc52581f9153a34c43308a9707660edc6968a9915422a340448273017d198602d82af03f205b46ba8a9b153a292c04b812f02720a8c5e88aa1076a2a64044866119d6083c5464bd19dea139c26a8a8f151a2a7c628836d17a135d604b809d075e0eb41d88a9715322a840448e6f1e962a420fcc2af1496025c04f83ab02720a8c0fc8a9b075e0ec454b8aa119222a542738e81151a35962f98bdb03fd07e61578a4b012e027c1d5812f027234a454b83b3076e2a64550849903f2122c2428a8d0b8611ac15884df0b5934a61518c91068a2a542e2830d00760ac46ba8a8c855f056c15746619ea207e6030809d013e0eac1e6812d025e04e41518d2915263594544816d0932122c2eb82e10cc217dc60181f89acb016c61280d11a5a2a72627c25104ae2a446278a8e9a5304bc02d83ab07660edc54c8aa10112179464e848b093234c2157c1571aca2a6c6948a93055e0adc7828a97076e3d5c13a8aa09e0b0c345ac4d319a6205b406d8a9b1acb0ebc1d68d619e9e2a5a698c097013a034406e83af07622a4454b8f4b154134a669480db02d934a6694816c9a5b025c04f83ab06ae0ecc1db8a991542022405f826f151e072c1008bd197a201aa694c12d025e016c15183ab13762a5c1d983b715322a8404480bf04e609bc5468a8f0c5e32c65968a86984b05646124ba598a634c25c6c05d185e018c5458033039a00ec0188c5315292cbe0b080d7185905f602b83ad0102032c0be8347069e2a5454e8cd115222ba433e86ad0c02188c31d867b165e2fdc1eb827e8cfb062c0c7818d150a2a1c0ad80f5026505f6065830100ae0eb40408059174a2a445748b8d0cfa1a145fd8191031e06345498a85150e03d40be8f3718df2a740ad8c2482fb02141d685790b062a8464e8d2d0a420de4231817c974b032c18083ad19a234d43c38ba5031e2a140ad8a9d19623c143424c5985662a325d2ccd1152a036411280cb0602015c1d68081067a2fe43428bfb1d6209342bc8290971b0eb41808f04965f0eb40408b8d15162e9454b8c6f18b2123c39e807b152a029c0558b2f19c92e9626d8ba498df2e3454583ad01021a0462c873d152a34d41a383d898b308745d24ae984a209545748a8c97ef04e40d94beb82b62a72594c301067929f601c8cee867704dc54242fb9a5202ac0178344824f29f45468147024e0cec04a809b013e093c12a8129151e2a8426c85f9185e292c17d8a9b069e08f47b38a98824f0174339867709b217f438c8f39024e04a45438a890006024c0cb808500c62a4c525827101ae2f643ca8c9d153e17bc54d433b94fa2a340a3833b149603141ab8c2f0be6182c6b0433b828e2ca41d7834f019a0cec0068beb15122f640098a9e965301740a38a9b05f602741db83b302522a8454c861304e602247ab864119d62a4c5448d850a8631ba17dc4290ea22a540218bbb043a2a7c1aa823d06762a6417d8b2894fb051c12882a914fa071c58f8aa11aca18c431a8bdb09b219dc2f987191e72049c0948a87151200440018093032e021419d806315263da452582750f2a) (q (ReplayFast.packedGroup 6 0x8140fb8a9f0f122a6c2f78a93030a035c02c8ca5054e0c72093c1610026086454882151516072454b85ef15262dbc2808a9d02ae2a14153841f024d08160e48a9703ee2a7c0b08013042a2a2c3c48a9b030a01641028cea802707dc54f81c9152e348c54e835502c217bc54980131d862a141538866802707dc54f8d23153a17240e48a9700262a6c5dd8161030a0164151827b1516330c18e8a850572174c70b88b6863b107c0938a9104ca33aa13dc2a303922a5c0fb8a9f1a462a740098a9b17762a540b085ef152601040e68c0903e22a1425b81971f12184c35a86fc846732ac54541c982c207dc54f818501ae0c740cd81570a022a540e48a91043209946258d230d860f0454e83a315ee3bb20e4c0d703ee2a7c0c28161063a141c5508581078e0f740b08215151617bc5498253033607dc54f818501ae016405f8759040a2a3c670824103922a1c13d86390465141e1398f2087bb3b0418ec1610bde2a4c0fb8a9f150a2cbc1e38a9d07ba0a9c18e43dd82c2016406b819f03ee2a7c0c280bf04e62a846258a91049a17bc549864f0c7e193432f819f032e0a9c1708c230bae2a6c24e848a863b051c5e541618e1a05840fb8a9f030a01642838a9b063a2a3c1378cea863b2a340fb8a9f063a2a5c0b0850715360f7454a8361030a016467580b904ea09a45498a910a9e181454281351cae0a8c3178a868c0b0aac62886350cee107c6b7450782c207dc54f818501ae01640098a9707923e145478d3b02c22a340fb8a9f04ea09a45498a91019a161c15286d7170a314218ec16107920c740fb8a9f030a035c2838a8502ae31ac61b82690451141e0fb8a9f07ba2a541b080d70a0e30dc6618e17028e1fda283ca8d02c23e1454783c903ee2a7c0c281390a9e2a4463c8269150e06647b843dd82c207dc54f83dd1536004c54b83031bd90f760fb8a9f0a0217240ab8a85085217546648a9706aa107c4e4416183ee2a7c0b08b6f153a0f741b383551536332454b43dd83ee2a7c0b08b6f153a14042e48a8d02ae2a14154813915420f7454581c70e9618d435b8d630a0e2a5c2bf83030e7d1406021860487bb05845b78a9d03ee2a7c5468aa104be0c7410f8a910b0214020b0c1f7153e2a34550825f063a2a543a88161153a0d841ee821f152214062e485070d622f6c33c8ef703f62f5c5498f3f0a42322a0b0caa10ea22a540fb8a9f151a05843cf8a8b19860f743a5835d0c6a2a6c35b849f0a02171c22f479f82c231723a8ca9503ee2a7c546831d0b022a4410f8a8b19861d2c31a86b70dfa1c365978a9c8dfb0d842e48504863b2a3406b831d154201ec37e8a9103ee2a7c12f816102ae2a7454285c9055207fc31a86b70e1a2eec5f78a9a8e1b2a541b0850516ca330a37ec1f7153e097c2c08d23153a32040ab8a850b920aa40ff86350d6e33542838a9b06c22eec54a43dd9516330c75d431d951a035c1ee8a911a462a7418e8a971f0a2a3c03d854f839609440fb8a9f0272055c54282a9040218c43288bca863b07dc54f8d23153a0944009835515362eec54a831d02ae2a1420f82a91de10c760fb8a9f1a462a740098a9b17762a5417e835504a2035c0398d3700662a2c66181c706390f7606b83dd02c201ea1eeca8d07ba0bd42a743dd83ee2a7454f85d505ea2a4c15285c910f107de06b81f7152e0f7437e8aa115261c3454882251975153e76082ba83ef3e1c0fb84d5154107de06b8b6315161d447be8a931d0e300c31f86310ca213641128a91054a07dc6118a9b16962a142a7879f15392d2e06b8b6315161d447be8a931d0e300c31f82251522308c54d83bb0336055c657479f9526046c0a3819705760b2c094849d16951d467be8a9303ee035c6918f3300f601dc54e8a9502ae007454282bb0556219c1ad873f96b22a6a386c3dd17b22a845468f8d153a1cfc38683af153616245b4470d81ae3ccc54a8bd9151a0f745508ae90e1a1d443cf8675150a2f347c54f8d8e7e348a37ec3dd154217bc54683cb0df93e2e7618157054634dc7a1cb1f151517be06b8f8d00ee09c40ce80d700b2085410e8a8b153e06147c580bf152e17bc1df8a9b0f131e240098f428bdf061402c85ef19d62a6a7c6c271033a016400b804100862a2c54a8f8d043208745488a9f1f162a5c17e87891536037c55085811b9d3e367c68a9f09b6135c54b83dd15413e360218a95008213dc7c58cc31c2e2a5c1a588889f17016406b819d030a09c41e380be9efb0f1c37e4bef8afe33522a7c19704a62cbc52580c50ec2050c5468bef0cca1904170827f16aa2a3c03f860f0a9e3df27c4c41f028e04a27c2c3c901ae0164043826f1a75386e5c88a8a8e7f035c5b18a8b1d0e300c31f862d17c20894548825d07ba2a8439f8a8f010e09bc7c280bb1c353e16137808701ae01645ba473f81ae2d8c5458241046a14dc13d46fd81ae2d8c5458059033a1bf45478f89044a2a441208f85152e0f7455082751eae02fc386873e9f0b016406b86fd151e2d8c5458f89044a2a4412b81c703ee3e14100862d17c208d426a8aa10a463d3a7c4c05901ae06745b18a8b03ee348c7998077153a005c00e80bf04ea2a841a28ee89f0f136c5464f858546035c54682a9194b2a14638815719492f5e0648a89019a2a6c04a80c100b22b7c0ff81fb151e071c0438a8b054a) (ReplayFast.packedGroup 6 0x330c00e84cb11120d2c1ee419d8332292c0398a8d05962a44128819c8597029c05c8225184d06760cc8a4b00262a240ce813f0d61067635881a5150e06ac5498073151a0aac60e861100e62a340cc8a4b18ea3d0a0cdc4d5152d06660398a8d0596030c544819b033a2a1454982ab0e7206643098bcd1de50b2e0398a8d031606a40d5819f150a0b2c54945f59a5a2a62165cd77151101ce16580731512004c0cd870d1495153e1ac854e80e70b2c03981ad0bea292c10c813f150a069c17c45f5829e0b2e03985f51522086c10c82ca8beb17d439fc0c9018a18165448013149517d62fa863f0bee1814525801304ee06ac17c471b8af20fca37ec1a9034a2a140738cd88d6306a454245f58bea01cc0d58a930d62085c165c2cb153d1ac65258129151517d62fa80730172004c10e821515122a7c54586391542197c54781d509ce2a5c02b81ab152608ec2948a9901020ecc79c45f580e6062c2f986230c761814525801304322a2454880c90366123c2fa465f849e090461845f580e6087454f82191522004c54485f51b0a17ba2fac0bb014e15e42c385f48c9b2a5466186fc8c73095431c460580e6181454f821b042e2a4454580c5185d1816039864d1522084c545803918c601a4544835903362a5c54284e70c0a2a82326c0bb018a33a40358a9506b2174e6488a968333066c0cc8a8517ba2a1a094c0c504a61c6c1208f4480e706a40398013151204a454240e9827e2a22039c6b1150a292c061813d0cbe2a8403981cd03aa2a2c547803900c617ec32085d3152603a46b5864c8cbf292c09e80c3031619e432f873f0002000c01c8be31516095412d8a911a722a3a39fc13d0cbe030c0c5873f00c600246a3473f8e7201440c580c30cbe310c5e38a8704c2068c549465380722a2a094c13f035a046c053812902ce01ea094c1290236029c19f8a9703562a4c6db8127151607345b180731b790cfe05d80a717aa01da094c0a701721e0a039c4d7153e139c54b854b014e04a40398a4b06b21eea165c1a90356067c54280e9151101ce54f80730e7a010470b8cc30f7904a654f80b904220a8c0c5812f150a04a40d581a5033e2a4c5438a8917ba03a43098be90846199432086530c4a2a4406482531b0a0b2c5fb82e10b0e37ca094c0b9042204bc5428a9f0546062c094861509b219dc2fc873f14960d640348007067d1cfe05c821108463a7a326ca9f0c9a2a4239cc14f1512066c386c14315091b5e0a78a888cf30edc1da8d608c0b06ac54982610cf2004c10e821915122a7c548813f0b020324153827f0c7e2fa45ee86048d8b17cc3058cd88cf3292c0a186790d63067c5444679835a03a454f867384360be232fc1ab0c9f0a9c549464d814e32ea310c04f098207c2074ca93054e03a45508a4b0186139c54b835900d617cc0d2860b18662a1a30eca4b1526094c061861d151600e438d8241151e0754273823b152e14a46778a9881d3292c06180e90c0b069454340e9952618143108a97076e03a2310ca930c0a03a41da8621153118e62c0827e8c430c2c05d83448c3b06b45e082f881d303a403e818b054e2f8a302c2610bdf06ac54945e399222a52189c05f030a02fc699824d04e2099c5478a8d152201fc0e581fb018a1d9431a83130cce0dac64f8a9b0a462dc454c45d383aa2a3c0e68a8b004e008413e8c9c8aab075454781cd1516009c010825b1542141c64e454f89ce2a5a283c25b04fa2a82263c0950a0e131c548450786b20c0404f833d0cee17f419c809509ee093c0358a8f02861ce454244b9830a12e4549809f012a093427b80e118961b0c1dc8a9715320c042118a4b0976131e5e08a7d151512ee1598a85028635d225cc25304c22a4455080e1077e312a211c0d9043201dc54f80410086385c0218a950082330c00e821911120d741a5842195360f765ac8a9683ef0f740fb8a9a87bb334454a82b9056213442d6801315120acc54983050196136c1ee8347152d0f7626d84d7152e2a8402b83af05fa098419e8bf917f601f40bc8a8686ab00e41b58d070be619b462082dd87862a6216dca9505fa373a13dc219043a2a4466e8a9e836315e42eb85548313134415a82ad0b5a334454a82fd04e23d5c0098a8902fa0d1c54c833d0ce613642f14127824e2a6c075c05700262a240c7813f075e032c13d8a8d054e0ce4075867306aa184c5f486650ca618945e882cb03622a3c0ea826b031201f405082611542139411d84d70ef62a7c54c8351165106260c4861d16a2195467c82db05ba0984558435580262a240c780570246002407380a1010a0694129826115222a8406c8c6881d7004c54480cb075e04fc0c784d90c4e04a40918bdd0362108c21080e5002203ac0738b2d03122a64310817d0d722a7c25c858506a22e3a13dc2a7038e097410082058c62300c26c8bfb039300240914127854e004c544813f031e049c54681c704ba080465e8631150e198c17085d7034a32ca093c01305aa049c54a81611775049e06d801305aa046c0938db703920be40fbc58f0d89072618a801305aa077c54f84c7069612ec444816184320be2093c01319960be2009c1f7153e05842f78a9303922a5c009821515161e2454d8205024e2a54661834b04f62a745b68019099631c44a6831d854e2a1213dc1610026085454581c9152e))) (q (ReplayFast.packedGroup 6 0xa6c15982b50b5a2a1420384eb0fde292c2f7818915351fbe0a18aa502462a5426c848703de17e454d8a8b06a6299a3cfc79f15320f04656479f86de09643c184e719cd09663c182591542096c13ecb9d151d09661e58783013e0254126802d0032007c012802b00e602fc11d8a8f049e09645488a931ee203745258a8909ae137c273827d153e2a5c5458bc10546391415984bb029e03f4542800718862a1a3c4c4df191d1e0e546825d1526095c7728a8e8967097c5508073077e313a067c54b038a00bc015801b00e612cc3c182a30b8a08342768a8d0266033c12f82010272292c5ed85f316b22a6c0638e81185e2a5454584c1191a2df41d2478380561d9e03981368ea30a646ee8de68e8f014c02a8c5915091ce61d883b7076a2a6c54b8a9901121b0a2a7ca89018204f40c782a300e61ce409184d90bf201ac2a786608e7303940bb80e68e3701cc10d8a9f030a1d1c1448c4a8023065c02980c70be619b400480110d5a09741298a8d15221c6c39c8a4a8e8f0f241aa8a968e73139c35f8a968e37135c21146fd818e01941a9836b152e1ac626d8a9e8d07065c02980c70002001c00181230c2a2fa433b86bf152e139c550865f876209845fd44e380aa072c06382a509c631445438c0317a206440cb8a89150a03d46128ee319122a72328c26319b519362738a8c8c530f2403982691ee2005c0c280cf153d07265468a97038e1d2431884d918060edc12f813900aa004c544819d1536031c3098a9d02b619f45428bfb05520722309c0c7151a2a5c0e387490c6a1a240098a891dd23cdc2c1857f1522334454f45ef81c208942b2c07b07bb04e40ce43a384d2301a114c63517b619dc2f9833d000e01a20fec2251ee907d61a985ea8343099410d8290833b066454b801315120ef406d819d153a19f424c83f303ea004c544858f152203242c48aa104aa0edc63a8a8b0af2036c02b805900e606845468759151e01fc1208bf28343163c54885891542095463a8a8b01b606820fac3bd01b6067454e849907e601640398a9f030a02fc0fa8287152107d654f81f5077a036c0ce8a9d09320fcc13b859283eb01641de80db00e606140ce8a9d09320fcc2b2848a833b036c1de819900262a2402c8073033a2a7c0c280bf03ea2a4406481fd196a09cc1378a93151a2a3c0c88adf0c62300c313863f03663b24247871a83fb2a4454f80db152e2a842c081fd177632ac16d41fd953e016406d8073030a02fc1038a9715422a347b1822883eb01641de80db00e62a7c0c280bf189609a4277419d81b60ef40cc8a9700b201cc63a8a8b033a2a441128cd1174e2a5405f8c4b05fa0d241348a8d0f422a820cecc751516036c1de801315120324574819d1776087454681a1154232d42c48a9307e60644743848f0c5106860098a89038e032402c80730e9218c460186270c7e197c13f8a8f1a4a34cc2478a93032206ca0cec27718ea2a2c06d83bd0332004c02c8073033a2a6404480bf03422a8477481a784e20be20d0c01304ee32d417c419d83322a5c54a834915d2004c54480c918ea2a2c06d83bd00b201cc0ce8759043a2a3c120884e833b2a5c1d9808100ae004c5448a8d1dd22a8465a8a93032207d474341998026016403983c7192e00b400e83030616067454f81a716ba06640d08166834f00740678a9115d2004c54480c906162a640408303152a00b454d83a315ee0eb40d38a9d09220d6c1ec87670d061a0433d86ad1e7233940c68a9308c6394c54341a795d2004c54480c90cfa135426d8aa1151a160c02a8c34833b325c1858a9901020c0c54a8029078e004c544805900e6067454d83a315ee031c1d6835d0fde069c33e81fd01b2312c7b88be7151a09342368a8e83fb1d9c54d80c709ee016454885871d0a26c443f8a930b2a01c464e41a795360d740098a89153a124425089aa833b325c01683c700260164039819d150a06864dd8136833b325c181830b0332036c00e80750026046c0b34199874e1d1a0c5c073049a09547b88a9080e7066454d8073075a2a640ce8f5080e717bc3588073151a066454d80c70342062c12e81a3855618aa0d0c19d152e02ec0408a9906160d12063c0c7019618120cec6b103322a6c1d78073151a01540c5819f1512032c0d581a515262a1c073825d055601f45fd8be3180604e409e8a4b00e62a340538c371abe2a2a0ccc19d03462a440cc8a4b00e62a345b28a8b1d0e071c54981a7150a0aa40fe419d8332292c0098a890c6213640ce8a85027e184a0cec1a7152606840ce8a9c834301cc54681a71526068454381991496029c05c815b00ea18f400d81e584722a3a0cec6310ca218d40ce8a9f0332292c0398a8d03ca319409c82a5179507960cc8a4b03462a445b286b7033a193454f41a38332292c0398a8d0176029c1ee83f3091e079437e81a31dee2a4a0d1c139091e004c54480c900e62a340d381a3150a039c60b46fd8272004c54480c9031618a676d863083cb02ec05383dd1dae01cc5468251033a2a7c0cc8a4b0172319403a8c371986006c00e80331516071c0fd862d0c5207941208a8f04760e9c2948e0e87bb15e403981991496067437e83dd04ee08a237ec013151203240398a8d04a2029c61b813904fe18fc5f4861383561bf454943dd833a2a7c0cc8a4b014e2eec03b8cab152a) (q (ReplayFast.packedGroup 6 0xb8c77a438d9cce3c9c27585a701fd0c76133826d15222a3c39f846c86271904764430f8e7e3e0216fca931a662a3a15ac0c9150a007c0128073196e03845498c4b05562a320e9c2a9151906561e38cac83073a440028200826b060c31540f98c22314207bc0c9063903d630d8665061d03260648135154209cc546826f151e072c1348a910e7e09d454980bd01ea2a1c07c80f704b2137454b89ab0c6607ea09ac0c9032a2a44133826304ca2a4c5478a8d026a18b465c413581ea2a1c06481951522099c5498263151e0b341328a8d039604d405e825901ca00b45f08617046e05d4290852308c60e4454c419581f203dc0ca8a8d09d2039407a8a87019206545468271152609ac54782cd026a1cfc03e825903a6292c02883b7014218640ba84630cc609dc16f8bc90bae2a6c5af82f883a703240ca8a8d04e2004c7034195805a108402a873f026a032407a8a8700fa09643038bcd032a2a4c09a80f5150e01f4669419584da2a3c0e58748826b032405e80a901ea2a1c07c80f704b2007c0128093013a06340ca8a89152632740098d3f04e22a845258a91151a04d454b8eef1eba0d5c1a68f6b15362a7454a89ff02b20e742398c98826b01cc18981d3153d032601680c9026a0d1454b4135871a2a84012801f00e6032405f80c1026a2a4c15a8a8d01ea2a1c12c83b70f3e2a240c684be8f3f030400980d10bc33da47778a4a871b01cc07b80f9026a2a4c1c685e11532137443e8a968bc314942f085ac871b1e7c012801f00e6032405f80c1026a2a4c15a8a8d01f203dc12c802d0aee13742698579152e2a7c43e8a99071a0e4c1f48d2715360a8c1d7835107b631ec0ff487d804a007c03980c9017e030409a8a93056a2a3407a8a8704b20ecc25f818d1512004c43e80d0897f015403e862b0c0e3ae41518bcd097d29f615182ee8f3f04d42f28a928bc3178415b82ee819303241bac3c7152d03261de8a9b056a2a340648375151e1e7c533c3cb15411e7e0e580190e9218d433b879f06020b72064c13515260ad427080c9149603140618a9113770bd454440c9818e2a6c1dd80131512032454885ef09dd0dd61d582b5151a03d4543825906ea063454483c7077a004c54b8a9b10fb292c7b4875e86eb0eac15a8a8d00aa03d4543807d04b200643038bfb179a2fe41e58aa106ea0f041dc8a9715363d843cfc3ab01560cf435f834f14962fac03a437581ea2a1c15a8a8d079600ac11d8a9915420eac03e825900aa182433f8bfb17f2181c3518521078e0ef454b8a9b0602154c19e83d306e904d609a83cb0f3e186409a84e101ea2a1c15a8a8d01f203dc015807309ba2a5c4d5887d151d26ae0ca825901ca00b40e582cd08da2b7c0ba83b30c5a118c54c8be10722148411b487d8476149c29485ad08e6177c246479f81ee03e409a80f5150e065403e8259056a2a3402a84e1014218c401584dd152e0ecc54c8adf0aa334b454744e1803e009403980c1018e02fc1df8a9a826b007c0128073026a06f606080c7066202fa09acaa1056a2a3402a80f5005a01cc2a885c10b8a04d42708421150e065403e82590142189c77e8139032a007c0128073017e122c24781bd03662a22270c0f5150e0ad45468259005608ec54782a509c1154655080f5150e065415a8a8d01f203dc12c802b0b5a12bc11d8a8f08da00b4210c3b1076e1082270c19500aa01f41668c51128218c4601866317f6154417142b581ea2a1c03e80f901ee096415a82a305720acc2d68a93032a138454b805704121e242578aa1173a0edc54782cd0f3e1fbe303866518ed1e7e5ce8a8f003e009403980c1018e02fc54d83b91532148c43e41f5876e09ec0fa8a4a89c30ad407b80f9057213842d642b581f203dc15a84e9952e12e627084e90b590ad607c80f700561e24550821101ea2a1c12c8339056a07f452585eb07860ef454c8a9b0972321a2f5c0c706630ef454d41fd95420edc02b833900fa004c0fe821d15122a4454f818d0192181c3208638856b03e407b802b0f122a84108801f004a01cc05f82b5149609ec06d8a9a856b009400f8073017e030407c80f700561e2455083b700ae084407a8a8700fa096415a83310bd62f1c1ac8039153e1e0e10b8a8a8663009400f8073017e063454480d11a7a321a15ac073027204d212cc783056a2a8412c8a8501ee03e43c44259804a093400f807304b20ad4550802b0f061fbc2b580bf09ae2a7c2ab856904221e7c54b809b01ca0cc443f8a4b028604960398125083e122c54e849b09320a24071487f8026086406d807115122a4454d813f0b0e0d443fc461580e6048c095841f09162a7424d80e886630094126801f00e6096415a8aa10f061fbc2b580bf09ae2a7c2b4879f152e027c04a802d0032185426c86770bf2213c1a8833d000e0c0417e806715322a542468a4b08d611bc68783311d2a2b3a427ca9b01a2036c5448a4b027a0d6403547ef856a2a8412c878300e60a6c2b4856b0f12101c24642b584b2152c15a8ce689732a5c1088bc103fa086c5458a4b14fa2a7a15ac2551522096c54782611526152c3cf8a9704b21e0c1268025005601cc15a8211178207f410d8a8b14962a7c56c877b097230347338a9b05120d5466342b584b2096c547852b04aa2a441308a930a961e7c54b8783013e026c04a80e50546) (ReplayFast.packedGroup 6 0x2a8413a8a93032e3112090c0e901422a1c2378a9908c601940038a8d032a2a5c0648a8504b2003c3378a930a4609b454740e9817a01940648a8501ca024c063873f15362a4415a826904c604ac5508a8f0c1a19ec0f24065800e2a340ca8a9701922a14039841f153a0194063873f037a2a6c54880bd09320ad41348263090a2a845478c5115960792032c195152e0324542841f153a001c5468259003e0094032818f032e2a24549801303fa292c55080e919d62a6c7b48eee81d302f41758d4280cb03245428007151a0aa40328a93032a2a5c0648a85083e2a7412c80e503ea0484550812503fa03a45f1406581922a140038a8d055607d40908aa1024a0192090c1f5000e2a3412c862b032a001c2a580a1150e00b400f802500e601fc0408a8f15320f0c2378391017e048471841f5800e02845438195005a01cc05e806500fe02045478a9904de11bc1c8848d024314ac6d14065800e2a340648a8500a609645fd8c0304b207fa003c00704d62a3c1398aa100fe09641328a910e7e0324542805304e22a4c0cb86090cfe079435686230c0e199405e80e500e6019454480ff032e1214246848f0bae06cc09082e083cb02845438195152e118c23786d315310196003826b151e01fc12c826515221cfc0648a8500a609c454981970c1219fc1398aa1017a02845438195152e019420f8a9d093607d45b98a9908c61b4a032c0131496001c1328a910e7e032454282711526065c1358a8f00fe02a412c80e50ce204e46168144800f028454380fd01f60b8c00381e5037a065454b806514960d4c1a086770bfa065454b835301922a1418ec14300d5001e0f280a1150e065454b80c9150a096420f8a9d000e047c18e8aa100ca292c09e8a89093607d42f68a98863b028454380fd01f61e22003c1e501422a1c07e80fb000e292c03282e38f122a82032c0a1150e03f40ca8a97005a006400f8025005609ec1088e4509a22a7c2118cdd1521001e0ca8a9701922a140f281bd04b20194003818f032e3d1a0fec3cb0bca350a0fac3c31e3d01960ca8a9706a60284543802d00e602040008a9900ca0f0c237838b0bfa12141c98689091e0f62003c0530c12316c33b80070d7d07960de80a1150e065454b80c9150a014c12c802d003e00940398a9b19d60ef454480bf031e036c525813d03ca107c54e8499090a118c2378a9901020c0430086ad18b619ec2f9803b00720dcc4278a9515160e4c66b8a9e83cb02845438195152e0324542825901ca19c42448081069a2a6454a846f090d05d67b78a88824b00ac03f80810bea2a3a07fc13f0ce103de2948eea81eb33dc75b8342814303fc549802502ea2a4407a801f00e6049405f80f71542028454680c9032a2a5c54285e503ca0ebc7ab80d114962a2453e86c083cb03dc55080ff152617940ba8a9101ea01cc53e817515221cfc0f240ff82ea2a440508a8d01922a1415580fe82eb03dc55080a1151a0324542819304b20094039826909c204947b887611495049607b8a6681ff03d439f80f71542028454680c9150a064c03e8195152e014c12c801f004a00ac03980ff0c02181c25f867b0cca2a3c1e5823b017e14842948a9906020de42318e310bae0b8207fc195152e0324542801f004a01cc1d583af017e2a6c06d80d114962c2454440f58e7e03dc55080a1151a03245428193032a2a5c072802d00e602f413a826f15262a3c15582cd01ea12fc0ba83b308c62a641c88571091903de0508a8d01922a140c98195152e09641db80ff024a2a4439f80f705560c74549412581fe02f40ca8a9701422a340648a8503260394039826304ce2a3c5498719059a0aac20f86cf01ee2a7431680c70c2e2a6c5d1817481ff06f40648a8501422a3415480f7832a2a5c1db80c9150a064c12c807d014218ac54640a182de065454b80c9003e0094015807301ee09c40de80a11522049410882a3053603fc20381e507560edc05f8aa10bca38c20f2c0c9150a064c03e825901ca2f8c307813f0c0904960b780f704e206f40648a85032601f40ca8a9700a609640928aa1071a07f41db821714961ab454585f3028630ba092c1e5153603dc13881bd01922a140c98195152e039400f802500e6135c1df80df153e02fc544884f01b617cc525860b027a179409241e581422a4407b8271037a0324542819300fa065454b805304b20ebc0fa86071542190426b8a9f0b0e09fa050c0f704e206f40648a85032601f40ca8a9704b200ac0f28a9b0142304c5e081f504322a2c550871b1495028603e80c9150a064c12c80f704e206f40298195152e079454d83af0142136457789ba83cb03dc00f8025196d06f600f802500e606f207bc0c902de399c0158421153e03dc39f8a910436304c14d82be81ef03245428a9308422a7c26b8aa101ee014c0ca8a97076e064c12c807d0c0e1994356862305c600ac0f284bf81922a1403e819304b2014c3f742e3832609ac5308a8f153630041714421952605bc0ca8a9701922a1400f802500e613dc1c6827309c210841d583af017e2a6c068884f01c2036c54485f31522292c3058c33027a0a8c30e4421819206540b784f7071a09cc2708a85032601f454b805304b2039400f802500e6181c30486ad0142199433b85f309b203dc1e580bf109e0d4419e8301153210842eb86148843))))) (q (q (q (ReplayFast.packedGroup 6 0x49e0938a9701fe060e09c8198824f001c0398127069e1d5c54e4127824e05160098a89000e1244637412780262a240be8a99000e051454a8059008609240e28ae9079a01cc0c18c03026e04cc151815b024e08045464183818e001c03986251dc206ca0a2c00700e61d5c1a383af15d2031c0a28eb9151905160098a89153a12441a383cd024f004c10e84a1110d049613d8339024e2fe40928a91028a048454a41459e6602ac08e4121875e0482092c3af19a20492093c14502b62a140098a8902fa2a640c18a9101b22d946658a8b024e0624549418380262a240ad8a85031e0ebc02b80c7000e09545fd816580fa32c20a2c27b00262a240be8a99075e1e1c03d873d00f204ac54880ab152a007433a8bf904aa160c1a386a30d0a3d5208eca97028a2a347af8a8b023a1d2a0a2ccdd153e004c544817d153202242c182550a9601641d78057018e0f34039827b184618fc3208bf90256056c542818f0c0e39d4399412b875e1cf4092ca9502430d1c63f40fd952e2a3407e8a8b038e0f2c5508749023b300c7b240fd9ebe299a07dc5f30c162f7407440cf800e01cc20f8a85056604da064c3cd04a21cfc7a685ff1531025e25484c880cf00e412a873f1dde019c54685f300ba30140398255046a3bbc5478759151901a60348a91153e0f3404b80a901a2036c5448a4b09ae2a340678a8f019209440a7873f0546333470d40c995222a245258a8d01922a140038766819f01a454883cd153e025c0688a8901b6292c26b8a8d01922a140038073190a01a454882510e7e3144601863f048a09e2064c2a90d81025e54883bf00e6025c54e80cf01f602fc0438a8f0192135c54640fb953a016402d805f149605a40a28a9706ae1bda064ca9d15be094439f80c8819f1cfc126827504de09cc5498a8f151a0a9462880c998062f6c31f85f304f209045458c751496054c03583570335025e2c483bf09320fca049ca15149501a654f8589077e03842f784d709aa292c5468a9707e20fcc7b3835702a6024c54a839d15320ecc180833d045219dc56f85fd151e01a43288652812700ec17e807302a6359c0348a850be6016c33680a101260cf2030c05b00c21cfc54880c7153601cc0c280c318c102560c2873f1522031c54d807300c2030c3618a9706b2025c04a8a850e1a318402e8a8d055208a40ff40c39496030c544873f1522031c54d80970182001c03980bd04d209941318aa1151a2a3c56f86350cee033c54b8359019208a418082fd02722a6454a8133073a051424f83ee819f292c39f8a9104ca2a341348aa104c62a3c56f8bdb0be618d435b82671526030c54480fd01fe04e40ac8a9d01f617241b6850500d212dc0f180331516033c0f840ff800e01cc09940fd950a1cfc5488265151a098c5478adf17b617cc31884d904ce2a4c0638a9b02863364001806906ca332454a40fb949603ec546873f1522016c77b86350cee0a0c03980c1018e2a6c0c2873f15220e8c55086c3017e2a5c1dc80c906022a6207dc1850e7e2a440638a9b00e601741328c6081f3099410882b3150a050c07c8a9700e60bf407d8aa10e722a9406189ba81f7017403984d7153e03ec0c280a1153503ee06383af097503e6132821105662a1415685c505460174003807309ce136c18684b915422a7c2118739030a2c6452586c30062050c54d8033018e0dac37e8c430bf617f454386b50d12335428183db153a12dc1c980f9152a2bdc1e08471071503e6208832c81eb136c54b40e99a062a1a072cbb9150d03261ac8d2a80cb01cc02e85fb0c82061405f8c4b04e62a44550873f0c71003e5258097013a027c032809300e6003c050c26918c1024e044818515322a7c1d9819a80cb01747b9400f9512292c548800f075601cc05f8065151a024c2a78a4b001e04f430e86608127292c0328a8d075601cc2f2848b1512292c09e811b09322a740b284e709ae2a5c76f841f0fe5019604b809d013e1d82007c27304ea2a345848a92800f01cc012801f005a03245428195152e028454380fb01fa001c1d583b707660ebc5508a99153611bc1c8838b0a4a16b42ef8b5f189a2a2424c8de5153a09cc134827502822a345488a93033a2c24525400781422a1c0648a8504b2039400f802500e601940078093154204941e580bf000e2a6c0688c6d01b62a245488a4b027a2aca003c00f01262a8409281bd00ca0324542825901ca001c544818f01fd001e0078093154204940de8065000e2a340ca8a9701922a140298259003e00940098e6f1ed2292c5488b8701d219d433b8bcd0bfa060c08e806a81d3065454b8f6901262a840098a4b01922a1412c805300ca003c0de8125170e08f47a48a988127003c00f80a1150e024c5488c6d1536065454b8007151a06f403280c9150a096407a818f1512004c2f04093832a2a5c0038a8d001e06f403280c9150a096400f802501ea063c544801319d6292c7ae8a9a801f01940038a8d032a2a5c0648a8504b203a404981211542003c549826704da2a445478f8315be2a6c31a86771a822c0c54c84871529024e05e8065000e2a340648a8501ca024c063873f15362a4415a8263025603e4547412180ca001c54680c9150a0964072827504de2a4c54781970556315a074c065000e2a340508a8701922a1412c80e508de2a6404080e90242) (q (ReplayFast.packedGroup 6 0x1860068a4b06b2061400380c700c22a2c5e081cd0b8a2e9454a8121007619dc2fe8d0680c30034525803919de2a641dc83551535014e12f800d14960eac029837500ab0d643af4053801a292c030809480270614092400d801a004c0a08a90802703ac54b80e700a62a7c009812b1535004e00680551542014c54f818500b201cc2c380fd04e62dd2006c0551542047454684e509be014c54f80d91522036c54d858701d62a5c1a883af00262a24039800d150a05147b686870c82361402bce3f1525003608e8a8d00a62a7c06c8a9101b62a6c2c380eb152e0d441d780c100ae004c5448059000e063c0ad8f6d0d0a1a1c3408bf90c820cf40908d85001a0c0454a8a930d5a2a6402185550491056e02a8aa101b62a6c06c8a91018202ac0758a9700a62a7c0098a8900e6123c0ad825315261794245415b831e0d441d7805702b619b4356800d0679056e2c38bfe823b03ac54b8053153e036c54d8351075e036454880c100262a24128811d028a2b0c75c40fd951a03ac02a8aa100a62a7c0c2805900e6056c05f83bf01fa2a6a0adc0551542004c544826f04ea2a3c5498adf170a36120a0c0551542014c54f818500b204960398b7681d7014c54f8055154218a454880eb01b62a6c2c3873f030a016400384e7151a0944092863f0c86300c34481fb038a071c545804100620c0c1858a9515320d74758412580aa2a843148a9100a62a7c2738a8d04a203ac06d8a9b0b0e0492075c055154218a454883c901ce014c54f818500262a2402c8073017e0934139826f04ea2a345478a93039607ec601863f1ad608ca02ac0eb1536014c54f8055152e039c095cbbb152a0d2c0738bbb01b6014c54f8cab1986385c44440eb80aa2a5c0298a9f19ba2a4406c857f01ce2d9479982da80ab0f1c0298a9f030a01cc02a8a8d01d62a4406c8c4a81d7039c02a8a8d05f6004c54480eb152606440a08a9b076204aa0a0c0e701b61592095c053153e160413b854b01ce2a6c2ca87330e5e2f22075c053153e160413b854b01ce06140098a8904e21e541088a9b0b2a0c143a383b10e662f2202ac053153e06140c58013151201cc02a809d032206345498a8716322e2a02ac053153e06140c580eb15221cfc2c0812500aa014c54f818500b2001c31f863b180633d40fd874b15320714545830b008200c2075c053153e061402c807301b22f9c7b88a8f04ce2a4c1528adf0c5a19ec06c80e7000e01cc3178a871772118c2378a99076a0bfc36a40e781ce2a440398053153e061407582831ee103ae2f580e7152208645468053153e061403980eb1ee204ac12f8a668257014c54f818500e6039c54880eb1ee2299c0298a9f030a01cc0738a9101d63dc41d58219151a015410f8a8b00262a243a58c0302562fec1de867d078e2a6c3098a9c8257152c0408a99078213ba075c0e715220864546801315120934134826704c62a845498a8f032219e423640e781ce2a6c06d80eb0256060c61b412b80a62a7c0958aa1030a01640738a9b01b601cc07583bb017e09dc0098a8b0282069c546414180a62a7c2c0824d0e7e004c54481c703f619ac60182410c7e2a3c6c2826d152504ae0298a9f030a01640738a9b01b601cc07583bb017e09d45498273151a09bc5478007024f18f469840eb81ce2a6c06d873f00a62a7c0c28013151201640038073152e03ac55083bf017e09cc1378275151a2a3c549807f039606443b283b315322cb431e8a8681d72a5c0738a9b00a62a7c2c080eb05b60f7463240eb81ce2a6c10a8f631519039e0098a89024e2a1409f8199152e039c5468127150a08545458053153e061402c8cdd01d62a845498c9d045a21fa093c0ff00262a240738a8d042a2a2c0298a9f0b0e1cfc09c815b153a0d9c2e48199152e3cdc34286870d66190428481e10501039e0298a9f0b0e001c039825101ce2a140a281250c861a243ab8a9d06ce3db409b82af0265049639f827e823b09441d783511eda1a145fc8c031945039e128873f00a62a7c0098a89031e039c54b83af06a23ae2073c0131512063c128805500a62a7c2c3873f01ce30d41d68f4e81cf02047a7405380262a240938a8500a6063c0ce8a9b018e039c112821d04462a445468a8b027e2ba41548b1f0c62300c5e684d90c4e18fc091819504fe00241e7860681cf0474550819b00262a240938a85027e067454d8013151205f454c800702ca004c5448127150a067454d80c703122a4457483af031e014c5fd8bf9025606245488ae9024e2a1402980131512063c0ce8a9b018e0ebc5fd8be90d5a188c08e8aa102fa2a641e2807317ee123c242848b08de17940738cd9152504760c48a9115d2067454d80c700262a240938a85031e014c1d8858303662a5c08e8a9d02823cdc20f8e4e823b2a5c0ce8a9b024a03f408e41b380262a240938a85027e06620c4c01315122e9c0ce8a9b018e049c542818f00a603640c48aa107622d9403d813f1516059c0d98a9709b62a34154825f040a2c7a0d9c19d15360ce409281c88313067454d8013151201cc3148189152e05f454c419d824e2a140098a89027e06720cac73f036506261e282691ee1049e0038073026e04cc1ee8a9b0026060c54b8a8902fa2a640c48127152207dc5468cd1152a022406382af078604847b8824d19ed0626544818d0e99) (ReplayFast.packedGroup 6 0x2a5c02f801300ca2a34128873f00e60eec0028069030a02fc1378a8f08da00140308a9700be0eec0398069030a02fc13a8088800b021454c8aa100c22a5c1dd807300be00140448d33151e148c0328a8d0396019c0098251000e2b7c316863517c219ec33382370aa615e41f8839306ee118c0b980e4800b021454c808100c22a5c1dd806700be004c0328a8d04a21cfc039846d05be019c0098065151a09440068a4b0e7e01440038073171218ac00282a305562f1c04a8a8481132a4c1dd807303222a245b4849d156a122a042c0611ea1019e0308a9700ce2a841da8f4e80cf019c542809d00c22a5c009873f001a328454a808515363d2c0074085801a292c04e801300ca2a341af80c880cf001c039806680c3001c0398061013a0214033c13303f204da030c00700e60184151833b00c201940e940618112019c54d800d1496004c39f8065151a094402a806915421d7c1a68a9503fe18d433380b700c23a0c54c83b91bf603fc2908cc480c304e40038073023e018205bc065151a019c54d800d1496004c12881ff0c6a199c044873f00aa01a4550875f069a2a541ab8a9d199a2a2c0e88a89077a2da40d88d4281270564099408980ca2a340098251001a292c39f800700e6021409b8133054604e478e408580260194546800d0125019e0328a8d001a292c0098251075e1cfc1a9875e80cb0034525801300ce09cc55080651536021454b8277190d021626d806704e62a8400980651536160c13b800d14962a7c2ca836b040e2232032c06704d62a3c1398aa100261cfc0068a4b01122a7c2c0806515162ff404285210a4618fc54c85f71bf633a454a40658026019c1398aa101122a7c2c0800d149609ac547805d000e073403282071d2e2a541b280b71582223205bc00d14961cfc6fd8a9519d20c4c2fd4065839a004c0068a4b00ce09ac5478273154202f4057805d000e2a64291806519d22a54027803106060c2454b853506b2081c445408981ea019c1398aa1076e09ac05e80130e7e003452584d1040e082c0448a99016e2a5401d82fd069a33b205bc0ff158237ea044caa1151e0034525836f0a4614d4445834d152a1884545824110b9019e02e807301122a6c5f68a99016e019c54b40b781122a6c02e8073077602fc0c286b080cf022454d805d002601cc1b783bd0eb202fc547818500d22a8429180b7030a01a45508a9f077a004c0068a4b07e63dac03387830e4d02de0c28069153e2a3c39f857917fa14c454582170e59022602e807301122a7c0c280bf153e0dd40068a4b0026337455083c50ad62a6462086750c8230ac13e4089802609dc0068a4b09b62a5c26b8c87154102161278f3c80272a440098a9f016e3e1c0428a9b152202dc02f800d149601cc0618a8b01ce2a3c56f8bdb0be603ac0638a99011202fc134826715422a4c1d884e2818f030c54580e7151e2a4456f8bdb0be603ac0638085153602dc02f8013153e0034525807306de0eb42718a9304ce02fc26784d50a6a2a84291872c81d72a441e380b681cf031c0428a9b152202dc02f8013153e0034525807317ce039c0f783c10af22a5454c803b06be1d02061c08515362a4405b805f00e6030a063c08515362a4405b805f00262a7c039822104362a2c54680c3818617cc5ed8f7b0e962a3c55083c917cd030e0068a4b018e001c0398c2f0272050c03040859522004c54f80b709b62a340098a9f0b1e02dc1dd8069154201cc02f8be7151e096c0428125052102160e5800d149601cc110828303f62a2c3618bdb007202142f98a8718c618f40ba40b780262a7c0068a4b152e02dc06180690b1e2a8408e8a8d04be04840928cdb151600e40e380fd03f603ac5ed8a890be6318a092c263151e099c549800700e6049a090c30105fa3d4c54c411d8026030c0348aa1016e2a7c006807300ba086c1328ee718962f9c39d808501122a3c5438a990a461d8c1668a9305660bd40b18a550e0103fe1ce83f081fb0edc5ef87a103962a2c3288a8e81d70034525835707e6127c54e40c3816e2a5c0398a9b01862a640758a8f010e2f9c6258a8d00b62a140068a4b188219dc2fe8353018e03f42f6825d15260bd4398806a81fb063c0cb817481d708bc0618a99152e00345258a9b06a602dc0098a9f00e603ac54684d109ae312c29a8771154103ae0068a4b188219d45e68ade81872a6c05b80730112312c5468a9701862a8413480bf004215441d7800d14960d4c06382570ebd039e13182908187097c0068a4b018e3d6a05bca97001a292c0738a9b018e0d4c05b83c51532310433b85fd00d60bdc36b40b785ba0eac54b800d1496039c54d8353018e29ac2f48aa10e922a3400980b7153e31045fc867703421a142fe857901860f6c01980391a6a319c54540e7802602dc05e8c27153d02de05e80b701622a7c0068a4b00e6088410d8a8b151a00e41e58aa10e962f6c2f980c318c22a6a061c3531a0d01860998a8480a73de454440138026017c02e805b09ee356c6e6801300be01740068a4b152e0d64546805b1ae62a12009c0131542061427b800d149601cc0308a8d09de097c0298be7017e2a3c061826715be2a4c5ed85f301ce01ac09c80ff150a065c15586790269039e0068a4b06ca328454a40618026061427b807318960f1c54b8f2700c20cc204ac1390261))) (q (ReplayFast.packedGroup 6 0x2ecc36e86570d361674168408994e20e5c53740858efa2c3a040c30d068901fe0248ca880fb1564671407982ae0aea039c161057501ae27a84f10a9613dc5a9406993d215244914067805e08e411f826f188d01961c28cbe80c7144473b4061808201e202bc1ab156901562ac85e680a7100472840518aba156a01dc327083500e601c8ad30296299201cc13b0286296a019c5a30b560afa009ca6906be29e2008c1511045003e1188296801b0e14299400b811a02a406a8b99047500261cf8c29074d001e2d485a10579001656a814702a60532001c37f19cd00060058a850006193c00182a300262a340008005000e2f045458507151e0a2475f400780060a8c0098a8d00162a140068a4b001e2a2409e8001013e00140608a9101c60954127800915422a3c54b8069098e13dc2728a99154a1dec7ac400380162a140068a4b001e2a2409e8001000a030400380031522038c12a825300122a845498a9700d20d6407d806a8007004c5468001000a0294051800d1496001c0088a9300662a3c283825b15162a845e081cd042613941568002806700445498013151a002c542800d1496003c544813d000a030400381d51a062a1c621803300722a2c10981ea802300140708a9b00262a340058a85001a292c0078a89027a000404f809b018209843418aa100c617cc0088ab680270004003825d152603a40058a850552000412b8a8f000a02942598a9b04a22a440068a4b001e2a2409e80c1192a310c26c803b007217e454a8a8b00d607bc1b58a9e801f000400280dd1522094c549825515420944546809f001a292c0048a97001e17cc7bb80cf03fa2a72007c00501a2003452580dd1522002454b835300162a14060831c8013000412a8aa104a21932000c00b150a0014060800d1496000404e800900260342004c001001a014400280e300122a640078f508013002c542800d076a0022028c001013a002c54280050182003452580e11536004e7bf8f72801f002c5428005001a0ebc1db8a9b01a200260078aa08007015407c8a948003002c542800d1496050c000800b150a064c5438009000e340a000c00900022a3402980131522002c5428005018200345258051178e00cc001803b00722f8c54a8a8b05460192029c00700fa03a2000c00d1496002c54281430012000403085f280030014060800d1496018c02b800100a50186305800b150a001c64a80e880af00140058a85031e2a2406880c1001a292c740806b152a3da46508a9680a70014060800d149601445fd8bc7180639fa009c00b150a001406e8a89031e038454d80c10156003452580510d5a2f1c2f9803b00d62a541a985d28013002c5428005018200345258a93032e014c54880dd151204f400484f3151900260058a85001a292c002805315220374544813d00262a4c0608bc1151600e436d806300121b12029c0050182002c5428a93032e015c02981a31519014e009800b150a2a4c0cb800d1496014400280c100ae1ab42f98053152a01840198039151601960e6800501520294051800d1496001c108803104920c0c54c8217152e2dfc54f406180162a145498197001a292c02880050182015c5f84053801a292c01d805280af004c549800b150a0014052800d1496001c03f8081000200245478a9900ae2a2c0e78e97152a014c2f9860b02863362029c00501820034525800700e6021403180d100a5015e549800d1496002c5428143001a292c004800b150a065c00280c1054e015a009c0131525015e0918bd3185d004e009807d150e001c03981768027002c5428197001a292c15180130c1e2a4202ac1cd1749004e00280c1001a292c028800b150a065c5fd8be90546001c03980dd151230cc698400b800a030405280a3001a292c0038073026e04cc09c81f900162a5c0098a9100aa2a3415982b905622a4c02b8a8b039a2e945528a9480af04e40068129149501560098a9104a20034525800b152e001c0398137026607e409c82a3000a0304552875f03fe3c7402a8a9506a62f6c04c8a9f01a217cc7828a888027002c54b800700e604dc09981f902720a8c00280c1001a292c0708a9b06a6004c54982b3151a01ac2f98bdb1af5004e0058a97000e01cc09b813303f20a8c0098a8d000a03040068a4b04ba0374544819101c22a6c1a981348027001406e8a890322002c54b800d1496038454d8353000e01cc09b8133027203040288c5515323cec5c685f715423d0432f400b800e01cc09b813303f204e400280ab001a292c00580931922004c07186691e9d004e0038073026604e409b8005018202ac052800d149603846948a9116b2313c12984b10b8a015c546400b800e01cc0998005001a002c068816c8017001c0398133000a0034009800b1521004e00683cd000e01cc099800504ee06ec071400b81ba05b2002c061152e0f1c0308a9700ca2a340058013150a065c549807300be34cc54780050be62f6c3d64013802601945468251000e01cc09b82a31aca00160028a9b00c22a5c0068a4b010a178a005c0051536019c0308a9700be004c0328a8d04a20034525873f00e602245478095152a00ec1af8085187a17cc040800b17b62a6410083c11a660a94549409580c22a5c1818061152e0d1403083748113019c0098065061e2a32042c03b06be341a002c06700c2) (q (ReplayFast.packedGroup 6 0x1450240df800a037a0f8c005049107760028de483ab001450141c7800a1a5a0b4c00519d504ce0028c9c824f001463040bf800a2e8205ac00516f1024600280be806300140184089800a2d3a032c5470a7e23c2024c05b1e06012402d808900ca02d4024805b011207c4032c559070a019455781dd0b4209b402a408993de016c044807d03aa2762044c54714c5018e6be888880b7022402d854711e1016e29f80888093001402d80910092049c0828062824f001403e879705d2338c5d585670b12162c17c84450e2501260488049137e00143b482c9058e1fc44a381691101012602d809100921b1c21483e5094206fc0924049812201243b581270a262212024c13300920244052c0a5058e076403e80b4814b1dbc0e3404993b223cc02481e1014907e616381d98a8e23120e3c00505920b1c3fb894d111205a614586cc826726642a388da822b023400e8b7a816b151c29c88ee816712bc73640a5831202da048c091137a14fc4dc40918112024429f89cb07f623c441c81e102e204242338649016d024629f899a81133b644eb405f841204c202dc05f1e06016a02fc05b011226a44d98997134e26b41fd855f00be338c4d78945094a16cc383883680bb12bc02e8ef88113016c2a281f100bf156403e85c1095e3be455a8ea716b60bac0178aac80bb01745ad81c70a26076202dc05b14a5017656c8b5b019d016e0678b5b1e2612bc2b48b551b45016604883a1008e025a024c83b137d008e0248b9880430c7c20b401f859222da00ac0891499001600285bd058600140ff801f002a173c2e88451022a008401187310dd235f40024023802a0b0c00281ff003e114408a805d00b6008c24f86e5040a0ccc28d82f305761e3a010c0051afa1c92002c005002a007c100810f0eee008400a801f0402043c02e805b0de21e2c08e8e8d00b210a420c81f880b3017402d82bb05aa080402f85c509ea27ec2a584f70e09008600a801f0402043c1008703000a017402d873105ea0aec7474005800a0084705873502d2016c02c80a502c60b1c39082f30f2102960af81fa8043001402e8059045602d2002c133000a07f40528015003e043c02e805900421cc4374874f044d029605980a5093e070a0fec00503f606fc16141fb80b601640b18b0b058502d61038734800b016c02c801f002a02d40b4810f000a1c0a05ac0b502d307ec16140b5816a029402e805b00b2007c00a810f02d2081c3728005044e023437686f90dee2e4422181a082d3007c00a810f04221d6a099c05d00b205a416181fd04221cd4115822700b204cc02e805b1c02082c08e841a84230164099805d00b6081c11582270416106c08e86f08417008475741fd82d20b0c00f801503fa043a103c2c90dd105a6745805b00b2081c105845902d1082e103805f00ba016c02c8461000a1ba437b822b044e2af4009420780b60164103820b0dee1174002420b840e017c02e805b00b2084400980050d7a082c3744211840e1172105cabd044d081e02d8059037e058a102c05f00b2295c5798af1069a296a100c2c3037e016c02c81fb1616058a0ffc45703f507f622981fb80b601640df816a83f307e437d842f0df107e6223843b0f0907de15382a5160d069e0d38b2a826f04dc540876d168507d648a843711d507c64ea853d11d907be296853304de351209bcad7026e29ea0f2c3251625078e163895083ab0b1c4a641d383a638cc6b488b483a722f457f888e83a3022c00041cf86961ea20e5cb3f168a0d1c5a441c98ea604240ad41c788d60f0c18841c5946237cc50c41bd880e101401840858efa0214554839b1629067e0cf84a08367281c51b8a210856284a043c0871b0106c6221843f11d5069e1548b0c8347016401f8f0c83430004575824315d9067646b82c50fb1034e1f28599074a034c0cc417982f2354420c419b8b4a16a42764199874a30ec1cf4197832e27cc2a4892e832f151c2a28902832b38ac497853d1475064e289859283230e146734081810213d20c7ceff0b4e34320c6c54b155d062e2a58d7e831335346a9417582ea1b2a0c1c43f1aa50486016801d022d03c66da84a7064603c4090409382e2024a0becb931e6905d63468d5282e705cc081883e82e7200c08487b482cb0f942cc4161930e14e44c6415b9a9a0a820abc65b1479054e16b8c0e829b0b5c5d74145821604340184141885a109209ec50b1e5504de1a88f2c826b0e047924133837e3b52094c5a70251049e0938ab4826312bc77d412b85363902094c4051cc1049e3878e28818b0314677412581920e3a091c2c70f8104860258bb0823f06d417c411d8b4635c2009c01314d20d5c1a7834914e1004e009811d06c60d6c53b411d966a0da4536401380262cda088c5930b222f0407fccc909dd03f62af8ce281f70fdc6c9803281db391c076841881f3115c5b340f58636172a075c4a71a1903a61928dd68027004c5a040e78a1a1e5a024c33300920e92072ca2d02e2212206ec1910db1034623f8481017d033e2b48ce68193032421b844e8193032421d8447136903263f8842f0fe5031e78d8598818733c455c40c1809a105408840b7852a0a8204fc2d711c5027600685a71a1d001e00384ec813713ec27c89e481330ffc1c28f07083502561c28f06801712a400680970dde073c023800a8127) (ReplayFast.packedGroup 6 0x129c73282f904563aa427280f114aa083c3f34273800e363a121c18504ca06fc1f5858d02660be2069c2c701a609c40e484f7030a07fc00384a71cca1ee40fec28b0b3233cc7108e9b077e02a417781d681a709c40e484f7094e399400380d308920b1c467854912b1034e16381c904e213dc2538e65030a07fc00380d312c2152446c40d389ee07242538e651b6a375c0c281ff000e04442b085631bfa090c069828b03fa166471082ee81a721c440a886f10ca034c436424387fe090a138c2c704e10896229822484e313f400382728393072413484ff0392001c138426984ee09a44ee42778a6e150c4774271858e263429e88d48393001c13b8d8b0b9209c46da8dd703be0c540e440ff81fe164213bc00704ee0b1c464853d12cd09de1388dd7062a110c6da81df0393001c16382771282072441842778a7a230c40e81c9852a072213ac437088627f2138c271000e0b1c139c8d10a7a2612138c0070b8e13f411841fd830a13dc14585990b260be408f81fc84db130c135c4a70f1a0c0c6f7426380e6058a12cc40304c5001e12c800709ee17140e3c2090f1a129c0e38e5084d314f44784267838e098e0f481e700610906044824084bf02e4053829084b7217c29e88b884b3001c25385c509ee09645de8def041a389212cc007094e3552120c1451a01085e1428090841f14ec29e8b3083cb0b9c12641c78606130a030c0610e7a132a0d1c4cb0642071a0b3c4ab064a07942618129895a0512090c3e907c2024206fc3eb0b31034e73d869b1b89017e459853d10b5001e02f818509ee1714094821701a6001c1f583e3037e090404882e7025e3a7c6db803f0b1a13ac229833f16b204840b1400781a6017c10b85c5030a13dc12c8007077e16342b18e9f04be0242003c05f01a6001c17282e701bd00fe0b3816b007e2d8206fc18509ee049c2c9400780be13dc06f85c501a6085c2e38185000e083c0d181d707d2164c04881b5025e36dc27584591d7a05aa06fc05f09ee171412c80d301be0b9c12d83bf022a097e1f489ee84b7037c173805f030a13dc0d1825a81bf034c10b812900be06140d1825f0b1a158c17c8e9f01bd097e2e284f703ae0fa408a81b5025e36dc01984eb04d232445be8bc5074d075e1f78c3901c20be20d1c3bd01a7017c27b80d305ce099a069c4f700be1e940c28599051e068c2c883cb016a11e44f780d30e25068e2e2821709ee017c12f8599051e0a1c2e3818504c602440da812f1b6e0afc15d81d704d604840d1845902d509ae09785c708b2059a132c4531829098e27b826300bd097e27b805f0f4a085c0948265014e0b9c0da812f006609a412f89ee84d3058c799841a84cf098c0c284f7017e1662132c05f030a13dc2cc80bf04c715842c8425f89ee16442b08599051e0454173818504be2f141d4425f8b8a0134209831f03aa1e2415e425d87fe3c1a08ac18509ee02fc78a809081a70454069425b817e164a12ccac116aa2a8a12bc0a71c45085e094801f09fa085a00fc5c7003e1ef212ac3ff0b59094e0448206800f171400342519d121b72127c3151729093609782ba848b091420c8417063e0512122c40101120514193841c8487122c0d2847280ff0e7c03f83a483a7270c21789b8836f06dc0b5419b859e1062094c05f0412171427b828b1da2389c020819b09ee0a2c7138ed1008208242e28185047e04a474f807104220b947558090838b0ffc0e2419b83e600ac14c8ca6825308242e2818509ee0af43d782bb03360f2409785630122084c0388e2680cb0f2c671405f80be13f4032405f849a04b402f85c7030a13dc0df8241025211ec17482f908fa074c14480908253093402f81bf133e13dc12085c5143221042e38a3f03a6275c1048437047e093c0948a2502e2090c1228c10825304a4769424f96fa13bc1e28adc849b13fc02d424985120be2120c2e5041e090417c42458a96066a121c3fd057a0b0416a811b084d09062e2826704d2001a11fc29b1cd108f610689fa846f15d42b98090838b374c641405f80be24aa096c2c91019026e096803080bf171c11b805f09fe026c11d89c280bf171c2e284f7095e074c10484ed0ad6152c4fd805f147e275c11b8b7d068a071418183cd07a20e7c4f8423b8b0a15ec6f9415b87f204240ad840c846f273427f8a30846b0b1c3014231846a076616381d9129908960df8d0a82f30ffc0df845302f212842398dd5070a36ba052cebf1cbd026e02489db0136278a042c56b0ada0242024c05b01fa016c05280850091082e14a8231044902162dd8dbf1d26021202ac05505d60bb42ac823305e2082a052c0a5046b27642a388f284670a3c5d640a5814a016a116c5590b8212bc7508ef8845311fc24080bf040108961b883fd02e20b4c234405d80ba0152111c28905060242050c2e919c6028417c42218ad212bc06785c11d4100ee01d8030843b00ec0ea421b89ae133478540858f760b144334015810a050c00a8a51072a0e6c527421785921eea10ac2e9020a07ea029c5a700a502062d385ab0101021e23d80be800b001404341bd800a06f20a2c005028903c600280f081a3001406840c7800a031a109c0051b8d08460028b8280a3001402840a1800a0282105c0050519081e0028e44840b00146824201800a1b320ffc0051cf107f60028f1683f7)))) (q (q (ReplayFast.packedGroup 6 0x1e74119859703320df405f417f903a233c46488cd087e060c709817f092901460dc8050863f04240bac1750de901c6038809083e30b0c00e81f0863b0b1c43441938516157c0c9431b85921f4a0ecc44903b10b0e161801d058227ba18bc4f71aae034a0bec31902f90c2e17485c305e708247878e3c85c30a2c2898ed0859b14fc6d442c3803a0ad2159c4f701a6155c052828b03250a8e14a815a84f70b1c19340218802008212ac5891575015658e805484a716d43d8424d85920602123c1bb05f1086e1518ef8840f11246ef41f1863e0c6a0c0ca5f05861f220bec4430be105ee6a483ff040d04a62d68129083105b66908d1b028a117a072c0e51b71049610c816a819b033478441078646105a071c1b91d39007600e8db511fd03662878ed0819b3ad469040978916398c1e5859680f3114c1328f09189101ae22f8f08806b01ac113401d803a00d467d850b01b101ae03c82f8806b0b8467d85c7012e00d474c850b09520c8c791832b03aa0c2c12987510ad2152c1038411041a01ac01585c504f60c7402c817b120e0b541798bbf0302206a035c2e11e46025c01a832b064607541ff8d2e806b3a642e3801d0d8e025c5c98e15003a12a467d82e10b8e05f402c850b0b8a0fb418b80351cba0a441788e59014e1ca478884d7120e0ce415e403588b2025c290806b0e7a038c01a8239048e041c5768afb15ce2bac066863681c73c8c74e82f901c62e7c042872880d712a42e28f231d3e01ac0dd80850a5a392c0598387068901ae04b82f902da2e7c02181f0803b025c67d82e100d6171c00e8429012e3c8c0be8317059a010c13b8124803b007404b8cfb05c201ae254832b1e460c8c0ea83310b8a094c12a82b3041a086c2b5824c803b3a6400e82e10952171c6da8cfb0b8a0c2c05984d700d6218c2a48898803b11dc00e43178952385418b856b0ada1c8c11c853286830d041864347910210dc44d4343858e150443443418a861504463433188f6033c23b872285c33a6416388690a92212a06cc2e1066101ee06c807b1e6601dc2298340810f11f40434341821a10720e0c2f9035612320cfc5970942067c028c1c100a10cfe1328ed7077a0fc406d81bf08a635b219ec443086e2e5a19dc98108922542170c5410a860b84472433999fe2702199c2c712d90cc6199854906610b365c98e15059a0cba199c9b1089227aa198c927089223c200ec097095238545c983170ae2007411c81f0865b37d4469854313190c9e2a28547118d0c7e2a2854710a10c7627b8cfb01a50c6e42d854911250a8e5be82a2862f1ca46848239017a1c8a07ac5b101e909b6253826c862715a43944311814e380a187c2eb1cf90c3646a854912b90c2e0e1851e8613150c29f885a85670acc68440d59a320352182ca1f146a10ac50842e385c6217c181c54911290c06180844d086a1f32180c7d10876245217fc85710aa39ec42642fd870a0cda17bc4f71982034a17ac2f71206150449c42e38a861504428413185ea04c2169c2d305c50bee19484c8803b007400d85710ade08e41c5853285ef15242a189f88107005c04142dd811a0b72041c0290666020a126ce31091a04cc12642f596aa3c4a177c54711a90bb6176853f0a8e2382176c8df0a86267a171ca310a862492159cb7d016501762ac805c855f0abc15942e1889223ea16fc3cb09190ac615889390a7e24ba16ec3e507523a940cc42db88aa147206fcc3716ca037a169c5470a7e249a168cd4f1ad90abe157853f0fa50ae629f85471051073e28a8d9a80cf12d403382b88397072c6ed82d1167a0d3c59c41cb839e072a167c2cf0a8a151c47b41cf839e2cec1a88b3685a30d6c1a48b42859f242c2a489e6859b0e240de8ed2828f14cc0a3852c854b27b415242c38a8e1ff2160c51315823be42ab8abe8577135c29742b9870614ca15ac2b50a86150429f88fc856b0ad4496854913e10ad62a2854712010ace15787d68563150c2a38a3c855f150c2a3880c855b0f5c4ae42ab862e0c6447b42a7817a02ac14840a9854e02a41b6836106ce29c2154c1330b2d0a9e05482a706c60d6c54042a794ea0da459e40a981520a9c1ae835f15050a9e53f836516910a964f089b307aa274a052c5571df2029456042a38aae02ca14dc0a3015e0a420f8c09703e2326a0e1cb7d09aa34220a3c26f047102a659f8b3b06d629ca01bc9c5143e36445084035815202e40e14001806e00d4000413794fe051c53240f181e204da070c0e1179d08161e889f881ab2c441928b231b4a011c04680ab01aa0e445cd410b9e622c44686810b021a0812146c50f098509d6285859283a709d40e94289959a132a142c4350bb90a061f283a884ff01244ed41b1836238ea0b0c1610a7e14dc4c2427d8a1e04420d8c8e703621124484424f8d1a093a040c5a3010109ee2d68c53082639ca138c271087e11343f0427982122b8213bc1bf02d909ce163883284e31f8c223896484872eec265420f841e234429c88d2841f14f42a389848393152c74d41858a962ac2069c00701a60b1c4a7853d1189039607289a48223129c73240d381a613dc13881c9094e399447f40f1964e2b44536835d14ed034e06982711b6a07246eb84f7000e04442b0824304e60a2c2cc83eb022a06e41638dd709ee0a2c2cc8c65065606146ec8089000e) (q (ReplayFast.packedGroup 6 0x10cc2a18931125e001c35441ef8a86245a0f6c54b033712a4557412987fe34840cd832303aa04a20eccba9037107165d480e7004635f40dc41bb895e2d5415d41b9861222d20dbc5ab067106d612d85430a6e21720d2c25f1d3d067e3718c0e83330a542da817107fa304473d854b0d3a1a8435c865d094636520c1c845021228420bcc1091141056648881091055008e0ac81790046151c430418183c2217a0bcc15917520b320acc1591b92008c25b819505820562029c06505d2338c5b981790909010614585c50a260b8404980530082320a0bec065090905e63398438815702ac1bf83df033105de718821c80df01bc3d1415f82f21232038c20903ca171411f8177030e04d423a8345044601c43ae8cfd05ca02740af85770ea2360a0bcc56b1d4501c60f282230eba089c172807080df0a2c170809300de07ca0b7c9c713c6046441c4159804612dc0a2cd7d056103be10481e519c60ba40dd823681a309446bf40938a26389a043c1091b41020e1c281ee80fb04bc0db406b824202446cb8198805f0a2c2e2820905c2144c11f822b00de07cc108802f1ca100361528a37040a2782002caaf001a343c12b81a50009014615a8dc9032d008e0118017004e12dc0f9805103e21e7429f85470e8901460288023096e005c01381f3010607c2028caab0047008c2a380350a8e14e40358023000e12dc18587db0592060415780510fa901ae01184b70a72151c180806b0fb60b24157807d0fa901ae00386f50d96008c2a380350a7212dc1648181055e1f5414587c700d603443e5406b8f8a1f4400386f50da21aac3d9806b0f9e08e4049406b8b8e01aa01ac2c90f6d008e00384b7006a03bc0f681f10a8e0b341128023028a218c0438200828b23a40be4023844a001c23b8183004501562298055033d03be01a84b7024a151c4748035030e12dc092800701de05640b78179028905662a3853f030e24140bc893a81df00d40c384b7024a001c01186f50d961a340ac818301dd008e2a3853f0a7212dc4828937127604d401141b1800e0afc3ae418785d2019423e82230eb905e614583e51c621d740998dca824b06fc1328453077a05e4092847d014104960df81c1091a0794097812482fb214c42b831f102505ee11482e900ca2dcc24280fd03b100d601a854702f600d416685470272001c0be80fd10c61bd412486cb0d360bfa0bec035059a151c29c84b703da07c4195885c82f7216421a8854812f217c42c82bd10a900d62e38547006a06c404b416f8a8a151c25b82cf11f20c7c41041458a8e14fc15c8921063e243a077c5450a8e12dc16788e505560a62068c3190531025e01a85470272001c04b81c5028a03ba04bc0350a8e001c25b80d101de1bd4365868d02b20a2c74f809682b3151c29f82b9123209e448740d18452338c174892b0ae206ec06840ef922624740be88f4806b151c01a8e2f03e900d609c8007006a071407781458dea1b2c34d8547049205141458159123e245473d88dc82b316bc0dc86d8828b151c29f84b705da246473d892081df151c29f8539126e0b0449d4035800e12dc1ff8035048a1bd436586af0a8e05640a283ff138205dc0778019005a346c18a84bd094605ea0a2c007027209241ff81df053e07c409a816f03ca0b9c09781b504060514131416f800e1bd4365861f138203bc0b78cdf030e06b413182bf85aa1b62124c827103e1c2c4128709057d09162a3853f0a72241449b893b1a1e0a2c19341bb837609220e2c065090a056610481e4806b170c1748065038a12040f88223026a056401a820304890b362a3853f10bd0afe37a86d10d561b245a885af181e35fc16c83f509263acc38f42bd8b622ed214cc6af0d1a102c207859b154d08765fa8198841b0d1c2178f1883bb001c60782d51c5a03d20afc1dd1b320ea204dc5c503aa0af415f820d0135056617c815f02b200cc10e82be807b00f465580db075109ee16487be80770ffc09a8ecb028a00ea11ccd8d092907e601582990406329a0ecc25f05f1006e00d84fd03f1006e163801a80ab0e14784401b803609ec25b82ef041e170402a401b80360762035c38500d508d6076803e83b3151c46c419f88a609946d78f0882ff114c250401b858e006c2a3817f096e0764467417f8a8e006c17786f50d922d444678ab110961aa40b0c54b079a372a00dc2c7003609ec0cf84b7085206fc685817f02c1067e0bf8539181505fe163817e80370b1c0bf801b04f6067c43a8d8f037e114c6858e051b51067e0bf84b7046a05820bfc27b003605fc6c781bf08a6342c177417f84f6041402882ee8037006c0cf82c70a7221d200dc01b033e05fc435843f142d05fe198801b02fe1bd200dc19f066209ec25b8d8f059a06fc2eb83e51a1610a47188b530a96165c56082870472006c16e419f833e0d2a11ac27b05160f946e5854b177e14e416a875d1bfd067e198819f0b8e05fc11a86f482ff1b4435586cb0d361a342a382c702fd067e082827b00a20b1c177405185160f942cb819f0a9601442148e09177d0cc6163833105df14fc177434b858e0d2a0c1c3e5030630542a5842916a50cc61638331069712dc10743498a260592198c27b06570e1477c4327834a025a119c3e50ab2352c23e847b04660a1c048402387ca0e1401141b99b1a0fd20c1c3e508f2) (ReplayFast.packedGroup 6 0x2260038156810b07dc0d34083800e041203bc9930036261a037c4630905012609981ab07d6122a020c00700820b1c0378048808301040248d7d1b3a14fc44440718f761154440406f8a862312024c04913c2001c0f1404980de012403b89d100e2020c0b789bc810711545b3407796ce115c037c06f0ff101c602489e3000e254416b899a80df001c1628950809322344998048801f003c16b8c1880db3b7475f8ea280cf220c0038949058e35f44e440658f8221e2013c02704e225ac220898280bf20b404588ce80ab027c46b403d800e006a01dc4351b5900d628580a48053066c4c7402784e21faa012c5691d45008e38b8db2802f0c444ff4007800e00d401380231af200ec00b82e905361d7200bc007004a005c01a8027004635e401d803d022e3c8c05880af0aee00d40df84a70b8a001c05880af014600a400b8077068a058c27a82911d9d00f66bc80b101463cc41f88264807700d401180071e4626dc01e4023804e001c011872a804f071c003802700dd00d6003803501ce00ec0038035041217142878f290f1900f63bf878080771bac1648736806b001c01186ff05921e9c6be872a805f37ac21a857d0d51007e22982410112041a003c03500a6007c01781a5006a00ec0df806d0b8e001c17480a10eba0994780803d11fd001e01d801f006a00bc0368055041a0b8c01d802f003e00d402a806d034a171c01e81b1000e27d201ec097051200f40618be504ee12641d440078b8a00d401d802f00da001c0558067068a02cc04283e702ee026c04181bb07ee047408d80f5114d00d601780350046171402f4035804606e4017c03b003e00bc01a828b0d220fac06c403580ca00be00f802f056a00ec00f8125030e1714104807103ca057c495401f80da024c01a802300a6007a01ac06d012600d42a1827a812700ec03680cb0516038c07082c3049a146434880df07d6024a070c03b019603761458348819701940368023025a008c2a1831a81370e14610409786420ca4178809a80db025c029806d0196016a06cc0e30eba0b9406c4047811a006402381a280ab06940df826508a60ef424680550252038401f82b70eb9036604883e30551032e073809780da008c45b802303b1024e1f1821680db024c029806d0125023e04787d8812701940a2408f8ffe044c0b9808f03a21ed202dc16d117900ee01d805b110e024c01180531111024e049803b00b6025c44185b105d2001c21a85cb0d921a5407d85c3004622241fa826905c606b404182f904be05f204bc0930076016c4418007012e22fc2a18862812f10d42d880971bd61aa42be88f080b7032c02d803b0046014c4e640cb80ca016c01d80231399016e02d805300ca016a04bc4350db22d4c1fa86a90a86152413080dd01960ec43b98775187d016e04980070076008c13f805b138610d4354816116a5016e01d805a8127024c01d81c50046014c4ec4093838a00ec020c8f30a86278201dc09700760104458802300a622ba020c04100a601b4020c03b012e008c0328a308077010401d81ff012600ec78081b48083024c01d8041012e008c00f817b1169024e077803b8076014c2e28023012600ec02fc21b00bd024e01d8053007601b610485130b8a0a2c170802f012638d40fc806d03e500ee0208007012e008c01d827b034a22d406c848301ca0b8c2538aaf04ae0212072c4491446172c36880f713e903660118097008200ec45a80070892288c2e586d10d5603641038895000e288c2e586d10d561b245a886cb0d3603ac19280e507ea124c5d981ad079a0b541d48be505f100ee02080970b8a082401d850f04d900ee10485c5000e112451185cb0da21aac3648b51004628fc50c8c0f0282077410382c905aa282c1fe89f1101a200401d8a2481ef03dc4868141123103de29e8a0f13ea050450e40418082071404b8a37004628cc029c5c51bae142c07b85c51bae142c6da826b009e3ab2028c1990329010602080ef038a025c45e802301f9010602981c5008221840288134810712a404141359142230401188b7114a15240a0853d112e1b8445d81ed1afd01460e28097117a008c45b88610a9203a444b404180a60144020412b8952095207bc20904d501060e28041012e04d428c8dd908b21b1c1458db51d3616640ef81e9185206f407b818d03423a7c09541a182e6044c0d0418d9222246c41582a311c503de5ab852701ee201209aca4914420bd450981410dc235fc0f68a3880a307140298041026a0bd41ff8519095639340ea8d2e808307140118a41008207140118a0d13420a5450d83f90b6a0504370859f1afe128c028818d0329010604b81c50046010451e4053812e0714011848300a622f407ec1ff116d014e24181c5012e014c01180fd147906de1458db50a323a6c254869103ce399412a412b836e34ba06cc3ff0b8a129c0958d0d0039025e04b80d90a86216206cc0970af20b4c032c0ef01b1014e174806502fa014c5b981a91c3a3a72095cdd31bd1025e0f7812b0af2150c04b41ef825607140b6c54310c104d61928e0d026a05b20e3c5c50a1e071a095c0ef0af207bc06cc5c50a1e129c6f8820913f60f2406c82830aee09ac66040d98412129c2e2850f025627ec13380d883e300840c782591dfd07be0f780ef8b860ba407782f283df071401183d703de))) (q (q (ReplayFast.packedGroup 6 0xb5c003804107ae10cc02580930926152c353869b1cf636740148978816315e4058825307ae0102058c5790165003600680b0816710cc02040b18af201041eb843304a60b5c29f800712b500366ce802f0af2123c4d9800d0866094c16b800712bd00be11d802e815b10ac06840a997520102053c18f003901d603a87bd0a8e1eda03acd9d00c9006600c88b1102e01d400388770526228c054889f0856056c0c080a6815301d4038885f08aa0cd42d18547116a3bfc18140a79b3a22d2038c0710f7d028e003887a811f146468840018002010a041cf3103e100fe7988166800715ac001401980e21efc0df807508ae16fc25082d116c200fc00c8d8680eb039445e4071858a001c43b4067800e21aa031c0110081011e0208007008e219c74d855f008e001c020886700c63a6c28c8d1100220f342a58953129625546f9806680c7010428c80390022001c4a58dbf0a3a296416d85a1085225544a380671bc2093c6e240478082004416382c5008e223c443851714b217542e7807100ce224421485a11b8a093c26140478526010428c806300ea36fc28e8a590b4210a46f084c500ce0c540ef8b950d162d4474d854b1afe011a03ac041058e23cc160853d13bd018e0208519058a0b1c00880071b3a1de43fd89bf1d3634441458167077e33cc0eb855f17850186003894d058e018c4ec404f800e285a026c6e7066d012e2a68092809302b40be8104805b107402580b28023142c0088477002201d40418061009200b47694049802201d4041847508f239ac026804f04261a442c9804905f1013e0268007009e12641f5808f05a202da047ccab0485013e03a804d1b6a375c02780a3065d01864e7806081070ffc183406180ea011470c40539caa1312008c0110a32014c2c9869107d6020c099804d05f1014e14580118a16004409e8d79009a01842c881a9093200fc05b4011827a38c46da8cab002204f416f8e3100a6029c0d48db500ea01345d480c302c6295404740a78a160134051c17f016d014e09e83cb009a16340e040119af20044285813d00c202e405d81ab014601d400e8bbd009a014c62f8e0f0b1a0be2051c075003a0114069804d0942129c6eb84291942013c5a981eb047a21ea030ce31189202d2008c011016202b4246854b1d8900462a580110a2e1d0c6e040118146152c053828700ea013402280a9024e12642c781a9007e018400887ff0fb21fb440387b5101e082c40440a98a96142c2c840a7850e01d400e8b65009a029c2c88127093206a40b580b6814f01d400e858f19e22d9402680071b1e05fc0618e428147152c13a40759b6a0f943ce804500ea0e94140837b0786130423c80bf02c901d61f28be50a161662026c0750a3206fc026806480eb06fc05b404d8a2e013424f85d4809b145c0228dc1009a1734063404d8a2e115c05b404782b620f2022ce5b1635010e01c80b70d3e0b140038a45101500e605b8007008e00e4164869f130500e634f800180020054000800701de2622013c9890a7e264a00ac0070036347a000c69f000202dc0038065002a3a6c145859919e60efc05181d703fe2f0a00ac0470002037c05b800707da01042258027002a010c01c804515f603140268c7d029e029c03a8a7e808b052c0a48a7f0a022c82021c0b71982010c0228c7308be02a2022c03916762b141cc8b46807302dc22f4015816e0fb4023801500722c12021cdb108be072a01cc04300ea035c01c80c1008a2c0409d8ae2808b04fc0a48ad280732c5c09f8b20802b02dc1f6804701be00e40808015018205440624015808202dc1f68047198203c46d880450029037e00382c912bd03160038b2115f605540ae8b17028604da013c3d10559000605b80df016e00040238041089603ac0d78111159e044c081846115fa2b945c08c5d1b3e29741b58afa8003011c05b800701c203ac0328e9b051638442cc83e9185201d471a84e70222375c08980270206116c1ce8af514ba2bf45768af900020312023c047000e039c3f280f30fce12a473280f681e7001c29e87c281cf001c2a387c2808f02dc00380f50fca03ec07384610fd61f843f187dd087a03cc1458599062e1f0c3798b330a92092c3ef8ac907d2011a07dc0b71c3d03d605b8e1f000e006c3f540b78d3e02dc07a80fb0ffe039c68980fd9022150c3ec40fb81ea02dc2a4869f0fb103d600380b7058e03d407bc7df0a921f0a07ac0b7000e0b1c2e380e71a2603ce3f485430f8501960038d8f00c902de16282c90d3e001c05b80ef13120674088854912bd03be0038547033902de00382c90d3e03ac081897112d61c74349864b01de26240038943016e07840ce40ef800e0b2434f8879094e03ac4b8896b0e3a1a4c325810301de077c67d8e71147103be00380b7128503ae1628007059220d2073c0071b1e048c3f540818ad20c3c2e0808081cb001c6d440e38a1e2b1a046c0d5064a114c0868021001336940468dab001100ee2d8832505ee0a1401d83cd06de2e6a070c51701bf173c2ea85a11cca116a040c3131dfa2d540408d4481970a9c06540d98c8a0c12052c00712ca02941638a0881970a440fd84308167044c08780f3082d02be17e8cfa8157001c00d8de2814b35f444e409f8886019a04dc5db0541003e2db800e812f001c68f40938f3235fa045c2c71149) (ReplayFast.packedGroup 6 0x39c45214031800200cc0248a3880530004025800111760004019801108ee1eac04a898f052600a4046833e805300040148477001e2114508803700fd00a6000884508ee003c01987ab03be00bc4d18171117602540238a1f007228440c180290d161a6401840398022042c19f40338066064c0008d88806b00040ca4033800222ea018c0011836287a001c0011486291c51a8003143d00be0258001800e000200fc01f1342290450d802f001e0144421402f832e286c05889a1003e290416b815300721b740ca822f0cae1c4404e4027885a011a00fc2b1032622da00ec98f13460b5c523401b96d6115c247804316d6115c00d40138026011a00dc51500c1005623b800e801b00540254001801a011c00d801d00220004214808b0106009a000c5c70036003400e85190002007c01f802780920086008851903f9007e006801b00420074040801f0a3237641638027014a2642013c00d003a006c0e4800d003a008400d82c7003e1bd436886ab177e0b5404783cd0a3237640088d17011e0a2c17c812b035a125c4bf401f9b6a077c163801f0dea1b2c29e86470d1a2324043881c803f020429e88d8803b009c006801b1e4612a40178031003a007c28784a90099007e0f38091003e143c05b40318036003413e808100620b1c01a8994806300340108047067a00c42d785cb0d961a34163827312d21d4c084831502ea002e005800e80630b1c2a188c9103a04240188175001d00c62d785cb0d922d4468a402f858e00bc010801b001a011c01884290892022c041895907da017c1e9805901c500c60188081005e00840238033006b150c46c40338dea1b442a188c9119e05044654031801a006c13e8340805f0034254802100360b1c19d828d010238e42e586cb0d1a0b1c18a802f12d21d4c419402f858e0c9418640218036003402384f709fe172406982f7062a0acc1638081132a0c3413e8969004202bc0074021964a2edc1b7868b1a122d440c2401b820a006c6d380210a6e0062010c02f0b8e020405185af01a6172c3648b51001a129c6da850b1bae2ef4678805300620734031818b01fd006e017800d008e006c27f8020805f171c023843700c5006e2e38061001a011c00d806700c600bc1928099001e00ec027803508a60192017c00d0686008601a80e48037171c04080a30b5e172c36880470036013c0a08062803700340088070801b006c04b808100d201d403683ff001a114c32c8479004234840198040801b003403482c7003602042e3898b12fa25bc017807700d621ca006c07500da0ffc0348047085210dc0108d211a3a00cc006406d8036074c163801b11a201b400d85c70a860222036c01b10e601a403580dd12f901ae14580810036262c2d7875500f60b5403682f9023e06b403583f5017a045203dc5af0db21ec427b8dba80f306a42298d5880eb020400d800f058e20bc4c5893f12de06641074069858e006c468854912b5003e003807b00d2003c2a1892280e70e4c19f4069801e150c6e8400f80d2003c00d897280d3003c03d8a2700f6151c491400f80f601d4515806900f6248c4bc807900e622ac74d81b70a9628a4007899c80f31e6c0ff406980f601a203ac075058e23342a4895680eb01e403a82c7119a14f44ba4075836e01d203dc07b1afa367445440a78632011e0548046814b345c095808e812307a4048408b8886022a050cccf169a280204fc5ab19fe0a747244081800e020405080268103020404f40a1813e04140ff409f813e04c449581930155027e04f85130155027e110892a804b17040124027858e0cb2000c027000102560c3830a809300440ff8d490091024e1788ab481230bec00e408b8892029201eca5502c600f2042c0830022146401f845e808f001c023823080ff04240c482a080fb097468d40398072324a032c1bf000e099411a81ab00c900ee00380ab050a00ec1e8831c80f72ea429f8547124101e6003897680eb001c163886e80e722b40398d7d145d01ce003897a80030004163803c80e3039400382c70a86212a036c28f048d019612f811e80c7022c003886c80c3009c03a404b804e00f63ec803d0a7a203a01ec0fd0582019201cc65d033d009e1628027027200e428a8139004e001c5d48d9d00e214fc4394027859204e403280390a26001c28780268067025438a402d87fe3122014c42d1b8500360168029001a09941de81bf085200cc082803d008235b406d821501220be4143828301962eec71b403d8066006c014802d0852003406981ab035209940df82d1023e0b2c03d821f0432029c042896e80670034016802904ca06fc214803d008204bc03e82e7006601cc5dd84168083099462480791b5e033201ec029005a003413281bf19c60ba423e80a10eba1e4c2c68ada805b00b401e81d2805b010404f802d008310dc0318028805b0b1c00389628053001c199400980420354192810d1a420022006c7f5019210a400a80a7016e130401640058a82000e29f8003005201841eb84330096094c16b80071309000e29f80050b7a003400184af005201841eb84330126152c6238345039e001c0364005801a00a42eb848f095e01041c28191000a152c2d185ab07fe01fc36383cd0125010601780410dba053429f80b1800e2622020c02f0d3614fc73d8a268053003401785790162)) (q (ReplayFast.packedGroup 5 0x8400440038026002c00880050002151c021803b0006009c00e4003800214e400185470002029c00e8b950d16195410d8ac10b8a08bc14b803080270014000854700650046006800b80a6001600280030a7a0044006803b001600fc00e804300920464003805480230014001853d005e0102005c005000614f401780110081001601784a9008a001402683f90026002c00a84c9002e008c00d854b1afe1b7434d846506de0cda00dc02f008a00140268013001612a4296836f014200bc0228005009a004c34e868f07f2007c013840c802f12a400a84c90b8215a42978cfd0bcd00560178045000a0134009800b062a009c5ca868b0d3200541b780a0802b3424254853304de00bc022804d000a0c84009800b1722051c67d802b03b6005c269400b802a003c00580231a12009c18a85b50a962e543458b510bb1004e0178045009a001401c8013001e34242a5800b062a02b40678036802700bc0228039036600142548459007a0c5426184c90386006c3528493079a004c0378c1f004900f60268b9500361a2a017c543008614fc000801d0012009c7978064805b003402c401b8d322d44257804d00360dbc29680cf0a9635fc01b40238076150c01b401f804635f400f80630a8e150c000801100bd008e00f806101f2019c025401f8202357400f802f04ca340403c802c803f11f40808007003e114c0768d58803f3574017401b969a013200bc4630811003e1c2800e801b00342af80930b2d00362e08ab5045a2ea42af809304ea3b1c02b830f05d2007c00d81690f2a003400b809f05a2008c22c825d00fa00f47668d86803f2ad4178855f0b26144402b85970a26007c0238120803f0bac55a401b80360044000801f0a72000a00fcb1d0466170423b805c8003000400f403d800200f2033c00102f10196000818c80c700040ac40558002015202dc00100b5017e000884680b3000417a405380020ac2028c001032d013e0008df8809b0004510404b80022062024c0011055011e0008736808700044884041800224e201fc001125100ee000893c8073000451b403780022922019c00111c500c600088d68053000444b401d8002246a004c00110c100160008a12800700040ca80010006060c4d182950052291c003898f003a00c42db88bb1b6a3a6c0ef854b0135000e0008003000a021445d4005800237da001c001005e21144d18029148e290c00189f7001228d40028a1e8013001c03940038002211401483930012114c0014031800228e2014c001134600c40008007131e287c2dc8295005228d401988451422060c06c86df07f2056c45d868b03be1aec49a84a30a86) (ReplayFast.packedGroup 2 0x8d7d175200640008d7d06123674000c001001a000a000c0010007016c001805904fa014a000c003000e03a400285470001001e0288045009d0016001803b000e03a40024007803a014401980351df2003c0cc80488007000c002c007005a016402880050a9200840144005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25008 : (runProg 6 (evenMask 217) (s25008,get4 s25008 0) p25008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h46 h54 h64 h94 h96 h100 h107 h111 h115
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u51 := (R u115 Z2613 115)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s25008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4859 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z943 u51 51),(R Z5758 u107 107),(R Z943 u51 51),(R Z943 u51 51)⟩,(R u121 Z2117 121),Z3384⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5128 u20 20) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6876,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,(R u111 Z2443 111),Z3689⟩,⟨⟨Z440,(R Z5265 u86 86),Z440,Z440⟩,⟨(R u1 Z1672 1),Z7197,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2688 u20 20) u51 51),Z4036⟩,⟨⟨Z654,Z5491,Z654,Z654⟩,Z1902,Z2885,Z4544⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4926 u78 78) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,(R Z5814 u107 107),Z1009,Z1009⟩,Z2204,Z3454⟩,⟨⟨(R u7 Z317 7),(R Z5155 u20 20),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z6900,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,(R (R Z2506 u110 110) u128 128),Z3741⟩,⟨⟨Z503,(R Z5289 u86 86),Z503,Z503⟩,⟨Z1744,Z7479,Z1744,Z1744⟩,Z2719,(R Z4130 u20 20)⟩,⟨⟨(R u71 Z742 71),(R Z5575 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1972 u110 110),(R u121 Z2955 121),Z4670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5044 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z5862,Z1077,Z1077⟩,Z2255,Z3550⟩,⟨⟨Z334,(R Z5192 u20 20),Z334,Z334⟩,⟨(R Z1391 u92 92),Z6988,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2602,Z3833⟩,⟨⟨Z553,(R Z5427 u93 93),Z553,Z553⟩,⟨(R Z1790 u51 51),Z7823,(R Z1790 u51 51),(R Z1790 u51 51)⟩,(R u62 (R u54 Z2786 54) 62),(R Z4232 u86 86)⟩,⟨⟨(R u96 Z804 96),(R (R Z5673 u100 100) u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,(R u71 Z2016 71),(R u121 (R u115 Z3055 115) 121),(R Z4766 u20 20)⟩⟩,⟨⟨⟨Z141,(R (R Z5071 u20 20) u86 86),Z141,Z141⟩,⟨(R u7 Z1149 7),Z6752,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2294 u100 100),Z3609⟩,⟨⟨(R u71 Z370 71),(R (R Z5232 u86 86) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1578 u32 32),Z7073,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u115 Z2655 115),Z3885⟩,⟨⟨Z590,Z5463,Z590,Z590⟩,Z1832,(R u115 Z2857 115),(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R u26 Z882 26),(R Z5705 u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2059,Z3255,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u115 Z952 115),Z5772,(R u115 Z952 115),(R u115 Z952 115)⟩,(R Z2131 u107 107),Z3390⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5132 u20 20) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1225 96),Z6886,(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R u111 Z2451 111),Z3696⟩,⟨⟨(R u26 Z459 26),(R Z5270 u86 86),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u65 Z1695 65),Z7229,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2692 u20 20),(R (R Z4053 u78 78) u86 86)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5497,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1914,Z2910,Z4576⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4934 u78 78) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1018 u92 92),Z5833,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2242,Z3489⟩,⟨⟨(R u71 Z321 71),(R Z5166 u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1349 28),Z6911,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u121 Z2538 121),Z3760⟩,⟨⟨Z518,(R Z5296 u86 86),Z518,Z518⟩,⟨Z1757,Z7600,Z1757,Z1757⟩,Z2761,(R Z4162 u20 20)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5655 u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,(R (R Z1976 u110 110) u118 118),(R u121 Z2962 121),Z4712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5055 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5872,Z1088,Z1088⟩,Z2259,Z3566⟩,⟨⟨(R u7 Z342 7),(R Z5212 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z7032,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,(R (R Z2611 u118 118) u122 122),Z3858⟩,⟨⟨(R u28 Z558 28),(R (R Z5445 u100 100) u107 107),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1820,Z7844,Z1820,Z1820⟩,(R u62 (R u54 Z2792 54) 62),(R Z4248 u86 86)⟩,⟨⟨(R u1 Z817 1),(R (R Z5678 u100 100) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2022 71),(R u28 Z3091 28),(R Z4773 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5091 u20 20),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1165 71),Z6789,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2320 u46 46) u61 61),Z3620⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1586 96),Z7106,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u115 Z2659 115),(R Z3978 u20 20)⟩,⟨⟨(R Z596 u92 92),Z5470,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1836,(R u115 Z2862 115),(R Z4476 u100 100)⟩,⟨⟨Z906,Z5730,Z906,Z906⟩,Z2072,Z3318,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4901,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z964,Z5784,Z964,Z964⟩,Z2164,Z3427⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5137 u20 20) u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1231 u86 86),Z6890,(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2472,Z3713⟩,⟨⟨(R Z488 u78 78),(R Z5275 u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1703 65),Z7267,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u115 Z2697 115),(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R u7 Z713 7),Z5505,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1923,(R (R Z2925 u118 118) u128 128),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4962 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,Z5840,Z1032,Z1032⟩,Z2246,Z3503⟩,⟨⟨(R u71 Z326 71),(R Z5175 u20 20),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,Z6923,Z1381,Z1381⟩,(R u121 (R u115 Z2547 115) 121),Z3793⟩,⟨⟨Z540,(R Z5302 u86 86),Z540,Z540⟩,⟨(R Z1761 u100 100),Z7639,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2769 u118 118) u125 125),(R Z4178 u20 20)⟩,⟨⟨(R Z779 u32 32),(R Z5660 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u7 Z1987 7),(R u57 Z3021 57),Z4732⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5062 u20 20) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z6726,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2280,Z3585⟩,⟨⟨(R u71 Z362 71),(R Z5216 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7045,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u115 Z2643 115),Z3863⟩,⟨⟨(R u28 Z565 28),(R Z5451 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,Z1824,Z2839,Z4340⟩,⟨⟨(R u65 Z845 65),(R Z5690 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2041,(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z4777 u86 86)⟩⟩,⟨⟨⟨Z184,(R Z5095 u20 20),Z184,Z184⟩,⟨(R u71 Z1172 71),Z6858,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2339,Z3645⟩,⟨⟨(R u65 Z421 65),(R (R Z5255 u86 86) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z7147,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u115 Z2663 115),Z3990⟩,⟨⟨Z609,(R Z5479 u107 107),Z609,Z609⟩,Z1879,Z2866,(R Z4500 u100 100)⟩,⟨⟨(R Z914 u90 90),Z5740,(R Z914 u90 90),(R Z914 u90 90)⟩,(R Z2079 u100 100),Z3337,(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4919 u20 20) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R Z5804 u107 107),Z1002,Z1002⟩,(R (R Z2185 u110 110) u122 122),Z3446⟩,⟨⟨(R u7 Z308 7),(R Z5147 u20 20),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),Z6895,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u111 Z2485 111),Z3733⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5282 u86 86) u107 107),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1726,Z7294,Z1726,Z1726⟩,Z2705,(R Z4100 u78 78)⟩,⟨⟨(R u71 Z733 71),(R (R Z5526 u93 93) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1931,(R (R Z2930 u118 118) u128 128),Z4636⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4999 u78 78) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5857,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2251,Z3519⟩,⟨⟨(R u71 Z330 71),(R Z5187 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1387,Z6942,Z1387,Z1387⟩,Z2564,Z3818⟩,⟨⟨Z546,(R Z5310 u86 86),Z546,Z546⟩,⟨Z1765,Z7801,Z1765,Z1765⟩,(R u62 (R u54 Z2777 54) 62),(R Z4196 u86 86)⟩,⟨⟨(R u96 Z794 96),(R Z5666 u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,(R u71 Z2007 71),(R u57 Z3034 57),(R Z4753 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5066 u20 20) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z6741,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2289 u100 100) u107 107),Z3593⟩,⟨⟨(R u71 Z366 71),(R Z5221 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1568,Z7056,Z1568,Z1568⟩,(R u115 Z2647 115),Z3880⟩,⟨⟨Z579,Z5457,Z579,Z579⟩,Z1828,Z2853,Z4358⟩,⟨⟨(R u65 Z853 65),(R Z5696 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2052,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4782 u86 86)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5100 u20 20),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6865,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u111 Z2431 111),Z3661⟩,⟨⟨(R u65 Z428 65),(R Z5260 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z7159,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,Z2677,Z4010⟩,⟨⟨(R Z647 u78 78),Z5486,(R Z647 u78 78),(R Z647 u78 78)⟩,Z1897,Z2878,(R Z4508 u100 100)⟩,⟨⟨(R Z938 u20 20),Z5750,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u57 Z2086 57),Z3355,(R Z4846 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z945,(R Z5759 u107 107),Z945,Z945⟩,(R u121 Z2119 121),Z3385⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5129 u20 20) u100 100) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1213 96),Z6879,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u111 (R Z2448 u107 107) 111),Z3690⟩,⟨⟨(R u26 Z452 26),(R Z5266 u86 86),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u65 Z1689 65),Z7198,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2689 u20 20) u51 51),Z4042⟩,⟨⟨Z657,Z5492,Z657,Z657⟩,Z1903,Z2888,Z4548⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4927 u78 78) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1012,(R Z5815 u107 107),Z1012,Z1012⟩,Z2209,Z3469⟩,⟨⟨(R u71 Z318 71),(R (R Z5162 u20 20) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,Z6901,Z1341,Z1341⟩,Z2507,Z3756⟩,⟨⟨Z514,(R Z5290 u86 86),Z514,Z514⟩,⟨Z1746,Z7508,Z1746,Z1746⟩,Z2735,(R (R Z4136 u20 20) u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z5582 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1973 u118 118),(R u121 Z2956 121),Z4680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5045 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z5869,Z1079,Z1079⟩,Z2256,Z3551⟩,⟨⟨(R u7 Z339 7),(R (R Z5208 u86 86) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1392 u92 92),Z7001,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2607 u118 118) u122 122),Z3837⟩,⟨⟨(R u28 Z554 28),(R Z5429 u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1791 u51 51),Z7825,(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u62 (R u54 Z2787 54) 62),(R Z4240 u86 86)⟩,⟨⟨(R Z806 u78 78),(R (R Z5674 u100 100) u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,(R u111 (R u71 Z2018 71) 111),(R u121 Z3057 121),(R Z4769 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5072 u20 20) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1158 71),Z6756,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2295,Z3610⟩,⟨⟨Z386,(R (R Z5233 u86 86) u93 93),Z386,Z386⟩,⟨Z1579,Z7077,Z1579,Z1579⟩,(R u115 Z2656 115),Z3886⟩,⟨⟨(R Z593 u92 92),(R Z5464 u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1833,(R u115 Z2858 115),(R Z4408 u93 93)⟩,⟨⟨(R u26 Z884 26),(R Z5706 u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,Z2064,(R u111 Z3256 111),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4887,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u115 Z956 115),Z5776,(R u115 Z956 115),(R u115 Z956 115)⟩,(R (R Z2157 u46 46) u58 58),Z3422⟩,⟨⟨Z267,(R (R Z5134 u20 20) u100 100),Z267,Z267⟩,⟨(R u96 Z1226 96),Z6887,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u111 (R Z2452 u107 107) 111),Z3707⟩,⟨⟨Z470,(R Z5271 u86 86),Z470,Z470⟩,⟨(R u65 Z1698 65),Z7260,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u115 Z2693 115),(R (R Z4055 u78 78) u86 86)⟩,⟨⟨Z705,Z5498,Z705,Z705⟩,Z1919,Z2911,Z4584⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4935 u78 78) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1021 u92 92),Z5835,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2243,Z3498⟩,⟨⟨(R u71 Z322 71),(R Z5170 u20 20),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z6912,Z1358,Z1358⟩,(R u121 Z2541 121),Z3762⟩,⟨⟨Z519,(R Z5299 u86 86),Z519,Z519⟩,⟨Z1758,Z7603,Z1758,Z1758⟩,Z2764,(R Z4168 u20 20)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5656 u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,Z1977,(R u121 Z2963 121),Z4716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5058 u20 20) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1092 54),Z6713,(R u54 Z1092 54),(R u54 Z1092 54)⟩,Z2260,Z3570⟩,⟨⟨(R u7 Z343 7),(R (R Z5213 u86 86) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z7037,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R (R Z2612 u118 118) u122 122),Z3859⟩,⟨⟨(R u28 Z560 28),(R Z5447 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1821,Z2825,(R Z4316 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5684 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u111 (R u71 Z2023 71) 111),(R (R Z3092 u58 58) u64 64),(R Z4774 u86 86)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5092 u20 20),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1167 71),Z6813,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u111 Z2332 111),Z3633⟩,⟨⟨(R u1 Z401 1),(R (R Z5251 u86 86) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1588 96),Z7114,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u115 Z2660 115),(R Z3980 u20 20)⟩,⟨⟨(R Z597 u92 92),Z5471,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1837,(R u115 Z2863 115),(R Z4484 u100 100)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5735,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2076,Z3322,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4904 u20 20) u78 78) u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z997,Z5786,Z997,Z997⟩,Z2171,Z3428⟩,⟨⟨(R u7 Z304 7),(R Z5142 u20 20),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6892,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3715⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5276 u86 86),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),Z7273,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u115 Z2699 115),(R Z4082 u78 78)⟩,⟨⟨(R u7 Z716 7),Z5506,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1924,(R (R Z2926 u118 118) u128 128),(R Z4608 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4963 u78 78),Z35,Z35⟩,⟨Z1044,Z5841,Z1044,Z1044⟩,Z2247,Z3505⟩,⟨⟨(R u71 Z327 71),(R Z5179 u20 20),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,Z6928,Z1384,Z1384⟩,(R u121 (R u115 Z2548 115) 121),Z3795⟩,⟨⟨(R Z541 u107 107),(R Z5307 u86 86),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1762 u100 100),Z7728,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2770 u118 118) u125 125),(R Z4179 u20 20)⟩,⟨⟨(R Z783 u32 32),(R Z5661 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u7 Z1990 7),(R u57 Z3022 57),(R (R Z4734 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5063 u20 20) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z6731,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2281,Z3586⟩,⟨⟨(R u71 Z363 71),(R Z5218 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7048,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u115 Z2644 115),Z3866⟩,⟨⟨(R u28 Z566 28),(R Z5452 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,Z1825,(R Z2848 u51 51),Z4342⟩,⟨⟨(R u65 Z847 65),(R Z5691 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2042,(R (R Z3121 u92 92) u122 122),(R Z4778 u86 86)⟩⟩,⟨⟨⟨Z188,(R Z5096 u20 20),Z188,Z188⟩,⟨(R u71 Z1174 71),Z6859,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2346 u110 110) u125 125),Z3647⟩,⟨⟨(R u65 Z422 65),(R (R Z5256 u86 86) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z7153,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R u115 Z2664 115),Z3992⟩,⟨⟨Z615,Z5482,Z615,Z615⟩,Z1893,(R u115 Z2868 115),(R Z4501 u100 100)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5741,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R Z2081 u100 100),Z3351,(R (R Z4840 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4920 u20 20) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R Z5805 u107 107),Z1003,Z1003⟩,(R (R Z2187 u110 110) u122 122),Z3447⟩,⟨⟨(R u7 Z314 7),(R (R Z5148 u20 20) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),Z6896,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u111 Z2487 111),Z3735⟩,⟨⟨Z493,(R (R Z5283 u86 86) u107 107),Z493,Z493⟩,⟨Z1729,Z7295,Z1729,Z1729⟩,Z2707,(R Z4108 u78 78)⟩,⟨⟨(R u71 Z736 71),(R (R Z5529 u93 93) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1937,(R u57 Z2945 57),Z4644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5000 u78 78) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z5858,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2252,Z3545⟩,⟨⟨(R u71 Z331 71),(R Z5188 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1388 u92 92),Z6955,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2576,Z3823⟩,⟨⟨(R u28 Z549 28),(R Z5311 u86 86),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1787,Z7808,Z1787,Z1787⟩,(R u62 (R u54 Z2780 54) 62),(R Z4212 u86 86)⟩,⟨⟨(R u96 Z801 96),(R Z5668 u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,(R u71 Z2010 71),(R u121 Z3045 121),(R (R Z4756 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5067 u20 20) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z6743,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2290 u100 100) u107 107),Z3595⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1574 u32 32),Z7059,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u115 Z2649 115),Z3881⟩,⟨⟨Z581,Z5458,Z581,Z581⟩,Z1829,Z2854,Z4362⟩,⟨⟨(R u65 Z854 65),(R Z5697 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2053,(R (R Z3233 u61 61) u64 64),(R Z4783 u86 86)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z5101 u20 20),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1204 u20 20) u32 32),Z6867,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,(R u111 Z2435 111),Z3663⟩,⟨⟨(R u65 Z430 65),(R Z5261 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z7163,Z1659,Z1659⟩,Z2678,(R Z4014 u107 107)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5487,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,Z1898,(R u54 Z2879 54),Z4524⟩,⟨⟨(R (R Z940 u20 20) u51 51),(R Z5754 u107 107),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,(R u57 Z2089 57),Z3357,(R Z4847 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4869 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z948,Z5770,Z948,Z948⟩,(R u121 Z2126 121),Z3386⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5130 u20 20) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1215,Z6884,Z1215,Z1215⟩,(R u111 (R Z2449 u107 107) 111),Z3691⟩,⟨⟨Z453,(R Z5267 u86 86),Z453,Z453⟩,⟨(R u65 Z1692 65),Z7222,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2690 u20 20) u51 51),Z4046⟩,⟨⟨Z663,Z5495,Z663,Z663⟩,Z1905,(R u54 Z2890 54),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1015,Z5825,Z1015,Z1015⟩,(R Z2210 u47 47),Z3471⟩,⟨⟨(R u71 Z319 71),(R (R Z5163 u20 20) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1346 28),Z6905,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u57 Z2512 57),Z3758⟩,⟨⟨Z515,(R Z5292 u86 86),Z515,Z515⟩,⟨Z1755,Z7518,Z1755,Z1755⟩,Z2757,(R (R Z4142 u20 20) u100 100)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5585 u93 93),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,(R (R Z1974 u110 110) u118 118),(R u121 Z2957 121),Z4684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5052 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1080 54),Z5870,(R u54 Z1080 54),(R u54 Z1080 54)⟩,Z2257,Z3563⟩,⟨⟨(R u7 Z340 7),(R (R Z5210 u86 86) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z7027,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,(R (R Z2608 u118 118) u122 122),Z3840⟩,⟨⟨Z555,(R Z5443 u100 100),Z555,Z555⟩,⟨(R (R Z1813 u100 100) u107 107),Z7828,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4244 u86 86)⟩,⟨⟨Z811,(R (R Z5676 u100 100) u107 107),Z811,Z811⟩,(R u71 Z2019 71),(R u121 (R u115 Z3059 115) 121),(R (R Z4770 u86 86) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z5088 u20 20) u93 93),Z163,Z163⟩,⟨(R u71 Z1161 71),Z6759,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3611⟩,⟨⟨Z387,(R (R Z5247 u86 86) u100 100),Z387,Z387⟩,⟨(R u96 Z1584 96),Z7078,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u115 Z2657 115),(R Z3974 u78 78)⟩,⟨⟨Z594,Z5466,Z594,Z594⟩,Z1834,Z2859,(R Z4416 u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z5707 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2070,(R u111 Z3257 111),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4891,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u115 Z958 115),Z5777,(R u115 Z958 115),(R u115 Z958 115)⟩,(R (R Z2159 u46 46) u58 58),Z3424⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5135 u20 20) u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1227,Z6888,Z1227,Z1227⟩,(R u111 (R Z2453 u107 107) 111),Z3708⟩,⟨⟨Z481,(R Z5273 u86 86),Z481,Z481⟩,⟨(R u65 Z1700 65),Z7263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u115 Z2694 115),(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R u7 Z707 7),Z5503,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1920,Z2914,Z4588⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4959 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1022 u92 92),Z5836,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2244,Z3500⟩,⟨⟨(R u71 Z324 71),(R Z5171 u20 20),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,Z6919,Z1378,Z1378⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨Z522,(R Z5300 u86 86),Z522,Z522⟩,⟨(R Z1759 u100 100),Z7607,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2766 u118 118) u125 125),(R Z4176 u20 20)⟩,⟨⟨Z758,(R Z5657 u100 100),Z758,Z758⟩,(R u7 Z1981 7),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5059 u20 20) u86 86) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z6723,Z1129,Z1129⟩,Z2261,Z3581⟩,⟨⟨(R u7 Z344 7),(R Z5214 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z7038,Z1461,Z1461⟩,(R u115 Z2640 115),Z3860⟩,⟨⟨(R u28 Z562 28),(R Z5448 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,Z1822,Z2827,(R Z4322 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5687 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2030,(R (R Z3118 u122 122) u128 128),(R (R Z4775 u86 86) u107 107)⟩⟩,⟨⟨⟨Z179,(R (R Z5093 u20 20) u107 107),Z179,Z179⟩,⟨(R u71 Z1169 71),Z6856,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u111 Z2334 111),Z3642⟩,⟨⟨(R u65 Z415 65),(R (R Z5252 u86 86) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1589 96),Z7124,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u115 Z2661 115),(R Z3982 u86 86)⟩,⟨⟨(R Z598 u92 92),(R Z5474 u107 107),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1838,(R u115 Z2864 115),(R Z4486 u100 100)⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5736,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,(R Z2077 u100 100),Z3326,(R Z4824 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4906 u20 20) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R Z5799 u107 107),Z999,Z999⟩,Z2177,Z3430⟩,⟨⟨(R u7 Z305 7),(R Z5145 u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6893,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3716⟩,⟨⟨(R Z490 u90 90),(R (R Z5278 u86 86) u107 107),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1712,Z7278,Z1712,Z1712⟩,(R u115 Z2701 115),(R Z4084 u78 78)⟩,⟨⟨(R u7 Z719 7),Z5507,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1925,(R Z2927 u118 118),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4964 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5848,Z1046,Z1046⟩,Z2248,Z3506⟩,⟨⟨(R u71 Z328 71),(R Z5180 u20 20),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1385,Z6934,Z1385,Z1385⟩,(R u121 Z2550 121),Z3799⟩,⟨⟨(R Z544 u107 107),(R Z5308 u86 86),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1763,Z7798,Z1763,Z1763⟩,(R Z2771 u125 125),(R Z4182 u20 20)⟩,⟨⟨(R u96 Z790 96),(R (R Z5663 u100 100) u107 107),(R u96 Z790 96),(R u96 Z790 96)⟩,(R u7 Z1993 7),(R u57 Z3030 57),(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5064 u20 20) u86 86) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z6733,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2284,Z3589⟩,⟨⟨(R u71 Z364 71),(R Z5219 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,Z7049,Z1553,Z1553⟩,(R u115 Z2645 115),Z3868⟩,⟨⟨Z573,(R Z5453 u100 100),Z573,Z573⟩,Z1826,(R Z2850 u51 51),Z4348⟩,⟨⟨(R u65 Z849 65),(R Z5694 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2044,(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z4780 u86 86)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5098 u20 20),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1175 71),Z6861,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u111 Z2429 111),Z3649⟩,⟨⟨(R u65 Z424 65),(R (R Z5257 u86 86) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1640 96),Z7154,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u115 Z2665 115),(R Z3996 u93 93)⟩,⟨⟨Z625,Z5484,Z625,Z625⟩,Z1894,(R u115 Z2869 115),(R Z4503 u100 100)⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z5747,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,(R Z2082 u100 100),Z3352,(R Z4842 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4922 u78 78) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,(R Z5811 u107 107),Z1006,Z1006⟩,(R (R Z2188 u110 110) u122 122),Z3451⟩,⟨⟨(R u7 Z315 7),(R Z5150 u20 20),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6897,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u111 Z2489 111),Z3737⟩,⟨⟨Z499,(R (R Z5284 u86 86) u107 107),Z499,Z499⟩,⟨Z1736,Z7298,Z1736,Z1736⟩,Z2710,(R Z4116 u78 78)⟩,⟨⟨(R u71 Z739 71),(R Z5564 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1951,(R u57 Z2947 57),Z4648⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5001 u78 78) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5860,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,Z2253,Z3546⟩,⟨⟨(R u71 Z332 71),(R Z5190 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1389 u92 92),Z6973,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2584 u58 58),Z3824⟩,⟨⟨Z551,(R Z5312 u86 86),Z551,Z551⟩,⟨(R Z1788 u51 51),Z7810,(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4216 u86 86)⟩,⟨⟨Z802,(R Z5669 u100 100),Z802,Z802⟩,(R u111 (R u71 Z2012 71) 111),(R u121 (R u115 Z3046 115) 121),(R Z4762 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5069 u20 20) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z6744,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2292 u100 100) u107 107),Z3596⟩,⟨⟨(R u71 Z368 71),(R (R Z5228 u86 86) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1576 u32 32),Z7064,(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u115 Z2651 115),Z3882⟩,⟨⟨Z583,Z5461,Z583,Z583⟩,Z1830,Z2855,Z4364⟩,⟨⟨(R u65 Z856 65),(R Z5702 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2055,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5111 u20 20) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),Z6869,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u111 Z2437 111),Z3665⟩,⟨⟨(R u65 Z431 65),(R Z5262 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z7168,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2680,Z4020⟩,⟨⟨(R Z651 u93 93),Z5488,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1899,(R u54 Z2881 54),Z4532⟩,⟨⟨(R (R Z941 u20 20) u51 51),(R Z5755 u107 107),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,(R u57 Z2095 57),Z3359,Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4874 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u115 Z950 115),Z5771,(R u115 Z950 115),(R u115 Z950 115)⟩,(R u121 Z2128 121),Z3388⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5131 u20 20) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1217 96),Z6885,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u111 (R Z2450 u107 107) 111),Z3694⟩,⟨⟨(R u26 Z456 26),(R (R Z5268 u86 86) u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1694 65),Z7225,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2691 u20 20) u51 51),Z4048⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5496,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1911,Z2897,Z4560⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4930 u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1017 u92 92),Z5826,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R Z2212 u47 47),Z3472⟩,⟨⟨(R u71 Z320 71),(R (R Z5164 u20 20) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1347 28),Z6909,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 (R u115 Z2535 115) 121),Z3759⟩,⟨⟨Z517,(R Z5295 u86 86),Z517,Z517⟩,⟨Z1756,Z7569,Z1756,Z1756⟩,Z2758,(R (R Z4144 u20 20) u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5653 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1975 u110 110) u118 118),(R u121 Z2961 121),Z4688⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5054 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5871,Z1082,Z1082⟩,Z2258,Z3564⟩,⟨⟨(R u7 Z341 7),(R Z5211 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z7029,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R Z2610 u122 122),Z3854⟩,⟨⟨(R u28 Z556 28),(R Z5444 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1819,Z7833,Z1819,Z1819⟩,(R u62 (R u54 Z2790 54) 62),(R Z4246 u86 86)⟩,⟨⟨(R u1 Z814 1),(R (R Z5677 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u111 (R u71 Z2021 71) 111),Z3071,(R (R Z4772 u86 86) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5090 u20 20) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1163 71),Z6760,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3613⟩,⟨⟨(R u1 Z389 1),(R (R Z5248 u86 86) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1585 96),Z7091,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u115 Z2658 115),(R Z3976 u78 78)⟩,⟨⟨(R Z595 u92 92),Z5469,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1835,Z2860,(R Z4469 u100 100)⟩,⟨⟨Z894,Z5711,Z894,Z894⟩,Z2071,(R (R Z3259 u125 125) u128 128),Z4809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4899,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u115 Z961 115),Z5783,(R u115 Z961 115),(R u115 Z961 115)⟩,(R (R Z2162 u46 46) u58 58),Z3425⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5136 u20 20) u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u96 Z1228 96),Z6889,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2454,Z3710⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5274 u86 86),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1701 65),Z7266,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u115 Z2696 115),(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u7 Z710 7),Z5504,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1921,Z2923,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4960 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5837,Z1023,Z1023⟩,Z2245,Z3501⟩,⟨⟨(R u71 Z325 71),(R Z5172 u20 20),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,Z6920,Z1379,Z1379⟩,(R u121 (R u115 Z2544 115) 121),Z3776⟩,⟨⟨Z525,(R Z5301 u86 86),Z525,Z525⟩,⟨(R Z1760 u100 100),Z7613,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2767 u118 118) u125 125),(R Z4177 u20 20)⟩,⟨⟨Z771,(R Z5659 u100 100),Z771,Z771⟩,(R u7 Z1984 7),(R u57 Z3019 57),Z4724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5061 u20 20) u86 86) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z6725,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2262,Z3583⟩,⟨⟨(R u71 Z361 71),(R Z5215 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7041,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u115 Z2642 115),Z3861⟩,⟨⟨(R u28 Z563 28),(R Z5450 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1823,Z2833,(R Z4334 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5689 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2038,(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z4776 u86 86)⟩⟩,⟨⟨⟨Z181,(R Z5094 u20 20),Z181,Z181⟩,⟨(R u71 Z1171 71),Z6857,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u111 Z2336 111),Z3644⟩,⟨⟨(R u65 Z418 65),(R (R Z5254 u86 86) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1605 u93 93),Z7145,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u115 Z2662 115),(R Z3984 u86 86)⟩,⟨⟨Z599,(R Z5475 u107 107),Z599,Z599⟩,Z1871,Z2865,(R Z4492 u100 100)⟩,⟨⟨(R Z913 u86 86),Z5739,(R Z913 u86 86),(R Z913 u86 86)⟩,(R Z2078 u100 100),Z3328,(R Z4838 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4918 u20 20) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1000,(R Z5800 u107 107),Z1000,Z1000⟩,(R (R Z2183 u110 110) u122 122),Z3443⟩,⟨⟨(R u7 Z306 7),(R Z5146 u20 20),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z6894,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2480 u46 46) u64 64),Z3722⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5279 u86 86) u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1724,Z7283,Z1724,Z1724⟩,Z2703,(R (R Z4088 u78 78) u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R Z5521 u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1928,(R (R Z2928 u118 118) u128 128),(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4991 u78 78) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z5850,Z1049,Z1049⟩,Z2250,Z3517⟩,⟨⟨(R u71 Z329 71),(R Z5181 u20 20),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,Z6937,Z1386,Z1386⟩,Z2560,Z3800⟩,⟨⟨(R Z545 u107 107),(R Z5309 u86 86),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1764 u100 100),Z7799,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 (R u54 Z2774 54) 62),(R Z4184 u20 20)⟩,⟨⟨Z791,(R Z5665 u100 100),Z791,Z791⟩,(R u7 Z1996 7),(R u57 Z3031 57),(R (R Z4751 u20 20) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5065 u20 20) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z6740,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2287,Z3591⟩,⟨⟨(R u71 Z365 71),(R Z5220 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1566,Z7055,Z1566,Z1566⟩,(R u115 Z2646 115),Z3875⟩,⟨⟨Z577,Z5456,Z577,Z577⟩,Z1827,(R u115 Z2852 115),Z4356⟩,⟨⟨(R u65 Z851 65),(R Z5695 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2047,Z3211,(R Z4781 u86 86)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5099 u20 20),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1182,Z6864,Z1182,Z1182⟩,(R u111 Z2430 111),Z3651⟩,⟨⟨(R u65 Z427 65),(R Z5258 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z7158,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2666,(R Z4002 u100 100)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5485,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,Z1895,Z2875,(R Z4504 u100 100)⟩,⟨⟨Z917,Z5748,Z917,Z917⟩,Z2083,Z3353,(R Z4843 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R Z5812 u107 107),Z1008,Z1008⟩,Z2198,Z3452⟩,⟨⟨(R u7 Z316 7),(R Z5154 u20 20),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6899,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,Z2498,Z3739⟩,⟨⟨Z500,(R Z5285 u86 86),Z500,Z500⟩,⟨Z1743,Z7303,Z1743,Z1743⟩,(R Z2718 u100 100),(R Z4120 u78 78)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5574 u93 93),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,(R (R Z1971 u110 110) u118 118),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4666⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5019 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5861,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,Z2254,Z3547⟩,⟨⟨(R u71 Z333 71),(R Z5191 u20 20),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1390 u92 92),Z6978,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2589,Z3825⟩,⟨⟨(R u28 Z552 28),(R Z5425 u93 93),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1789 u51 51),Z7813,(R Z1789 u51 51),(R Z1789 u51 51)⟩,(R u62 (R u54 Z2783 54) 62),(R (R Z4220 u86 86) u107 107)⟩,⟨⟨(R u96 Z803 96),(R Z5670 u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,(R u71 Z2013 71),(R u121 Z3048 121),(R Z4765 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5070 u20 20) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z6749,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2293 u100 100) u107 107),Z3606⟩,⟨⟨(R u71 Z369 71),(R (R Z5229 u86 86) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1577 u32 32),Z7070,(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u115 Z2652 115),Z3883⟩,⟨⟨Z585,Z5462,Z585,Z585⟩,Z1831,(R u115 Z2856 115),(R Z4384 u93 93)⟩,⟨⟨Z864,(R Z5703 u100 100),Z864,Z864⟩,Z2058,(R u111 Z3254 111),Z4802⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5127 u20 20) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6874,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u111 Z2441 111),Z3670⟩,⟨⟨Z436,(R Z5264 u86 86),Z436,Z436⟩,⟨(R u1 Z1666 1),Z7173,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2683,Z4028⟩,⟨⟨Z653,Z5490,Z653,Z653⟩,Z1900,Z2884,Z4540⟩,⟨⟨(R (R Z942 u20 20) u51 51),(R Z5757 u107 107),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,(R u121 Z2115 121),Z3382,Z4857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25008 ok25008)
