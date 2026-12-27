import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s31298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150620972045170425880) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 6493974564656153624584) (lf 11879702695) (lf 11879702695)) (lf 14295802005) (lf 974899)) (node (node (lf 113261375897744) (lf 136354877866086) (lf 113261375897744) (lf 113261375897744)) (node (lf 516151) (lf 828750302432985110) (lf 516151) (lf 516151)) (lf 69825364418591) (lf 3449251)) (node (node (lf 963857191877664914) (lf 139654083887216) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 15503777987) (lf 7231979450987862016036) (lf 15503777987) (lf 15503777987)) (lf 125909249589412) (lf 3342661)) (node (node (lf 123156108132504) (lf 9150666041026793046100) (lf 123156108132504) (lf 123156108132504)) (lf 6376005711) (lf 7315742797) (lf 3375481))) (node (node (node (lf 1409359877) (lf 112162400469046) (lf 1409359877) (lf 1409359877)) (node (lf 131953275027600) (lf 5682263784414951669772) (lf 131953275027600) (lf 131953275027600)) (lf 16577650839) (lf 8121147495)) (node (node (lf 10805715081) (lf 116561923440716) (lf 10805715081) (lf 10805715081)) (node (lf 1144019320927797406) (lf 6125039693076896153626) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 140202699579599) (lf 3211535)) (node (node (lf 12416393367) (lf 9150666024534118629430) (lf 12416393367) (lf 12416393367)) (node (lf 15638077637) (lf 7674701309857208188966) (lf 15638077637) (lf 15638077637)) (lf 128108608413863) (lf 3260753)) (node (node (lf 15235113123) (lf 9150593986731289870426) (lf 15235113123) (lf 15235113123)) (lf 16040714439) (lf 69826438291503) (lf 3359103))) (node (node (node (lf 13221666949) (lf 139651667968076) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 7231799293808627335180) (lf 1499191) (lf 1499191)) (lf 1745049) (lf 16577781975)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 828753601639006240) (lf 14161600707) (lf 14161600707)) (lf 15101321377) (lf 3244315)) (node (node (lf 14631026843) (lf 8634085144969901506636) (lf 14631026843) (lf 14631026843)) (node (lf 120410416455883) (lf 8560145030894435418160) (lf 120410416455883) (lf 120410416455883)) (lf 66527500755045) (lf 3318163)) (node (node (lf 126455515504802) (lf 9150639028225121796196) (lf 126455515504802) (lf 126455515504802)) (lf 14027432081) (lf 131407411994831) (lf 117657945423896))) (node (node (node (lf 112159850864772) (lf 123159932829786) (lf 112159850864772) (lf 112159850864772)) (node (lf 135801968320663) (lf 828750302298767380) (lf 135801968320663) (lf 135801968320663)) (lf 120410617757850) (lf 1720444884563640382)) (node (node (lf 47830836387863) (lf 131956428636256) (lf 47830836387863) (lf 47830836387863)) (node (lf 15369609413) (lf 855785095008075808) (lf 15369609413) (lf 15369609413)) (lf 15772442787) (lf 3359031)) (node (node (lf 12819112095) (lf 8634040113371674230868) (lf 12819112095) (lf 12819112095)) (node (lf 44535388872717) (lf 1071965575314260038) (lf 44535388872717) (lf 44535388872717)) (lf 1117024664621465828) (lf 3457387)) (node (node (lf 7315267627) (lf 101166881873968) (lf 7315267627) (lf 7315267627)) (lf 14295916691) (lf 62129454063665) (lf 8043744270026546003992)))) (node (node (node (node (lf 548883) (lf 1490998) (lf 548883) (lf 548883)) (node (lf 12819226795) (lf 8560009900915381501960) (lf 12819226795) (lf 12819226795)) (lf 52232641372183) (lf 2023651)) (node (node (lf 3288473613) (lf 139654083887216) (lf 3288473613) (lf 3288473613)) (node (lf 8523341879) (lf 828753600967917590) (lf 8523341879) (lf 8523341879)) (lf 105785658223678075989245982) (lf 3178761)) (node (node (lf 1253401) (lf 9150539923744552026166) (lf 1253401) (lf 1253401)) (node (lf 1035945575865442498) (lf 828755801064947750) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 61029942616135) (lf 3260743)) (node (node (lf 1335331) (lf 8634085150467459645526) (lf 1335331) (lf 1335331)) (lf 7449731147) (lf 925805) (lf 3473785))) (node (node (node (lf 2483134469) (lf 125356540198966) (lf 2483134469) (lf 2483134469)) (node (lf 1499315) (lf 6272559594774731063308) (lf 1499315) (lf 1499315)) (lf 135804653068487) (lf 8523800663)) (node (node (lf 14027071633) (lf 126457528238156) (lf 14027071633) (lf 14027071633)) (node (lf 21475229728) (lf 8781370839695903424538) (lf 21475229728) (lf 21475229728)) (lf 9371954918371161194654) (lf 3326223)) (node (node (lf 101715631349897) (lf 8486457149184428113996) (lf 101715631349897) (lf 101715631349897)) (node (lf 15637979273) (lf 8781650069469870669862) (lf 15637979273) (lf 15637979273)) (lf 135805726941383) (lf 3391829)) (node (node (lf 15369281669) (lf 9371999951612480929882) (lf 15369281669) (lf 15369281669)) (lf 12396644407632502292496) (lf 110621361578709332299202606) (lf 3506559))) (node (node (node (lf 1188963496839159812) (lf 126458065109076) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 105015777091763) (lf 8560027917512914272268) (lf 105015777091763) (lf 105015777091763)) (lf 2039961) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 8560036935707285307424) (lf 1613893) (lf 1613893)) (lf 1859683) (lf 3244321)) (node (node (lf 2214846491) (lf 8634103159368411021388) (lf 2214846491) (lf 2214846491)) (node (lf 129206509461699) (lf 909831590682116158) (lf 129206509461699) (lf 129206509461699)) (lf 1621361844068098150) (lf 3514795)) (node (node (lf 1400875) (lf 9150666050922397696102) (lf 1400875) (lf 1400875)) (lf 16175079633) (lf 140203773452495) (lf 126454038577176))) (node (node (node (lf 385041) (lf 136354072559706) (lf 385041) (lf 385041)) (node (lf 9076626847213796245654) (lf 855785094202769428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241869901) (lf 140203773386943)) (node (node (lf 10256632915856673923090) (lf 128658162139236) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15369543813) (lf 1071957877122252832) (lf 15369543813) (lf 15369543813)) (lf 57731139018789) (lf 3522875)) (node (node (lf 14966579355) (lf 8486484175180238897236) (lf 14966579355) (lf 14966579355)) (node (lf 114912724082885) (lf 1044957171689521246) (lf 114912724082885) (lf 114912724082885)) (lf 13355938164705535475754) (lf 3260783)) (node (node (lf 1433647) (lf 7231754255613330292744) (lf 1433647) (lf 1433647)) (lf 14698569923) (lf 132507192074417) (lf 9150548914451132366872)))) (node (node (node (node (lf 1335429) (lf 1785946) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 891813890416492552) (lf 16040583343) (lf 16040583343)) (lf 14967038163) (lf 1859763)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (node (lf 8523341855) (lf 1044936278686892054) (lf 8523341855) (lf 8523341855)) (lf 123710025195679) (lf 3293449)) (node (node (lf 18143619751945) (lf 8486511180285328752694) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277897) (lf 882806693175001126) (lf 13356277897) (lf 13356277897)) (lf 131407277777123) (lf 3195211)) (node (node (lf 11208532131) (lf 9150611998930776129622) (lf 11208532131) (lf 11208532131)) (lf 14027448523) (lf 1957999) (lf 3219847))) (node (node (node (lf 9463472261) (lf 117661435084876) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 7231790286609372577804) (lf 12282388627) (lf 12282388627)) (lf 9076798001593970114710) (lf 7986667575)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (node (lf 5570601027) (lf 6272631663363885400096) (lf 5570601027) (lf 5570601027)) (lf 1843297) (lf 3162391)) (node (node (lf 6789122479188201341064) (lf 8855401037858544992332) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1908873) (lf 855785096081817648) (lf 1908873) (lf 1908873)) (lf 9076870068535266394310) (lf 3359063)) (node (node (lf 1324114368627269666) (lf 9150612004428334268512) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14027448525) (lf 132507192090831) (lf 116558433779736))) (node (node (node (lf 145137145610249) (lf 139652204838996) (lf 145137145610249) (lf 145137145610249)) (node (lf 105015777091735) (lf 8560081960708442816524) (lf 105015777091735) (lf 105015777091735)) (lf 12765570287955625001034) (lf 206716307144808)) (node (node (lf 10268876947) (lf 125358956118106) (lf 10268876947) (lf 10268876947)) (node (lf 11953940565910645915652) (lf 828759099197227040) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15504023779) (lf 3211559)) (node (node (lf 2080595991) (lf 8855473095452583051340) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173398221003) (lf 1071961177267748926) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 15638257893) (lf 3506533)) (node (node (lf 129204361715875) (lf 9372063010803357253738) (lf 129204361715875) (lf 129204361715875)) (lf 8855446076609906966672) (lf 8855513644349823500462) (lf 8486322012608304431128))) (node (node (node (lf 647215) (lf 131956428636256) (lf 647215) (lf 647215)) (node (lf 16711622839) (lf 7453367392674450538516) (lf 16711622839) (lf 16711622839)) (lf 1826911) (lf 140203706269886)) (node (node (lf 10256777044239291965458) (lf 128658296356966) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 125908377182341) (lf 8560289137286418513952) (lf 125908377182341) (lf 125908377182341)) (lf 107598678076773038304034852) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 8634103163766457532500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114362968260804) (lf 8560172060188781084734) (lf 114362968260804) (lf 114362968260804)) (lf 131407411765419) (lf 3408241)) (node (node (lf 7449485359) (lf 828743704423596040) (lf 7449485359) (lf 7449485359)) (lf 46734814781461) (lf 132507124957360) (lf 9150566928849641881624)))) (node (node (node (node (lf 1597603) (lf 1917034) (lf 1597603) (lf 1597603)) (node (lf 925745) (lf 7453367386077380771848) (lf 925745) (lf 925745)) (lf 16577716439) (lf 958565)) (node (node (lf 9731940489) (lf 128655075131446) (lf 9731940489) (lf 9731940489)) (node (lf 139650796011694) (lf 7453367393773962166294) (lf 139650796011694) (lf 139650796011694)) (lf 140202699612375) (lf 3244301)) (node (node (lf 101715631349911) (lf 9150611981338590085174) (lf 101715631349911) (lf 101715631349911)) (node (lf 1908935) (lf 999900283486847014) (lf 1908935) (lf 1908935)) (lf 131407277777095) (lf 3457357)) (node (node (lf 11476983971) (lf 9150666042126304673878) (lf 11476983971) (lf 11476983971)) (lf 13893198023) (lf 62129856897071) (lf 3441021))) (node (node (node (lf 10000375941) (lf 126457528238156) (lf 10000375941) (lf 10000375941)) (node (lf 1515669) (lf 8191020978444014092300) (lf 1515669) (lf 1515669)) (lf 1761433) (lf 16712130743)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 7305649331493499338784) (lf 13624713411) (lf 13624713411)) (lf 1585320401457348688) (lf 3293463)) (node (node (lf 1270064574955216914) (lf 8486484170782192386124) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 12175256455500821782594) (lf 1071957878195994672) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 9076870068535266164902) (lf 3473755)) (node (node (lf 100617059360931) (lf 9150666047623862812768) (lf 100617059360931) (lf 100617059360931)) (lf 16174948559) (lf 132507192058031) (lf 125354526933016))) (node (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (node (lf 105015642841239) (lf 6493929535256949604372) (lf 105015642841239) (lf 105015642841239)) (lf 122610245001371) (lf 208914994790492)) (node (node (lf 14295408773) (lf 136354072559706) (lf 14295408773) (lf 14295408773)) (node (lf 117111747289283) (lf 7674638256163890004000) (lf 117111747289283) (lf 117111747289283)) (lf 15772475619) (lf 3326247)) (node (node (lf 6375596055) (lf 9150639015030982262860) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 909835988728627270) (lf 44535388921925) (lf 44535388921925)) (lf 136905372803301) (lf 3342697)) (node (node (lf 15704875170) (lf 792721503199559712) (lf 15704875170) (lf 15704875170)) (lf 6107619411) (lf 1974385) (lf 8486421091800106762264))) (node (node (node (lf 1695889) (lf 131956697071716) (lf 1695889) (lf 1695889)) (node (lf 3422904347) (lf 6125012669280108625942) (lf 3422904347) (lf 3422904347)) (lf 69825498701911) (lf 3195139)) (node (node (lf 100615985488019) (lf 131957099724906) (lf 100615985488019) (lf 100615985488019)) (node (lf 1468229558850871362) (lf 8560054952304818077732) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 128108474179749) (lf 3547567)) (node (node (lf 10625756950164884619280) (lf 9150621005030519259220) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114362968211596) (lf 8560289158177139441734) (lf 114362968211596) (lf 114362968211596)) (lf 130857655943338) (lf 3424627)) (node (node (lf 4228243495) (lf 8559964864919107715080) (lf 4228243495) (lf 4228243495)) (lf 12544308438262509764628) (lf 958563) (lf 9371954879332323426328))))) (node (node (node (node (node (lf 286725) (lf 9150638986443679940632) (lf 286725) (lf 286725)) (node (lf 12819243183) (lf 828750301493461000) (lf 12819243183) (lf 12819243183)) (lf 117112082825364) (lf 811091)) (node (node (lf 1187857) (lf 131957099724906) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 7010483406417541988374) (lf 516143) (lf 516143)) (lf 105784551419033653416149022) (lf 3482023)) (node (node (lf 963870386017198226) (lf 8486421108292781178934) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 15503843527) (lf 7305766427282834440228) (lf 15503843527) (lf 15503843527)) (lf 127558718357668) (lf 3162439)) (node (node (lf 123156108132496) (lf 8634058128869695373398) (lf 123156108132496) (lf 123156108132496)) (lf 7449747535) (lf 893035) (lf 3408249))) (node (node (node (lf 2483101701) (lf 116560447045686) (lf 2483101701) (lf 2483101701)) (node (lf 16107577488) (lf 5903624713299868942348) (lf 16107577488) (lf 16107577488)) (lf 122609976631495) (lf 8121147479)) (node (node (lf 11879456905) (lf 117661435084876) (lf 11879456905) (lf 11879456905)) (node (lf 4228259873) (lf 6493974574551758274586) (lf 4228259873) (lf 4228259873)) (lf 140202699579551) (lf 3244303)) (node (node (lf 10805780629) (lf 8043735291414593568844) (lf 10805780629) (lf 10805780629)) (node (lf 14027366537) (lf 8560145025396877279270) (lf 14027366537) (lf 14027366537)) (lf 131407143526599) (lf 3293521)) (node (node (lf 8338730055520019054755) (lf 9371954915616207143002) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040845519) (lf 110621361578709332567834670) (lf 3383707))) (node (node (node (lf 13221798021) (lf 119860995244116) (lf 13221798021) (lf 13221798021)) (node (lf 34638307680279) (lf 7453160222693544607756) (lf 34638307680279) (lf 34638307680279)) (lf 16711852185) (lf 16577781943)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (node (lf 15235342531) (lf 7231871362397781671968) (lf 15235342531) (lf 15235342531)) (lf 123710025113761) (lf 3277083)) (node (node (lf 14631002258) (lf 8855446073854818779212) (lf 14631002258) (lf 14631002258)) (node (lf 120410282221763) (lf 8781695110963702595632) (lf 120410282221763) (lf 120410282221763)) (lf 66528037642343) (lf 3408225)) (node (node (lf 126456052375714) (lf 9150666049822886068324) (lf 126456052375714) (lf 126456052375714)) (lf 132506252353741) (lf 131407411994799) (lf 119856968712216))) (node (node (node (lf 13691388045) (lf 125358956118106) (lf 13691388045) (lf 13691388045)) (node (lf 7010591510958326464662) (lf 8560009907512451268628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 999919527894007962) (lf 1720444884563509310)) (node (node (lf 47832447000599) (lf 136354475212896) (lf 47832447000599) (lf 47832447000599)) (node (lf 13758931077) (lf 891813892027105312) (lf 13758931077) (lf 13758931077)) (lf 8634112179769926238370) (lf 3424567)) (node (node (lf 14966595743) (lf 9150548947436481200212) (lf 14966595743) (lf 14966595743)) (node (lf 51132727140365) (lf 1044946176573243466) (lf 51132727140365) (lf 51132727140365)) (lf 1925227) (lf 3539307)) (node (node (lf 2885984269) (lf 1071953476190060592) (lf 2885984269) (lf 2885984269)) (lf 14698602707) (lf 13577312605488510992432) (lf 8265105198911463276568)))) (node (node (node (node (lf 548899) (lf 1671244) (lf 548899) (lf 548899)) (node (lf 16040452267) (lf 828753600028393480) (lf 16040452267) (lf 16040452267)) (lf 65426780905495) (lf 2023635)) (node (node (lf 5435957261) (lf 139654620758136) (lf 5435957261) (lf 5435957261)) (node (lf 8523341855) (lf 855785094336987158) (lf 8523341855) (lf 8523341855)) (lf 123710025195735) (lf 3211529)) (node (node (lf 18143619768341) (lf 8486466144289054965814) (lf 18143619768341) (lf 18143619768341)) (node (lf 14027382981) (lf 828759099599880230) (lf 14027382981) (lf 14027382981)) (lf 61029942616103) (lf 3293511)) (node (node (lf 2617548835) (lf 9150593984532266614870) (lf 2617548835) (lf 2617548835)) (lf 6375989319) (lf 7315693645) (lf 3506553))) (node (node (node (lf 4630618117) (lf 131953610063926) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 6493920523659648335884) (lf 1466531) (lf 1466531)) (lf 122609976533143) (lf 8523800631)) (node (node (lf 14027202705) (lf 131955086458956) (lf 14027202705) (lf 14027202705)) (node (lf 1597507) (lf 828753601236353050) (lf 1597507) (lf 1597507)) (lf 9371954918371161129118) (lf 3195157)) (node (node (lf 10805780617) (lf 8634031101774372962380) (lf 10805780617) (lf 10805780617)) (node (lf 1908945) (lf 8560081977201117233194) (lf 1908945) (lf 1908945)) (lf 135805726941351) (lf 3424597)) (node (node (lf 125355399856260) (lf 9150666044325327929434) (lf 125355399856260) (lf 125355399856260)) (lf 12396716465226540220432) (lf 110621361574202983892762670) (lf 3539327))) (node (node (node (lf 1188963496839159812) (lf 128657088397396) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 101717107957927) (lf 828753600296828940) (lf 101717107957927) (lf 101717107957927)) (lf 1117015867253227672) (lf 1693419988264583272)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 6494019613846566944800) (lf 55531042086981) (lf 55531042086981)) (lf 6913040483) (lf 3277089)) (node (node (lf 2214846487) (lf 8855464088253328293964) (lf 2214846487) (lf 2214846487)) (node (lf 129207314768067) (lf 936853188446388286) (lf 129207314768067) (lf 129207314768067)) (lf 1621361844068098148) (lf 3391845)) (node (node (lf 352291) (lf 9372026979807314968678) (lf 352291) (lf 352291)) (lf 15101206673) (lf 140203773452463) (lf 131951596797976))) (node (node (node (lf 647185) (lf 139652607492186) (lf 647185) (lf 647185)) (node (lf 9076653869361651826838) (lf 1044936278552674324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321749) (lf 140204243271902)) (node (node (lf 10256777031044749778962) (lf 131956697071716) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 125908377247941) (lf 8560145022098342395936) (lf 125908377247941) (lf 125908377247941)) (lf 107598678076773038304280644) (lf 3350935)) (node (node (lf 12819095703) (lf 9150566961834990714964) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082829) (lf 1071978769453793374) (lf 114912724082829) (lf 114912724082829)) (lf 13355929156955920744490) (lf 3285391)) (node (node (lf 3288719403) (lf 7453115184498247565320) (lf 3288719403) (lf 3288719403)) (lf 14698569875) (lf 132507191877809) (lf 9371909843336049639448)))) (node (node (node (node (lf 1597573) (lf 1835104) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 999900281473581064) (lf 1450033) (lf 1450033)) (lf 14430134471) (lf 1728691)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (node (lf 140200551833775) (lf 1071957876451164182) (lf 140200551833775) (lf 140200551833775)) (lf 140202833862871) (lf 3326217)) (node (node (lf 84122774184073) (lf 8486529194683838267446) (lf 84122774184073) (lf 84122774184073)) (node (lf 1712327) (lf 891813892429758502) (lf 1712327) (lf 1712327)) (lf 128108608643271) (lf 3244363)) (node (node (lf 11476967587) (lf 9371981935014948159574) (lf 11476967587) (lf 11476967587)) (lf 14027448519) (lf 62129856929895) (lf 3375485))) (node (node (node (lf 10000343173) (lf 119860458373196) (lf 10000343173) (lf 10000343173)) (node (lf 1466533) (lf 7305577262904345001996) (lf 1466533) (lf 1466533)) (lf 1761493) (lf 17114800375)) (node (node (lf 1812111379) (lf 119860995244116) (lf 1812111379) (lf 1812111379)) (node (lf 6644342851) (lf 6493992592248802672672) (lf 6644342851) (lf 6644342851)) (lf 53332690051105) (lf 3211543)) (node (node (lf 1269787) (lf 9150548943038434689100) (lf 1269787) (lf 1269787)) (node (lf 1044949476048404616) (lf 891813893100847152) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 9076870068535266394278) (lf 3490135)) (node (node (lf 1324114369164140578) (lf 9371981940512506298464) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 123709085573325) (lf 132507192090799) (lf 117657945423896))) (node (node (node (lf 9731907717) (lf 119861129461846) (lf 9731907717) (lf 9731907717)) (node (lf 101717107859607) (lf 855785093665898508) (lf 101717107859607) (lf 101717107859607)) (lf 12765561280206010400794) (lf 16712016057)) (node (node (lf 14295408787) (lf 126458467762266) (lf 14295408787) (lf 14295408787)) (node (lf 11953940565911115702276) (lf 7010555469509138186272) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15772459235) (lf 3227943)) (node (node (lf 4228112411) (lf 9150621000632472748108) (lf 4228112411) (lf 4228112411)) (node (lf 1053962173263995074) (lf 891820490707484740) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 136905372803303) (lf 3178857)) (node (node (lf 11678343330) (lf 9372063014101892137072) (lf 11678343330) (lf 11678343330)) (lf 1728595) (lf 9372026984762365821102) (lf 9150404799263056248856))) (node (node (node (lf 1216014783430770704) (lf 136354475212896) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 16711622809) (lf 7674728321559367811092) (lf 16711622809) (lf 16711622809)) (lf 53332690034775) (lf 1148553160883421374)) (node (node (lf 100615582834835) (lf 131956831289446) (lf 100615582834835) (lf 100615582834835)) (node (lf 8412670172895966150788) (lf 8781695102167609573408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108474425541) (lf 3473729)) (node (node (lf 1318945) (lf 8855464092651374805076) (lf 1318945) (lf 1318945)) (node (lf 936861435992506508) (lf 7674737351848366751806) (lf 936861435992506508) (lf 936861435992506508)) (lf 129207851638955) (lf 3457393)) (node (node (lf 3154468903) (lf 8559955857719852957704) (lf 3154468903) (lf 3154468903)) (lf 12544308438262509879364) (lf 1085498367650955440) (lf 9371927857734559154200)))) (node (node (node (node (lf 106663500726404) (lf 1966192) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879694480) (lf 7674728314962298044424) (lf 11879694480) (lf 11879694480)) (lf 14967038103) (lf 958549)) (node (node (lf 10805715085) (lf 131953610063926) (lf 10805715085) (lf 10805715085)) (node (lf 139650796011678) (lf 7674728322658879438870) (lf 139650796011678) (lf 139650796011678)) (lf 122610245099679) (lf 3260685)) (node (node (lf 10805780631) (lf 9371972910223507357750) (lf 10805780631) (lf 10805780631)) (node (lf 1630345) (lf 1044936279760633894) (lf 1630345) (lf 1630345)) (lf 131407277777063) (lf 3178833)) (node (node (lf 12013854883) (lf 9372062999808240975958) (lf 12013854883) (lf 12013854883)) (lf 14966972619) (lf 69826572574767) (lf 3473789))) (node (node (node (lf 11074117765) (lf 128656551526476) (lf 11074117765) (lf 11074117765)) (node (lf 12416491669) (lf 8559955859918876213260) (lf 12416491669) (lf 12416491669)) (lf 1843413) (lf 17114783975)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 7674584212968361459744) (lf 14161584323) (lf 14161584323)) (lf 1585320401457348640) (lf 3326231)) (node (node (lf 120407194820755) (lf 8855419052257054507084) (lf 120407194820755) (lf 120407194820755)) (node (lf 12175328513094859710530) (lf 7231979457584931782704) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 9076870067985174806694) (lf 3162463)) (node (node (lf 127005875298467) (lf 9372063005305799114848) (lf 127005875298467) (lf 127005875298467)) (lf 132506252353743) (lf 140203907735759) (lf 128653061865496))) (node (node (node (lf 1207006482650996740) (lf 131955757547606) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 100617327796375) (lf 828744804740546580) (lf 100617327796375) (lf 100617327796375)) (lf 122060489244874) (lf 2089087)) (node (node (lf 954846693886673028) (lf 125359358771296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125907840311491) (lf 8191147090228696973344) (lf 125907840311491) (lf 125907840311491)) (lf 15504007363) (lf 3375405)) (node (node (lf 6375858207) (lf 9371999943915899535436) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 936857586492899398) (lf 44535388921869) (lf 44535388921869)) (lf 16175145189) (lf 3359083)) (node (node (lf 128654538793122) (lf 101165808132128) (lf 128654538793122) (lf 128654538793122)) (lf 14430150867) (lf 62129856913489) (lf 8855355973274968883224))) (node (node (node (lf 1433759) (lf 136354743648356) (lf 1433759) (lf 1433759)) (node (lf 172627486720042) (lf 7010456384819777716246) (lf 172627486720042) (lf 172627486720042)) (lf 53332690001951) (lf 3252619)) (node (node (lf 118209782145171) (lf 136355146301546) (lf 118209782145171) (lf 118209782145171)) (node (lf 1468229559387742274) (lf 7010555471708161441828) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 127558718603460) (lf 3178821)) (node (node (lf 123705863905425) (lf 9371981933915436531796) (lf 123705863905425) (lf 123705863905425)) (node (lf 1695823) (lf 8781650087062056714310) (lf 1695823) (lf 1695823)) (lf 129207784521898) (lf 3506547)) (node (node (lf 7449468967) (lf 6051252706886319079432) (lf 7449468967) (lf 7449468967)) (lf 14295916741) (lf 958515) (lf 8486529178191163850776))))) (node (node (node (node (node (lf 548869) (lf 9150666008041444212760) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 7231844327605877866504) (lf 16040468655) (lf 16040468655)) (lf 1761367) (lf 679987)) (node (node (lf 1140957193) (lf 136355146301546) (lf 1140957193) (lf 1140957193)) (node (lf 1040447) (lf 8560009908611962896406) (lf 1040447) (lf 1040447)) (lf 105785658228184424664121374) (lf 3514795)) (node (node (lf 963870386419859607) (lf 9150503894947532996662) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 15503909063) (lf 7674701308757696561188) (lf 15503909063) (lf 15503909063)) (lf 1892455) (lf 3211591)) (node (node (lf 1008894837821472912) (lf 9150566962934502342742) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 5302214727) (lf 7584194661) (lf 3424633))) (node (node (node (lf 4630585349) (lf 119858981978166) (lf 4630585349) (lf 4630585349)) (node (lf 450611) (lf 6051198665889813790732) (lf 450611) (lf 450611)) (lf 122609976631447) (lf 8121147447)) (node (node (lf 14026940553) (lf 119860458373196) (lf 14026940553) (lf 14026940553)) (node (lf 21475344432) (lf 7010483408616565243930) (lf 21475344432) (lf 21475344432)) (lf 9371954918371161194702) (lf 3260687)) (node (node (lf 101715094446217) (lf 8265096220299510841420) (lf 101715094446217) (lf 101715094446217)) (node (lf 1908933) (lf 8191246172719034187814) (lf 1908933) (lf 1908933)) (lf 131407143526567) (lf 3342673)) (node (node (lf 1351717) (lf 9150612001129799385178) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 110620845065368920025317422) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 123159530176596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638307581975) (lf 7674521151578461880332) (lf 34638307581975) (lf 34638307581975)) (lf 2040033) (lf 16577650871)) (node (node (lf 12013756563) (lf 125358687682646) (lf 12013756563) (lf 12013756563)) (node (lf 14161633475) (lf 7305658338692754096160) (lf 14161633475) (lf 14161633475)) (lf 15101206689) (lf 3178785)) (node (node (lf 119857371898002) (lf 9150593979034708475980) (lf 119857371898002) (lf 119857371898002)) (node (lf 129206375243971) (lf 882809992917844030) (lf 129206375243971) (lf 129206375243971)) (lf 66528037642341) (lf 3440993)) (node (node (lf 126456052433063) (lf 8855491124144743727206) (lf 126456052433063) (lf 126456052433063)) (lf 123709085556881) (lf 140203773485263) (lf 123155503644696))) (node (node (node (lf 13691363460) (lf 128657491050586) (lf 13691363460) (lf 13691363460)) (node (lf 9076653869361651925158) (lf 7010501419716539875348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321755) (lf 140204310388959)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (node (lf 15369674949) (lf 999900283084193824) (lf 15369674949) (lf 15369674949)) (lf 1876069) (lf 3359035)) (node (node (lf 10671579287) (lf 8265123246295321624660) (lf 10671579287) (lf 10671579287)) (node (lf 59928820162573) (lf 1044949475108126800) (lf 59928820162573) (lf 59928820162573)) (lf 61030076604459) (lf 3162479)) (node (node (lf 3288637453) (lf 5460866824533992112136) (lf 3288637453) (lf 3288637453)) (lf 14430134467) (lf 13577312604388730732592) (lf 8412679151501408124952)))) (node (node (node (node (lf 1161964990027153412) (lf 1736788) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12819226791) (lf 7010555456314998652936) (lf 12819226791) (lf 12819226791)) (lf 12618104422856248672326) (lf 2023603)) (node (node (lf 2214731785) (lf 112162400469046) (lf 2214731785) (lf 2214731785)) (node (lf 4228309039) (lf 891813891356016662) (lf 4228309039) (lf 4228309039)) (lf 123710025195727) (lf 3227913)) (node (node (lf 13745439023113) (lf 9371909859828724056118) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630405) (lf 7010555472807673069606) (lf 1630405) (lf 1630405)) (lf 57731273252903) (lf 3342663)) (node (node (lf 2885984291) (lf 8486529212276024311894) (lf 2885984291) (lf 2885984291)) (lf 7449731143) (lf 893029) (lf 3539321))) (node (node (node (lf 4630683653) (lf 136351656640566) (lf 4630683653) (lf 4630683653)) (node (lf 1466515) (lf 828743704692031500) (lf 1466515) (lf 1466515)) (lf 135804653068439) (lf 7986798679)) (node (node (lf 7674638256168252833928) (lf 136353133035596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4765294659) (lf 8560081968405024210970) (lf 4765294659) (lf 4765294659)) (lf 9371954918370892693662) (lf 3227925)) (node (node (lf 12416458905) (lf 9150539935839179931724) (lf 12416458905) (lf 12416458905)) (node (lf 1712265) (lf 1044936280029069354) (lf 1712265) (lf 1712265)) (lf 131407143297191) (lf 3473749)) (node (node (lf 56628540203047) (lf 9372063002007264231514) (lf 56628540203047) (lf 56628540203047)) (lf 12396716473473078771728) (lf 132507192090855) (lf 1245208))) (node (node (node (lf 145136608681988) (lf 131955623329876) (lf 145136608681988) (lf 145136608681988)) (node (lf 101717107957911) (lf 8560054939110678544396) (lf 101717107957911) (lf 101717107957911)) (lf 1794139) (lf 1693419988264583272)) (node (node (lf 46730922074131) (lf 139652339056726) (lf 46730922074131) (lf 46730922074131)) (node (lf 11953868503918561476612) (lf 828755800662294560) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7181475939) (lf 3326241)) (node (node (lf 4228128799) (lf 9150611993433217990732) (lf 4228128799) (lf 4228128799)) (node (lf 981897982156300482) (lf 999903583229689918) (lf 981897982156300482) (lf 981897982156300482)) (lf 132506789404901) (lf 3424613)) (node (node (lf 876587) (lf 9372063008604333998182) (lf 876587) (lf 876587)) (lf 16174948497) (lf 9372026984762366017742) (lf 136349643374616))) (node (node (node (lf 385055) (lf 125359358771296) (lf 385055) (lf 385055)) (node (lf 9076653868811560468630) (lf 7674701299961603538964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321741) (lf 140204243271870)) (node (node (lf 10256777044238889312274) (lf 136354743648356) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 117111747289221) (lf 8560226086891635212320) (lf 117111747289221) (lf 117111747289221)) (lf 107598678076773038304280612) (lf 3375425)) (node (node (lf 14966579351) (lf 9150593983432754987092) (lf 14966579351) (lf 14966579351)) (node (lf 112713566560397) (lf 1071984267011932264) (lf 112713566560397) (lf 112713566560397)) (lf 131407411962059) (lf 3309935)) (node (node (lf 3288719399) (lf 7674476113383164837896) (lf 3288719399) (lf 3288719399)) (lf 8043744303020015894674) (lf 132506789224625) (lf 8265123213309972791320)))) (node (node (node (node (lf 1335443) (lf 1867876) (lf 1335443) (lf 1335443)) (node (lf 401455) (lf 1044936277747367944) (lf 401455) (lf 401455)) (lf 14430134423) (lf 135255098540210)) (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (node (lf 140200551833759) (lf 7674701301061115166742) (lf 140200551833759) (lf 140200551833759)) (lf 140202833862863) (lf 3178765)) (node (node (lf 10268893333) (lf 8634103147273783115830) (lf 10268893333) (lf 10268893333)) (node (lf 15638077639) (lf 909828290939273254) (lf 15638077639) (lf 15638077639)) (lf 128108608643239) (lf 3260747)) (node (node (lf 12013838499) (lf 9150639020528540401750) (lf 12013838499) (lf 12013838499)) (lf 14966989007) (lf 69826572574827) (lf 3391869))) (node (node (node (lf 11074084997) (lf 123158993305676) (lf 11074084997) (lf 11074084997)) (node (lf 12013838485) (lf 7453151215494289850380) (lf 12013838485) (lf 12013838485)) (lf 1843415) (lf 16712130791)) (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 828752502127362080) (lf 5033746499) (lf 5033746499)) (lf 53332689952801) (lf 3227927)) (node (node (lf 6107160603) (lf 8265123241897275113548) (lf 6107160603) (lf 6107160603)) (node (lf 1663051) (lf 936849889374634032) (lf 1663051) (lf 1663051)) (lf 8781695141208057757862) (lf 3359067)) (node (node (lf 1324114369164197927) (lf 9150639026026098540640) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 132505178595533) (lf 140203907735783) (lf 119856968712216))) (node (node (node (lf 10268844169) (lf 123159664394326) (lf 10268844169) (lf 10268844169)) (node (lf 135802102669479) (lf 1044936278015803404) (lf 135802102669479) (lf 135802102669479)) (lf 122610245066955) (lf 136905708339384)) (node (node (lf 10268876933) (lf 128657491050586) (lf 10268876933) (lf 10268876933)) (node (lf 14295802051) (lf 7231916398394055458848) (lf 14295802051) (lf 14295802051)) (lf 15369789635) (lf 3260711)) (node (node (lf 6375596059) (lf 9371981929517390020684) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173398212802) (lf 1044942878038360132) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16175145191) (lf 3228009)) (node (node (lf 128654538793122) (lf 666609718516678668) (lf 128654538793122) (lf 128654538793122)) (lf 5839167571) (lf 9372026984762097385646) (lf 8043699234030272217112))) (node (node (node (lf 1302673) (lf 139653010145376) (lf 1302673) (lf 1302673)) (node (lf 136351858475160) (lf 7674755343157132083220) (lf 136351858475160) (lf 136351858475160)) (lf 69825498701915) (lf 3162371)) (node (node (lf 100615985504407) (lf 136354877866086) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630279) (lf 828753601907441700) (lf 1630279) (lf 1630279)) (lf 128108474425509) (lf 3506497)) (node (node (lf 6509830175) (lf 9150611997831264501844) (lf 6509830175) (lf 6509830175)) (node (lf 114362968260748) (lf 8560181067388035842110) (lf 114362968260748) (lf 114362968260748)) (lf 130857656139978) (lf 3482023)) (node (node (lf 4228243499) (lf 6493929528659879837704) (lf 4228243499) (lf 4228243499)) (lf 12544308438262509879316) (lf 132507124760752) (lf 8855446045267516456984)))) (node (node (node (node (lf 1089541) (lf 2031736) (lf 1089541) (lf 1089541)) (node (lf 16107577518) (lf 7674755336560062316552) (lf 16107577518) (lf 16107577518)) (lf 16577650887) (lf 2023543)) (node (node (lf 11879456909) (lf 136351656640566) (lf 11879456909) (lf 11879456909)) (node (lf 139650795946142) (lf 7674755344256643710998) (lf 139650795946142) (lf 139650795946142)) (lf 140202699612367) (lf 3326221)) (node (node (lf 101715094462601) (lf 8855473083357955145782) (lf 101715094462601) (lf 101715094462601)) (node (lf 15637995657) (lf 1071957877524906022) (lf 15637995657) (lf 15637995657)) (lf 135805324288199) (lf 3211601)) (node (node (lf 15235080355) (lf 8486511200076538052698) (lf 15235080355) (lf 15235080355)) (lf 16040714443) (lf 69826438324327) (lf 3506557))) (node (node (node (lf 13221601413) (lf 131955086458956) (lf 13221601413) (lf 13221601413)) (node (lf 1351829) (lf 8781316788803793485836) (lf 1351829) (lf 1351829)) (lf 15101239449) (lf 17114783959)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 8191093047033168429088) (lf 15235326147) (lf 15235326147)) (lf 1585320401323032608) (lf 3162395)) (node (node (lf 10604470418) (lf 9371927886321861476428) (lf 10604470418) (lf 10604470418)) (node (lf 12175328519692063694914) (lf 7305766433879904206896) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1908841) (lf 3244383)) (node (node (lf 127005875364007) (lf 9150621013826612281444) (lf 127005875364007) (lf 127005875364007)) (lf 15101206733) (lf 140203907735727) (lf 136349643374616))) (node (node (node (lf 112709673787525) (lf 136353804124246) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015642742935) (lf 8559964871516177481748) (lf 105015642742935) (lf 105015642742935)) (lf 122060489244826) (lf 69826438225983)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (node (lf 125908377182403) (lf 8560081971703559094304) (lf 125908377182403) (lf 125908377182403)) (lf 15504007331) (lf 3391789)) (node (node (lf 10805829787) (lf 9150666036628746534988) (lf 10805829787) (lf 10805829787)) (node (lf 42336231399437) (lf 999907981276201030) (lf 42336231399437) (lf 42336231399437)) (lf 16712016101) (lf 3391851)) (node (node (lf 3288686629) (lf 1044923082332766240) (lf 3288686629) (lf 3288686629)) (lf 14698586323) (lf 62129856913457) (lf 9150503878454858579992))) (node (node (node (lf 1695903) (lf 128658296356966) (lf 1695903) (lf 1695903)) (node (lf 172627486720026) (lf 6125039690877872898070) (lf 172627486720026) (lf 172627486720026)) (lf 69825498701855) (lf 3318163)) (node (node (lf 118209782210711) (lf 139653681234026) (lf 118209782210711) (lf 118209782210711)) (node (lf 1468229559387799623) (lf 8560081973902582349860) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 127558718603428) (lf 3195205)) (node (node (lf 88521290481808) (lf 8855491114249139077204) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436465227) (lf 8781695136252470034526) (lf 5436465227) (lf 5436465227)) (lf 7584194667) (lf 3539315)) (node (node (lf 7449600047) (lf 6125039683181291503624) (lf 7449600047) (lf 7449600047)) (lf 14295916693) (lf 974947) (lf 8855464059666025971736))))) (node (node (node (node (node (lf 286739) (lf 9372062965723380514840) (lf 286739) (lf 286739)) (node (lf 11745452199) (lf 7305631303900850290696) (lf 11745452199) (lf 11745452199)) (lf 47834326425623) (lf 13651122103079349665842)) (node (node (lf 2214731789) (lf 136355548954736) (lf 2214731789) (lf 2214731789)) (node (lf 4228309039) (lf 7010501420816051503126) (lf 4228309039) (lf 4228309039)) (lf 105785658228184424395685918) (lf 3383707)) (node (node (lf 963870386419851410) (lf 8486457137089800208438) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 127008023044291) (lf 8560145024297365651492) (lf 127008023044291) (lf 127008023044291)) (lf 57731273482311) (lf 3227975)) (node (node (lf 123156108083344) (lf 8412724221582542372950) (lf 123156108083344) (lf 123156108083344)) (lf 6375989323) (lf 7584194637) (lf 3449251))) (node (node (node (lf 1409392645) (lf 123157516910646) (lf 1409392645) (lf 1409392645)) (node (lf 3691405347) (lf 6124985642184786214924) (lf 3691405347) (lf 3691405347)) (lf 118211661586583) (lf 8523800679)) (node (node (lf 11879587985) (lf 123158993305676) (lf 11879587985) (lf 11879587985)) (node (lf 21475344416) (lf 7674566195271317061658) (lf 21475344416) (lf 21475344416)) (lf 8265145767599913156766) (lf 3293455)) (node (node (lf 10268876937) (lf 8412670172889455689804) (lf 10268876937) (lf 10268876937)) (node (lf 1613961) (lf 8560289140584953397286) (lf 1613961) (lf 1613961)) (lf 127008828350631) (lf 3375445)) (node (node (lf 15369281699) (lf 8855491117547673960538) (lf 15369281699) (lf 15369281699)) (lf 62128917192781) (lf 110621361578709332567638062) (lf 3441023))) (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 7010501415318493364236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1843353) (lf 9372063017957162926262)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 7674593220167616217120) (lf 15235375299) (lf 15235375299)) (lf 123709957996704) (lf 3211553)) (node (node (lf 1302559) (lf 9371954907919625748556) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 891817192172601406) (lf 129207314784459) (lf 129207314784459)) (lf 1621357445551800420) (lf 3490145)) (node (node (lf 1035927981531652258) (lf 9150639029324633423974) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 132505178579089) (lf 140203773485231) (lf 125354526933016))) (node (node (node (lf 253969) (lf 131956025983066) (lf 253969) (lf 253969)) (node (lf 9076653869361651925142) (lf 828753600833699860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241869909) (lf 140204310388927)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (node (lf 14295801989) (lf 1044936279357980704) (lf 14295801989) (lf 14295801989)) (lf 59930430971973) (lf 3391803)) (node (node (lf 12819095707) (lf 8412697198885266473044) (lf 12819095707) (lf 12819095707)) (node (lf 100344827939109294114947140) (lf 1071971072872398928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13355938164705535475786) (lf 3244399)) (node (node (lf 1351139265060618276) (lf 5903588682303826657288) (lf 1351139265060618276) (lf 1351139265060618276)) (lf 14430134419) (lf 132507192074449) (lf 8486466127796380549144)))) (node (node (node (node (lf 1204357) (lf 1753174) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 855785093397463048) (lf 16040452263) (lf 16040452263)) (lf 12618104422856248672278) (lf 1859795)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (node (lf 8523341879) (lf 999900282413105174) (lf 8523341879) (lf 8523341879)) (lf 140202833862875) (lf 3260681)) (node (node (lf 18143619768329) (lf 8412724203990356328502) (lf 18143619768329) (lf 18143619768329)) (node (lf 15637995717) (lf 855785095410728998) (lf 15637995717) (lf 15637995717)) (lf 61029808136231) (lf 3162443)) (node (node (lf 2886000675) (lf 8855464093750886432854) (lf 2886000675) (lf 2886000675)) (lf 7449862223) (lf 893005) (lf 3187075))) (node (node (node (lf 4630814725) (lf 116561923440716) (lf 4630814725) (lf 4630814725)) (node (lf 12282388643) (lf 7010429357724455305228) (lf 12282388643) (lf 12282388643)) (lf 135804116066455) (lf 7986798647)) (node (node (lf 1204243) (lf 139651667968076) (lf 1204243) (lf 1204243)) (node (lf 5033730115) (lf 1044936278955327514) (lf 5033730115) (lf 5033730115)) (lf 9371950412022486253726) (lf 3277077)) (node (node (lf 12416393353) (lf 9371900864724097204300) (lf 12416393353) (lf 12416393353)) (node (lf 15638077577) (lf 8560199070791429079082) (lf 15638077577) (lf 15638077577)) (lf 135805189808295) (lf 3490133)) (node (node (lf 1324087980348203042) (lf 8486529217773582450784) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 12396716473473078755344) (lf 140203907735787) (lf 112160387203096))) (node (node (node (lf 145137145552900) (lf 136353669906516) (lf 145137145552900) (lf 145137145552900)) (node (lf 105015777091751) (lf 7010555458514021908492) (lf 105015777091751) (lf 105015777091751)) (lf 52232909840411) (lf 206716307161204)) (node (node (lf 1243006692703223812) (lf 123159932829786) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11953940561512599404548) (lf 8191120068630932701216) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7181492323) (lf 3162407)) (node (node (lf 6375612447) (lf 8634112166567665778764) (lf 6375612447) (lf 6375612447)) (node (lf 1053955576194228418) (lf 1044939579503476798) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 136904835916005) (lf 3457381)) (node (node (lf 3154468899) (lf 9150666053121420951658) (lf 3154468899) (lf 3154468899)) (lf 132506252353681) (lf 9372026984762366017710) (lf 8412535036313332006936))) (node (node (node (lf 647199) (lf 128657893703776) (lf 647199) (lf 647199)) (node (lf 12416639129) (lf 8560145015501272629268) (lf 12416639129) (lf 12416639129)) (lf 6241820749) (lf 140204243140798)) (node (node (lf 10256777044239291973655) (lf 139653278580836) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 125907840311429) (lf 8781587015776552484896) (lf 125907840311429) (lf 125907840311429)) (lf 107598678076771388835266596) (lf 3408193)) (node (node (lf 14966841503) (lf 9371954912317672259668) (lf 14966841503) (lf 14966841503)) (node (lf 114912724033677) (lf 7674728344649111994430) (lf 114912724033677) (lf 114912724033677)) (lf 131407411962027) (lf 3342703)) (node (node (lf 4228259887) (lf 6493920521460625080328) (lf 4228259887) (lf 4228259887)) (lf 1744981) (lf 132507124957392) (lf 8855419023669752184856)))) (node (node (node (node (lf 1597587) (lf 1884262) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 1071957875511640072) (lf 7583703087) (lf 7583703087)) (lf 14967038151) (lf 991349)) (node (node (lf 5436219409) (lf 126456051843126) (lf 5436219409) (lf 5436219409)) (node (lf 105015575691422) (lf 8560145016600784257046) (lf 105015575691422) (lf 105015575691422)) (lf 140202833862815) (lf 3195149)) (node (node (lf 88520954929289) (lf 8855464076158700388406) (lf 88520954929289) (lf 88520954929289)) (node (lf 14027382921) (lf 936849888703545382) (lf 14027382921) (lf 14027382921)) (lf 135805726957799) (lf 3342667)) (node (node (lf 15235063971) (lf 9371999949413457674326) (lf 15235063971) (lf 15235063971)) (lf 16040730831) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 13221568645) (lf 125358016593996) (lf 13221568645) (lf 13221568645)) (node (lf 1515685) (lf 7674512144379207122956) (lf 1515685) (lf 1515685)) (lf 2040023) (lf 16712130775)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 7231862355198526914592) (lf 13356277955) (lf 13356277955)) (lf 53332555735073) (lf 3277079)) (node (node (lf 6107127827) (lf 8412697194487219961932) (lf 6107127827) (lf 6107127827)) (node (lf 58829979623499) (lf 1044936280431722544) (lf 58829979623499) (lf 58829979623499)) (lf 9076843046387410583718) (lf 3391835)) (node (node (lf 10847144912193109418018) (lf 9371999954911015813216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 15101206735) (lf 132507192058063) (lf 123155503644696))) (node (node (node (lf 83572548509828) (lf 125358687682646) (lf 83572548509828) (lf 83572548509828)) (node (lf 105015642841255) (lf 8560145011103226118156) (lf 105015642841255) (lf 105015642841255)) (lf 122610245066907) (lf 893021)) (node (node (lf 14295441557) (lf 131956025983066) (lf 14295441557) (lf 14295441557)) (node (lf 15369543875) (lf 7305703374689027883040) (lf 15369543875) (lf 15369543875)) (lf 15369789603) (lf 3309863)) (node (node (lf 4228112407) (lf 8855491109851092566092) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 1071964475802632260) (lf 1679437) (lf 1679437)) (lf 16712016103) (lf 3309929)) (node (node (lf 15704899755) (lf 720658411603361814) (lf 15704899755) (lf 15704899755)) (lf 6107603027) (lf 9372022478413690945710) (lf 8412634115505134338072))) (node (node (node (lf 1433745) (lf 128658162139236) (lf 1433745) (lf 1433745)) (node (lf 4228210715) (lf 5903651740395191353366) (lf 4228210715) (lf 4228210715)) (lf 53332690034719) (lf 3187075)) (node (node (lf 118209782161559) (lf 139653412798566) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468220762757849154) (lf 7010510435711887654948) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 125909316706469) (lf 3522881)) (node (node (lf 6509830169) (lf 8855473099850629562452) (lf 6509830169) (lf 6509830169)) (node (lf 112713499443340) (lf 8560226103384309628990) (lf 112713499443340) (lf 112713499443340)) (lf 130857656139946) (lf 3359091)) (node (node (lf 7449468971) (lf 828744803935240200) (lf 7449468971) (lf 7449468971)) (lf 102762974726246480931749908) (lf 132506722107568) (lf 9150593950447406153752)))) (node (node (node (node (lf 872488965) (lf 2080894) (lf 872488965) (lf 872488965)) (node (lf 131953275027600) (lf 5534689831825006821388) (lf 131953275027600) (lf 131953275027600)) (lf 14430036119) (lf 8523817079)) (node (node (lf 14026940557) (lf 139650191573046) (lf 14026940557) (lf 14026940557)) (node (lf 1144019320927797406) (lf 6051252716781923729434) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 140202699612319) (lf 3162383)) (node (node (lf 10268893321) (lf 9371981917422762115126) (lf 10268893321) (lf 10268893321)) (node (lf 1712325) (lf 7305766428382346068006) (lf 1712325) (lf 1712325)) (lf 135805324288167) (lf 3244369)) (node (node (lf 12013887651) (lf 8634085152666482901082) (lf 12013887651) (lf 12013887651)) (lf 14966972615) (lf 61030076833839) (lf 3539325))) (node (node (node (lf 11074183301) (lf 136353133035596) (lf 11074183301) (lf 11074183301)) (node (lf 101167016476820) (lf 5903633720499123699724) (lf 101167016476820) (lf 101167016476820)) (lf 2040021) (lf 17114783927)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 8560027928508030550048) (lf 13624729795) (lf 13624729795)) (lf 15101321425) (lf 3195163)) (node (node (lf 119857371898002) (lf 8486511192379956658252) (lf 119857371898002) (lf 119857371898002)) (node (lf 113813212455107) (lf 7674701315354766327856) (lf 113813212455107) (lf 113813212455107)) (lf 62129454243941) (lf 3277151)) (node (node (lf 100067236438178) (lf 8855491123045232099428) (lf 100067236438178) (lf 100067236438178)) (lf 16174948557) (lf 140203773485287) (lf 139648178307096))) (node (node (node (lf 9664831620) (lf 139652339056726) (lf 9664831620) (lf 9664831620)) (node (lf 135802505322647) (lf 6493974571253223391252) (lf 135802505322647) (lf 135802505322647)) (lf 122060489179290) (lf 1720444884563640414)) (node (node (lf 30238650343447) (lf 128657893703776) (lf 30238650343447) (lf 30238650343447)) (node (lf 14295867589) (lf 8781442900588476366880) (lf 14295867589) (lf 14295867589)) (lf 15772442819) (lf 3522861)) (node (node (lf 10805829783) (lf 8486466160781729382484) (lf 10805829783) (lf 10805829783)) (node (lf 51132727140421) (lf 1044943977549987910) (lf 51132727140421) (lf 51132727140421)) (lf 16712081641) (lf 3441003)) (node (node (lf 3288686605) (lf 101166210785318) (lf 3288686605) (lf 3288686605)) (lf 14295916739) (lf 62129856716849) (lf 9150539907251877609496))) (node (node (node (lf 1695919) (lf 131956831289446) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 6493974572352735019030) (lf 1564735) (lf 1564735)) (lf 69825364451415) (lf 3350935)) (node (node (lf 819742003801809042) (lf 136355548954736) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12027736550504854511682) (lf 855785095276511268) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1044961022799544484) (lf 3227973)) (node (node (lf 1008894837821472912) (lf 9150639019429028773972) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 5436465223) (lf 7315742821) (lf 3252619)) (node (node (lf 11879702699) (lf 6272613635771236352008) (lf 11879702699) (lf 11879702699)) (lf 117112149942421) (lf 974931) (lf 9150611964845915668504))))))
set_option maxRecDepth 524288 in
private def p31298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e400646758cea0032618c0b51861340604c803100ad04a60b0812897b313045ec4cff8422318a67ec15f023203fa67dc65304e933e626f801a99ef057c0be4bc189862f0267ac03b19e7026c02f4cf182c633be260817e99db13140c04ceb821233a6260818099cf16bc33847178dd61c5a5edc03517b51ad601986b499cb0efc1b846bd8f1e1af2671c01705e533860b48cd699bf057c12980fe99bb057c04046a5832206aa039c6a500e51cee01a873a99b702ac66cc3930101335e0558cd5872a020235ac11300ad1abe067876b0d5d1a8e03986a30efe1ad464e80e899a7177c1d54cd18e061a2264fc67d195d267e15a8c9e930726a44cf847913051b3e3678072982f07cc60b4ccf8156332a666c7050e231e443884ccb83fe020234fc0730d3e1e3c344804d0006306a664c65d091130fe0398c3f01d51c1e039869f0d461e3c3bf86890e0e331e0258cc5800a0bda661c25d0541330647988f90b3a240265fc201010132e60a98cb8997b12c41d64cbb848a1b5a65cc0b5196f091462c4cb580f20882659c4e5035532c604783850cf532be1be8cad856a0be2655c08f0716143433d4ca7994e01ca654c71b0755329e3518ca58d1a0132354c6a900e5328e11d82669943043c0754c9f8aca0cf264ec241037d2ec625a8bb099371a3438f4c998cfa0bf264bc69f00e5306e60d81b08093008c0244c95821e02340f686d6992709bc1334c91804a012a647c4b50759323603a807b0cba16a4613c5d904411b5e62287410dae06bc0038003184d311634886b918891b3e36781b4991717b410f4c89840a175a643c16d0836040237fc77f0dfd1c36375870c990b17a411046a18d4201ca5d8c073075a2ec434f4c83840a17ba640c021011a31fe02586ab8d56033a63ecc71055130ce0c88c3298f71a3434c47378c2e1cda63cc28505491b9e3cb86e698ef1c94375869c98eb027410d4c73813a30f2638c7850de131be10081be8c9b1934636c6590f061e5c3ca46858d0a1cba635c20118151d163a284ba8e6f187c32646ed8f2e1cda372c6e50f461bb23c2c7870f091a9e353807298d31ccc3a487a88e531e5c3944687854a1a1c3724c678c5211e43314b9d8a822e72632c09b18211e863d187a117fd1aae35587910d15318e1cb80808cff026433f4c6180ea304262fc16b04a203fa094c129014205f262ec18f0a1e06da369c77f0da5316e364868d8efe1a3262cc073187e03c262bc7a30dc9315605484c503091a5e3c8869698a72e8c3314c4f8c2e2ffc5d1c65917461e8261ec03b00bd1b3e61e86d28cff00c402f467d8e1a01cc33f86a88cef1b3c36b86770cfa1a243858c4e98a31a8c039467b80e61a7c35186770cf61a243838c4f98720132626c77f0e0d312e36b87410e1531260c781b0988f0ad420482fe988b012400080e898870e440404c3b987601ca620c77f0d6930fe35a8c3d8efe1a8a61dc6a517a203a261cc00505f11ac63c786b0986f008c046810f186b0124609c07318261a22619c20d049e06fa361c76b0d85308e61186ce986305440744c2f8f1e1b3a35fc7910d7d076e0c981da8e071e3c3814c2d86fe0554039869f0d4619dc33d871b0e0e0ea423982f6985701d410d4c2982f204e423980ea8d6f1adc3b586d4984f03a40248c258d62308e3c7868898431e443554c1f8cfa1b5a60ec7a50ebb1e5c3ae4c1b8dae01cc33e86a6983308240eb4c17831e06ba60ac0bf0289304e3c7869e982300e402f4c0f80ea01dc1504c0d841a302e0c881be98130834603c19103811dce2f186838d061dca5cbc61f0cc22e4c325429b8c3e2e5a14cc29b00f60a62602c5b50cd9300e0cd819d0c291a16342878a8ddb1bb41534c0181ee09a25ffc61f0cc52fbe5f786e48d031e1434086f105492ff60b7829d17f701fc2564bf98e8e1a1437a82a697ef2f3400d46878d0e1bb25fac62b0cc52fce37686e18f461b825f8c3a50bdd193e30b864e848f038c12347798ef2181a395c7870e551cd6319866c8e4f1c9c3d1873497df1e8c3c04bed814e086a371c6810dc6091a398c7a30e612fae00a801709c52fa60d0820b03a92f9e10481d297cb081c0ea4be3859a003437d878f0ce92f861a383708e8b1e143c3874497bf064c0e94bd9873e2f625eec42b084603225edc0a300ad2eb615f8bac97b3105c5df4bd787320afc1aa4bd580f201f40bf4bd38e122f463b586b68a3b144c28e8614979f19643a687870f312f360ca81970c292f2e1cd8354979317bc2fb8bc7840a2f161d18080978702f41f64bc1872a2efe0b184a6977b08d430a4bbb8142057c08b817e8e7702840948056830f1e3c39d4181830e01d40c04bb980f6060a5dbc0a704412ed61d48bb38e062ec63c7871a975f08142ea4bad87320d32254c2b917591296254807d09492eb61b48bab87220d325d4c659054a1e543cb86ee974f06a40d3801a974b114432c873517471e8c3c94ba18416075a5cfc19903a52e7630b864d09da2e6e3c1874b8f2e1d2a5ccc52d17090f2e1db83cb01012e5e3268b958cc22e4e3c08b918f461e825c7c6170c46193a09fc0c7027d2e3630b86250c9d2e2e1ef83e100352e262c188f88bcb162410c85e4970f0894140827a970b066410381c6970711942398b8187b211421b3c58708da0d9a5bfc2190b12079a325c6170c95) (ReplayFast.packedGroup 6 0x39fe3be8e7d8e9e13aa6dac3851b692e8e6e385688f4f2e8c33046e38dc61e9a342c68507e9377e6ef877a9cf737f41f94e798b5e17d2326c6170c9939de1038199038139d66488c25984a03a2739c201180d39c62c1859d0eca1e9472a4e6f833e068430a4e6d83d61a9a735c4ad00ea0f42734c385056a0bfc666833c9ccf13042564e65831619d2731c389056a143c17f4e618a1e0bf272fc0b5187d397670583549cb70e1c3a44e5983f2056c6284e578ac6075272ac6270cc1394e0538e5182c20202727c5ed043939360538e4b82c60202724c1ff17bd391e00b8e1b1716036a692c0a11a4939162c28e108f431e843c04e439736192a720c4cd09dd38fe1ad8359146118de31b82749c7b185c6368b8c9c7708645d44ca18bc61a0c3c446378c6e328271ccda305ed38de1d0866a9c6b02a404d8a369b630dfc6d882fc9c67007c1ad805a9c63113c19c4e2f8a5a071a650c161052e328403b81848d371b0c34d805a9c5b326c1d54e2b841a0a5a714c7470f31389e10480809c4b15dc5eb4e23816202d45104e2182c20a5a70fc00d0d153876021801a99430a5c14c82111941386e26d8e198c86185270bc38d0a120be270ac165017e041a709c16704120a5a111c09d00c1087611180770439384626584ec9c1f0f541fa4e0d8e8e1ea2705c3e308b938261058bde9c0f027c1e84e058e9a1d7a701c09f00c1380630484fc9bff15646e24dfd8e5e1e626fdc3dd080537e62698df78ab613ea6fac2e5080537ce32284309be319141334def845208fa6f6c2eb0a0137ae05c813c9bd3134c2ba4de7868e116a6f2c7430971378e26b801a9bc31e2c3274ddf8e560fd26eec61f0c9d376e37e871c9bb3135c26a801a9baf0f7422d4dd582ce04f2229c46708a5374e2de80809ba331c41534dcf82e6131a6e6cc6d0c9d372e16483709b93059c6ca4dc78ec21df26e2c4d309f9370e266856a9b830e742e8445387ae114a6dfc63d0ce536f61c487489b77026c0404db9807a01826dbc35106aa0ae41bc4d1b8152346a6dac2b51b670be46d8ccd1009936be0ae813e9b5b058c0548cd48f0f10243c38bd301e136ae0128da9811e01326d3c4d90ae9369601282f91b4733440254031806201826d0c2050bd60e5c2e84d9f82ca02fc09e413f88ae04fa6cec5db0a1216926cdc0c50279366620d81069b2f057409e4d95827a0504063845a9a7f029c69f4cf989c233e26c9c017017602f41848d918a4614a430a4d8f82c236226c6c4e30c29362e0848d89814e05f26c3c07b02f936162f582209b0718fc3354d81814e05f403d821a85870b0c16086149aff1c3417b4d7d848a02c460b86b701d135ee2dd866a985701ec6154d798316012461181ae9aef028c10d4c4b989606ca645c0ab191535d61cf83089ae70e043a44d71813a30426b7c16b010135b600f804a9ad718f4249866e9ad3007c1b0804b18f731ec02d4d3f82be34fa6b3cbf3054935962e2866a824b028c0924d63801e015a6b0c4d309f5357e2d78578824b00cc0924d5d840a086a642c2051909356e0fb8c509ab31a240254d5782de0a5a6aac68d009d354e101816f19ad2f160b78bc49aa30ab417b45b18b6202026a7c203043533fe0b58cfe9a9b06c46a5c00b05f134d61d18d349a93097c12c86149a8f07b428585dd0b492f161088bc49a8b134c2bd4c4b98960bf262dcc5b02f134d63348d349a870d8402d4d039a06305a6a0c689009934fe08c817c9a731d2435486890e1a34e269ecbcd035534ee34680509a7333140264d37881203c2654c749195134d610885d4824b049402b4d338e82169a698c251052d348669082969a5f19a414c4d2d856e0c22695cc2f1a0606ba694c4050a0a0c22693c08f00a1349601a80569a4719a414e4d21842219aa68fc50d1a3b0ab417c4d1b8986060a68cc63d0cd5345e05b80fe9a2b0f242fb4d13842234461d080809a1f0efc2fb4d0d8da61c7a685c71b07513426364868d0095341e20687330eed34163588c309a07090414b4cdf8cb20af637b82a685770af415d8614999305543a44cb9809630946184cab8c7a3286249866a993f00cc02b4c978f321d1c25c426b84d6040264ac10f1861323e04f805e991b06bc60f8691009909ae322826484c7098c306826a990306d4623cc4b05f130de1c78c8c8f47025c669479f83da32aa3cec385193d1e6e0a58c368f2f02441d447958702323a3c8c38f19911e3e0fc8cb88f0f0e1c623477f816632023bcc14b19411dd60a58c948edf0dfc17c44ef8c3213ba1b3c3a706cd0fe630d83f887ef186c1fb43f58c360fd2328c6170ca10fce30d83f289e3186427844eb8c3213aa276c61909d91db608c8cde8ed71e1c3bc474d8f0e1d323b2c7970f291b763cb86dc8eab1dfc3aa46ad8efe1ab23a4c78f192d19d63c786748e1f1e3c3b246f98f1e1c3a37bc6f90ded1ba637c86e88dbf1be436f47478e921d1a399c7490e651cbe3a4872e8ec31dd43b047198eea1c623a7c7750e9d19e63d186788eb71e8c3ad46eb8dd61dba3acc6eb0eb11c9637587248e031bac38047418e821db23abc7410ead1cfe3b5873e8d971dac365400d8f22003237ec7910df919663cf86588f331e7432c47958f2a19623c9c7930cb11df63cd86588ef71e6432c46078efa181a3bbc77b0c0d19e63bb8606801b)) (q (ReplayFast.packedGroup 6 0x322664485f69f97190c1344e7b8c3639ea7e4c09d0be53f1e1e184c69f8b0f0c2f74fc3877e15542f74fc18c6619aa7d8cfb1069d3efe01d80649f7b084c2f94eb5858a3ad27ddc5590bdd3ec603f80791f613ee6267859d0acd3ede2f785f104023ed6055821a9f670f242f74e418e9a39024a4c58d0b1e25227d8c21b1f493ebe2ad84fc906b20d4417846d108920d6237846b10693eb61448cde9f57004c0304fa98b0215fc4a64fa789a2153427e4fa587220e742fa4dfd87220d3a1fccdfd07f13e8e32085309f430afc1cc834e9f3f167472a47ab857a1eaa7cec4cd0afe13b65e784ec9f3718f430a4f998c8214ea706c4731d1912e670684b89f2f0d541c88378931311fc4c44f6d85023db27cac6231b993e4e3768de49efb16147be4dc38ec2370a7c8c3c1010131f663e864e9b8715fc6e14f8f8c560a243304f8d858e0d527c5c72f0ea13e161ce820b1f093e2631d853a9f0f0b1c15c84fa9f0b075400c83549f070b846024c1582ca3052393cb830e4e3d527c0c74709793dfe1de84c69efb15147bdc7650f06194275bceb706a93de62a784d11ef10fde39783f69ef318d42984f77978618527bac3e70c29114e1eb84530e4e0fca654c3e701f637ca3d0c09719511dae03d81848ebf1e84327456b8ed61d7c2b54f7385c214027b8c595172d3dbe1e082e306f13db66e88b8c9ed7165c72a4f6982ba02027b3c7650f061cda7b2c32702613d8e10585f09ec30cac18985349ebf18cc3374f5d82ba060a7adc20b0ba53b1e0488ec69b3305b46cc4cc78122331a735c3951cd536c60488db08f0f05643c34d9d871a36726bec1571af9364e1d08d929eb30e0c3d1479d81221e72720c57f1c8139861c68e609a87022c6a14e538406394a733c1631ccd35a60458d688f2b02543ca499f870a267a3c8c15b0f2131760fb8c5c8eff04443bf4f4383363d0a794c37d1e513c960b48f249dcb05a47724f03804e3c0a661c16b19853b3605f8ecc9d2f15f474b4e458a7e3912717c20f1c5d3d5e1448bf49eab11ac7074d1b82c6346a78dc5151e353d4e1048bde827f05a409f4be98ade2fa25cfc207173d3d461a8834f07ba0ae42014f4f8a1e19da7a6c07700f2075400c834e9e970e8c7a4c20b01013d1e10081c49e8b080463a4f438496070a6d9c191038506ce6d981b29e83184429b4f3f821e14e279ec61304d13cee1ce820b0ae2174233bcdb30ced12ae1d1816f0cd212aa758c18f1d61382e24c8e0a9067119c4194e41859639024bec58912f920ce23788329e7318b4311862913993cde32184d10a613cd6051822092a725e416589529e67062c0fc81ae806302640184f31832606aa797c3dd08b93cb60b48dea9e57137400d4f29855e0d6419c4be583322f92698c167041234c2793c02f09d20b3a6c1c29d1b060a5a792c39b08b212aa791c0bf18bd3c8626f83450ae93c7e130825b18061854163801a9e3b14d429882610c82041a2e7c16b053d17362e6807f0b9d3c6e304860f180608040e04f19807a017a78bc58b09d53b262878ec89e2b119c1eb83f29e27197c5c9864e9e23062c7674f0f8d021942714ce2909793c362d685349e17052c0498c3e9e130fb430a4f078c16184c1364f0582b2378620480ea8e670864154440d8c4610343998de09e07021c02d4f0189f63bfe30784029dfb0bac77b4efb848a1dd277cc6410861373e2388dce9def134427d4ef5831606ba779c1cd170d3bc60c78c1a989307cc6244a1d8f421cda4f6ca1d06ba27b21fac46707e93bbe2b881d49ddb100406d4eeb899a15fc2764ee989a213f2773c4d10a013b9622c81449b7b36f43444cbb8e221b4229cc1f9197514d629c86090a693b8e0a58a1e9543052c5504ee189f206aa76fc6b101d13b761a3857497ff0a145ff4edb856a0ce272fc1511cbd36ce00580031b653b6631986549b4b00940258b7d859e2dee37e868a96f31a2438182f696d70f541f94b29855a3692530c6fd059927de08589f694b72984087811114b52986530810d15012c9e0878ae4964b2dac5938b250a122ca25b5cb6b16f2142c5bd4b6b8a1a143c5be4b5d96ba143c5b54ed7854a3b5637b87aa9da7134429b4cc78d1e1c246634ed18ae215cc2984ecf83da306a33bc67703612fce5f982a69d9b059420f811f02013b2e0c58ec983f606c2763c3a9194b329438f4ec58b8213642984cc3841a330a761c07900ee19a42eb4ec186da3afe15c834c9d7b18fc3364ebb83e202246284eb9980606fa75bc3e51d6b0b1c30a4eb388b22eb2758c1f3036d3abe020840105e53ab60618427020d3aae0ab80f09d533744328485b886a216a753c39d0ada0b1c1a74ea590ce119c426485b8c46216a39cc7610e713a8e2da8ea18c7619aa74fc6210c953a761ed8e9b8c8a1852301c4cd09d513be0b08e2687e3180c1f884ee9c13134c6a28e090ae93a661a38376980b13446024e978b26133c2b34e9585ae0ba400d4ce3801e338a749c03d00c93a465848b150aca2c7252acb2d14aa077c59b4c058aa213ea54dc63b1809291613f866c94832a6c522835914812a6e1ad835d15353a3e1d38c969d1b38a425d47778eee3a2e39783f29d131cbc3bb4e878b521d04353429b8c2e0a3c14d4e85899a13b2741c53d09f90fd61eb83f4848f18c41234e818a2218523b9c7730ef9) (ReplayFast.packedGroup 6 0x331e1bf8cc69c73042c71c4fd78afe416a422cfd710893e162b88f848c0715fc3014e478032391a61bc1fd186d311e2878c471d9138e60a5909a8ef3043c6638bd10ef200240008e389d17186474550e188d60fe630d83f8a1bf11a43bd50dd8c76172c33650db9d4616d454d854d1aa617c286cc497098d435e33484c6a1ab02a463150d384220a5a710c66b0cde08447104dd19ba2192a868c53d1f65374e2dd8dd2a19f081472650cd891e131a644cc890bdd432e03b80790ba5432603d807d0ba5431e2bb8b9f0a7526de1c3844f1db526a68378f74932f265c4db8473135143160798268a18716e42f950c18c16183406450bf89aa0b7427d4fd388ce3f4a4fac111021627d285ec6110c12099a35fc6bf0d1542ee2958614a04f05bc14e4fed8c8614da4d0c46d20991dae03b876a930b3fb44c289a09e73135c7d74a5b8c8a409a4c9cf391325280e1148e1a93ef16cc85685f483cf07340f349f194b6280c4fb89f0a1730bac1bc50b783ba0a927c9c4651f2542d616e83df080542ce2d685769bcb1d942388de4a123058483c818492df0724848492d92de25b4236892c92df11ac2378944928f41c42f9492f925e25bc2378946a1630e5425650af88d612f274dc3e31d35428e03f90a2a15b07fc1028576a15707fc0e950a982ca0402853c04309f5429683c8d4e9abb41c46ae50a380f2086a850c6971a8700ac6a1509f82ca02fc07f509d8572006a84dc0b101d5426610481d4a12f0b141a6509584d209940b58100a127421c817cf75205d30860678c210e39413e03a904ea12316442bb4c0184ca048413640f781ee30046f8908f841a0702808d01108c1175e10885d69cbf102472f508d80fe0a727bdc6171ef5422e14282a6a113134c6f4857b032641d2843c2291d353f6e1a1837084d709ac1314fa5878a3f6c4b543519f4a0d42842c64320de1852841d0730c2942063ad8568a0ff0a0444f507d84d241ee0618614a0f301dc03a829ca0ef07344e84f758c8a3dd283ac57b0b66074a839c22b045a006a837c22f20dd41c603b80790bad41be118801aa0db175c2f9506b841e07025cac61f17293c4e30f8f12930b11e44c2492f88d611b449750698c8a0f9c11886149803191460050678c2609923f6ca0f14d2044457047e18fc21fb423f87e28fe71fcc3f5c4730fd503f607e8df2a0cb02ec05e8614a0c7058414e4f6b850a3daa830c6231199264e3108992a0bf0fa41a7505d83fe087a6dbc205043d0cfe1ba8db7067e2f2a82dc4cd0acd4166101829ea0af190c299505585120a927bec6191ef9414e2498ea28c5718ac14490528cbf18a4634865ea0a7165410c8ed68f570a243d58f8ea0a31c4438e504f80f212ba1e2c3d707b2258a1d9c3c507660202826c6171f293cae26d8f2a99cb0b7c672504b9fe2006a16cc2d908053d5e31480e31eae31a6634840e8ebf187c3af50418afe4102824c10904e9411e63b83a88d03151410c8680a08b16d475185f11aa617ba342c6850ca13a167428650a087150446e4e418c323902820c64b1d0b2e6c74248cf914e11a4467503f8e9a39124dfc583137d1f8623a84790fc140f65e78602868312741a0845ea0770e6c2535039873a3ad41aa4f9187623e4239cc7390acd40de00c83ec9c8339043bd49498b06252281ac5f717b60cca161c2c306113e7630c8f9ca067083c75c503180f212b25cacb950c9d1bce34186f2a05f0f945d3502d8746129a815c3e51f3540a608584baa04f0f9430a50058b2a40126e5c3351b951dce10c8772a04b09fc7af50239d2a13ea810c2190bc5407e3b287a50cbd40761cd834ea037134449550198b760ee42f749658326402a49ac4d109fd24ae1828fa2924724d449147198e321cb2492c58f0b0624aa491c92508da11944914925924a11a44b24e1989a238624a0c5830b1e25024bec58312f9405e3128621120d405623584671341404e1ca834106e140461cd84aca01f11944b5491f8c3e1894310891e9b9b185c6e6500d80f2129a65ac07f19691f5623684650fa93e5e7cb8376a01707fc0ea4e8f88da3a3a804c2b9069d256e2c1858f12b53e4e2398f931705255e2c18956934f16242c189a69ff3160c7fc50078b06163c4ac4ed79dae1982802cca10e6d400e7c782891dad400610785d29fff1d9437782a89ffb19fc1994ffb858e13ea7fcc589139d255e2c4858f12ad26fe2c4858d137d219623288649fef16442f848778b1a21da7fac5530b7214d410085f09fe7133c4de4ff18c863fbe26e86149fdb11fc23a898a9fd321cc23288689347183c3058fe8927b268c232846d1279268e4a3846913453fae23288109fd306ec29d4fe789a2153427d4fe58c4226ca4aac61f0c4225527f1c6410c293f8641f846d10e53f7e436846d106d210643a846d10813f561ee8043007e100a4b4c289175124a64b4846912512116421846510891a06340864a9f73164410985f49c8715fc7218602983b3ee460e8fd49d1716343b2445388ce114a3a8c6031d161d427eec3d71fb70f544c244538596114a49bc46708de24da7ecc58b059639ea7ebc46708d621827eac59d0c4e197a7e9c3d71cf524d6233846f08d624d27e8c40914713f3e3ab870a9f9b11e432f4de388d6209a5cec4cb0c422e72177c50309fa0bbc6f14fbd8b223ef2641cc830bed))) (q (q (ReplayFast.packedGroup 6 0x30c8425183860a0e7c899c6691ccd43e628c8a3b0a5a289c0f685050416172c2e18a29031e312460d86d90e4a058c1cf8305095a12c42618a370bc20df41d78a3506ae3e826cec05113c934c60838ead01823642629cc53145e054c0ab8a2121f2287a629c1471a45311e32d84ac93ab18dc5164755855a28c40ba8325147511ee73b8a2882eb14240f885df012e0dfc0ba847b05f105d62ef81f1012e14241bf817505fa11ee3858c4d0eae1d0438f8c510a9216a489987a3075a0a2c23e846d189d05d62ef81f1012e14241bf89d502ea1c7c3b38c510f460eb42d4913308da11ec314828b18a505d61568a31001600142ef81f1012e14241bf89d50d1a1b4c3aa804d0362151c4f28a2709ca163401b86a5144a07745148be50ac63674375870f0d521c6c3d183ad08da05d423d8e8c8c6f051c6238a2319fa046405f81051442054c31b8a2e988f05240a7814d144228e45178e15084a10b46239183144d311e70a842b1a6228a4519909f023a27942028109188e368e6978a3c988f311c73080051b45311e1c6818f188d34fe69f8a22a3c347e402b831d001e28cc8f080fea3f3047451651f78bb6177451b8a2b0406336a8fac50f055a0e3417f4e818a2e3a028f9c0811ba635ec1ca85f4a3e3017c1bc441d8502246a209c41d08261852211c4230852300a8f7c181028605c28f6c42f0c2929ce71f8a7294eb47b453a835d146d47b61b08359146932960488ca5223d47ae08780eea3d300640ce8faf05e5479e1568e16a3cb0e8482d852d00320c224a9c9531379478e24a8d7aa3c3090462e511f86b2447a8efc1fb0d3d30a60a88bd10d861b2c6144c7798ee0eaa8eec635221f16b488751db987e19f48ecc00905ed475e7a3913f216547568e887aca3a711ac40651d182ee204a6bec10d1af9473e100821aa39b16345d451cba15a16cc2f84fe387b63f8a8e4c2e10a05471e1378deea38b07348e1c2190d0d2fbe5c68bef170d1ce619b85810e721142870c2cb21c147062da8fb2a103183430885308db7079c0e690810db546fe00f854b22be1d643494e3b8b1238ea8decc57170d46ee570810f151546e60868a689e8318347a051b7944a13a451851b5989a0be28bec63b09b245f28d9c3e308c546c61df82e10ab60de42818c731a1d3bfe1758eff1bd93fbe31d8feea35f005c1f48a5988c2296422d51ad909e11ac43951ab88d6211a432c86510dd46a62be8dcc9a33126468c51a78fee0e9c3ee51a58162056407551a388b22efa076c0b101d9334666890fea3433344027519f8e061bea8cec37f176a43fa8cdc157213546660488c90a07b15fc81e4dd18c4a37428cbc4a11af51ff62a187fc92ef14fc4bc497392e615044bb5195a19e17ba3f9c3cd0bed1f863f087f30ff1464e321826c9f330c147cc516f8b5e45bc2f751918ab23eec8b7d16f0be1463e8928f470be146367c3834ea31713648c4c5bf0aed461e0b784a6a30b118c6cf8430a307083475c5181858a11541aa517fa0ca006a796c4611e5a116a522c2a50b2229128bec5bf0a6145ee01c8064935326a400d50db8b6a153486d85eea19f0e8c86751798c7a128c33751778c7616fc299517588760bca8b9c08f03d601ca8b8c4151d7145be7e08d530e6931a63148c690cc545b62c78f029c0700ec701427b851e089413d50b389b242ca8b5c5e91e7502f605c80bd08b945a61e18370a2cf16b46d35165841643528b1cb470a1a2c3a8b0c1f90369419e3059066990314340fc8c809e9f0e347a74b7d804a0abc1ae8b7d22bf0214026515d829a0254354515b8b9a17441d1866e8d0f2e1c1408686a2b328c45138a33071a062c1568c46a2af23cc47688ff0a7e23d2479c8f311d6150c47348f38a82151447951558422174a8a9c1c5038209546015151816a03aa8a7c0b50271453673781d2a2970e6c22c8ebea2930e6c75f51479cde2f9a53dc14d14f5451615a838505f1450e0618106a0130e448045141844a09f252cc169027927d60b6810493df29644fa89ee8e031c0434e513f8332081c0df50a9817e42a289ec399057e0c22765c50b1d961b643ac8546a27719f417c91398016306a89bc1770f6544d643a81770f7d44ce2c485830b4944c6889846108ba13fc897c2b9203944b61c785aaa2570d1c2305129891e1172893c0b70205449610781c4a24705ac08251218f022e3a88fc37d0755447631c8654a237136c1838536a233186432685fd09d9445e2098332a22b187c6e651138c1e117423082c7203944461cd834ca21f136429950258696116a07bc26f01ed381e1b58e068e331d9474686ef08e24094153436788de0d9c38c8b6aa21b113c555510b8a1e142c5af51099382162c4ac510782ba02a462141d7841615c40eb46bf804202cc04681390d7e012a882c3591e4d440e052910182de335287fc385056a0bda87ec0b3029204e287dc1d703a606842ba50f9817e3b9269bc1591a6d3d6e2b88f5a94b304440878a58a1ef134c2bb50f58b5e17c2593c5af0aed1b8e31486e318cd2a3e5458409168d284e5478b27142543ce5a8850f168d43c62b8834ea1df0b946fb4bcf979e3c5a708c10d02162822508ca0b0a1e28425cdce1117363a7a70fce1f009943b62048778a1d711bc5b550e99dfe1402873c2e51809439610590e39cde075282dc52d20d5) (ReplayFast.packedGroup 6 0x8c0128a2514620644770413f8d121a3438182f90a0a39dc0e081c51452066c12e82610c2a28bc927815b02a628e409f8a20a4f306fc00a8102a4ef029c66e527586fa0abc19d431d863a28ea924c5e1223d3b2e51291b71d95488e18d8a3283af0cc451d812b065a349451b831b144a28cc0eb92229a2714342858a331a2628f2736c50524e228dc1038a29040228ac1078a3d03d239b49278741189a49242d485dd14761484939c2fd1465492603f807b0cb619749248a38a4e3081c51482011456083c51e81e900fe01ec04b83830bbe1aa437585a50b52159432d865d146a28e4257845924df09dc510400782ae09146288c590da6001c0db526d841a485451352279a36288a3d0c5df0f4136c60a5814d1a63287c12e8a2e831b01e403a8077031a279492a9226831b020c011804d0d12489c0558a37031a0dfc1c18a330a5a28f20c6c0a7144602ac51b808300ea1ac438180230a0a06345198db10ede10140048d3100da07d40fb8a2f147a1494295926b143e043c20480e914720904697526b84ba041c6d1c0c120f534c63cd8749143e05240a68a21145e097470a418d815628dc01192290a0a06943448691185e1d5c0c68a270a5a148451e8a3b0bb6151c18691b6831b06340f981b0991b028c4f28023015628dc041807500e20df41bf8381070628d45198a39147a10ac89e8d310a5a09046468a26997b028c4f280a7144602ac51b808300ee368c5138cbd24d6070265ec083014627940558a37014e288c6d18a2700ee32f4519926d038132f60538a2301462794087814b015628dc041807900ea1de42048049080a28e434486930d1a1d24392924f03ee28bc51e8d350cd2176465e84aca4db020c05189e5015628dc0538a231b46289c0cd819d003201e42098308a4d70df41bf8381146a28cc51c84232279368e087814b03e635e43cd853904820e041c18a2f1b4628e2934c109021e499e07f8a1ea4cb10142049230a4c71c0c39d8b99170a28cc28282fca4c310ac51c4bb187022ec292fc313146d47f61e591fd070628da8fec1f109620f2c51b85df075a47f42d2525d82de19a42b8925b88c212ba619ca2d1866289292cc3311475495e282850d0baa17a451d525581460202929c14d03de1d22928c13d1441493e0fa8c508233046451650f980d601bc1bf837d07020e0c5198a35147228f489e90cf21f228aa926c1211459333e0f681f31456333c514524b872e19a4924c4bf0959308e6118050a48f28b41298a269c3b0aec70e52458092012c512801d0322009400d82bb1461490e0ab9241945a48fe1298a1ea47b047c643523b82da040291cc1dd145148de0508e3513ca48d60119228a467008c6da5231820e287a917ca29245b489c512522b8146489e0ee8a2a9fa32f147e851038716440c51c521f855a28c26edc12b19e1075e156837f243e075c2748a2b012e17847e7850d144e083c91382f724560e7451a911f1bb64412915c0a119ba020450f81631fa1489e274802f055a1c1437e9105146a1c34349870b0eae48a44f2921f03ae0e7451585e1244e151a914c0910099489e2848a3d0a1a289c107870d0d2631341bf80971b5627940508081028e058462881ef145d3f3e7e782f883af0c9c518812b17b62894017921f219e28e4156837f1b1205740af8a21143e02d420482f70e0a1bf40069105031a28d40eb8a28a43f0c9c51882ad025628f40ba85db14562f6c90f5225812e17841d65223864e28c2910c25314591d563aa876ea43f14248db8e171f9f3f3c2a3521d9816289290dc6130c16141428482c3146548661cd9180a42f03d41335209a27e1cee1278a2c89031aa460d871700160cf2145c28b0126288c39d8a2c85170cbc51d85dd03f60e3428792110ece16a405282132276051c1458a2f090228e41ca8e27241148560ba8a3b2416484e19889e4a423143c1c68c4d0da60be4907c00b1d9148360978a2ca417025c0fd8f4ea41328ac51481f3065a27940478f4ea40b28c4804c3692011440e1bf9103146d47fe22c8bd6a133019c2858c490db21bac3ac85630aca28d48ff8bd6890307b428587590ac6351c0d886d90e4a1c342ee838f240616a423e8481075a0bf451b83171465351e0c4818f213228a23acc27f0bba142c0f68d470b460e3c32d8a3902de48140c78a2904121d640da920784820a7a902c5dd0a1607b40d887598db21d643af8548a407142c900c1ed18363c440c78a251ea628a28efc50b23bd47fe0a3806f0f460e948ff8e35144605240a79200a3ff0e642ee850b03da389c5148c490db230bc37586890b4a158c7d08369146236ac18b89e48f4701bc51b8175146647fc90187a3145d480e0ad8153240328e422c8a20a3ff0afc1cc85dd175a0d541ab85630756351c8fec7410e451e8e51b817514660afc285806f028e07b48fe8a21029205440aa8a23143e28e42158455227a046c0808105001e090484281b509b21b64889872506ae1e8a8fec4591472056450f91fb817e37528b0ca370a0a07b402382130d3e0dfc1c18381146628f451c90f9144602b45e28a2f1df6287c0b691faa1f3058c1cf90f922c202028c1c37d0d3d458605089e50a5a289c2828163230628bc8fd8a1f061a09145189161184636aa8fdc301060a148c2828d3104824584617868900a20134084801d0202)) (q (ReplayFast.packedGroup 6 0x5840b58a23021e287a8b8c1f323f1416e26c85710a653f3e0358de11e7f28e41c5926e9bc303bc513814702da05bc0b18a1f145e3cfc511408f8126023c645ca2303ae279261bc14702d6059c0b78a1f1c46378451c451f82c205ac0b38a232306287a077c0ef0a3e27949108c8a8a3f03bc03d8c370212147c51e8a2d04a6071493c852b22e130de61b80ef02be288c046816d147205ac517814700ea01ec025868d1f9e06fc89f8191145228940ee924f14560e3c1c0821f147a17ac51b4fcfa44203ba61bc0ef00f6008c0128a25146206440e081bf0c86096c07c8e1c81df03bc64591cf145628b40eb8a23049e4262211c73b145d04be29081c081df03bc51e8a1f13ca147c097842282e32f44347805081df287c03a807b02e207040df80ef20b6141428d824114663f3c4f2810f144605740b18e23147230dc69b4fcf9476042402b91cf006a00dc5158a31236e0cb41568a370bc20dfc7e7417180ea00449458171025e287a7e8c09119730e046534c378d761c3461b81910332289451481dd17da28aa61bc1c120b614145198c318716486a211ca2302c228bc0b18a3902ba288403d8171038206fc0778505048228f4618838f03fa1ae49488741011e30da0b8ca2302c228bc0ae8a210332454a097c9e5011a043c0978a3d01de06440cc8a251452008c02586890d6232e40b881dd084532e60a381671fa2388c075412f93ca043c04681471e8604bc65c8001004630ec51281f103ee47e651591059c9228a265cc51f028e02340978cb9186a28840fe8167145d322e03a807b037e00449454c45a3f2015a077c07b0382146c51d905b146606fc1208505028e01d40778c8b220a28e41c59221143e1024622510582da05bc0b18a1f02e2288a645ca3b00ae0c9c01a8935236e1f1a077ca3b00f606fc07a8a1f01de102451c816f02c6288c906817081df01ec0df80f5143e09040e08505028e03bc35d8bd10e1a1a3c90689e5009e001417d44239476108c5154c4581de1e6e35d870d2435147e28f879b1445147e6458a3b021201ec0878a1f145a31145138253038a49e40df851f082a300a622cf43191628ec0878a1f063228cc046814702d628bc0fe8c51189a3114192921f05f1311628791048f373d0c6458a3b00f6057c0ae816302c2287c5108a39145e1e6c513928f011e02446228a2aa51f1e3c2049105863228ca645ca2d1e8614f4084859100f6322c513879b143e094c0df81c524f2067420f8fa29e870e341c1925f1465322e28581471916287c0af8a23011a477a645c1fb028e043c511816302c228e45178245036a1b3c36c808f0dd630de61b8a2a8f37043c511816314720e3c516807b220a023c0488a2b146e322c51d879b1e861d9c626921b24df0c4c519521b88120bf2882c161145e07f40b18a390cba0e3c0ae8a21028e1aa43758f43147644142d485051cee454e13b8a28a20b01ec2ec8bb71456177c1958a369e87058451781fd02c628e432e838f00ea01ec3cd85a90bb217746c2c22114551e6e03e807b0a0a14240e08f4322a628cc0ce8413243504be120807500f606fc9478241227e28a40fb807b037e06445128011038a01d4516879b025e015a3cdc9e502e21e6c51d838d0a4228ca622cc8b146d108e03a8c8482e331140b88a3d13ca02345178147084609046358a250046449489f804b0a5a28a43468a33249e0e2c51c816924dd108e0b88a3d13ca02340a38423144a008c65c804b14421a2434581690d621bf451c91eb01d210142048009146614b4186913d062628c451a9105146d108e0b88a3d13ca02345178d851466108c0288a390d1205a43589183992a2882622cc45145d42661518a2e82e328bc0b88c45854628aa0b8c9e5011a05c45108169230628e41c78c45048231ac84c4c45945e28e41c7808d028e31143a08c370a0a39cc84cc79b1449361603d852d180d108e046814700ea01ec204838b0e0e1de40fe81ef146e28f46c28a2a82e3460c0a389e502e228cc284838d0cf505c60b980dd026605c48c1807d0b22279484c8019033a06440cc8423144a0c24297879b18060e249468a34a13302d48c1807b13ca4a441c18a372132051c03d89e51816090473a830b14614a4605a814700f61a8a8c1c07d00ea01ec4f2806903ee07f40f88a29145e28ac0cc84ef02d6059c5118a1f1442043c7249099944a008c64e8cb89a270204713820d040628a45138a2b031e344c04790991d9d3ab60fd837b073e0e4c1cc85a9147228dc51a8091230611f41d64d6f802a05ac106819d0336064412e8d6f144a4a0c07f837b00461014084929114663ab48f652918a12468417e528f83320644106821b245d4a362bb9180a517483402b4fd1833228a40c88a25251614b40c68fd114654a2e0cc8a29032228942028019250e28cc2048a3907462f14334816f197a399c92580aca51306645148191144a101400c81f7147a4a145e28a39081228cc296928787420c22942c1eb1456063465e5233a4661414892528382d6041a919c069250628ac635923314494a0e0f5927ea4134a0c5179285241228a2941c1ef03fa4a0a942c1eb03ee4a0e5158a3d01560e5c65f41b38a1a06ca940c10900a149fe89f8a28a4fb0424074814b025a288a93dc157249d473e05191ce827f3c6c1bf8201012204fc770d229003a) (ReplayFast.packedGroup 6 0x6b40408a3707260e541c88a33147228d4287865d089e30e43b48715225a267c72ec56303aa28a261cc1ad146e0e5451c8391146a113c361c6c30271047651e80bf1442054c1308a27031a39747ba8c51189a0474202841f1cc228ca08ec0bf144206340a98261144e3dd435487170d4e1d0408e8a391872143c2858a33147644f418a8a35061e28dc2278f29146130e632e818d225a158c78d411d9eea005c6ba8a33145a0984513850f017e28840c6815318a21a3462691b713ea042408e8c3913c946de1308a270a1e02fc510818d02a609043674f75818202fc1c7838d071228e45198a3517ba44f272eca3d017e03bc72e86410c763c6c7ba837b071e0e0c51c8a37079612b27bac5630a0a28f45108153031a1a9c3a082850b553c6e05f8a21002a330a72ec0bf1442030c06080150c2a1364661c1d522a514be00b80ef06f60e0c1a78f91146d098691082608a4f149c29786148f37395c19e418d83d2005472e81bf1e3628f46618a33031a397403880af01de090411891b70a0a14942df85c11e463dd406183eb143e12bc51c879b1a6d46de72e81e9230700540e04f1b9cba07a400a81bf03fa3c6c51750e5802e0054717852d0ada08c48724cc39cba330c2118231031a397400b81fd03ea28f4514852d0ade43967ba92869e371cec72e4cc39cba07a4130c015037d063672e81e9002a06fc72e818d147a07f4211418d9cba07a40578015031a0e841d1839d146628e451a8cc3038e09041308a1f081234dc5e990fe84c3005472e81e91986071c061826104ba28bc8728f1a998706342e48505073a28d41d18a39074228cc72e81e9015e005407781d5145207d451782a1198609048aec787143d063672e81e9002a03bc04081d5145207d451781c1031a30ca85dc1c11e47149485d4e5d944e07e451781f3145200545f34ccf83f628f40778397199d173e33586090ae910860f4838108e203bc791825118be288408280c107ce101420f8421146618542e78a35089e43fc384873f0912196c15045cf98be005c0778251020a3c8c0f485cf1ade3f0413a4d6f873a15b472e441382b618dc1288a2e833735bc0cd819d082535be00c8309250e01e41cf8a3d22ba289c18c8199145207dc0c88a25147206b451d831b13ca008c65c815902b6287c6b78a2ea2bb0e7c51c81ad031207ec18c8a3b0bb63ab44f281d714463fc60a78bb09d5b142c0fd81b10db21c943758eac934708bc4d18ff09e3f0e0c1c68a3719b628ca711c0af027a388a78dc1f5145137860ab868d035a493c51486890e0600243a481f9144e39dc282852d0ede28ca23dc157035a043c69f8de10d121a3438186b123d603a42028009197a28f48f28a3306fe1dbc927850508f537860d6804a9a7f055c0d680050002008c0748a250d763104739870d0a0a1dbc519852d147a32f61c181fd18a132065178157143e053469f451f8a0a147a288ca330a22142492c451194660ab41bf82f9189a1c7c3ca85db24b104fe5188a33055a0dfc0d680ef0736144451e8c81144604fc0519255197e332c1018a27145228bc287814d236a493a09fc39b0a2228f46408a23146628c41d280ef13ca0ccc09f85050a1e289c7398201197e3c6c51280451cee3d1c0e08a29002a32f49468f1f143d04fe156837f035a2ca417c8109021e1c345168a1f083604fc4fa8a2704a207ec8ae8a2e990328cc1bf8a31035a03bc0eb80a713ca32fc2608a270a1e2ca4631c109030914461cd8a3314620e94077820524aa0ccc2f48511176e288a288c5e901de0e6c102925513ca0dfc0d68c630a0a2ca4084810f143e106c64389f5001e005c06185112109318e012837f035a3cec69a8a29145e05340fa8ca6986f08146314c298236315228fc50f1cee289a0b8cc1f1d6103be61b8a37035a03bc1c08a3902e237844f240ef81de27940b8cc81244503be28f8a23186e28dc0d6817101de289c0a38de10d3e28e40fc8a2f02d6059c8c18a1f1442388c0288c290d1d322e1878a308a3f30dc51b81ad02e203bc513814703ae05844f28a2f03f21a7a0d6c091012a322a0b8cc81146605c418d89e482e346dc0778a2703f206b4517918302e2147a8dbcc811466051c186920c990330dc51b80ef144e051c1bf8c81143e05ac0af8a2f144607e404a91b713ca19dc2868a3b064a483651891f9804a329a61ccc39009546de61b8a3706fe320450f814701de289c0af8a23012a05ac51781f918a23d6e6268d1e990330dc51b837f01de289c0a38c81144602547ad8409147205bc0b48a2f1c4607e41228c511876313408789e51a3f0cc41938a3b1a3e28c27adcc37146e3204511809506fe051c8fc8c9923f230dc51b8c81144646dc517816f147212d41bf80950ef227940778a27028e01f40fd81f3147a28a419382fd14621c24626873f0e3e121c1d483ad0cb629d42ec8f5aa3f330dc51b8c8114460dfc04a877913ca03bc7e78a26a36f30dc51b8c8114460dfc04a877913ca03bc51381f9000e3f3e2869258990330dc51b837f01de289c0eb815d02c605844f28a21147228bc04884090f1d30de61b832d13c930de61b8c4b865628ea61bc0ef144e3f3c61b808d1446057c50f816314720584517926f048a14342048c810016312a61bcfcf01de289c0a383131466143489d81f9145e460c0b88c36a307)))) (q (q (q (ReplayFast.packedGroup 6 0x289c047826113ca0e34516825f031a005412981c30a0a19ea130c11d00ee003c6224135811e097c08e818d026a28e41c7826113ca0c5c51983c70a160c721e3c1d71446023c7788a290412426218bc08f0a1e3c445129215051628da130c25f031a314462686a7183e03bc1308a330a1e3b24367800b0006090417f8c35080a0424082426184be063465391df004a322c51d4135801e005409a8383071a3dd451b8a330a0a0c2c18b83151462279451d85dd1b563b2c34887571966151a09ac08f04be047406180c1031a005c3538c1f026a28bc13089e503ae0cbe1518a2284c3097c0c68c51023a01fc00b8261242228ca130c42b0612141434f4135811e01fc03b80ef0412480c5148a3b031e478476489e5026a28ca12fc11d00fe01dc05f8a21018603040c6801700ce01bc0aa814902a628e45118a2f178a075c1068a3d13ca289c09a8f4f146504d60778d13085628ec28e8308823b02fc51080c30182005c0778261144e0cbc0408083026a28f412f8a35078e28cc2318a23015249dc515811d02aa28e421583090f46147451d411d81de0cbc0408463144638d409a8a3d24ee28ac1c18083023a28bc1308a270a264802231c3c71466097c51a8135147a03bc1978081010609842898463071e0e0c78f8f750a5e28e451b8a2b09b2158c215831523fa45dc7c883cd1cd5118e05f8a210292144c09a8a3d01de0cbc040808304c2289c0c680150d4e1d042318ef10911144e1e38a3304be28d4282841f2279118e05f8a2102920634077832f0102020c1308a270d521c941e38a3304be28d409a8a3d0182196c23185050a16165c89e8a3b17ba0c5451c8795146d118e1308a27031a03bc1978081010604743cd8a2e878f04d451e80ef065e02040418261144e02fc510818d0a1e0e342318a23029244ea12fc135147a03bc19780810106098451380bf1442063400a838904be196c1e38a330a1e118c51181490d4e3bc43a084899452395c2d544638106075c7a789e4878f097c32d8135147a0e24077832f023a28bc1308a27018603040c68017078e0c24282863b0c2a13642898a3b23ee16a43b386d31a8e06c21e3c25f0cb604d451e838901de0cbc0408083017e2884060818d080a2f7451c8155089e01cc39f848884bf03bc08e8a2f04be03ec150425f84be28cc09a8a3d07120cd4077832f0102020c08e8a2f04c2289c05f8a210186063400b83090a0a234c92d8a3884bf04d451e8261144e143c46a413581de0cbc0408083023a28bc1308a27017e288406180c1031a005c23183c70bae28d4613825f0ed218542b782a11452090407d8c170da21b4c3888c51026a18da12fc0ef023a097c5174c2781de0304061811d145e0f1c2eb8a350a0a364446a8a328baf15b412f8614878f118c077832f0102020c08e8a2f04c2289c06180c1017e063400b85d70ba614146c885d91466235451a8f1b069e0d5c1e38d2f146e09041bf83ab1a1a06d246ac0ef065e02040418261144e02fc510818d070a44ec0a48a2303ae19dc4f248d382aa1e6e90386ce88c703bc1978081010604745178261144e02fc51080c30182063400b80150cb6199c3348615147205542318a35070e113c03986a70d521cfc60f87170912101431b81d51a0628a231bc56309b20cf494382b51465118e2b68f1a84bf199c12f82a0865f0984513832f0c6e28a405f8a210186234c519839f07320e8451c8463146a28f40aa844f0aca1e6c46a48d384c2289c197863714520dec05f8a21031a02bc4698a3d07460e7451c8a3502aa113c361807291a7063c1bd80bf14420634764850f0db23bc43868155195a28e415a839b14690cbe13080bf018603bc0d68715146e0e541c88463065e27940468c2914450cbe51081ad146e0e4451a83951472113c1c98a3d11a60cbc29a48d3944e06b451b83931466143c4694637823a28bc6138a2d04a218da613c37b04c2289c05f8a21031a1a9c62886a9183e313438b842f147a30e41cc8a330a1e483c65645a5984e1692656c37b05f130e605f8a21031a0dec1308a270d521c5c217801503aa1e6e51a8a3d06f60634354871718a231342b1879b089e28e41cf8a330a1e32b23cdc37b067a0ad41578a3309030c34518442f86f600541d083a3073a28cc51c8a35089e0ad43cd411d817e28840c6801502a6047438a842f06f60e841d1839d0d5228cc51c8a350e2e113c15a82771cba0cf2217c11d0e2a02fc510815304c2289c06180c1031a0054077842f0a0a364451982771452075461c85630ae228e451a838b089e120261cc1d50ade15c430a8461225910be08e80bf144200542178a351ade330a217c017023a10bc61c8a330e2a02fc510818d02a6030406180ef01021da43548717002a0ad466180ef0ac60cf4226912d0c2a15bc8a9512d8cca10b4257442f823a1c5405f8a21031a054c00b80c1018603bc04087690d521c5c00a8a39225a28d42278277145207542b785630c2a0cf415a8a33085e4a1a896ca211ade3c6e22e83549adf15c48a947698ed228e41c58387146628d49438d6f23d91da60778c3914660dfc51b8769070a28d23b4c769078e0f3c80e8ea70b5e185421684ac987310ac94347698ba217542b686650c291c560778083035a02041cb8a36823b02fc510815304c2289c0c680af002a03bc51e811d0106) (ReplayFast.packedGroup 6 0x3c00a81bf0382421428a8a3b239e05d451546a1823a287c0e18a39053e063405780150d46055c51780150f4519f61d191328a5f0e6c8d142ff838628e414f811d143e0634057801501de28dc6d68395144602040a580a513ca043c351429f81de020c0d68081072a28da0e1c015053e289c0e1820d193a0a7c51381c3041a047450f815900d628cc204818d015e316400a852e83870a7c5138015145e070c17f808f14560804297c78708c714140e042ff945e01ac51980af023a287c0e181590812063462c41c3853e289c2318a2b011e090408e8a1f02b201ac519840908e2097c51080c7002a070c0df8ef91cd90a7e08e8a1f05fe091414f8a2e85ff0bfc515806b14661a8451e850f0a5e047450f815908120634057878718b10a7e33e8a2305fe28ac0358a330d4228f4287852f08e2047450f818d015e03bc1208a2d053e3f0436b8083035a02340408a3713ca0ee479a46d782b210248248c3e8cfb0bfc515806b14661a8451e850f0a5e047450f80ef0dae19f43c3452f80d628cc08e8a1f015e07fc1018a29145e09142978d368daf01ac51982ff1456047450f81590812063405780ef1b1630fa350c2ff1456047450f815900d628cc204818d015e03bc102871518b219f61208c288913143c13042ff811e047450f815900d628cc204818d04c2143417f8a3a885f082c77742ff823a287c0c68159145a01ac5198409015e30fc62c8109048233ea130c67d22720bfa12fc26104be28f42448a27023a287c0a8806b1466063405780ef040a1c54217808124aa029c05589e5144628dc087837f1cbe30ec51c82410dad10be12f8a3d023a287c0a8806b146606341bd839d07461aa451a8a390e1a0ad420482f684c3047450f8489144e10bc1228a2f048209843b4442f945609842448a2700d628cc08e8a1f01de10bc51786a106f60dfc88180811c6a27943ba8a228d4328ac2178a2f011e097c51e8489144e047450f815100d628cc0c680af01de1aa462c870d080a102451c83a3178a19a49258e671a3e02b2217c261011e097c51e8489144e047450f815100d628cc0c6801501de1d9c350878f04ee1c442028409145228e421781d50ac615c451a82b5067a113425384c1065d1d9e0358a33023a287c077837b06fe020451b80a51c6a279477d8a2284c3098412fc489144e047450f815100d628cc0c6850f071a2f7412f8a2b011e308c1228767145d097e12f8bdd80d628cc2448a270a1e047450f80ef17ba309c3c38c29848a0a5c5174c27823a287c2448a27184609145178bdd0ed1308e0358a33071a047450f8151031a1aa438686a7183e1224513850f036d2f760358a33071a1224513850f023a287c0a8818d04821e1c46ac6a70d52307c38681b79a9606da3c3c06b1466047450f80af01de020c0d68081146e0e541c88a390f0e28d2469c4bf094d122600a8489041a1e8e39d81be8e8319a48274489945e122400a827703a628a2244c20722a5071e1c98a3680d70c6c4f281c70a0a01ac120811d143e06343a08a27048a28bc244806702a2037c5108e131452063c61181b08f371a240284489823a287c0358741144e09145178489038e1414120818d01de1d9c14b476981de0a5a3b3c203041228ac514808f1de11d060358241002a06fc1068281145d12261bd806b0482047450f8313146e0df41c18381146a28f451c8489144e1b5e12286d19a5e28ba2ebc11d143e03bc2eb41c7838e497a2ebcd53015628bc65f8245144d071e00b81c70612175c35bc41714711a7e2ec85df1a6a28f231bc025035a32941d58a3506ae3aca2ebc1ad023a287c0ac838100d6090408e8a1f01de18dc51382450bae28bc8698a3c8c6f00540e141c780d6090408e8a1f002a01fc1bd839f07260e840e38a39146e28f45138159035a175e18d89e523be144e18c8a3a80d7047450f818d00d60dec1cf839907260e8451c8a35146e28f40ac81ad0d521c941868319146228ec2ed911e862f3154511406b8a262f44347831b13ca01ac513831714560c346d58a308b57023c0284489823a00541c18381147a28e471790e5046247fc8c080c8862f0054077831704021222035c31b13ca144c5e8868f0d72307c0c6856f0b5628ac03583168b57063428ec51d009915be6d4851d800606ba289c11d143e005c077856f145e1474033806f02b2052c0a88a39144628840eb80c5018e27942898a27082e0c242d58d91146e38d451e83151a2628ea2d5c3171456063400b80ef061214146c881b5147a1b642ef87250dd60eb42d484b1188d144e10685128a3b047450f818d015e1474078456f823a287c0c680af02ae3aac28ec0e9080a0c6c4f2810f061a0c4c5118a31146e43e401281ad194d0c5e08e8a1f031a02bc00b851d0402080c0ff8a27145e28a40ab831718a206b492f452f8d6e3ac228ec11d143e063405780ef0102495404180a713ca288c087814b1875144e08e8a1f002a05640a581511472288c5108daf018a149c0e044899e3e28f429681c088c7080400a8c9c878f029c511810f0dad0c7668d8a38862f310436980f11a523ac209acc590482070a08ec0bf1442047409a8261947a08441059153145d04d605f8a21023a04d4515825f840628bc0ff9152826b047403f80c30182005c00a8135144e097c5198527061203ec0e1425f826a)) (q (ReplayFast.packedGroup 6 0xdfc28692250e3e31343698d4c8d4f0e7410292548a3f075c5118007096a48f451c451d86fe3472231c1d714460dfc1d18a39066212d49128a3a865f28cc51381ed035a0dec00380ef242a28f41ce83a3146a28e415a832f22761a9c3a48c510a1a307c3448c4d14760bdc932824108c50cbe00380ef029e05645118a1f03ae0cbc4f290ff0e161c3460f869300a21474084851e8ed328ac3b3c1c10322066491c8a248eb305640ad8d30833739cc51280230eb20e841cc8a3d146a04bc51d85db194a1202097c19b025d1d6623d871781de020238ac39f061a105c518913d0632009451a8a3b0dae28ac2f08ca48daf03bc23d8cbe8da31ae46d882411456023c00380ef145a094c12a824b143e49147118c248d73043c920447b88f63d1a359cd99147111ee0538a23015628dc516824104a6093c50f847b145d1a8e12782968d43008c2ebc0830099147e12080fe89530e940479160885728ec28c8a3c8847134c280432f800e03bc20282ff82360402150c08d14460a840968a2c854306b451b80ef011a0c5a08cc08f145606b451b8205040207fc51e8a271452142c62486d90e1a04645198e17055a0a7e18f8a30823327940478a2b0402289c1028a3d0a1607fc5148c490daa1cfc1018a2f011a288c14f8119036f001c0778101080a10ac51c81b70f210a7e0468a23035a28dc0778a1f053e042462a429f811e28ac1008a27040628bc1228205147a142c0ff8a29189230bc34486d517a2019c0748001009d097e10087a283871d240a88dd51441063637c800701de0634514899f036f113413b81451441063615a83890e06147c17c4171829e396a09ac30b1462009418a8a3b07260e94077808119b63e440418e3514563e840268a230ac61a243878759213104760358f3e81e302ac61b406b81de01ac1028cd680d7288c5159099144627940788a2701de19a4035873b054103c63ba8efb04821b42035c20f0422289c77d8a2e800f005c0358a3304be288406280c7000e0dec1c6838b070a0dfc51e8a39146a28dc22c8355069a15b430a8665077a3c92003c25f1442047450f818d015e03bc0e18a39036e001c0788a3d0746020409a8a371c6a33840528a23145627940878f0a826b04d40b88a22826b001c0788a3d038628e414f81b7026a289c0358a33023a287c0c681d7219e27945158d3905fe1c2c3868c1f0d2615bc06f805085ff01ac51980f1147a070c51c81d713ca06340db8007053e34e487f8c53146905c600381c314720a7c0db8135144e01ac519811d143e06340a5877918a23d6c4f240f1838628e4003829f036e097c510806b1466047450f818d015e003c0788a2b19c228dc0b88a2302961de44f280a300ae042461f4171800e070c51c80f11456428c72640f180d628cc09a8a270a1e070c51c8007053e06dc08e8a1f031a09840a58a2303ae36b44f2920b146d001e0db8135144e01ac519811d143e063417f80f1065e28f42878007145e080c1048a2b145249b46248a370db21c3473191f5146a12a451840f180fe06dc09a8a27038628e40358a33023a287c0578067035a023c51b8a2b0bae08140ff80f1147a28a435c850f02e10cbe0db8135144e047450f818d015e108a17fc1b7026a289c08e8a1f031a02bc17f832f147a108e1088a2f02ae32da197c2ff04be28840e18a3908b228d422681b7026a289c0358a33023a287c0c6850f000e39a45178565041228a217fc07f036e070c51c811d143e02bc03381ad011e28dc51585d7040a07fc0788a3d14521acc3888422836f04d451381c3147201ac51980ef080a06dc0d6808f053e28dc515807f097e175c10281ff094e28f4514850f1d6232ec21141b780d628cc08e8a1f080a04d451381c31472097c51080af036e052c0ab80e7144628bc0eb84c10cfa27942978a3d146a143c15a82ff1b5a28dc905876f14561c247268bd117aa49f451642ff898201dc7ae41b7826a289c0358a330d4228bc0db8203041208445158a29147a063c2878ece836f06dc12086a10ed228ba0dbc6a1145e01ac5198405026a289c0e18a3901de0bfc1978a3d0746492c33e8669178a06dc92b8fcf01591a860358a33023a287c09a8a27031a0914628868d0da606dc2868a3b08c7147490941b7831a31443698c4d026a289c03581b714650cbe09a8a2700d628cc0c6850f11a90bfe09a8a27031a314436982ff147a082c60b8a2885ff01ac519818d0a1e06d209ac1c31472047450f818d01de0bfc03f8207041a08041078a29145e28ac51e8157011e1aa438b8423065e288c09a84050982129a09ac1350a0a047450f82ff040228ac047818d041a28bc0ab8c51189a01ac939432f85fe0804515820d213104d617f8201145608345178135065d108e12f8a2100d628cc2268459133e28d209ac2ff040e28a40c682011456023c08e8a1f041a28bc0ab86a90e2e083c51e807f038628e412f8a2100d628cc09a8405098214bc5df8a35089a267a09ac2ff040228ac047811d143e08345178157031a02bc00a813485ff0bfc0358a33023a287c05780152306141417e870917a206fc1208eab08450bfe17f81c31472097c510806b1466047450f818d002a101435080e10dae28f435189e5021e288c260852f146a118c3ce46d784be288406380c5002a42ea351c25f1442031c0358a33002e) (ReplayFast.packedGroup 6 0x4047803713ca03bc0408397147a14240f88cb102430a2c51641198002084c077811901021da451d8121060628ca090c50506f600dc4f280010bc2023c0778175147a0e8c1ce8a39146a32bc626870d0e3e1a4c912879500a212c46318a228233000408c8a330242141428d8a3d025f04bc01b8ee113c904be34487030ea904863b38000823314840974001806e27945158001147606dc0eb8a370232289c1008521033504660eb8a37145603bc12b8119070628f41028080823328ac08c813f145207cc0eb8a37035a071c62886d31d62090412b8a2d000e03bc0408203145e091450f812101fd071e51681c71455095e09f8a2903e628b40eb8a37035a28ac0db811900fe0dec1cf8399074228e451a8a3d04ae0a2e2098159143d095e2b286a90dd6169209fc13f145508860128ca483af28ac00081d6836f00040db81d79c9e28ea0e3cd4f190106de5198a3706fe06b48518119000228ec00380ef197e289c0db81c7145208846428a2d040628f45178c81249e313436982fd18ba101412082452461071e0778cca836f428c0778cbf144e28cc0008a3b0bd228f451b81fb006e27940d68f4e83670e9453a8ca5055e48a42c986890df20cea09fc1ff043504660008a3b190a28f408c8a270a1e28cc0008512823303bc10090a30101000601b89e5000e03bc00085050232289c36b8e7303662894011813f1466142451e804d073a0e8c3448a3514721c0c87f8a2d081248fc932413f840200dc4f2819b038d046600080ef0a16143451e8a33040a3442000c13f147a14f401b89e501de095c0008a270a6a07ec0eb8ccb010228a408c8203189228bc36a8c2f0e7e1a240288109036e287c0ab82451e861b3a000c257027e28f429e803713ca03bc65f837b060628cc8408481146e0e441ca9209146a28e40008c6b144a0a841454001806e279415a8e170e1a1a4c07786430eb2000433d804f011a04246c48a22890300dc4f28007035a0a2c5128c6b0322190c70e8a310a3a009438686932451095e01b89e501de095c51386d7040239cc51281b3051628cc66d819b146d118e60181c0851700dc4f2802306f6001c0778db5009a28d4344839b0e0628e417e921b2482499212bc13f147a00dc4f280ef03f6075c6658081145204646248c2f0d12095c519838d0ced095e01b89e5009a009424041d783f600dc4f280ef00fe0dec0d986771466336c51b85db1d5a063c5148e49031628920d9c0370542279209fc03713ca03bc0788205146e02040d683a1073a28cc51a8caf0e16307c09f8db5004628947398a271892441209fc0ef01e228dc01b89e5073a28d41d08a33195e1c34349870b183e31341d18a3906f606b410285c9027e289c2959229000300dc4f28007000200940118a31144a31ac0c88e1d0482096c8ae413f806e27940778e590366481c517403781de04fc51e828b006e075c51582050f1e16dc04041d783ae0cb451b41d7806e0a2c282831b146604fc51e80ef06fe1e441078081073a118c51a871f056a46d201bc28b027e28f43c38a270a5614941988a3b014628ac0528a37063628cc1bf850503ae288c0778037143e147c912871f189a0bf4151840524d628ba01bc787144e0cc451d80a31456029451b831b14660dfc041828b0a0a075c51180070296095c912871f0e36313417c851d05fa0a8c15a8a31145e1d2451a80372512427212bc28b027e28f43c38a270a4a029451b80a31456020c03c8505063628cc1988a3b03ae288c07784b1096a28e43ce81eb03de28a4517913f0cd212ac12b8e9b09591e760a5837f0e92052c2f0837f0e361d4c1d585490b1e268464c4787863628cc1988a3b014a28dc1bf80a31456020c145850503ae288c0f688d50f0d0a2e18d8a33066228ec0eb8a230516289c286879d0106028c0528a2b146e1e1c0f6837f11ab147c771913a8f3b0c6c519833114760a2c513850d027e28f40eb8a2301de1e743c88a2b01e208143538a37010228d41bf83a3056a28e417c8bb30f291e4618d813f147a03bc3c88081072e0cbc51b4791827e28f40eb879114451e761988a3b027e28f40eb8a2301de17643c78a2b0bc228dc1cb80810f23084484c478f827e36dc51e4511806e015a145c13f147a0cc451d81d7144603bc10791251cee301c6d88a29144a48ac0408397146e0a2c2ec85e11b090a2e0eb8a23027e28f41cb8a37074628e40d68bb103d6428c51541f780360adc15f878f146104fe1988a3b027e1424911413f863604fc51b832303ee0a2c8ac8a24851704fc51b831b14660e341918a31055a0be43858c1f03ee289c05280ef051628ac2888c491451144666581ff0a2107de3ce831b14660e3409f8a37064628c415682f90e1a02940eb8a2301de39dc51481f711aa36c4354808f0f2228aa46ace7714523d1c6d9922c8f3b0c6c519838d066204fc51b832314620ab417c8c4d0b22075c511800701de14d43ce80350322006c26d85311e3a190c50f8c6b227e30340a58a2b145228bc047924e8f3b1644198831b0a6a28cc1c6813f146e0c8c51882ad05f231340eb8a230f3a473c89f8a2b011e36c43d1c1f118a11e7609f8a37014a03bc9178791997e0804288c3b9043d04fe18d8a33066228ec0ba8a2b0bb606b40eb8a23064e28c428e8511189a28e438f813f0f1f447c51a478783da))) (q (q (ReplayFast.packedGroup 6 0x404180371b39023e0478000825f001450f8001014e288c0a5808f810600dc4f287490f35002e0028a1f0002020c01b89e5145e055c0478a2b014e288c087800b0a72289a047c001010600dc4f28005143e28bc0ab8c510da61d24344800b144e09142b7400b801600dc4f2808f004628940c8800100ee06fa047c005143e28bc0ab800101061d24344812e801728bc005808f144d04fe260852e825f00dc4f281218bae0002047c241000a287c0ab8001010600dc4f2874918a21a246208121011e071c5184121800a287c000803713ca001c0778e3514463254928408f800a287c0ab803713ca00040418007145a092c12a804d144a008c653404d8322387200ec68f1921002e0028a1f145e055c0008083006e27948fc8a31061a04fc51940058002020c01b89e5000e03bc00280a71446002c00e804d24d21ae45168a2704a228bc0a681f90e9100760008005015628dc00e837f07024984519404d811e289c0058c2f009a090460b8a29030e000400280a7144602ac51b801d080a020c01b89e51c9228940c58d791e66323403681fb145e28f483c86690cb628e408cc4b5090d023e910804d800a0074000803713ca023c513847b0c820132047c01d040e002c3818001000a029c51180ab146e00742028083006e2794003837f1cc243fc17e8a3d146a14142868a3b22d628a40f98707029e1aca026c00b0e060004002801d080a01dc01b89e508f631ac2828a251d7231bc21381891466323417e400b8002001400e803713ca002c513847b0c8210546018c6f248e002e3448001000a029c51180ab146e00742028083006e279420f841b146628e41bf814f00a2039c08481f9145a10845174005803a081c515808f144e07b400e8405000a1a243818c2f009a06b40d8800b05f5013600e8405000a1a243818a2b011e289c0f68037000230bc0038a37015a0dfc17b800b035e090467e8a2c800b00dc4f280010106001c0778005250203fa002c03713ca28ac0478a27003a10140008083000e0904322800514721094350804d00a22894012818d179a3874518400583da00dc4f280010716039c0a78a231c6a48a42b780051afe1b62073c001010600dc69c89e4811f001c077924d244203fa00ec00701de04ba000c001011e046451981f7003a0e7c0908a38803b07dc07781b3143e05640a58a39144600740848cee803b0464519803713ca007451381f70366287c0ab8a2f02ea03bc0ac8a39178a28f468981b7146e389c514814b049a095c3448c2f182e31240738a2d0a0a44f46968dd10f8228d41b98e3f04e624ca0d9c24d036e28dc0ba81191466000400e8a2703da00dc4f2800701de041c08082410212095c3448c2f182e06bc0da8a290006141489e8d2d010228d4518820b036628f212bc03713ca16ac000424d83ee0464519824d143e056435b424d8232081e20f8a3283ef05d4000801d144e07b40478c51006e27940db8a370d1a071c518811903af0c3451941c7804a48a20dbc11924dd063600380ef021203fc1268a2c82eb0464519817514720e0492f4175823228cc20b925f006e279403781191466000400e8a2706fa28d4254913c8233001c077811900de05d40c68405025f49340804119803a289c08c8a37035a00040f6803713ca023c33b40df8482001c077810901be499a070c109000e03bc20280e1025d06360db8385031a28d20dbc119146e000400e8a2703da023c13081ad8a1a312a0c6c119146e03bc6218119146e000400e8a2703da00dc4f2808f1e9e28f4625820b0a1a28a462486d9185e1c3434482fb000a36a20baca1f0002007451381ed006e27940478175147a143c1c6848918361b3c3a4800301c635620baca1f023228dc000801d144e00dc4f280ef189614343cf8a3900d645945148c49185e1a246d5829e82330bd4000801d144e00dc4f280ef24160cbc51e81191e9228a209fc74918a2329c69c86890da6000c02880e3035d046600e8a27006e2794000920b147a0bd41978119145e084438b4119803a289c0c7837f006e279400081ed011e001c07781190e92314469c86890da6101402881af02120914097c101143d04661bf803713ca000400e8a2703da023c00380ef02ae287c08c81af0db230bc3448da900a200140848101080a35fa08cc157143e0004047824113a9007608c820f147a00040c68a370bbe0e0c1038a29041a28bc0f4808f006e279400380ef03ba28940c8812f1466007451c87150a0a0c140de8107143e055c938401d806e2794003815b19721d2400e871b03ed04be1c1808f006e279409785051b6604fc0c8803713ca001c00e8025003628c416b86a4825f05d40978a3a831b0464000820d145e083c51e81e9011e00dc4f281ad0bba28ec18a8321146628c41c682ad004a0134653868902b6054c0a68703031a28e45108a2305ee28d426184050a5d06b60f4820f147a081c514820d145e06b4047803713ca03bc0db81c70d1201441518109062d071e047870f0e920a442d341b7841e28f41068a2f071e28e41519226835b00dc4f2808f000e158c2b28a35201228c4012804d0d120a8c5168a230eda287c0ab8749071e0c7209fd243194d04660778119146e310c51a81ad027e28ca0d6c119146e03bc66c413f823228dc077813f19aa28e20cdc357067504fe08c8a371896) (ReplayFast.packedGroup 6 0x1e4630f899280bb01747b7478f813636e20dbc459036d1e1e01f8bf68ef3021c0bc477582a245423b6c38706b212d479490510f2d1da6105857103b51d9e3058f3c8ebf056c32e8e868eb30ef43aac2e106e11d1610681c48e7705dc3dd42558996062c29f8f8b04a91c5e14086da8e2b070473984d709f91c2e2ad87f28e0f1d145c74701893a35ea375c5911e6d1abe31a8f791da63ba41078c0a80e71abc03946d589a23b4c298820f0da91b6e11282468db3186c6ef46638c520a1463c8ed50cc51b5e650864a8dab0e8c2e946d38c2e3d9a368c5890ef51b3e1cb80de8d7f156c2fb46b987ba3f5469e46b78d6e27242ce89ce8d6f16542cb89c68d6727344e9859313a11aa68dd8a0e84d72ba4549810f142d03fe13580fe8d47365422f46a18b7e369a34fc3c908951a6e1708df68cfb0d1c79683eb01b6010401c8e988cf715ec2ba820b0ba919de8ca85f68c6f156427e446384ce09a410684628c0f2b04544810f141516ce5848277161d16c607189d68b5708a484945a789320f8c6f345a586fe0eaa2d1c02b059a1c0402d456f825e183c89544b3850a44546ee875f0f1a12cc37b908a8acb3ed42f7453982da12b2297c28518cd14ae1bf87788a43052c0bc451f82221afa289c41b13e908be3088231045e408a254c4cb0c5a181a244c3dd068e3cb420144878c7612542e4866a840f0e6c103448194360d6c50c447b94822a62215c011002a036a214c0771b0d109e690866e884305ac71542d189d2013c5bd82d088270e1c71843c7a4520dfc5bc432f84520c86501904a80c300e4030431d87d60fa45d343178b5e0c5631e866c85f726144dd42ed8032074c0ec820b1e410ade1a38d5e85431384097429f8056021c34d81388523005400781aa85172f5c82d90b284c316bc336425fa2ce42cc5d68ed084af16cc2d8425585963c5a126c2ed0805092e114826f01aa08fa124c3051da509161bc8375040f0ae41aa41f784320a920ebc39b1c9500de01b8a511492077452641c3877a0de20dbc169207506d6305861304cd06ce8358576836301ec0e041af882e0e7c09a41ad8b2243da0c6cdc52261062e1ea82cb08de0fca0bac32317b617da09ac16f095904be1a3857a82434054807896c823b0dc4647837681df1844304826481cf16242c984cf0db503861c0815b0e91037e1088e50811f02e40a2406b81261e8a024c50d036100de01b8b2b03c62bf201bc1e503be2be2005c0951ae5001e2e685d5073a15ea002c08d21d9000e1b68db88003001c1208049144e001450f80030002002c6358a25250a49fa005c007048201245138005143e00dc4f2806b1446043c00180710002020c51580ad03e207ac0058a3d145228cc6258b85246614f4282852b146a2ca47689204800f001450f803713ca01ac511810f000600040418007011e28ac0f78a2f00a237543448d051441023e0248a270006001450f8001011e28bc06f8a29250a28940c8825e81bf023c5178049144e06645f3408f800202ac51b8049144e001450f803713ca01ac511810f000601c4036808303fa34fc51e804b0d12378476f4049945a012400181ed043a28aa024c005143e00dc4f2806b1446043c0008083011e289402486930e4a000c0f98a2903f228bc0fd8a3d199e28dc038807901de17645f48795075a28e42588d2f0cd212ac25682491d35023e00181ed22e101ae0018001014e28ac0f78a2f03d628a40f88a3d03da289c0388005143e002c519806b0d12498c20284090cfa28e2035c001014e28ac00181ef145e07b451392371865002e00181ef145e07ac51481f1147a07b4513873b1731000e000800300d628cc0058e3521f20e0435b400b800600dc0478001015a002c51a8a2300d628cc0028a1f00ee279406f8a27026a047451e400b800a287c01b8389070e002a06fc0df000201dc90e8005143e00dc4f2810f011e28ac0008083009248e4344870f011e28ac06f800300d628cc0008b85173214142908a3d147617741518a2f181e2f9432d85630b45023e06f800300de001450f8001010601dc01b89e501de02ac0538f1f146e288c51e8381011e043c51c8a271a5e14e451740df800601bc0028a1f0002020c01b89e50482037c51383c70006090406f8a2701c20e0451c83a500d628cc0008037015a105c87c40e1800a287c000803713ca28dc71a80ab14461dd451540df800200dc4f2808f146e38d405586d11445023e0358a33006e27941c08383147228f4296871480d7001450f8001006e0dfc1c6838b146e38d4005ca3d00d628e2001c003144e002c000807701de1a8c516400381de000c512818b000201dc005808f1a561a22047c003144a00dc4f280230241000e047812f0d12000c36c86d30e1a00dc4f28001000a287c0878a231c6a071c518808318a203841868a33198a48a2001c001000a287c01b89e5011e043c5118e35025e1a240e38a31000606bc06f80e301ce075a001c03713ca000c914412f8016001450f80010106001c0e1408f825e28ac0058005143e000403b803713ca03bc0478159029628e45118e3502ea1a243498c2f0e4a0634519920b1a4628f20c6c001000a287c0a58a231c6a056451c81511442002c03c803713ca001c6d7818d146218dc2f085df08561a7a0c6c043056e006c0c48bcd036210a42828d2c82eb)) (q (ReplayFast.packedGroup 6 0x2fb42db85ad0b6a14f45178f23114236661f483eb069e365c22f4d958026391a6c5cd531afe16dc2dc83c90b6a190c2638229079214f4831826d24ee17da6c3c61f20c122864508d859bba2e3c4664d7fa1a2354a6bdc26f0452190c132826902d60a726a3c0d91a8d35e629e8fb688c305a42304d1d8c1e1294256816d02d234748894d73853a09b2450c949114135be517809d067d228630b87830f0a35bc45090df108535be41987649adb1e1c2014d658b6e0c0c29a4d5982de02026a9c8151a9b151440d4d4b82f6037a6a3c0d3003534fe23388629a7308c48624d3783763fb2698c28517292906520832e9a5b02dc134479f8f3e4252695c9bb1a532e7c8c54bf5a35621b22e1cf8f1f72415205cc0b901b50a3e1478b9118ae170c5fa46e381c61b8a2e1c471228204cc79745c18b82170c0404d238b823b141cc8da683b339bc0ec456b839a15aa690c5af0bdd114e13084530cd5347e8ad866c9a3b0324126801a9a27185481c83fb06e12ee603b8bb89a2319c40b08d829763057c08249ed80f201f40be44a1894202024f5c44f1761120624089ed06b20d844f54497892e19ba5f9c29321b91b6e140817717e61b6a686c4df2055342e2478de69a0b123c894905f08bd0ade2d78347056e3b7487d860904120982681c5af19ce19ac30586090c7e11747098b2699fb16bc2478cb31976339c305863f164e384c8944cfb87020ea2679ce7b0bfe3732677c193164d33863068611045609845f38b26999f1364863403d807a33ca658c6250c99114e229820921f6333c8a344539abe32c45934279a1ea33642f7418b899a0cdc1eb82cb08d2114c0c587770e5a09e46e14c4b866e312a66dc5af0bde43d42e785751aa618241304cd98c7e3af46a9866a99af0f543a84cd5802a40da667c60b212e31046b24ccd8b8e074a662c0390805330e1a38dc908bd32fe5209025003532ee247860f0c12116c2b68cb2997333e430a4cb782f64332659c48f0cd51bce39986f3144532c626f9110835b07240d64bf98b7e3a8225ecbf9097932be0dd9056995b02dc08049e99b460402240c48113d1329615682cc99430f5436c4c9d8abe3b6264cc5931445324e61786891b51322e05a8c8a991b0dfc17b4c8b889a04e2642c281216e2e1a640c32b0be92f3e74188f280cf019c02544cb8b16132c5e74c71899639f2637c14f02f1103e1ec840e8daf189436b4c679dba183c6f34c6387ba0b7c20145378c22183430985372066420262ec5750af6082c8a64a29841228a262cc2eb1e01315626b819109f9314e14a9178800b2da45af838b0009312e3018c499c0a3f5a002cb5f15ce2d94548800514292186430885508fe21d2623c4fb035531161b0802b055a14748cf82ce988311541cd9096981f12d46074c3f871a0bf22d4c38303e2177c2d44453866e114a61cd13519bd309e30c861b12e92436311890c94b72e2c20149a994b626a2612c327006a309c1988c39184a064401a8db301e606ac61dcdd909f530e61988c27187236cc0c8908f064e00d40d5826f217a13ea61cc327006a309261bc643153930ce8478c29a0d63af254ec2291925290e30a8a4187d60fa400d4a0385022482162c2c5140511ee520847b14860d8454e4c27806a015c03b8c07064e309660286a4906308dc133482f8cda12ba3d1c82f107e20c441987a29847086447f4aa185720b8487b834e95070e0c2ef83ac87ff0ffc5e1473988d2133c2c9873894fb01f41a64a7b88da204a1e7c3cf0be929e653c814902a229f253ccaa114f129de53b81510296055c5524a7794ee05240a98a8294ef29ec53b4c1fa372283a526ca4d1079306e1ce90f0982f025c9244c0f86fa02540b88d0a981b18847214b93971a2e4c7c74c0b8a82205a5fbc03322fd2fa65b6910b16352f96427846f107d2f761ee83eb01b51e861c187a08d6f07ac62846b38d6e1aca5d9cd51004a46825d8c9d7199a43fa5ccc3c30bee0dd404e8b8586ea3c641b84b7b8b1a163c4a64b798b1a160c4e04afd873a3afa57cc63f091e19ba577c61920792b7e0b481408dcb0a043728a4895b316b47e14a9985c23582542c5511dd1298e142876694a30e741a64767854e31c439b420d8c22183c07d80c8836b06d41068766949b11b44384a498502450251ec28520fd28d624c8e0b0c7a19bc2918a349477298c7088a84947328e456c85dd15dd28e62f085db15bd28de1968378945f0f0c2fb45238c8a0f8c24c8d191c1619bc5178293052a116c1ce8d9f058e3a9c2b6813d1be6005429184e323621742293c52704d128d60b3842683f329a4570810b151507d60fc81f516111cee39d886e94673a9c22d4a31a0f2060a517c3e30932382c31e866f1f3628b60b38d9a883b0a1420e4a2b8b5e3462514c60d0c26438a513c4a11c6d28960609282921b189430f890c935b26144d6477982921de2511c58920411b3e05486ce8a3f052428f4a2182de492a50fc6291f99286e2a691c094330d0c8d741e78b06079a4f2d0451535275e1c28eda93ab0d6493a49d386fe3542210c25d084127262a991dc85ff057c17f49bb89b245da4cfc0851ad9264e00f915e91ab190488d47f38722381a3c8c6490f211f0631e91968f7708a481747a38c363e523bbc61b0eed1e7e118907c8f3b162c720479b8c2e19623a8c57f0ea1) (q (ReplayFast.packedGroup 6 0x11c46c54d6d8a7a42fc27d860f0c1235b26b9c4d320d125ee6e685ff0c4239ec4bd45b980a614f42dc82e521de42fc30784d7114116e632480530b7236bc29e8d731b8a134c2d5844a836739dc0d94d7380a619242dc8daf089614f402985b90c8a08bc6ce81a9034e30ec07d8daf1af220d48ea8941074a35cc03e8d7e987714f461d4d9d8c92014c2dc8daf0896014c2dc8da71e7203ec29e84fd0a060c7c304822f1ae601f46ce4daf8a7a09bc6d181a9034e262427d8dad9d2a354e07980d11aa5368e137853d09fa092c4c44c3b9d2a30ea4a0c6171282256c7148da29283377488a878b1f0225026b9cdad00fe07046b94dad8a7a32226d3c53d0a063ce474a4da39fca37326cec53d0a06371418f8c889b0f135c0e080ee9aa73d946a98bb91eca418c1314d7f80f630ac83649898a7a313c0798dd88b7319240298fa70b72439c4c4844a8b7314f402984d10b72301416b8fa70c8609bc5d380d101e63d948318a9c8b73190c2dc81bd0a6535ee1888c251da535e629e82e11ac20efc8e48f8303520de44a3c05f18e6251a6b2d13d06e520e62c788389aa707046128bb90261313e3088c4e9a3b14f46ec8e1d09f532be8358fb6989f18244d44bfd974e13542d542ef8a060b6c1774b6b89ae351a4d4c2691352099a256d013095926a662a908e830701e403e8182931313442d5495f97d6419224bc63f052a125a477c3d51fb123562378838919f39ec4af42798a7a16bc13c48cd80ca02b2029c81500a6302a462c019002606aa421c84311dd1f563ea88c51fbe41323eac54120861f544d088a89087150447b47d58a82231a26dc3dd1e590a2e5c5861481fb11a442140f980ea40c207ac64304ca099c0de80f90101014e029844100a6354c07a80fd051603640698f2b045214f42da8e47195e351a145c22901b2034c7958643051503f607a822900a6354c07e84db15361b3e14a82930a71136e321828b0c1e126e18f840281fb03f407a80531aa614f44f2843b08662ff207ec0f50452014c3218d53153603f4145c98305160f6c30a428b8876129207ec22900a603d426c84db087613746a98a9b0a7a10cc07e8d1c81eb08a4029864301ea03640698f2b0515097e11c826881eb354c46683bf0a7a190c02982291d4603d424d825f12920f3418f840307b6183c1e483a504fe185c189832d0a623fb43678cff049e27c43f087d5192e313c47247d58faa233a466cd531d4603d429e90a50bed126e32183dd1e5e375c4c1840302ce136416f908d1ea10a2e1fe861481eb190c0298229119a260c24d8d530a7a03d467282df06f234041998bd705162e7c85940f580a623342198d53093610ec751853d0bee190c0298229130614f46a9825f1292361c109864f0f1a1bdc07a8dcc919b354c0298433093608a429e88cd1e5e42a446a9192919b014c6a98ea30866126c21d853d11aa136402984db1b0e354c30b853d1aca0d54672864f0f061e3437b88cd042603d46bf48cd919a354a49ec5ad0bdd233629e85f68937354c751822900a6190c1e483bf127a16442d68433119a126c4c1c3dd0c29126e6c38d3109352336029831f0c1e1374466493d80a6190c29e8f6103760c4c18f85310c1e233626d88a19a8e100a2dbc9891305126e49e89a881eb31e442040539aa6014c21c80f5114205bc24d85b5052614e46d1449b914205bc46685b709352336450816f0a7a23346bc8d64919b434425648a184de08a43218a9b153a09940b6849b0b6e35e224dc4470959044e137849b238d03d66a9805308723a8c6c3853d01ea09fc08984470c9e1e0c39488a11b3a35e42c88b95119a22fc472846b1eaa2dac06582c9238e24be61283329143354c0298ea30226368c2dc8d7a8227354c029843901ea09fc7518d8707920efc1e681131af216445ca85ad125d044e13782290c8609a467f8f6081eb09bc1148643153a099407a81bd0a7236744508c250226471a6ced1e51af1228607982290a7a0ccc0268115238d14e61dc83cd0101126e612813084b7190c60040539aa614f412d88a10c92112c114853900a6126c18286430a7a14c42088f228937126c29c8d530a7a235629285ee893714e40de80531142190c6a9853d077e0f340408c530936097c6ce453980a622846a9853d1b4e14e409a8dad0b6a235229cc2290a7136b609a816f1b530a4c04045398c862a6c29c826c9b4f14f46a983050a6a3d042da85b90836409c8c9405391421924029844a9b4714f42f7492f925e26a261cc29107d926a64a48dcc80a7354c29e805304b70ee407ec5b70bdd014e29e830500a6354c321825b01fa14940dd8ea3114216b44d48e9b207230e46d18d9d8c2e36743c18ddd103d368e17183731a020cca6cec9231aff25243b24c3980a6354c321830504b603f42928ea3114216b484384151d3616441df89231afe37c413f89490c2e2e5461c4d7f80a606f46a983cd0102190c182825b01fa14944509087082a3a6c654824f23dd03f618281bd0a7a3e8c30780fd010223561e685ee84b7184c12d843080a7354c450830519523a8c32186170a7a443c46a85351fda16e43078f2b01fa02041e6805306660b8c1a789490bee116c42282130eca445437791350551228645084711aa635fc2da85911b173c4c40f48a19aa60f242638d53086a35fc1148d8b0b72) (ReplayFast.packedGroup 6 0x32cc18f866f098e0a4c4f685d080ab044c07b863f00a614f424380550d4216fc6b08cb305c23afa02ac53d00a603dc31f827d1b1636bc6bd8113092e2fcc1e5804d043a121c0408f830352019405681730452386418e88c109a201544f4817b04fe255c15e417b845218fc418405580aa05ec466498989a637146b08615034e0b5c1708e1d063a06cc061826d12f72f9c492d0f71a8a22ce2e2834c8227014c07b863f0452192413e81131166249430a81a9034e14f461d80c3125f08dc4d44925835213dc22588bf84de24ba459c27d0c92014c0898da30895044e11480f70c7e014c29e8e1902261a846e28d611a460b1418e82e10699044e02982291c3222cc0898923063a362a1ffd06501b5044e029822901ee3864324827d1b160c7445f827f0352069c02688b312ae18fc6028c3b05ae0ffc06182bd02e6112c0898c36917f014c11480f71c32362c0d481a70c7e30ec061883091673e0c02947c98186099a3cdc83319e5013613e80f70c7e014c324853d21b61e6c2dd8229117e069c0d48caf1a3a005c61b892521b618fc3cd85bb05861b5429e866f116601340b680810a721f243854951845208dc13248bf81ee014c3cd85bb21b609f4324853d1b4622fc492c6cf0cd217dc72984c7089522fe029853d0a0603dc27e91c91b4e436c26b8caf059208a413c827d0c7e09b405f9113117e2306419880c917f22fc4588925209922fe679883b8b1e160c41d404d8c7e13dc29e822f0c2a1b5486d866f1166030c0b68101009a3002459cc0704d91f2692a83328f3714f42f78cd90be109f6219827c8f1714f4397c2e50a051c5639786ee84fb014c13e88b317fa03ec29e85ab046e313a378c6210ddf1624654427d80a614f44e582e904fa03ec6ec84fc84fb22cc13e853d00a6371421a8da31b6247241db86ef04fe475415ec2bd0f351bbe07b88b304fa14f40298dc513960ba416b906f0c0318fc68f878b0cd909f645980f700a614f462986d50a7217dc38a88bf0f92014c07b86d5116614f462985390bee1c543e08081117e028c109822f09f60ccc3078bfd179e262420f823b04fe032409982a50dde1bc437387850c9e180413e48bf8a7a1b5462985390bde08bc31f8faf0a06369c30780fb04da19a41868df2916703dc31f80530a7a134418290691da606ec74a85ab12691f2627b85aa8f17083c13643b7876e1cbe2a18b888b030b841bc43b7876e27142c089508dd717dc63983788dab0a4c2de8ebc8b730ccc89e82c306e601e402f43b78afa161c4a740f781ee10ec1db85b9081b206c2a18816876f014c2688643045203dc2dc853d1dd2069c0d48a4318760edc36a88bf116222cc23f83d9081a3c4c17a86ea8dab16e402980f70a7a3ba40d481a718760edc7c186430452134452184fb05921b54397878b1b091b5678a88c121d622921dbcd730c8614f418286d51e6e3b4c1db90008f2311bc40540f780a61e4417289b30352069c07b825b8476296a07bc5b904b6014c3c882e5136606a422087c901ee015c0528d2517b614f46b085cd23a22ba451c8cc08f2325ec11b897b00a603dc6128bcf0f221924225479180a625ec0d380f7006a096c4978791187503de02980f705ca26cc0d481a714b6014c07b82e5047a26ca4a0c4d516d523e627d88f918b1087e03d8075043d23e630486110c1e118c05b810100f605ac6c340f792f608dc07b47c98f92150c3e540f780a625ec0d4825b034e03dc61d84d30b5614f46b0864908961e460d38d5281ef16e412d897b01ee36c42dc825b11f2014c4a0827f0b0626243c88dcc931308a4322898904d92f3e1148645146309a44c4c0fb17f924be29e898891f324bc47c4989931213ea4aacf911aca0cca4a0cd7f172a33042ca892f8a8623c227fc33300f20c2207bc0530c9225ec0c880f709fe13dc74a906904de112a27fc0f704b6014c73b897b032241ac87b81c100ee13fc2dc8db104de06a48f8895723aa25544a040f784b625ec0c8908f00a6192407b8dad125d03de12d897b0322070403f908f09fe192429e8333045203dc225841f1be103de02981a90452096c07b8309002e30ea4bdc25b0b7236c402989cb059214f46e291c912ae44544bd49cb80a626ce29e850292ab44546e6862112aa272c1d389b2925f0ba416b906f1d2a112c07d8df089ff13fc11b825b0b72014c29e91c9125e070426b8e8300a513fe2dc825b00a613fc170892f0382135c0c885b904b62f3a27fc25b0b72014c324853d09fe06440e0807b09f6313c5188db501f6112a6dac05309aa2e9a6d8c8bb0a86367646e846b117122ee470846b117528c629e805309f613543048a309aff23dc2a189009953160c4e244ffa39213fc26b81c1125f01dc03f83d084b7014c873864900a616e46bf86d50896014c6d784d10c8614f412d8d7b09f9096e0298daf05d20b5c83785b90c8624bc12d8c3784de34e45d3425b8a7a190c76984d10a660c0c6e2915504b524be321805309a236bc17482d70376006c07990651b3a28c461b816102251b5626886430a7a0c1476981bb125e3a546b986d5195124be49784fe9b5f014c268853d09f536760298d8b89a23a0a2e9c1bd0ba535fe02984d10a7a0c7c27d4a31974e03cc13780d1153a28c40984d7993da131a2dcc53d0b723ecc68a83c90b2214f46418bed098e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a4412486fa27a0dc2425c84b08d621ba513c28103c22e1a3cdc0d70f3528961d385e483c3078415248c18c961e1446049f58b063dea4e5c65701f92716709867093530bac4cec1a70352296a3cdc2eb10ae0b643cd840285df35bc5e440ef81de2e9c17749678ab647224afc2cb189505ee0bd881885b70b6c7ed417b82f620224a7c4d11fc5251e62d899e926f0b74839492f8c1619ba493c2851f3d248e4af80da8943128c250491b820a27d40af84c690af37b44a08efe8f731ee438b885690e305dc438424d8c26093204bc097150504661c081189137064444d491587364a32295c08d0a5516e630685b88e5f156c39742498aa20922486c1670281242e1e183789207080c5db48e98c7a289a077c4d501dd235630b8c2684b3096451242d987be0b62460c6190ef50b4601182d08f770e8c92e47a183e21e82357c60f0f75153e2a786ae8953186425440938126494a005c14f001504660a78118913700448f4479d88de1e7239dc73b0afe22563dc817710d921d607b89231ef516e630985b922510a2e31d828a90c7163420e47f585122d3a3f7c7ef08ca1fd2145cf2b05152136435846510e9212623288629073208c233882490671e3437b87890d0608645228a22849b08ac6a3824d20e51f9610c8c788fab0a147b847158bca12dc39946eb891e388486641bf9ef603de026880901ee1bac2a2881481ef03dc87387d481ef1f540df8715087603dc71e86411f0610323eac0f708191c5607b87151f06255a375c0f71035160600b834e837f013429e8581037e1baa3d1c6170ef61e145c78dcd0c4a2242375c0f70b023e0c4ab87a30c2e1dec0268785171e2e3444841bfa03609241078c55037d16063d1804d0b02151447486eb112916063d180f70b0218946e680f7137d1ebe23787ae8f4703dc41a8db111763e0c2a28bf48e17235442440fd906603f43d143b7876e2132375c62523511606026889a88630b7c1bc43158c42244a173c5410fc903de173843b0a7a20e407b853d05ce23344a484330fa90b9e18a843505ce14f407b86eb0c8201344814315921614f42c082e70dd603dc026864908960c5403a83cd0e16028c1098649089618f441a804d0a7a109c20b83330592230431091d518f90c5629e863d062a353c2fb85f119fe0c7c1898d2f09f6183c218490b81ee14f417386eb106a013421c8903908220ec6e64315a2f2374c18a46eb877e472417086ea911b24dc493846912cd17fe2ff8dcc857b0af442345ff8bfe18943109017121a240a173c0f70b020b9c48589490c822232485c53d121522360268dcd0bfe18943109017111a24367ec891285cf03dc17391d310ee01346e68c0b11e3189441448418c4223c2418ce951bed160629e80f70b020f242fb8d5d1f65160629e8581106203dc4668841125d23361df843305be33941bc913d1ff920c62c0853d106220e687782e50c1e140c4668402906303dc6058839077e20dc41848398a7a26cc4a74831907644522c0c0f70a7a243441c8581106a24bc07b804d0a7a26cc41845818b02251c8e4483981ee0efc41a892f106a013448f864f222a1e045c88839147a39542ce88189063185c41882851ce22262486c04d01ee14f4421891b121a245248dc0f7009a0efc60588351292246a4a3c03b128d24be026891f0c9e1e0c30b895b0ec90b9e82188da85ab0b9c16a9072923744546e6862512350c066f1882281ef03dc4978301087620da180c53d077e0b7c67283790cfe0ccc1808bd707ba37ec06c907300be36447e4492f81ee190407b853d077e279440f890d1f8a16444ce8b94921b14f44d9804d1bc624ba41bca7b10150af6237883681ef26a47c190db057a256c02680f7121a373215ec2bd0b2234c215ec9a9009a3f9c7d3853d057924564d98915222926ce5c6878d0dee2e4c7de90548ebf0e3c3af49158b06163448a49a98a7a279443b9115103d26760268a3c931300fc00d48778b0621da446c04d11190c0e18184a692e316342c189708f23208c23788208c831e4440642498c8209224a7c04d10510c1e18391d3116924be026888e8ad708942b5490b9f8a16f451783c317da086c7e390cd1add23c63118625121523360698d6c918323342c788c0919b253c0bd8902918322fc3c1864f19e6405a45fc6170ec920f6234846d133920c6478817b112d044e30481128f370f845d3478b907a11a443345b9891e28b433745378c3e19821dbc46f107903de7d381a71fce010c268864101ee18541f38e1c860f11ac40942bd8be231ac2f7830b0a6909f60bb90ae82f707345f740f78a7a14dc183907280a702dc91d404d80a603dc026878b05ca18fc11481a703522e2c30a84d51141044e307848f146632ca077c2db09f5015614a9216809b03dc31f80530a7a08a402a89890226015407b8497045209f431f80530a7a05ec15e804d09ee27a4497404d80aa03dc029811302f60af413e81a9045218fc29e84fb0b72183c1db80f700aa014c089804d02f61c540d38617046e23040778dcd04fe38ec42d40ef8c7e19b483580ee8b730ef40e18d010b710ede114863f225242a449742bd834e08a431f853d04de0af427b8e1d20f626a215ec1a9117d05ee02a804d00a614f48e483b701ee09f46d181130c2e272c164817b11821dec3c2879b171e22c20bdc63f091e) (ReplayFast.packedGroup 6 0x13c41f88e4512a513c65bd89aa87e323543be874f09e20fc44bb89728e7315ec2ba85c717bd1cce8de87928dd3302c459857a8953337c3998a02884f0f8c24c8e0b1e5a37ac0b38ea71b7d0f162898426844b24244b5896312f225d457583c5044a1ba425443d9900a1f7440087e90fe21fdc40183d908e61ce2434cd3110ba21cc7068868905b33f42c0869f2199160624789ed1b32341422d85811b2d062e4168881107e21ec42e88690c5e062a36dc82d10ba1b6c43940018002279c0868a3e944f13047104717905a1c5c42e45e596f627742f2888693bb060430c889513b926e6305912893332e8460c866c8fa720143e991c5100524661928dfa8cb30cac26345b1830218644c888950ffe16c448c45e59fc219643b286f70ee2289c2f24921900a24844cc86db1371297e0e98be700f601fc2e38a5e949338ec524873294bf20bc3394a499a622632399c6590dee1cca513d1a71a621cca45dcd531361173e0098609117628042e7857713de19c2500c0130022171c2e281d3069a15ea212c3e7084a317c33749c5938a11724f7cbe704120a5c00c8a7c931b0a043e9495d8b1e16244ae4349869217142ba49399aae19aa494c9ef14be28040868a7e924f3e5c01c8c8f00be0dc403c8f8c923b255c7bd46f38b1e1bcc3ed48f385763c22478c6130c1a317415c85b9069a4524467c07d084d22ee33291110ae922361a6914918f9220e02f809d1a5d21fe02688bf0f06192c74f8623119d21f64a48835151617f4311862109da263242cc5af10b221e42fa860921562c9a1dac5af07860ed44338b270c1209848c3866a90cf2f7c5f3807b10b7129c673485990f22eac657485598d6351a423ca1909c63a6a419ccf90faa185400c8bc28fab33e400d8eb50aea33342bd479190661942237d1190c9a188c310898c88cf3dec2338b9b1119119e494846708de24e2385c78117221e443c08b910e151e163c286508e171f547b5828517fe1c2c43e8c67172d20f6026883d1d3e192c3118858907b185c636482794e221423c8c8891106249c43f478598da20cc75240fd8ca2192430b894b01fa31b2368caf9092e123c52282931b821a8a2ffc79110b50ede30b82bd0cae35b4327878d0f0a1bdc2c681e10da2245a0f0cbef0502078215ec17b057a24bc1db884710720a045c687830f1a1b9c37b82a5043232145ce887e876f35b46e642bd929617fc1db82bc9043252c41a87648f1705ec3c585a70f7321146b6864f1b9a1e0c3c686e71d161bdc51388f08f172104180c6170c9e1e0c3c686e70dee0c0442287651d16289c41443018dce05ec30b83010eca3a2c47881c9949207245c3430186022fd468588ba88cb210423287b88e2b1c547ef431592961e2c44a8fdf1eda0c546e6478b92961e2c310883d12391e2e6e687158f16330c41044659082193c3c686f70f021b843c486830b1a21046e688f3104e119438a8866904f215441387170f6d1ee632787810dc21ee2478c589122d114e2d7863d1456114a43cc5af08a5216e43c894b057a216a43cc17b125e211c42d858910f1216e4788dcc8f23252c1db8f7d10b50ede1db87911a171894661c2810d0124be2478d0b198624ba42dc85b1b9935b631086251226247631086251efa24726b2c2131fed354e3ff89190db6264269fc5ad09b224aa0e4c1c9026615ba698c17710e534be83883ce9a470efc2184c6788e216446334cb7973a20f2638c0410072070a4cacbe51329313e020833295d725fc7798908952f13642bb8b9f0a6529c6233886a890319fc19381c288f729c4240810d08f528ee5378a9702162baa3dcc7b9105127e665b880493e728ec4fc89f2938f1df463889c695df427c0818513020a005c061845d00fa057c7bf834c926f132427642f185e224da103c2b92012081c6bc8354851f0a3c3c04959920a3bcc4ac49c795de271a58fc1cd12fd14262858509163d0fe652b8b7706c22dc21f8c77d07f239ec3a783f085db137c1768c4e9a3b01dc03c85d496d72dac427497392e62602657c609195d26564bf895911de2652613c57b184e15d266cc423213a3172660c53f100932de49080e3133132ce0bd87bc89db18642764cafa0ea15d2654ceeb1c8a271a36ccfdd0db131f62e2867098d70d2c26d4c5b936a11e44ca49cf939e3e744e14a8b9516193262cc7b108ce1ed262acfd71fe6159a627c3450af5307e808845c935725744d589c305962602545cbf52082212a4d6ca1515ce043c548494b8b1216342c7894a935726047e989aa930b16242c689c285f7261417d89ad08e6266a53ac5890b1a21e2539cc1f15151b5e40d880b103a20242c386d694bb0cdc47d4a3b947604440878a5c94e329d45398a7093f338444fc4b8f8f9a2e3c44e4c4b9896142c2868b6098972c4c2848b1c98933cc46054c37800e15da613c20b03a5302e67c8576980301041ff46678cce191a0f1caf51496078c5844bcf908219325e4c0170026036a5dbcc491dd52e4e010801f0001096e0d381a904b52e3e07188ca866f22b419b88d896d7119c434493fa2d20d545e589ed1f8d20f641e893908ca24fa541c4970c7e123c65986a3073a0d3c6828017027929ee40884671019291631f8cb28c071d2c3ae86031b963f5a423cd3f108d28ce24b848717e60ecc65b8080904b18fc33748219042)) (q (ReplayFast.packedGroup 6 0xaf642082bc86030c048d881e106020d9c38b817b200e16c21b3c44102650c060f0818b047e04cc180879b103a05ec22883b48603062c0f0823f0266110440e817b1082382419a83010592358429e864b0f121a0c3994301908220d440d85890c9a150c45488b911ba0d9c46340e781ce23fa0c5c1330316111c180879d100a0adc0bd8b79088216c60bd91ad0b6120163ce8133088e1104327c8350c9e1f7e47688cb115a23bc45e464f906a210432787831d1620523cec79d06011f4e6ec88308f870adc3dac17b11f646b42c185b08f3b20740bd87178b5e134c87b87170ab6472a38bcbdf1e72074a180c133088e1c5c40e879d10820c023cec81d22ae210432587830c2e110441047178e2e1b62399c80b103628944094717846e04ea38ac3250845062e0c581e10dca1bce36c86ed8b5e0efc2fa90a31856129c67382031b051bae2d790f50bde428c61580ab1a9e216a372c6d90dc316bc43c8609164e15d44f78ce707364444253801900f6074a36cc17b103916c647d88bd113a073430d87328317062c40e41e1888e04ca0c5c18b22ae04cc42081e1057a0c06220830085030a040fb42bd92961c5432641e1908204cc0c5915708820af4752864b0c9a1e3437b858d03c2245a15ec5890579160642089cb0c990ed60bd84d30e720cd42c088410c961e0c37683b51192235c5c188e08b0314f454c43b5908221142c4864c81cf23ec47a8c2301cd0cde41a864b0f061bb432685890b1e0ed20c5c237026604ec0c582e123921404195860909aa1d541aa8bcb119d062e223813b02f63fa47fc888708821b6430d87930eb6220444283371d2d04ee21183251b8904ce0c58275047e0694099813b0b020a4446281030dc205ec45d85b10dca318c22546e582f61e741ee891914b240641a746e18b5e199c7ea844a8ccf0a446244581847e199c09dc48f02760a441dd83c31f8e1bac6cb89b8877710ec416413b891e0c7422d91b119fa16044168f5107764332099c275047e062c099813b0dc205ec49c46e1a2ae15840c082910206112c6fd8fd50d720c9c18f830d1e62302c332800482770a44081848f0dc224bc09d46e18522040c21d88d51296455c2b083b715222f9437089f8826709d411f81330ccf1b5c2254451868e3822099c275047e062c18e848f22523854099813b82f61f4c40290cd065a27c2099c275047e062c18e91291c2a04cc247845b0352069c6d984d31bce32fc1a5861502761c5c2c885c71836199c1e590cd02e6349422886f30dca2272379c40d0de5114629e84508e2f271487b46f3965a29ac5488b1b142a35f45a745ff8a7a358407b45cf909221b21eccfe1196e3f7a1dac94312762e0c498418b84ea08fc0c583d908950d262d78349052223142e783bf0bea31cc72483790086302a1a4c5af034e134c87b83b50692219a1ecc3d90bfe1b6e0bd86db19651b5e0d381a90c3b0b9452d45ff8c3a16bc2e78d23077e31cc2fa45cf90f221643048cee87b318740c082750bfe173c0bd8ff907b2221c7f48d3113b6292230ed0b5118917fe0d289a922ae15844ee84651fd2261445945cf84ea173c14891570ac2040c2ff803519f23cc437445ff830226b43d645cf834e06a4704892514b63d4c446418b84ea08fc0c58019002e231426a90b50bfe20c42e745ff831609d411f88c5216a005c08184d50026006417683490faa382475f83351ac237dc30e83310bfd187610e827516d6221c4ae821913c21b822ffc53d0c3a19444e587830dda17fc32686d70cb211c43da8b810f651b5e0b9842909821bcc2c88d108bff09d44f88429098234442c884519036086436b418b88a210ec2e785ff0316089638b85ba831705ec112818b11091c5e192893e8bff05ec13a823f0ab60f2468a891b19062f6c5f689f10f79173e0bd86d91ff2186c38b445184ea08fc21d845109a613840d580430076173c48588588b9f21c40e185fe88a310ec13a823f12d611440d58291008600ec1f686150386173a228c275047e10ec4b583b508a22e9a1dac859076a2c9c4fb8bde88a3382419a827512e6358429e897715de0cc44ba83d30c16289c4f884c718b211c422887df110e186c2c486e088a3210432587830dda11443e14977877a2eaa4bacaef065603240a0815d21b125ce170897b111925ae0c981a7164e258e1db8870928b25b41658944926f08fc30a81a5126d25665228a330b7e2a0a160c4d90b7e35247c482c107d924261f18f9a8ef725e44bf84cf12f226044bf857d0b262e8a3a6cb790ef6273c3a68ca9137a270410c80e68db324244c08b1f2385048609086d880ab18fc02a45bb97322f2c1aa8fc700fe16ec68843cf927e242c2d78d71079e017a395d1ad0e55254e46a89850e571dec395884f10ba3d54439494d91aa26145b588b3910e21ec440903f0ef516f61aa8bcb1af1124e6558d6b092616f414b81611f8d20164f6880490e3261446a871796d6221c370ce3b0f262634370871689531ef42548a4910e1122616f8985087622ec49086191166122449cc6db0fa522ce7f48a48900b10a42e88d109003004402f47f18c32271a3ced00717ca1e4c4ca8c5712b21e74575477d9bb214023a7c5af12720982278c1cd13810fc646a883512960fc427889b1134a11cc4c844f1929a270c74789b087e32dec46a877d0e9e) (ReplayFast.packedGroup 6 0x4846f7824f1d79136e31f826d0937321c337440f8876037409082290c7e1854201849b064a0b7c20784d909b5103e06e840f09b7252440e8837037d103e2078d210439103e87a84a887e73c8c8354207a0d60736847866c81bb0484114863f0c2a135c70c8c3301ba37d422540dd824208a431f861509a6386406e8a8323621b4206ec121045218fc30a84d51c32136c06e84f70806073434f8fb3250e40d20e6c1210452037431f8615039a0a4c27b8403034a125c26984d51c32039c1e582070b7a0dc2103ca7b01ee24720e6c63f12a1037626d8121092e0504114863f0c2a135426984c903a2140c164820709e616ec21d869f13963ecc68a82e90b2236246ec84c7019211c406e81cd009a22147d29007109e0fcc396876114ba159a0e6c9cb039a3dec2c786510f021cc445188a50c46103a279c50303a2087440e80f723923a4c01b44db824208a431f861509aa134c29e84f309ea43a42ad832b0b7a1d64265c9cb12ae127e7bd881c891332042b041d183a2048431f899886ef2fe422a86a083a3048421e81d107ba112c24b8a45091e15c435141d1824210f42448b9f0c7e297c0088015003207441f683fb093e26ec21d86eb09520ddc33f805f191e13fa1bbc37706f23e147c882951d7912a68ab881d1296128e41b8f7a893f048431f84930b7e0c646674493824218fc2b0843b0dda21e2244c1210c7e11940c9831d14bd119630784518a020c9427e443d8c7e451c8a685c71d7910368d683b687ef179c0568dd2879f16bc29c85f4849b22f412688fe876b257445688bd11fe238c1da861b1d1d0ede47d88ed117a232c2bf8ca0844b23ec11288ed0afe13b21dac8d9119611cc4714349a27a0d221b3c8b71e2a23421a4d2870af1060e0c18bbe862f1e641fb877a862b2f346c64303925a25b44d889b51316251466b42ed8eba1d9430d85f912fe2c7c2b441cd94ba23ec0e68b2e852f26fc14b88e6857b18ec750892b0cda14c40b78302852f188407b864c83c323540f088ec849b186c71d42099f5244220f0c8f5115a078445e4121824228d4090824d05da414c15e8a9b1d46128c14b820921661ed2176c2bd049a048418a82ed09261ed2176c315057a05ec80382ec862b0934090863d0e9e0c5c2d7831504060efc2fa43158c7a21e2178c53d22fa03dc40e42ed91ea227447d88bd11b2297431784cf0c360f5c2b542d58c7a0f8c24c8d190cde08442e888e9073a4612126c81d049a04840bd84d90b7e34a47cc424d903a206c12681210866103418385891ef50af62198120849b10d4090423389a20bc44c14121903a05ec09085bf0c761364694853b063234aa115c8ad11b223b447d895f1179089626684cf11cd078616584ca82431b6411281e1024208ac308860d19c20bb46139157068e093452f857711aa164411988450f7226143b988868467048411582250c22309c1a382ed049a0784670844712c5089636c822503c20484670823305aa0af412a42d59296455c42082bd106a193215ec22b10aa0b546fd4233844a048467081e122ae0af440e42258db204840f08ce1043a15848ab822504660ed44434301a2f600da119c43b03c2048467085b9079d08960f0812119c2252c8ab8561043a08ac2dc860d14be08b40a18275087a23542c089cb110e08645d48b2b04ee2ab20f0c12103c208cc3088f7283c3048411981e1024208943da861105e21402112c22d04561844306861308460ba466c41e183c208cc09041e182421b6430888f1084504ce07b88450c961e0c394864d134e0fd44be4121844a04840f083150f860784180813301960894090831506922dec47188ad11da438445e434982f60adc327431586020784112813301960c548d68952862b0c040f082250f16210441a8dcd055316242c788aa83c308940f0813301ae449c154818123aa2e3c54042a9826607841128121062a035c06c80d302f616bc681885519f22c9c24f81d10a7217bc2fa853d04262104325878d0dee4754154433781b2034c6ec90ee862b0c542b09157103a087426d817b068e252c7bd8b370432293218ac21d01a6035c18a817b1ff2248419b8a19174e215a19bcfe1095208644f0431590aa069c0c5c2e5084504861128121062a062c37243158242089409980d70de61b8436d4121844a04cc06583150242455c46a83370f162614395433791aa21144a58bcf0e55048618a82250266032c1a480d1066e0d9c0bd8ff902410d9e1768ba706cd0cde18a82250266032c19b895d0243048445e4337844a0c54099834901a203540bd884109a620cc1db81a70e7230ec19a8336876f1c547004349862a08942254315844a04cc06b8349062a11942444315a2ae158418a85e4869304cc17283490db108960998225076e10ec223848f017a20b463880da876f10ec18083b7103908962238224879f252c8ab8580844b0c04099843b1792258c22882250b5e31c47d98325079d1146180843b026610ac4b18bc910b21b621dac219166d0d9e170842286030c0436c4349847a108a180c133047a04ea0f0c2390265062e37687b4826704cc0c5823f03c20c0422083670f6a0a442d783491a06199c24f8035020e04c45dc8d1b17da17d21b3c8d5034a0d9c3c58985235a22ca1b3d15706ce095645e88ff115a23d4476825511950d9e41a894b179d))) (q (q (ReplayFast.packedGroup 6 0x8a431f801507fa185406c80d3025e15848ab8d3d19f204a4090863f03b2087468080368253048400a83fd025e08a406980d9043a15848ab863f1a7a068c200861519f218fc09481010c020a4c7c889550666017c03c82c2834745ec31f81a303b200da0d1c63f197104be09082290c7e00541fe89410c2904a631f807b052a347a06ec6df03cd01962ad8d14807b231461c401582420d9c0e8803d0c1e019406e844b07ba04bc09491891f0600540d281a3103904be2da8555057904a606e81d100ca462c09481c3024104a606e844b0dae005206ec121092e00540d2803d0c1e074406e88c5052204a421d83ed077a04bc5228af9091e43342c8827f0d4605cc19a83671d5222145db887a8253005406e8291118a019401e81d1024210ec1f6918b150503760328f8300ca286c0e880dd02422a0c21d8367099503762df90f680cb00f406e844b07ba00540d281d102421b5c0948065057623348ab89dd03463fa43a641a3937e3dec2e78e8510c901960d2894903560f64032804d0f7a21ec30c886880cb25244ee806510d21ef2094c12103a200f4307801501ba112c1f0863f045215dc2e3812881bb068c00a81210c7e08a414881b515f2302406e41b5802a068c01e8291118a10ec1f641a3807a0054090863f0c1e125c4f481a7046e183c114879f036a070200ac03d0c1e0744090863f045237bc23280152312068c22583dd07f6093415e85cb0b6a26fc0e183bb1a260e941898f911fda0a54129866f08e20d9c0c089dd13e61f1464b8fe90f221fba0e1c36703850936090863f007a068c22583dd03a2183c00a918908ca08a429e855506560c640e18d1309e63e220e1c81d137e128a0d1c1d1007a183c0908015231211946f7863f0452125c5f9848713d2093421d91c101fa0b1457c848f14320fac12780810d46070c0d1805d21390b163079189238203f424083bd090e2fcc24b82451b760d9c4df89f318b2127a126c015090e04845f9849703a200f4307918908ca10ec2aa8325065603f40e182c506e103f654180fc802b00f409084650c1e074431f8229002a112c1ef83dd07f60f8412682bb119a455c10e83bb06923e5c1e583b10782323c008840f052a36a2207cebd20d6136a1e5c3710666344c7124349889623341a4857b06661fcc01b43bb9a0228da15dc3fb07ba183c090863f0452124c1958d1306e22454335424d807a005422583e107f60f741ef812108ca183c0e8863f04520b8c4a484a90daa06ac80c82c305760ccc1d2824d009a1b3c7f0887b0cde18646f28872849b048401e8465002a112c1ee81d10c1e0f841ef82e309521b541fd81ab057618fc114901905860604032824d0f790aee1968d770bed093631f833313e61b3c24d41ab929214f4032887b0f7a18647f0886880cb25242514015807a0484232860f03a218fc1148497002a10ec1de81ab05760c940328b27145e16ec6c490cc80cb048401e860f22ae019436889bf03c329ec24f4065843a455c0e88577025e15ec2e28ec1006d0056090863f007a183c232822903c21b548f183bb058610ec34f80151a2a086c051833319c623ca00ac1e1024200f431f860f092e27a436a822923c60eec21d869f0a7a0cc400a83ed0032004c03240158242125c01e863f23c6183c36a89e904520054007806583820204032826d04fe093405681731d5220720f0c121092e00f423281d10ac2455c10e843b03c22a0c52285c70b8a0f2c8668dbb006d0b8e2bb8a010dd10ade15b86ec84bb048431f8c0320d613ca115c4ff043647ca094cc0701bb08dc84a403d824208a431f8615081e112c24b803d01ba044c0948c0307e613cc335866d184a1254469825d049e423c29385150665037601e8121081e112c24b80dd045218fc30a81ab09b22fcc70d848703870ef41b881c30b7a36ec86641ab877a048424b863f04520dc424081c3227a0ccc2b086d523c602046dd809d219a0f3c81c85f4825300f4207844b01ba0484114863f0c2a044c0948bcd0456136470d8487069e112c5f984971f7e0a440d584db020200d413f83cb01fa3a8c2aa85b5098217cc10982e3009a1ef423d883e85c727cc78787bc8457048431f8129179a103c22582290c2a044c06e88c509c621640f04129881e112c09082290c7e185408980dd025203f42aa85b50d3e17ba07ec36701fa2072094c1211bde103c22582290c7e1854089803d01ba07848f1869f10f20b0c5f584db02520ccc29e822a82530cc409490d70bdd08ae0908229081e112c31f861501ba044c0f0887917d6136c13f869f045617d4126c2131e1e2072115c40f024218fc114844b01ba185408981e10d3e09fc43c85910cd2131c0b98ea9045507864e5915701fa078201ec0dd024218fc114803d18060fcc27980430d4900f6207831f061a0c9422580dd024208a431f86150992074412684d91fde14d42da84eb05c606ac01e8367809a207201ec21d05920d9c01b803d219913ae089881d01ee03f2126c40f049a112c18f83250592048424b80dd045218fc30a84eb0bde343c5cc85af1b12433481c44eb8992455c1b38cbb0da10d9e46a8a7b06ce21ec4c28e7e86cf19443c18a750e961ca42758366849b103c090863f04520aec22580dd0c2a044c8ba8ce30022136c271827f139621648ab80fd049913fe03a900c89e7) (ReplayFast.packedGroup 6 0x2a1412641a3822a3f2a073cf9106f101fe03f8439002901fe09080e700fe30240c88c2880ff048400a80e7032e09bc1148055238e37ac06b80cb00fe455c2b08e770c7e049c08a8a9d08c60a4c84783d3088e068c1a082a11f220b0c19982c9035646b46ce884b181a2fd20d5c9bf11aa455c43f87f109e20c5a0d1c21d22ae15841804197a38e035c31f8197084219b48358cd51805065e1378229153a118c66a908e80ff039c0908229002a09bc02a863f032e30240d38c0703522a74835807f01e619cc5d38dd9105e0fa430a4197824200548e3824b01a2376422841418c7e08a41378133822a09a2073c1210c7e08a400a826f04d204540908015238e069401b8133088e05044df915701ce0c1c88c82968283048400a826f0c7e08a413280551a7204f48e3803702660504223829317be15bc4a58835107a09520a0c0150242471c09988c522ae158401b826f045218fc1328293034a015469c83ed1a7a00d401d804314f6111c4aa894b08de0fc2099c015026603ee09091c7034e18fc1378d391d2a03ea099c121026608a431f8015238e069c0d484f5148504ce09082290c7e00541378d39238e00dc07781a703521f5407d84f50656185422383ed1d6a1d5407ec95710ea0ed207dd1c70352069c6ec8c4681df13dc47940378882005601b81d1002a04842918121002a00dc077813302822e7c8c580fd032e005401b8121026603f407d81418c7e08a4268894f07fe30040d4850082670054090852301fa068c0998015006e03bc5cf918b028104ce0d180fd0265068e09080ef006e00541148e190d5e13cc28d8ee8832f21144df81bf1039050618282f1108a26fc24f4133806e048407d801481df00dc0e88015006e03bc09980fd024228d453a863f034504ce26c85bf1f3103ee31f8a35195616fc12640ef806e092400a4037802a048431f80ef026600dc0d28191180e3024835807b0daa35ac6df8499028203ec8ab82c481f708a45fe85ab01f6328c1064037824204cc07780150c7e00dc36a81c10856300c6f7824f0822209201bc197026603bc73b821d0ac2455c0d5842b038201dc60880368357065c8ab8121026603bc00a825d1bde0f8c1278d6b0515065e09080ef032e1b540cecf390381065e090813301de005431f81970856081a0cbce77024218fc12e84f31bde183c1f183e507ce083c1278f7305c6347a099c0ef002a048431f82291d3a0f6c0ce83f3039903be077823d01de03f42158bc90356048409980150c7e08a40ec892309c600cc0208039210e065c0f3818103861b3c88b41c398a618fc0e184110cd5076607e80ef0266048400a863f045208e413480fb01b601040dac55b0a0506ae090801502661b5462980ef0c7e08a4686826104f216bc515827f195606d40d583cf0426235415e41b584523a742708d46826703bc11e812101de005411481b50266455c4df80fd179210ac2718e9b03c104ce0da801505aa03bc0da80fd002a10d406581d9239214f440e88451ef61bc409941b5824203bc00a8229036a10cc21a82951d3619f42134295a2ae0a2a0dac015024218fc21981aa832f18fc833842504d903be09080ef0daa065c5ef81a5002a314c07e863f04520a5414888c5027a136c13f82bb06920c541f18367108a089442281b51d510d2646a801502421b54629845304f215bc1e78213057b3c3c43d884523990aee090863f045232ac2d78315082a08dc1344295802a04842918197002a0af409041b58e763dea0cbc015024228d407787c10daa314c31f8229032e0efc0da8eb7048a0dc463a83250bed06d61df85af079e02042f7809d064a0de20cbc0fd032e005451a80ef08a610d440e894910e9065e00a8121146a03bc1148f391f5e156c0da8e950a0503be07781a501fa048400a82290576455c14a8435058a3a6c2d38197108d0b1653a894d108a3dea14ac0ef05760a440d280fd0242005411482c51d36126426d8d19052a3a9c09e91b2858b252c8ab846712990aee07781210576005215ec22917fa06d42d542bb8c7e08a411b8a3081df03bc8ab8015146a03f40f3828b908a29d424f425f864e0eea0f3c435002903be00a8121146a37bc11481e71ee6183c0da84d701de376402e840f06320a4c12884a11be5079e07e845109a6005421a8a3503b3255c43a881c836b18fc10680fb02820a5413641298aca17c207ec433002b048407e86d5002a04a421581b5038207462aa89e4836b06d4094c01501b2034c090822903a2365409481bb0035074600a81210c7e03f436a812903820ff460141c38bd20fda094c121045218fc00a80d30472425207ec015047a04a422581c301fa074400a81290242125c6f581d9092e06f42158bc90c7e29148948bdd0a4a146c2968bf70766313a0ecc015024203f4114863f025207440f381d9049b26fc0d141e79792136433e8f76836b112c09081b50029068e46a881d01ee1e1207ec1290896048411481d103462e7c8c58015025203f20ecc4d1180214020d1c12103a20054094842b0c7e08a40d1918b089603f65e48a831786386407e41a383a62f9c0d141d182420054094842b1866070e09080150252112c0dac63f0452125c656825e8347068c13641ab89a6300421141a380f632b2097cba7084504a6090801501b2034c11483fd02523fbc14541298242)) (q (ReplayFast.packedGroup 6 0x222201bc649024228f200ac0150c9204840e0891f0c961e0c01b807f039100563248121038213942b08299039a00543fa41cd8c9204840e0891f0c961e3437b87e5105501fe0bd807f0c1e379c2388a3d143907060e08037039a2b640bd41cd8a8214f43248121006e13944218897077e26ca0e0c03702f62b640e686490242247c3258783038207444268e8a83a31924090891f0c961e3437b8781172200dc1df85c3101107363248121123e192c3c181c1087607344138e8a839b00dc32481210876247c325878d0dee1e045c883bf038213942e188390da6218c50e82a7033a11c40b98658839306ec74541c396ea143c59141c182f600dc1a39167006e05ec3248121123e192c3c186e7039220220dfc43b068e0f7421982df1bae44ac0b484ac83773fac40941b98e6e1e0c373829b12de09ea0d5c47910a5068e2d78fb2830700f40c18814833b1e043c68b910dee19846b282a48307202c0c188370b1600dc0cbc04d1ef5060e21d80370c920014320858b009a1b4c0c182cb10a104f626c9084806f202c2c581970a8a15040bd881b102e00dc09e88131342203a0cbc649032e1904234880910220484312881f051e192a0cbc58b0c921b4c0908cb1113d060e30b88c10bfa39fa0a0c7af0f6104f62aa8d3e8277260c689413385d623e207ac23101e903f60fe875e81f702547f840f382920a7a077c147094d039e324800481bb05b479740d5837230da068c2e51dcd01fe1a38edd0cf634741cb8b84807b2a1401e4055a14617d201ec13b00aa00f406881b500fe0352068c13b00aa00f417080d101ab1924002881e81a3187c320883b0c9901fe32480050c2e1cdc3c18781172201fc3b2870b14f501fe5c48f6b0ddd01768568c7480ab0b9487480d901a61df201ec53d1b8a03da01bc5ad0aaa3eca00ac44704e9001600a8439006e07440908015006e017401e8005052218fc114826f0daa301c134807f04ca09fc35c88c50e020b0c08f8055062a0f4c06880d50a7a1b3c19940d5834a03548d6822481ab069443e83bf06f20dc41998c73066a12242c8887701aa2edc425911881ab2fd47bd40d1918a06941648043063e0c941798d0f0bde084c639859106ea0cd4068804d11f62de462a80dd0ec5034678791ad10f6213c3a8888480ab048400a826f045218fc01b86d5000a301c1348115007a017435c829100fe099402a8bdf056e09e46818d5f079e310410980d116f620d4090801504de18fc114893710f5034613f8f0e80ff123c67e8a8305fe3f1a002c1210c7e005401b805d238e08a413780551bd601fc06b80cb0e020b0c01e86d5022a049c13484631cee070404083d30c1e0f3459380d1000a0de41998d710a7a12242c8840d01aa3dec6ce884b17ea3a7c301878281ab195c3428970800b048400a8037007a18fc114805d0e020b0c8e380cb01ae09bc02a8deb00fe049c08a82690daa07042318081079a39dc3078b2701a22a7409188d5064a343c2f78f450b2219a41ba8335000a013447d8b79235a371c62a40d19136252441a83330a7a3dec1db407f8e02123c67e8d0502463f1a02ec015006e00f402e8447024218fc114826f0daa23141488055045619ac2d7831508820fb202ec12104520054137863f238e065c099403d8242005401b86d5007a301c090863f045209bc13481150ab603ea01ec0370242005436a819d024205048e34037802a10e40c18121045218fc03f81a301a200543528043007609bc02a8037007a06f44ac80e7106a017402687de80bb0484114863f002a09bc02a80d1006e060c03f81a30d4a0a4409e8b9f231606f401e895900ba183c4df80430076035446a8c2501de069407985910a6219ac75e831308e211542108373026205cc07e8e8d0605068e03f80ef1376060c4df81210c7e00540688037007a2354114826f00aa34e409e8265052625640d2805d0c1e0c1c29987930b2219a43ad80f308be013419a88ed1fae23ea0c1c121045201fc0688037063a3862077c1ab024200541378325034618fc03f80d1006e00f429e8959034a0cc419580ef173e1a9428a851b007646243358ebd06f226fc2388421106a04c40b987df01fb22fc3a187830976192c2fe862309da261a077c1a306320484114801504de01540688291027a14f431f807f006e00f44ac81a504ca0a4c0df918b00ba183c7c485910cd2117c19a80ef01e726fc46a80f305da273c3b88c230bc503ce4df88bf0f06192c2fe862309da1dcc4c7405d8c2a34f422e9113093a017404040ef90962edc5fa403d81ae1ae41198dfa806f034411e80d1006e309403f8121002a08a40c18f23088200f401b807f024208a400a80d1184a060c31f826f037616fc22085c9037a015407780f3153a04c486a8cf51a96091407e41bb81a200dc612812100fe005428d823d030709bc31f8ebd0cd6108409884c1030500de01b81ab847a034201bc121045201fc00a826f0c7e34e401b80d1037603bc46283ed137626fc53d881d01ee06aa077c4d101de13ea0ddc07f024208a400a826f1f9618fc1328d39006e0b0429e80d1034623144df83ed088e21140d5c9371029068e2a8807e81a301fc0908015238e092c06881ab034606ec52041a38242005413791c70452068a0dfcc1906ee10f20d5c121002a18fc114807f238e035c068824b1066) (q (ReplayFast.packedGroup 6 0x7c0418d408603282c00f8089162e0e041ad8ec685e7022458b8b190702002c0448b1701060bc638d82ed87520b161b0830d1621068618d8a0a814b047c544409f8ae228a490c8e811d850226041809f014a292c505801f0342022402540a99e622c22044c1a1058a2c740548ac1013e292c0558b0b074a020c07582ed14ce0c4c04442ed8d1e1b2c34586970d12277c0f28f0322da05e40ef8af508da08545848769192e05c458a40eb829e05340a58b19161e2a2420d8a2081132c4c34486b103420b1458e80a91582027c52580ab161601d4044838504662c54176840508362a243ba80eb155602bc77242ed944207361518b0e81131a24381868d012602245878b09039a10145108b1904ce2a2408a8cac839b0bdc6a890ff05562c4458a8369183506860528a0b013e292c00f80a9158202ac58580750212181c08882a714ce32b405b8405083e106c58982331632053c2eb86890d1a1c0c04980891aa20bdc5878b0916220aac0e681a10082006a16ac0411dd90b160528a0b013e292c00f80a91582020c16a8b19058a012c171c1090c0e044420d805314cd0b161898b13071a0b5458c80ab161607c40548ac101061a24162874902922aaa16ac31f162202ac58580a51416027c52580a915820e3c0a78ebb0d1a36aa145ca0b1582267c08486070222299c6568405083e0a2c58942c58d1202ac58581f101522b0404182c501261d24587814b059747ec54442c5871a0e245898b1507823aca160ccad14cd0af658581e515e90aee20d8a88856f3c0c53342a79582282c30381111a2e299a12ac62f0512165c76b418584aa06120e8c63904e210dc22481d083b318e413881d8854b09c4150c5570ca903264f684291ed23374064429f9f06463214dc4790972287a14bc45922210a562cf833a8523176c1d5428b9aa20bf45ab850f1621098689f90f684a708dc01e42078afa03dc802413184c23e1c0988353069a01e403e8206826309842fb828b04a630ac7c382911b3e37ac09842919ac2428c1a7413189ee39247c390a3069e2a8485686a717da08dc09889f10f590a3e5c9804a8517098427e8ea70bdd094e14584fd04a60c7422e428b9f0e183c269901d08b9094e22c8c41031a00dc13082530bde320c75384fb0572010c841823d174e086c860842d01f100de13085f70bde320c1ce8ea709f613f475f803704fe0a2c248867724aa08f411b8a6b155e2b9c3bf8a14806f116401b84c6851709842f78ea704a60e7427d85f709fa0ae41a7893d086a11140218213190609fc2388c412106191c026828190ba198c445427f97da131a130c2611bfa40247fd4051811a0142130c31f1ac1094e12982610c660012129c25305720b1c27d825f8ab20012129c34f203a0e743384217842e37dc2ad84d509a637f419942179bf23e820f6c095075a0ea42c3835f042e2ea2087c10f233104961c28c50819b07b477a40878662021c145832d051e2dda043c281010e0c9c1d2828b019a042468083f9024a084c00286510f022e4412985f30b222e544578177145e2392129c281000a021c12981091a020e94193837884a722ac45785df0a6d0496084825f115903361d282130bc201342fb88fe810f0424680832d064e0cc418d808717b6309459f8a4f16762d0459e8b0d0a1a14748508704810f0c6c1988109064e021c196828b1a0203345838b05148e2bec5818b01024a0d8413f8a651e06094c34c8af7189a143428e40cd864e021c196828b05020cc418d80cd16ee2dbc5b98b3f009a13a40928a6d02162a541298b210a1a23b449a88f4819b0c6c1988109064e021c196828b1a020254066828b051f013414740cd82e62dc45ba8b4114ae0fe401782ad024a29bc51d8f0304a6168c34a8b23019a3992147c28110390a2e04382812091021e0848d0114a6021c196832716962d140158361051e29a478186990d3a313437f872506620c6c5a78b47055a0a2a147c32d169634045298327168a0d8401983310636015c5a78b4700ee028c1bf82ad166217842d2871f189a1bfc17c8f270a0a458c6038afe85171474167853f0b490a0622291d084ff29940858a8684f7041408180751ac509e620f810282d718cc289816b1ebd09d61dc820684df11e423583d5143e197c3d287a90e521d1c8148e0e83670d845da851c82d705ac1e2408981121ada06ace7701aa06ca134c37d06b21e5a133c6b10e0610241c591d91e090976012804b23320234563425582c2058c7af424fa26e1f8a126c6190c3622da125c0751b3509263a291250e6909161cb85d48393182c0e4423396260e2c58c4231843223aa107ca3915da2bcc2ef8adc83cf407c107413182623d9427d41b1845218e40e881b10452079a098c331026106ae23a81aa84571f2430a42259856428c257420f93a241dc4e684cf174508368ab8561184608742e686b31685081e12b85ee83a308a40e881e7847e0a4484a8c09180e099c0f0c07b020107662af8654836306c406983fd180642520e8c42b036306c48478d2d212906c61338265036232b20e6c4151a91072630786130f3d037685480dd03830f7460f41b998b62742090c0db1bdd01fe2e08576806f029c7b44015838235343248121103e05ec00a84d90372187c0e080370d0220aa00ac649024200540e0891f0c961e3437b889f0502) (ReplayFast.packedGroup 6 0x141434486930d1a1be4392809f0bb2177c58e8d350ba22c3c2b1814d249e275458485711629027e0448b170e06274c202809b15820274585837f0106447c1d68b15096206dc5558149012601ac35b8b0f163a027c58440fb95820b8c50540e581320b240448332817b01b40448b17061a105c5888319163602f45258099013a282c5858dab0bc21a441108757162a44f428285470a92013400a40bd80f201b418c8b1b061a2c4420b8089162e020c1b080bd1616029c0518ac1141604640798b1d01ca44f41618b150cca447c2ec8bae81e70e0c14840e59622022458b836100b22c6c036808300ea364429480fb162a0dcc1be83a9096203e427f8ed90b7e19a4226845701ee099455589332286241407980e515110466560871f0e3a1a3434b8305056d03ee1bc8c40817b01b41868b1101122c5c1b0805900f20c6458d84170426178418d8a0b015a04642608bbf04420e0c58a8b1d227a11546c8406d81122c5c03c807500ee2c641c0806d096a2b040508dbb014e282c5258b0b017a2c4c07d83190233022458b80831636264c2f08e2c81f701b405e8b1300ea01dc03c8089162e2c6425a8ac11b760b1452540bd80ea01dc03c8089162e2c6425a8ac11b76292c05380bd162a03ec1d38187162e0d845888b0b03ca077c57a8b0900863cc427c85f3103503ee05e8b1500ea01dc03c8089162e12d45608dbb1496029c585838103ca077c57a8b090ed2076c58e856303e2177c3d08f5908fa34cc39140bd81122c5c25a8ac1014e2c2c03a807700f236ec52580a114160e0415a8089162e0d6c03b81e503be2bd458481db0ac60cec187871280db2c640368b13017a292c07d8ac1014204641808b1482330284505801f0232022458b83811d8e061e0538b0b01122c5c14581df161103ee0448b170702020c0a7818701f6002c628871b02420ea4505836101462c4458585e106522c6a0c3c11901122c5c1c081871416028c58581eb161206cc38f871d189a1c4414a8b15056a0d6c87f841306721024555844d182a2a2214ac0770ae207940ed8af485170d5c1b08c1b05722c420d9c089162e020c1d483ad244a0d5c1ad85d916360bc458a4187829e04642c88089162e0e04041807913be048438f873d07520d5c1ad836306ca0d8458a8b1105723afc60d844d03ea121424186290f4d0486023817301122c5c03a8c4d0d1a267c084860702220a9c53380b7195a1014322841513a6323458882ab008210043c381208233022458b838101062c741658b0b014e028c5608a0b02322c5415a835b0752303c38f871d05da1c4414a4119963a0b2c58580a31416029c5608089162e01d414581b30f2a1c7c38d868d05da061c4cf85a1023204243038111080a0b020d9c2cb1616029c560814f0146282c0448b170702020c03c85990b3606cc58882ed0e3e1cf41d4848506ae113475f42ed80ea31343468c3f1862267c2028a8902120444160428b9582053c58e8089162e0e04041807501f6002c62885db0d12313458d832505150b2e0448b170702020c0f880970e361d240708cc902b22c3c1658aaa817b01b45898b19017a2c5404d8ac1013a2c2c04c8a0b01122c5c58c838101060bb45888e9306ae0ea4607871d03de1c4458789b71b922aaa176c381004a0d6476341c7941648d457a40bd81362b040a7809d1616022458b8381010602f434486930d1a1c0c39286b7038e0ea404b8b0905560d5c60d8b1c817b026c560814f013a2c2c0448b170702020c05e83a9075a489404b83570bb22c6c58e82f116121adc1768c4d038d0bc660d8f3b0a2e3ad2176c2ad064a2c420e3c089162e02745858097163a0e0404183a906ae3a9c1d685d901362b040a78099141601e403a82f70ede1014204850515123cec68e8b090cb645cc39f8485089a425c1a68615002e18fc08340bd81362b040448b170e36002c04e8b0b03e207ac58e8b090ae23d3404c8a0b011202f458b406d81122c5c58c838105e20c0c58a82bf00da292c04c809d14162c2c0f881eb05e62c74584871f18361a3405ec36d038d01b658c82f106062c540448b17070201b434c869d0d1a1c941798b0b014e028c5608a0b133e0c140888a6680db2c641788303162a0afc0368a0b014602845858ac103e207ac58e8b09183615c41ab8bd703ca3c0c57a8a67017a064c4c4406d86062c540368089162e0e0404183111616029c56082ed14ce04444a3431185e61c7c187c68d13250bb60448b170702020c18286930e4a0bb2182c04700ea0c3c4cf430381122c5c1c0807506061c7c38e868d0e221a5c1828b0b013a029c0518a4b1582282c1ad8f03133e299c187c1090c0e107c656430581122c5c0f781eb161e0c14525830f1622264c1888a0a861f3ca4226844f121a2aaa182cb0901122c5c04c8a0b246a3d4c57a41c7838e2c42181c089162e020c1d4835b06b2292c588809d060a2c2a178c089162e2c641c082f11496026404e809b14162c2c181922505e62c6c58a830f04d22c42181cac101120c0c58b42f381122c5c04183a906ae0bca181c00b0e350bce5d68089162e020c1d68097244a176458e8b1b0a323a9c89e89091a390bc60448b1716320e0404182f3151205643a482f085e7022458b8b190702020c1798ac10142282c1818cc901c22aac8fd8b0e860b48941878b1a8607))))) (q (q (q (ReplayFast.packedGroup 6 0xcb4505802b1581029e3f382e70fd100ae046802500520c4c0258b130d161bf4652402980522b04084802b19da2c5a015c02915820424003817d0056042468080291582057c544802b141604346328a66814707d47e8402b80562c44186802b16220c9452580291582029c0ae8aab02c62c6458980fb01462a2420480c5162a00ac5888a0b021a299c2008161161e022c0848b1b017a2c3c555842b085e09dc58440fb80562c4408480070a2103161ad89ea817b2c7462585db01f9029e01480a7158102ee102839d19b9029e084800702f9028e0148ac10212001c67b4089811631dc02d402b805604240148d81158100ae0158a0b1616292c187803586c21c4c38f81e51eb2077c57a8b1d1612064c3b4820b03aa2c542b192748057292c044800f006a2bd41988b1b09d200ac050c1e5161500ae015809b86362c4a015c361005600a456082f5055a31141678c4b0df6433c3818b1913a61024202809985fe2a22044c109011101de1c18381163a433c58c40298212001c0148a0b00ee2a240858c9f14cd0226003805680ef00a4505810900db001c6b183271622321c58c832d06362c5c1198095096a026c023cd01149500a60888a67005201ec003823d1822086c15e8a4a80530444533810902e6011c3038029054e01b45258039016e040421980da80db02dc08080ff00b2105432280b70866036c01f914703c500a611480291496011c0b980fb0222299c30380b70212449c13c840504662c4c05d8b11055a0bdc3868693132500a6308860d008e05cc0888a670c0e042401c8229224e10cc1ff400780ea001c051802914960264050802914960264505809d161601b458c80a31582022458b8083014e01dc58440a7829e0e0435b868d00a101de0038077033d02860848229054d00a60368b1901462b040a78089162e12d41c0808301420ea438e871b0e421a5c365817900b60424014801f00162bd45058bdb042a2c2a050c089162e0d8458880a101122c5c03c835706b63afc58a40a3800e01e403a80771b76029c52581871615028603680070c261174125800681370d848238d4280db001c0448b17010601b404d8ac1020e028458880a31416065412e86890d161a3c35e86970d9603145558d4302f2292c258809d09fe2c2c22682a302722c3c05a80bc818b028458880890136028c0ca8a0b04ba1a2437c8007162e01d406281451dca0462072c44d1e51028e0508b1101122c5c04c8a4b06c2028c585800700da026c56081071a861a5434e86bd0e4a3d6458e80e504b228b43a08a8919162aaa072c0a31616026c0e68ac0814302840724107829a052c58780bd84b22a22056c51f15550286003804701362b041868b13015a027458581071512052c0448b1706fe020c0ca80bd0d1a1adc584806d0c260284587806b163a28a451687ba817b011c0038089162e020c02581c7004202f2050c04701362b041868b13015a02745858089162e0dfc0ca80930d120282083c00700da01d40608229020d065604d806d000e18443068075021227a4303418783ca077c57a8b09032a074a04dc07500ee01e46dd8a4b1c9a026c5854119889a08d204dc0070c1a184c03b811880db022458b840501362c440c3806d14164664344870313a6076a11acf291629061e0c3806d80da076e20b8b1280db026c5888099149600ac0448b1706c210144e987050d2e01b20c3c41b021233a4303409b81122c5c04d837f061a2c4a08cc1df229a2c22050c0511415026e202800701122c5c04d841708362c4c54481870142282c6638bd1023102860c38b13000e020c03b80a301422c2c560814b23b607ac584819f833e074a0c3c3270212001c505810d14ce02ee05d82d482331dd45168aaa817b08d4533409b961e01e403b80bd1582393458581ef0136292c0508a0b003e020c20d8a8902ae329a05ec0bd01cb0c9c50540bd8112027c58b409b81122c5c04c809b14162b0404fc41702322c4a04bc37d162901b604c80e51495001e0448b17010602f4589809f1496001c0518b0b00da2c441b0802b06622c6c2f085a50e3a1a5c072406d864e001e04f8a4b017a2c4c0368a0b015a001c5608083012e33ac4cf4121880a274a04bc01f18f5001e04f8a0b14960c3c1ab806d013e292c0448b1706b62c541b08b1105720a5c555912f18820d8c03c8077017a2c4c0568ac11c9a2c2c1bf84710e3e001c1d380971cce39e41928ed911921c1c47f40978832106c30a8a890ada054475d8b1c800f0d5c04f8a4b01122c5c036835b162a310405e8b1306fe020c03b9225075a025c58d85d9163a3a9c1458e810c2a199400340ad9496282c00f8089162e0dfc04181730242046405680fb0d321b2438f8213133e1a246b48b11030e0ea43bc835706b606ce555914b1629061e0448b1706fe020c4ef84b1096e13fc072835b06ca2c5422c8aab02921d241418ba881cb020c02d409f80da026404e809b14162c2c07d8d2701122c5c03680bd16260264505809b1582046407d809f16220274585837f010601e434486930e1e1c9407283ad09620c9458d82a3161e04d432d8669163a312c2d44119880a106c2958a8881cb01b405e8099013603ec04f8b11013a2c2c0448b170bc20c9458d409f81362b0404e8b0b0132282c0448b1716260dfc041807900ee00940728b290096) (ReplayFast.packedGroup 6 0x17ac0538b0b18860a8c00d40b9805212c425f8179029e2c6205bc08d0016299c0108029009501ae0058a6700520cb45058021011a3424589832d141602340058a6700422aac0a483a5066a00a40bc831f0096147c58886890d1a3e4c38186b100d61dd46a88a8902da08ca05ac00b14ce0d5c1b58f03149501ae0038c43072201ac5858ccb040616ca035c0071886029c58e806b06262c4a035c149071a01aa053c2050422073458540a58812029204bc02902da058c54485211581014e02687cc806b466464d8268803f0e7c89e91ff08b20c644dd84ae8037059c587400b800e002c04b8a0b00a6292c00f8085003612c4014831306320c340258b1716362c44349868d014e1c9401a80f3075e02865858b1d0bb236da00dcb13000e002c04b8a0b00521114223800500362c5c262831f097e0f241958ac1162208cc58d808d165214140738c4b1ac2173200dc00b000e025c50584b106fe024400d8b11064a2c6c065871f075a48942ec85db161636dc58e401b801612c4014801a812f049c64f40718646282a030c35706da025c1d44051810a00a44cf80510d1e2c643658c6e807f2c240ef8b0a8057267c0428c7a801700ac0058007007e0dac030403f801600fc02dc32d141500fe005803f149600ac1c88007047a2bd403885ed014100fe005802b0722016c588823d1636292c0038af509d200fc1df807183ca078c585821f199500fe1e881830bb246fa015c05b1622002c0158007162a01c405b86b514160cac08a8b1b01b600e401f80b5149501c6005832b151201c458a40b595ea13a45be407180b62c440058029065a0c4c5058b13070a2ecc00583131626101420480711631027e5898029011a052c6488b290d12312c3a48a2105062c3a038c00b072a0c4c589838500b62c441968a0b004a2c6c1578007009e1a2438186f9228a14146258a21161e01c45608093161636842f5856303360f42038c12319e1013e5058029009d016e18f800a80a7001c6084051812a00a400f899f0d161a3c34b86cb00b638cc3bc83570365010604a80291a761c7a00dd1990d261c9400d400b962e00a402984390246049c08a8ac114162a240208b13061a0c645888b1b23321a2437c8051163200340058aaa80a300a48cc86930e4a12d41c0801b814e1e5a006c39f036e05a458a80e5094d002e01491990d161bf434486b1004a2c4c0a58095000e277c05a8775192a18c4028800b0e922c641c1837d163a2c545e28d93057e2c3c1218071001a062400d803f15ea029c793407185620acc68340518052466434486b1192a1a4c392800713be07a40388287161e07b425a8b19073e3562020c05302462b0408a8a890296049c5058b17012a10e4015830713be0dfc2958409080e2c6404f8041064a02e455580cb0d321b0462880fb16160144525801f00b60d948a78e33174903ee003806b03de2c745e28b0e80a3014c0938a0b02462b0408a8a8902962c5c04a84390a56102458c809f00820c9405c8aab016a2c6c164840708161124015802913be014434487030d6232546398af5004603ec58a836d0572452422a818d1d5d03ee18382b5228a387c28382270eee19e489088bc8197282c0148d3a81732c6c5058029036e05a458a8d3b000e1c7c09281e901020e8c58e80f303e20d5c1ad8b0b0446292a04fc053162e049c5058029000e2c446b480fe80a72c5c003818101f6041c5888ac1012a00a48cc86930e4a029c0298b19096a33ea029c09f0172014a053c00706ae029a05cc029013e093c0a58b110052466434586fd0d121af435880250056032c00389df0f621edc6b48a4b0072018406d80b906ae02bc55580e9027218c407e8726820f0c34589832714160c940208ac10056036c05c80af016e2aac53c8a890a561014204844b16323b64252844d0d86282c01480070d1e267c07fcc11149503f637c82af13aa3ca416782cd0cea13341eb83f5044e3a22062c2b5024a45144eb833b03d216642268563163a12ac8ad405380a62a2205ec7d70fba15043ec402b80562c5c1f7800708020ff45888441086602f41ab80c501f7327c50540e781ae1ff43ff40d78a823302062c029012200948cc868b0d261bf43928ca5059a0b4c58982ab055e0c6458a8b1b227a03cc2748b1d15ea364c2948786817b1004588802b162e0fbc01480c516260ab406b80e71416009405e919881cf11040038c9e81af10045888007014d031621f844108022c441f78029000e0c6c18c8a0b1636024401291990d161a4c37e8725014e00a43ee82d301e603dc2a08545163a1f642d687da817b298434540a786c20184525402b88022c440538b15055e00ac1f78029065a0ff42208433065610fc5058b1b05a22bd405e80d71ac2031206bcb15005203dc3ee835d1c06292a062cb1b19b626ec8ab40bd818a02f46eb40a788022c4401583ef0052001c1c883d1065a1104219832b062610fc505821716362c4c15682d115ea035c5d58dfd1e1a029c07d85af1896039c47a40fb807e0ff406e8a8908122c6409a82630c8e34f206bc32d00521004015800707220cac58d83d1042e10fc2198441066a035c07b82090fee1f74401846d000a201c3f4843f074a11e414d8c1d0b223d8447a40d786960014062c029094a1f8458c40bd88c242c2015c35707de100406b81811622)) (q (ReplayFast.packedGroup 6 0xc58a8b1706b202545898b1b001e2aac0b4801b0b4a1c7c38e8c4d0e2214747948c4b089a40b200dc0070bc2176c5858bc71639003e58b80950016299c014800f016600b4610400f80062c541ac80070b4a305c07980a0801b000c58a800b14ce00a41868417162200b41578313162e02541be835906360c645058b1b006a46646d284b10d121a4c27486f90e4a2bd419d800d182e158c5558b0b12ca02cc0a48c351c3e073c5844003803e292c0048313003e292c0078ac10016299c0048003162200b4014801b06ae0cb40158a0a803f018c1b58b17001e2b0400f8b19096a0e040238b13012a0d5c1d4831b0082282a00fc0471626003c560806306d62c5c04a800b14ce105c00f831b063244f45558a0b0a3e11345eb806b096226ec252401f882e05a400f4047801e2b04031836b162e002c5338003162200a402c8aab01660524036804700a6001c0f4808102de2c3c0fe81f5163a15c440081d480db0dfc04a802d00e5016603f804780c60dac58b800f15820254014804680a7018c1b58b17001e2b0404a80290736011e58c8047029e12d40bc404f97a638e2023c003162200a4364868d2332282c04d86c50052000c58886c90d1a46645058c4d1632003c56089d3014a099c00ec06d1511003e0058a6700062c440168007003a292c007839106d6131418983d116260cb41958b1b008e01ec0298b1d009e479a029c36b0722095c7d5834e809f282c01491a0808f003c1c883131626000c588800b14ce00a400381d7220e337458c823315562a2420480b3012e3c12007c003162200a40038b17009e011c505809123321a2402c800f16260e6489e83191636014c544806f0102075c7b4814702c22c645558e75161e0e041468cc880df001c0148b17009e011c0078b13073244f418c8b1b00a62a2428280031622282c8cc86910eae1a34048806f0882111c1838077161617842a48547009a139c3d1407780f6001c03b820319962c3c93d8b0880df01ec58b8a0b0122001c0378b0f02ae021403b8ccb249e2c22042cb1b162e00a458585e121861f2a037cb1b162e00a41088e53163a17cc2ed87ca80a70bfc08d815f020a014c07a8445030a4242007c02900062c440238a0b23321a4c39286890e061a34048804f003a292c003851d00de2a2417f811b0112057c082800f155602140aa815316322c3c1cd81d70526399a042c37f000e31440f48081073a2c742cc81f10b4a2c2c1ab822280df0dfc02780590052000c58880471416466434486b10d1a02440038f05163213040db81d7155607a40a88c5080b3002c53380af01620262027c003162200a402786892332282c023c12b008d013e202800316221c0c35889d31626105c05b8b18808f011c00ec01d065a002200ec04f00b2000c5888029141602140378417163202dc5e8801c80df282c20280031622002c533802916260a3c34487030d623544037823321360aea027c00b0006299c0278009065a282c588802d005200ac1ab80a6809f000c588800b14ce00a40448a89016204fc58c804f06262c4c11980a8809f0224544813f163205640058a670162000c588802d0052001c58b808b015a0e0458983991ed20c6c0f48c13009d02b61bf80a99e0a102404bc6bb0e1a3542001c00314960c7c0044089817e0bfa031c00700c501fe22c8ade80d70e7c15f8355175a0d5c0038d7500d6025c0b4816302de1b1c3668aab15822c3c34b8725016a09dc58b8b091f0a0ea41c18b1c80d7136404084af00fe389c86e40518016299c0af8165015a2b0201fccd10095009e1858b1280132c5c0048027161600fc58d85e1103500fe0138b0b007e02e402184f903be02a2013c06b141600fc05c80430016299c04480b3155602c454480af00122c5c04580270052001c015899f06ae0d6c3468b150572427414b819316322c241c08051158202ec4818b1d161e056c6ad40b98012016400382bd20ba078a044c06b14162c5c045800b14ce009c02c80290d560a3a035c327007f2c5c5888d430d321ab462680291ad2282c0058a67004e033c0058a67016202cc5448aab023e3b34854812116250026004809b0bb22c5c0058a67004e0dfc01f8b1106c2022201fc3270013176458b808b0016299c0138029141635a4588899f00561a24349835706b61af43928b1500120c34589837f075a12c40358b19036e4524555844d21fa00fc560406b80521e541338ac115120bfc05f806a816f002c5338029080a107c8d28a888007001c0014009857210140148007061a0c9c18f83251626282c58b8b1b0122267c1bf80cb0d121c7c38182f705fa002462580b7073a2a2420d8b1900a22b0405c8cdc80a312d402840b981be07a40708b0e816f00a46638bd106fe002c53380070a561dd48cd8f0515822aac5878b1903ae0a5c5e2820306ae2c746698b0a807f002c53380b30d121af401f8138814f002c5338aab141600840598029000e2c446b48b1707220c4c26283d116260cac156899f16361a2438186bd0cea385c0c4803f163a04e475385eb089a072c1a891cb03a62c2201fc00702aa054c58c8b0f073613bc729803e80d70d84588808b0016299c55580b3004e00a4003806b18fe282a035c1170a21006e02d806b1626023405b86890d1e1c0c3658391000e0c7c58880b907a20cac58d91e7163a) (ReplayFast.packedGroup 6 0x60427287ad23aa27cc000854b237e1d4c4ff89fd140e30bc0f9818f009101a600280670ab2140c18f85f680cf08dc0314065800a1c644094063993a0012030c58f2229016e13881b080b3140c27d8609046e1952029c563040d014626e8d3680631884018404f9dfa04ca025c6e30c0a3d5a011c02319260332023c64b0f061e2436e868316fe06b4511404385ae301201ac2eb17162282015c5530b5a27248eb85f08017002c7f3401f888210fc3e68441003e013401380150f8d007e21f8005003e10cc22086510f022e443d9852f0f7d00a626990ee804f0b942ff401f887611043e2400f801e111440e400f8ab6007c0158029001e13ec08984d50c1e3f9c7d8845b091a0f24644400f803e00f427c843b005603dc3248035000a08f411b8027001e2b9c2238175142a04440a086d30f7d009e015801f004e256a020c237039100fe85384fc805300a401a83c9098d00a62228005086a0894032401f803e097c01a83c3003e433486c8fc700560bba00fc44512ce00d47e38471078600ac00f837512160cfc15c9219073613dc27c8043005228bc6448213210a05ec140401f878600ac639801f0bed00de2c186d2806b156c26285f719062fb2018c6270c5a266a016c4d50a0100ae269869b00ca156c01584d3215a00dc1e481a3204e09fa015c4d30af637a42f48e491b8900a624584c6804f0a1430f80f70c96156c0ce402198962fa200fc3c309f215341bc803b110500760ea900b1ec5006e16485fe801f08dc27c8a6a801b284450b400b861a153a004d07904d9001e8b18b4e8007002c533800f1416008400680091582000c58a8029000e0c4c18c830d162e2c6c5888091233200d41ac82af1b4a1a2434984e90df21c9457a89d51e52305c0798563089a2c2c58e896517b20e8406f8b19161e11dc051400f86360036007800d162600245608003162a002c5338029003a2c5c00d8bbb14160084048803e8037007458b800f1626000c58a84b1003619fc525808b06b6467200dc01d162e000c58a8b13070a006c505401d80122b042628009158200340af8007023605fa00dc0091582000c58a800b14ce00a40108091006a012c58886930e4a0ea41ab835b0f1e292a007c40500122b04006800b000e0bfc08d80c301820322006cb1300122b040038a89001e00342048ddb163100360018b1516262a2400690ff0016299c0588003162a0ad41c28029000e1c14384871117a20cec0768f050eea466c1208b1915562c3c5e28e131d21003e5448b1300062c540058a670052282c010800f003643fa007c01d141600345448b13080a102458c8009158213040b1800b14ce00840018b1516260ad41c28029001e2c5c048804b0d121a4c38186f90e4a45144eb833b003e0eaa007cb1300122b040018b1500522f04007844d06de275c52587130d1a267a00ec00b14ce282c010800d151202c40018b1516260e140048ac100522c44054801d163210142608027162e2f0422689d71aaa1c4a013c0091582058c0018b15070a00a48cc80910d121a4c59486f90e4a2754794911f003f164c226902d1639003e0048ac10982058c5898003162a001c1ca8bc121620f44195844d1636275c3898dd3189a312c8a2400d8016299c54480b100062c54589838500122b04014800706ae003458b800f16220d745258031141602a458c8163072a130c1e8801d080a42c464e8e0306562bd40da8b1b19b613a407b88ec803b00b46a8801b8e121c345e8869300ce426a007c00d063e2c5a006c35700062c540048ac106b60d64525878f16210026006801b162e12d40018b150052003c5898009162200d40d0400f801e0024588400f80062c5415a800d00362c5c25a8095070e00a41ac80350752282c38f801d189a3232004c01b0012292c0068b17096a0254003832701961c7c007401b801a053c0018b150016299c014801b162200b400f832d0626282c589808d00961a34092401f803e016a00ec00d0812029400e401f80d2002c533801b162200b40018b15001a0e1c014804b0d120c4c5898b2904ce2a24195801f004e2c6c58580f11895009e0018b1502ca4434028401f800e07bc0f88b0f19fe2c7200dc01b1556007c0b2807100062c540068387029e002c5338029000e0084046804b0d121a3c38186f902e21b2c0f4817901020e5c1c98b1d16260ad487f914508e6167c19e401f801a002c533802915120cb45058021011a012c3448267004d006e0068003162a002c533844f0a3e01c2007c0611b71003658c800d1626000c58a800b14ce006c00f800f080a106c87f804f1511007e0058a6700362c440168003162a003458982b5070a00a425884bf088a111c58b809506b200d41d48a0b0e3e0cc462686ff16361474167850509ca035c8b480bc8037000c58a800d16260ad41c2800b14ce00a4003831f064e0c9458b8a0b16360254010804b01961a2438186b105f2312c5e28b0f029a024c9278b091e9605a40b68aab151202cc34380e8801f000c58a800d16260e1401480071622003c1ca832d0656282c58d808d16523244625868901d61d240f4808102da027c544400f9622000c58a800d16260ad41c28029162e02541ac800f0662282c8cc8b290d121a4c34685050e061be43928f290676169422685d90b26129458e8665074603bc062400f9622))) (q (q (ReplayFast.packedGroup 6 0x1621f8005103a005400480010866001416f8f8310ae191c0d381a9006a2e2c52d811d058e2ef2004c0971051001616f8441000a0ef41df821d001200446fd83dd087e0cac000822901b2034c0df8321030201948ab820d15ba01a411840118012110421980110132016a008c005077a000421984a5088206040048065002201245724011847208dc0048441000a0ef403283bf000210cc2528181043a0ec416f8403065a0c4c195860f0026323c1b58011184e01dc8ab809f0419004e201860f05b209040228f9714b601448ab80d5157e282456e80231591002600282df0012096c16f832b0a050026002844108660cac02740058026002416f800517c210ec21f83dd1bf61104000822910ae0364069821d0302019419085cd0ac2083c40d40138012001400f82df087610fc1ee8dfb088210cc7ea8001045208ec06980dd0642004c4628f310ac2455c00b8d0117b6295200bc333135a2f54184401385b62e9a004c0051a460b7c21d8dfb086600046308deb03810016004801719ca004c1aa800500a9005e0098009002e42e43aa835500f230f416f8f73124e3bfa00bc013005e10fc00280090876110416f8433002e2f5c1aa833300fa32d429e8561003e01bc0008bd500ca268c6a389291846298c03f401785be0dc2009c01305b210c40028d710be9004e16c843118ca007c017843f001210ec22082df0866004c016823b000200642528c6100c601bc509401387be004c00b802f087e002416f837117ae0ccc1978560805f11046808430800b10fc0028009005e00c46918555000241c46084031805e0024218800121963042017c00905be00ba002c00905be0014017c4030c16183c309813a800b002416f8433000a0ccc1fe8bd719ca022401c8d9300020cbc2e64005888200cc68080571a4600148654009887e002416f8371086200c42018039005e034c605402f85be100c632843b088215b402e823d1ee6019411c802e80630ff4220843105be10cc018803b14b6064402040318862183c02e83e11ee6050c22084311a02002421d818100ca000421984a505be0dc41a280a3047e007c1ab805f063217dc0dd881b0b12065c17d803080bf1294408805f00ea24a45518acb04a209dc5694075894a07740248ace80bf2ac455c8abb157a27ec55b8a9f156607ac1568091185900be5668ab503ba2b42004c02f05be100c1f0837108620d140518441086600240e981e10115002630580110332017c03a8008805f0b7c1b885730ae210c41a280a308823404408824108660fbc1ab803918ca029421f843b027a18540508e770c7e017c6308d71010601bc0478d4701a606240c9812f20f2019453b80a7005e281c5628ad700462ae2053cab7140a2b540118ac2805f0ab40178be3194a04dc37f8aa9154e32f4552402f804a00bc4fd40a5886200e416f8371068a028c22084330c162e2c0cc803900be3184004c06f00020022051c613198a41ba050c2df08660c4c437406f995a01bc080409f80c62bc204ec0471035026e0438ae0813318e415240378ac603dc01b40978482005440a409580fa01e413a4093850a337a045cbe7173e3c1a044c2df06e5002e0ec800a80b3000451e400b8ab2016418f800b011230ac2ac8fbb000241646ae8dc52112156417081308093012443081ab10bd02262ac85f7063e156402c40858442283a040c5090385019e26882610a6500b616e802c807f094c01f4043809a194201fc4d10aa213ec2a8830d1e6e3e0c16b803f05d241bc32184d100a2290c57e8a85187608ac7f681bd063e010c00090a5053a1afc86440439ea6351201fc55109a213f42a8803f063e3bda01fc4d10aa202047f68c25007e2d7c028806700860cca01fc0810aa200fc6e240678aa2020479b40438aa2309450a804316c60e7414f40438aa214148a2870917a208bc2a884d10c86386474a8241015e030c063906515222abc5358151021a03a201fc55109a201447c186431ac200fc021822f1d2a290c1158f5300cd02062a884d1061a13ea03fc219120101de3218fed0ba614c2032c06500d22252039c001053101c644b88f7118e237407186e308f21814634406d80da2ce42f08b6680db176c2ee8b3480330b9403680d901a600646ec83df00e501b6172899d21d100c603281811846087456d401988760004018801908660bea00cc23d08760004219803108e2116c038834b03720cdc1a1895d00da0cd4069844101a223d435984cf0ace1d6c00080190f2501c617280d301b22e9c3be403180020cdc11e818b10ae0344803806d0d66000421988f5006201c40f34073974e1402038c01f02120b9400c80d300df0f84201401980de0064009843b0fa601940c08c23043a2762037c2e5174e04bc39780d10b9a308c10e86b313c501b65f2843b1fc101a6034806b8002207a034c58d0966204a033c57714a215ea032cd310f790126202886108f20122031c1bb01ee018c0d586d30b0616da031c0f713ea265a024c47310d500060028445000a1124000881b0f5a001421f8307102600040bb821d0b12060438c821913b1007621b805a800300142af8063000a09cc8b78445087e0c1c000887723aa09340324001800a018c139855900ce140c19382711f4e092431b84d7001e37fc2ec8649003a01a461591911ba602740b5830d0472) (ReplayFast.packedGroup 5 0x14003801d0007001421b80050036001c0018027000201c422487ac800f00b40024003800a10dc0098505038a001c00c80730006009c5a890f30a1600c400b4007800a112400680130a0a0714013800100e6001c2ea807d07460e840828a8f1699001e0028505000d00360098505038a003403980050a0a009c00f80078bb2157c003913d061a0c4c18d8b49168a02145a5401f8a0a009c00085d50b9a09141bd839d0742158c5a58b49168e001c15a832505ee2d14382871113a900360068019800a009c22491230032449c00f87ac801b00140098505038a000c013801b000200bc07c844900662d445499101035e2d9c0108b610abe0cc4192800d0a560092019c0050892000c013801b000207ec285850f006200848798a8d0abe0cc4192832b026a00345a98b5b07360094046810f16b2052c6de4031804e006c00081af06322d3a017c0130a0a07140188017800a141489e8003004e1124186831906260c6c00b802f16a2142c5a7402f800600cc2858ae716ca363c2f9802f166d00ce5b68ae91b1e17cc036881a802f05cc00b850b04d61eb200bc173003600045b48b5516c628544d68b65002e1db2018c005002614140e28003003600845ae855f1186112419883250656003401284b516b6143c5b34025804e43cc0128b6115c62d6c6c78b33005f177c40d40258a1e2d5c5b38025055a0f1a009c073002500b631a82a08027006c014807b0ed6004c3d640298892001200bc0170fd61fe200bc47f002d004e013809b0025009e0028059004e155c88e4027800a0164013801d803a110c0e8401d800a0074013c0050047157488e401f803e09ec5d887ec803f29cc69281f88037111400240198206449c116823e802f11d43f1401580f62fea009cae1141e1aa40888d1714d100460bb8092801f11e4144804a800b20740098011001e12c40008005004e20dc00a88af0b1e3dea00ac005001e12c441b80270da60aa4014883a8023004440a8001001e12c4183880d103e00dc00a88190b12163c269881b0d36202a00acf7b003633ca007c0010022003c46d88e5007a06a40d381a5002e013400c881b002a237c2c19115060e0cdc30e40198c3e004446d8219008e014c46f4017801e0004472817b002a005c40d40158022236c26980290d360c1c03088a6801f004c00780151036000440f8017800237743c686f7147a07da00ac01300861e3437b800f103600f40d28001002a00fc00087e511ed0056021878117223dac31080430f121a0c026809d193223f2009c815002301a421d8001002a010c3c1881f1d1600441de86408023013414287671b9e2872004cd67048d)) (q (ReplayFast.packedGroup 4 0x9c03389690c36258200ac00d1121002600b881b0b1201ac0098009002a32844114015802e0052004c01704320a2400485fb1c76005600d8306802316440128591002a0074010802b0052004400b83068023005430c87ad11ba1634008402b80521fec01289af001e00344634025804a3eca010c591004217bc09483130059007600a865b0b22007401589130042006c4878029002e1f3c20e830702ee2fc425e402b8c32007400a865b0b2200a4017801b0056005c18387ad147a226444981770afe337a017c02500521f442f885ef04260e9463c86f50e8e005c00d890704fa244200ec81b002a16442ca801c804705dc487401d9132225c0138023152d00562cb801d002600bc2c8800d0b3a00c401985ef0be23ecc05580148067141444c800d227a02542ba84df061100562c885f10cb604a46a78201002a020432e8b2480630a24120859d005e003401288190a0a16448c781290be207fc1018579227a0202017c59710350076012881a80070074001400b800604b400d8180800f207c4478007049a3eb2002c00b000900ae0158004805b3fd400240278c6a0012012c55f0009008e2ab80048043154c002401f8aba001200ec6530009006601487ac802f10fc0024013800a09c4001400d886e0012003c58d116d000e00280030046) (q (ReplayFast.packedGroup 2 0x28f45698111010e2832004c017116a223c00788b0800f206c00d8001103e005c18380130012001c30d80150b0a08647ff896902ee224a00ac61b0462005c183858912d2008c7ff4007802e00041838013001222d40bb80068013005c0068013103601ac2c482190012005431582552006006c4638591060e) (ReplayFast.packedGroup 1 0xd0052006c0018007000a000400987ad103e0024008881302ee09bc3d58890800b001400f800780320004003881b0016004c10e82190532)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31298 : (runProg 6 (evenMask 217) (s31298,get4 s31298 0) p31298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h64 h84 h90 h94 h100 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u67 := (R (R (R (R Z4050 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u69 := (R (R (R (R Z4052 u14 14) u20 20) u78 78) u84 84)
  have u22 := (R (R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84) u86 86)
  have u29 := (R (R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84) u93 93)
  have u32 := (R (R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84) u96 96)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s31298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4896,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),Z6782,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 Z2177 108),(R u57 Z2941 57)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5049 u14 14) u78 78),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z7192 u28 28),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,Z2420,Z3333⟩,⟨⟨(R Z541 u67 67),(R (R Z5191 u20 20) u84 84),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u100 Z1794 100),Z7531,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R Z2611 u118 118) u122 122),Z3641⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5786,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R u7 Z1986 7),(R u62 Z2780 62),Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4955 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6885,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u108 Z2225 108),(R u57 Z3020 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z5138 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1605 u93 93),Z7294,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2444,Z3384⟩,⟨⟨(R u108 Z582 108),Z5506,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u100 Z1856 100),Z7600,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2649,Z3692⟩,⟨⟨(R u65 Z856 65),Z5821,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2022 71),Z2843,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5011 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,Z6909,Z1341,Z1341⟩,(R u108 (R u100 Z2283 100) 108),(R u121 Z3058 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5157 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),(R Z7413 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u108 Z2487 108),Z3445⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z5734,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨Z1899,Z7703,Z1899,Z1899⟩,Z2668,Z3756⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5858,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u100 Z2069 100),Z2863,(R (R Z4759 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5029 u14 14) u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1387,(R Z7072 u28 28),Z1387,Z1387⟩,(R (R Z2346 u110 110) u125 125),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z500,(R (R Z5175 u20 20) u84 84),Z500,Z500⟩,⟨(R u100 Z1750 100),(R Z7444 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2551 121),Z3572⟩,⟨⟨(R u71 Z739 71),Z5757,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1937,(R Z7753 u28 28),Z1937,Z1937⟩,(R Z2714 u84 84),Z3806⟩,⟨⟨(R u22 Z1080 22),(R Z6493 u28 28),(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R u121 Z2119 121),Z2897,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1169 71),Z6791,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2207,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5055 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1560 32),(R Z7217 u28 28),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2427,Z3351⟩,⟨⟨Z546,Z5471,Z546,Z546⟩,⟨(R Z1817 u67 67),(R Z7568 u28 28),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2619,Z3647⟩,⟨⟨Z811,Z5798,Z811,Z811⟩,(R u7 Z1993 7),(R u62 (R u22 Z2787 22) 62),Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4960 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6889,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2232,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z5143 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z7306,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,Z2450,Z3390⟩,⟨⟨Z589,Z5712,Z589,Z589⟩,⟨(R u100 Z1860 100),Z7631,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2656,Z3708⟩,⟨⟨(R u90 Z910 90),Z5834,(R u90 Z910 90),(R u90 Z910 90)⟩,(R Z2052 u36 36),Z2850,Z3885⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5016 u14 14) u78 78),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1368,Z6957,Z1368,Z1368⟩,(R u108 (R u100 Z2288 100) 108),Z3071⟩,⟨⟨Z436,(R (R Z5162 u20 20) u84 84),Z436,Z436⟩,⟨Z1712,Z7421,Z1712,Z1712⟩,Z2507,Z3471⟩,⟨⟨(R u7 Z707 7),Z5739,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1909,(R Z7735 u28 28),Z1909,Z1909⟩,(R (R Z2691 u20 20) u36 36),Z3763⟩,⟨⟨Z1023,Z5866,Z1023,Z1023⟩,(R u100 Z2073 100),Z2868,(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5034 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1391,(R Z7128 u28 28),Z1391,Z1391⟩,(R u62 Z2356 62),Z3257⟩,⟨⟨(R Z514 u3 3),(R (R Z5179 u20 20) u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u100 Z1754 100),(R Z7452 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2576,Z3596⟩,⟨⟨(R u71 Z746 71),Z5763,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1951,(R Z7766 u28 28),Z1951,Z1951⟩,(R Z2741 u61 61),Z3822⟩,⟨⟨Z1129,Z6723,Z1129,Z1129⟩,(R u121 Z2126 121),Z2911,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),(R Z6841 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2216 108),(R u121 Z2962 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z5093 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1569 29),(R Z7255 u28 28),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2431,Z3357⟩,⟨⟨Z557,Z5489,Z557,Z557⟩,⟨(R u100 Z1848 100),(R Z7589 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2640,Z3663⟩,⟨⟨(R u65 Z840 65),Z5805,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2007 71),Z2825,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5003 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),Z6893,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2241,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5148 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1668 1),Z7399,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2454,Z3422⟩,⟨⟨Z593,Z5722,Z593,Z593⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7688 u28 28),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2660,Z3716⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5841,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u100 Z2057 100),Z2854,(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z5020 u14 14) u78 78),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨Z1373,Z6990,Z1373,Z1373⟩,(R Z2316 u61 61),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u90 Z469 90),(R (R Z5166 u20 20) u84 84),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1736 u36 36),(R Z7434 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z2535 121),Z3500⟩,⟨⟨(R u7 Z716 7),Z5744,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1921 u69 69),(R Z7740 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u100 Z2695 100),Z3782⟩,⟨⟨Z1062,Z5871,Z1062,Z1062⟩,Z2080,Z2874,Z4808⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5039 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1424 90),Z7146,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2401,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z519 u3 3),(R (R Z5183 u20 20) u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1758,Z7486,Z1758,Z1758⟩,Z2586,Z3616⟩,⟨⟨Z754,Z5775,Z754,Z754⟩,⟨(R (R Z1971 u110 110) u118 118),Z7774,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2761,Z3827⟩,⟨⟨(R u7 Z1139 7),(R Z6738 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2145,(R (R Z2926 u118 118) u128 128),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z6857,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,(R u108 Z2221 108),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z361 71),(R (R Z5098 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1601 u93 93) u96 96),Z7266,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2439,Z3375⟩,⟨⟨Z578,Z5497,Z578,Z578⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z7594 u28 28),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2645,Z3675⟩,⟨⟨(R u65 Z849 65),Z5814,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2016 71),Z2832,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5007 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6898,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u108 (R u100 Z2277 100) 108),(R u121 Z3048 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5152 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),Z7404,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2475 u44 44) u64 64),Z3428⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5727,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨(R Z1893 u5 5),(R Z7696 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2664,Z3738⟩,⟨⟨Z954,Z5850,Z954,Z954⟩,(R u100 Z2062 100),Z2858,(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5024 u14 14) u78 78),Z247,Z247⟩,⟨Z1379,Z7042,Z1379,Z1379⟩,Z2336,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u90 Z486 90),(R (R Z5170 u20 20) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1743,Z7439,Z1743,Z1743⟩,(R u121 Z2544 121),Z3506⟩,⟨⟨(R u7 Z723 7),Z5748,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,(R Z7748 u28 28),Z1925,Z1925⟩,Z2703,Z3800⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z6305,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,(R u57 Z2095 57),Z2878,Z4854⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5044 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1464 29),Z7175,(R u29 Z1464 29),(R u29 Z1464 29)⟩,Z2407,Z3319⟩,⟨⟨Z531,(R (R Z5187 u20 20) u84 84),Z531,Z531⟩,⟨(R (R Z1788 u3 3) u36 36),Z7510,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2602,Z3620⟩,⟨⟨(R Z780 u14 14),Z5781,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7830,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2769 u118 118) u125 125),Z3837⟩,⟨⟨(R u7 Z1146 7),Z6762,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2162 u44 44),(R u57 Z2935 57),Z4888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4899,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1163 71),(R Z6783 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2187 u110 110) u122 122),(R u57 Z2945 57)⟩,⟨⟨Z334,(R (R Z5051 u14 14) u78 78),Z334,Z334⟩,⟨(R u32 (R u29 Z1555 29) 32),Z7193,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,Z2423,Z3335⟩,⟨⟨(R Z543 u67 67),Z5459,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u100 Z1797 100),Z7532,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2612 u118 118) u122 122),Z3642⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5792,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R u7 Z1987 7),(R u62 (R u22 Z2781 22) 62),Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4956 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z6886,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2226,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5139 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1614 32),Z7296,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2446,Z3385⟩,⟨⟨(R u108 Z585 108),Z5709,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u100 Z1857 100),Z7603,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2651,Z3694⟩,⟨⟨Z859,Z5822,Z859,Z859⟩,(R u71 Z2023 71),Z2847,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5013 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1353,Z6911,Z1353,Z1353⟩,(R u108 Z2284 108),(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5158 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1701 65),Z7415,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2489,Z3446⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z5735,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨Z1902,Z7732,Z1902,Z1902⟩,Z2671,Z3759⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5860,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2070,Z2864,(R (R Z4760 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R Z5030 u14 14) u78 78),(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,⟨Z1388,Z7080,Z1388,Z1388⟩,(R Z2347 u125 125),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z503,(R (R Z5176 u20 20) u84 84),Z503,Z503⟩,⟨(R u100 Z1751 100),(R Z7446 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2556,Z3575⟩,⟨⟨(R u71 Z740 71),Z5759,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1939,(R Z7757 u28 28),Z1939,Z1939⟩,Z2719,Z3809⟩,⟨⟨(R u22 Z1082 22),Z6529,(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u121 Z2121 121),(R Z2900 u64 64),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4910 u14 14) u20 20) u78 78) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1171 71),(R Z6808 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2209,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z5056 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1563 32),(R Z7248 u28 28),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2428,Z3352⟩,⟨⟨Z547,Z5476,Z547,Z547⟩,⟨(R u100 Z1845 100),(R Z7578 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2620,Z3649⟩,⟨⟨(R u1 Z814 1),Z5800,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1995 7),(R u62 Z2789 62),Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4963 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6890,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2233,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z5145 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1659,(R Z7322 u28 28),Z1659,Z1659⟩,Z2451,Z3413⟩,⟨⟨(R u108 Z590 108),Z5713,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7641,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z2657,Z3710⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5835,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R Z2053 u36 36),Z2851,Z3886⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5017 u14 14) u78 78),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1369,(R Z6961 u28 28),Z1369,Z1369⟩,(R u108 Z2291 108),(R (R Z3092 u44 44) u64 64)⟩,⟨⟨Z440,(R (R Z5163 u20 20) u84 84),Z440,Z440⟩,⟨Z1729,Z7423,Z1729,Z1729⟩,(R u57 Z2509 57),Z3472⟩,⟨⟨(R u7 Z710 7),Z5740,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1914,(R Z7736 u28 28),Z1914,Z1914⟩,(R (R Z2692 u20 20) u36 36),Z3776⟩,⟨⟨(R u29 (R u22 Z1028 22) 29),Z5867,(R u29 (R u22 Z1028 22) 29),(R u29 (R u22 Z1028 22) 29)⟩,(R u100 Z2074 100),Z2869,(R (R Z4765 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5035 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1392,(R Z7135 u28 28),Z1392,Z1392⟩,(R u62 Z2360 62),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z515 u3 3),(R (R Z5180 u20 20) u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1755,Z7459,Z1755,Z1755⟩,Z2581,Z3613⟩,⟨⟨(R u71 Z748 71),Z5766,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1954,(R Z7767 u28 28),Z1954,Z1954⟩,(R Z2744 u61 61),Z3823⟩,⟨⟨(R u7 Z1132 7),Z6725,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2128 121),Z2914,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z6845 u28 28),Z1182,Z1182⟩,(R u108 Z2217 108),(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5095 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1597,(R Z7256 u28 28),Z1597,Z1597⟩,Z2433,Z3359⟩,⟨⟨Z574,Z5494,Z574,Z574⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z7590 u28 28),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2642,Z3665⟩,⟨⟨(R u65 Z843 65),Z5810,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2010 71),Z2826,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5004 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6894,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R u108 (R u100 Z2270 100) 108),(R u121 Z3045 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5149 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1669 1),Z7400,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2458,Z3424⟩,⟨⟨Z599,Z5723,Z599,Z599⟩,⟨(R u100 Z1867 100),(R Z7690 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2661,Z3722⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5846,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,Z2058,Z2855,(R (R Z4742 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5021 u14 14) u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1375,(R Z6992 u28 28),Z1375,Z1375⟩,(R Z2320 u61 61),(R u108 Z3117 108)⟩,⟨⟨(R u90 Z476 90),(R (R Z5167 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1738 u36 36),Z7435,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 Z2538 121),Z3501⟩,⟨⟨(R u7 Z719 7),Z5745,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1922 u69 69),(R Z7741 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2697,Z3793⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z5872,(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,Z2083,Z2875,Z4811⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5040 u14 14) u78 78),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u90 Z1436 90),Z7147,(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2402,(R Z3263 u125 125)⟩,⟨⟨Z522,(R (R Z5184 u20 20) u84 84),Z522,Z522⟩,⟨Z1763,Z7488,Z1763,Z1763⟩,Z2589,Z3617⟩,⟨⟨Z758,Z5776,Z758,Z758⟩,⟨(R Z1973 u118 118),Z7777,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2764,Z3829⟩,⟨⟨(R u7 Z1141 7),Z6746,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2157 u44 44),(R Z2927 u118 118),Z4882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z4918 u14 14) u20 20) u78 78) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z6858,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R u108 Z2222 108),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z362 71),(R (R Z5099 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1602 u93 93) u96 96),Z7267,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2440,Z3376⟩,⟨⟨(R u108 Z579 108),Z5498,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z7595 u28 28),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2646,Z3689⟩,⟨⟨(R u65 Z851 65),Z5816,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2018 71),Z2834,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5008 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1328 90),Z6899,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u108 (R u100 Z2279 100) 108),(R u121 Z3055 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5154 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),Z7406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2477 u44 44) u64 64),Z3430⟩,⟨⟨Z638,Z5729,Z638,Z638⟩,⟨(R Z1894 u5 5),Z7697,(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2665,Z3750⟩,⟨⟨Z958,Z5852,Z958,Z958⟩,Z2064,Z2859,(R (R Z4747 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z5026 u14 14) u78 78),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1381,(R Z7043 u28 28),Z1381,Z1381⟩,(R (R Z2342 u110 110) u125 125),Z3211⟩,⟨⟨(R Z488 u78 78),(R (R Z5172 u20 20) u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1744,Z7441,Z1744,Z1744⟩,(R u121 Z2547 121),Z3527⟩,⟨⟨(R u7 Z725 7),Z5749,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,(R Z7749 u28 28),Z1928,Z1928⟩,(R u100 Z2704 100),Z3801⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R Z6309 u28 28),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R u121 Z2112 121),Z2884,Z4856⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5045 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z7179,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2408,Z3322⟩,⟨⟨Z535,(R (R Z5188 u20 20) u84 84),Z535,Z535⟩,⟨(R (R Z1789 u3 3) u36 36),Z7513,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R (R Z2607 u118 118) u122 122),Z3632⟩,⟨⟨Z802,Z5782,Z802,Z802⟩,⟨Z1977,Z7831,Z1977,Z1977⟩,(R (R Z2770 u118 118) u125 125),Z3840⟩,⟨⟨(R u7 Z1148 7),Z6779,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 Z2164 108),(R u57 Z2937 57),Z4889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4901,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),Z6785,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2189,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z5052 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z7200,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,Z2425,Z3337⟩,⟨⟨(R Z544 u67 67),Z5462,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u100 Z1799 100),Z7534,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2613,Z3644⟩,⟨⟨(R Z809 u96 96),Z5794,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u7 Z1990 7),(R u62 Z2783 62),Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4958 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6887,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2228,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z5140 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z7298,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,Z2448,Z3386⟩,⟨⟨Z586,Z5710,Z586,Z586⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7615,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z2652,Z3696⟩,⟨⟨Z864,Z5826,Z864,Z864⟩,Z2030,Z2848,Z3882⟩⟩,⟨⟨⟨Z87,(R (R Z5014 u14 14) u78 78),Z87,Z87⟩,⟨Z1358,Z6912,Z1358,Z1358⟩,(R u108 (R u100 Z2285 100) 108),(R u121 Z3060 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5159 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1703 65),Z7416,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u108 Z2498 108),Z3469⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5736,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1903,(R Z7733 u28 28),Z1903,Z1903⟩,Z2677,Z3760⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5863,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2071,Z2865,(R (R Z4761 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R Z5032 u14 14) u78 78),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1389,Z7086,Z1389,Z1389⟩,(R u62 Z2351 62),Z3254⟩,⟨⟨Z509,(R (R Z5177 u20 20) u84 84),Z509,Z509⟩,⟨(R u100 Z1752 100),(R Z7450 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2560,Z3589⟩,⟨⟨(R u71 Z742 71),Z5761,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1940,(R Z7761 u28 28),Z1940,Z1940⟩,Z2735,Z3818⟩,⟨⟨(R u22 Z1088 22),Z6713,(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u121 Z2123 121),(R Z2904 u64 64),Z4870⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1172 71),Z6830,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2210 u44 44),(R u121 Z2957 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z5091 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u29 Z1564 29),(R Z7250 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2429,Z3353⟩,⟨⟨Z548,Z5480,Z548,Z548⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7579,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2623,Z3651⟩,⟨⟨(R u1 Z817 1),Z5802,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1996 7),(R u62 (R u22 Z2790 22) 62),Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4964 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6891 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2234,(R u57 Z3032 57)⟩,⟨⟨Z386,(R (R Z5146 u20 20) u84 84),Z386,Z386⟩,⟨(R u1 Z1663 1),Z7351,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2452,Z3415⟩,⟨⟨(R u108 Z591 108),Z5715,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7650 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2658,Z3712⟩,⟨⟨Z935,Z5837,Z935,Z935⟩,(R Z2055 u36 36),Z2852,(R (R (R (R Z4733 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z5018 u14 14) u78 78),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1370,Z6980,Z1370,Z1370⟩,Z2295,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z444,(R (R Z5164 u20 20) u84 84),Z444,Z444⟩,⟨(R Z1734 u36 36),(R Z7424 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2512 57),Z3475⟩,⟨⟨(R u7 Z713 7),Z5741,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1919 u69 69),(R Z7738 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2693,Z3778⟩,⟨⟨(R u29 (R u22 Z1032 22) 29),Z5868,(R u29 (R u22 Z1032 22) 29),(R u29 (R u22 Z1032 22) 29)⟩,(R u100 Z2075 100),Z2872,(R (R Z4766 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5036 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1393,Z7140,Z1393,Z1393⟩,(R u62 Z2362 62),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z517 u3 3),(R (R Z5181 u20 20) u84 84),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1756,Z7481,Z1756,Z1756⟩,Z2582,Z3614⟩,⟨⟨(R u71 Z749 71),Z5772,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1957,(R Z7768 u28 28),Z1957,Z1957⟩,Z2757,Z3824⟩,⟨⟨(R u7 Z1135 7),Z6726,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2131,Z2923,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z6846 u28 28),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,(R u108 Z2219 108),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z343 7),(R (R Z5096 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1598,Z7260,Z1598,Z1598⟩,Z2435,Z3372⟩,⟨⟨(R u108 Z576 108),Z5495,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u100 Z1850 100),(R Z7591 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2643,Z3666⟩,⟨⟨(R u65 Z845 65),Z5812,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2012 71),Z2827,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5005 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1322 90),Z6895,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u108 (R u100 Z2273 100) 108),(R u121 Z3046 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5150 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R Z7401 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2463,Z3425⟩,⟨⟨(R u29 Z615 29),Z5725,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1871,(R Z7692 u28 28),Z1871,Z1871⟩,Z2662,Z3733⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5848,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z2059,Z2856,(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5022 u14 14) u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1376,(R Z6999 u28 28),Z1376,Z1376⟩,Z2332,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u90 Z480 90),(R (R Z5168 u20 20) u84 84),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u100 Z1740 100),Z7436,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2541 121),Z3503⟩,⟨⟨(R u7 Z720 7),Z5746,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1923 u69 69),(R Z7746 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u100 Z2698 100),Z3795⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z6029,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,(R u57 Z2086 57),Z2876,Z4851⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5041 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z7158,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2404,Z3317⟩,⟨⟨Z525,(R (R Z5185 u20 20) u84 84),Z525,Z525⟩,⟨Z1765,(R Z7491 u28 28),Z1765,Z1765⟩,Z2590,Z3618⟩,⟨⟨(R u32 Z768 32),Z5777,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7780,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2766 u118 118) u125 125),Z3830⟩,⟨⟨(R u7 Z1143 7),Z6753,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2159 u44 44),(R (R Z2928 u118 118) u128 128),Z4886⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84),Z35,Z35⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z6869,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,(R u108 Z2223 108),Z3018⟩,⟨⟨(R u71 Z363 71),(R (R Z5100 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1603 u93 93) u96 96),Z7278,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2441,Z3380⟩,⟨⟨Z580,Z5500,Z580,Z580⟩,⟨(R u100 Z1854 100),(R Z7596 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2647,Z3690⟩,⟨⟨(R u65 Z853 65),Z5818,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2019 71),Z2836,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5009 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6900,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R u108 Z2281 108),(R u121 Z3056 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5155 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),Z7408,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2480 u44 44) u64 64),Z3441⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z5731,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨(R Z1897 u5 5),Z7698,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2666,Z3753⟩,⟨⟨Z961,Z5855,Z961,Z961⟩,(R u100 Z2067 100),Z2860,(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨Z286,(R (R Z5027 u14 14) u78 78),Z286,Z286⟩,⟨Z1384,Z7051,Z1384,Z1384⟩,(R (R Z2344 u110 110) u125 125),Z3231⟩,⟨⟨Z493,(R (R Z5173 u20 20) u84 84),Z493,Z493⟩,⟨Z1746,Z7442,Z1746,Z1746⟩,(R u121 Z2548 121),Z3528⟩,⟨⟨(R u71 Z733 71),Z5750,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1931,(R Z7751 u28 28),Z1931,Z1931⟩,(R u100 Z2706 100),Z3803⟩,⟨⟨(R u22 Z1077 22),Z6341,(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R u121 Z2115 121),Z2885,Z4857⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5047 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z7189,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,Z2411,Z3326⟩,⟨⟨Z538,(R (R Z5189 u20 20) u84 84),Z538,Z538⟩,⟨(R (R Z1790 u3 3) u36 36),Z7520,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R (R Z2608 u118 118) u122 122),Z3633⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5783,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u7 Z1981 7),Z7852,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2774 62),Z3841⟩,⟨⟨(R u7 Z1149 7),Z6780,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u108 Z2166 108),(R u57 Z2939 57),Z4891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4903,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1167 71),Z6786,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2204,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z336 7),(R (R Z5054 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1558 32),Z7206,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2426,Z3341⟩,⟨⟨(R Z545 u67 67),Z5468,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1805,Z7537,Z1805,Z1805⟩,Z2616,Z3645⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5796,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u7 Z1992 7),(R u62 Z2786 62),Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4959 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1250 57),Z6888,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2230,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z5141 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z7302,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,Z2449,Z3388⟩,⟨⟨(R u108 Z587 108),Z5711,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7630,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2655,Z3707⟩,⟨⟨(R u90 Z899 90),Z5832,(R u90 Z899 90),(R u90 Z899 90)⟩,Z2044,Z2849,Z3883⟩⟩,⟨⟨⟨Z141,(R (R Z5015 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1364 u28 28),Z6950,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u108 (R u100 Z2286 100) 108),Z3069⟩,⟨⟨(R u65 Z431 65),(R (R Z5160 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),Z7418,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2504 u110 110) u128 128),Z3470⟩,⟨⟨Z705,Z5737,Z705,Z705⟩,⟨Z1905,(R Z7734 u28 28),Z1905,Z1905⟩,(R (R Z2689 u20 20) u36 36),Z3762⟩,⟨⟨(R Z969 u67 67),Z5864,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2072,Z2866,(R (R Z4762 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5033 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1390,(R Z7097 u28 28),Z1390,Z1390⟩,(R u62 Z2354 62),Z3255⟩,⟨⟨Z512,(R (R Z5178 u20 20) u84 84),Z512,Z512⟩,⟨(R u100 Z1753 100),(R Z7451 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2572,Z3591⟩,⟨⟨(R u71 Z745 71),Z5762,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1945,(R Z7762 u28 28),Z1945,Z1945⟩,(R Z2740 u61 61),Z3821⟩,⟨⟨(R (R u22 Z1098 22) u30 30),Z6716,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,(R u121 Z2125 121),Z2910,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4912 u14 14) u20 20) u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),(R Z6839 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2212 u44 44),(R u121 Z2961 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5092 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1566 29),(R Z7254 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2430,Z3355⟩,⟨⟨Z551,Z5488,Z551,Z551⟩,⟨(R u100 Z1847 100),(R Z7588 u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2632,Z3661⟩,⟨⟨(R u1 Z823 1),Z5804,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1997 7),(R u62 (R u22 Z2792 22) 62),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5002 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1276 121),Z6892,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2235,(R u57 Z3033 57)⟩,⟨⟨Z387,(R (R Z5147 u20 20) u84 84),Z387,Z387⟩,⟨(R u1 Z1666 1),(R Z7360 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2453,Z3417⟩,⟨⟨(R u108 Z592 108),Z5716,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u100 Z1863 100),Z7676,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2659,Z3713⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5838,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R Z2056 u36 36),Z2853,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z5019 u14 14) u78 78),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1372,Z6983,Z1372,Z1372⟩,Z2310,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5165 u20 20) u84 84),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1735 u36 36),Z7431,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2518 57),Z3498⟩,⟨⟨(R u7 Z714 7),Z5743,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u69 69),(R Z7739 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2694,Z3780⟩,⟨⟨(R u29 Z1034 29),Z5869,(R u29 Z1034 29),(R u29 Z1034 29)⟩,Z2076,Z2873,Z4807⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5038 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1423 90),Z7143,(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u62 Z2365 62),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z518 u3 3),(R (R Z5182 u20 20) u84 84),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1757,Z7482,Z1757,Z1757⟩,Z2585,Z3615⟩,⟨⟨(R u71 Z751 71),Z5773,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1963,Z7771,Z1963,Z1963⟩,Z2758,Z3825⟩,⟨⟨(R u7 Z1137 7),Z6737,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2136,(R (R Z2925 u118 118) u128 128),Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1191 32),(R Z6847 u28 28),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u108 Z2220 108),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z344 7),(R (R Z5097 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1600 u93 93) u96 96),Z7263,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2437,Z3373⟩,⟨⟨Z577,Z5496,Z577,Z577⟩,⟨(R u100 Z1851 100),(R Z7592 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2644,Z3670⟩,⟨⟨(R u65 Z847 65),Z5813,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2013 71),Z2830,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5006 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6896,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R u108 (R u100 Z2276 100) 108),(R u121 Z3047 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5151 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),Z7403,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2469,Z3427⟩,⟨⟨(R u29 Z618 29),Z5726,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1879,(R Z7695 u28 28),Z1879,Z1879⟩,Z2663,Z3735⟩,⟨⟨(R Z943 u3 3),Z5849,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u100 Z2061 100),Z2857,(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5023 u14 14) u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1378,Z7007,Z1378,Z1378⟩,Z2334,(R u62 Z3191 62)⟩,⟨⟨(R u90 Z482 90),(R (R Z5169 u20 20) u84 84),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u100 Z1741 100),Z7437,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2542 121),Z3505⟩,⟨⟨(R u7 Z722 7),Z5747,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R Z7747 u28 28),Z1924,Z1924⟩,(R u100 Z2700 100),Z3799⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z6173,(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,(R u57 Z2089 57),Z2877,Z4853⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5043 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1461 29),Z7173,(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2405,Z3318⟩,⟨⟨Z529,(R (R Z5186 u20 20) u84 84),Z529,Z529⟩,⟨(R (R Z1787 u3 3) u36 36),Z7492,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2596,Z3619⟩,⟨⟨(R u32 Z777 32),Z5780,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7789,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2767 u118 118) u125 125),Z3833⟩,⟨⟨(R u7 Z1145 7),(R Z6754 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2161,(R (R Z2930 u118 118) u128 128),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1231 u84 84) u86 86),Z6884,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R u108 Z2224 108),(R u57 Z3019 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5101 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1604 u96 96),Z7293,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2443,Z3382⟩,⟨⟨(R u108 Z581 108),Z5502,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7598,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2648,Z3691⟩,⟨⟨(R u65 Z854 65),Z5819,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2021 71),Z2838,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5010 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6902,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u108 (R u100 Z2282 100) 108),(R u121 Z3057 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5156 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z7409,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u108 Z2485 108),Z3443⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z5733,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1898,Z7700,Z1898,Z1898⟩,Z2667,Z3754⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5857,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u100 Z2068 100),Z2862,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R (R Z5028 u14 14) u78 78),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨Z1386,Z7071,Z1386,Z1386⟩,(R (R Z2345 u110 110) u125 125),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z499,(R (R Z5174 u20 20) u84 84),Z499,Z499⟩,⟨(R u100 Z1749 100),Z7443,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2550 121),Z3534⟩,⟨⟨(R u71 Z736 71),Z5756,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1935,(R Z7752 u28 28),Z1935,Z1935⟩,(R u100 Z2709 100),Z3805⟩,⟨⟨(R u22 Z1079 22),(R Z6409 u28 28),(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R u121 Z2117 121),Z2888,Z4866⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5048 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,Z7191,Z1553,Z1553⟩,Z2413,Z3328⟩,⟨⟨(R Z540 u67 67),(R (R Z5190 u20 20) u84 84),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1791 u3 3),(R Z7522 u28 28),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R Z2610 u122 122),Z3635⟩,⟨⟨(R Z806 u78 78),Z5784,(R Z806 u78 78),(R Z806 u78 78)⟩,(R u7 Z1984 7),(R u62 Z2777 62),Z3854⟩,⟨⟨(R u71 Z1158 71),Z6781,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2171,(R u57 Z2940 57),Z4892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31298 ok31298)
