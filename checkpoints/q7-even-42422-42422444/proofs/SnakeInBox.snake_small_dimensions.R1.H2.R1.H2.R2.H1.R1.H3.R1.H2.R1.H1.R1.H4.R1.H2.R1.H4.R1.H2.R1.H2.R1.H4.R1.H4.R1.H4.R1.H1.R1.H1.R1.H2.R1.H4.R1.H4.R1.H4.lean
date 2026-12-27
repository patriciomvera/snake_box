import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s36312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 1044949475108126800) (lf 57349)) (node (lf 87045020344130017658339344) (lf 1144050653250650123) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1044949476048404616) (lf 1144040757645852730) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 135805324288199) (lf 8560145008904202862600) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9731907717) (lf 3219847) (lf 9731907717) (lf 9731907717)) (node (lf 1053937981793255562) (lf 9150566928849641881624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716473473078771728) (lf 8855446073854818779212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826438291535) (lf 6125012668180596998164) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940553) (lf 1026920779927552054) (lf 14026940553) (lf 14026940553)) (node (lf 1351829) (lf 1026937269984591900) (lf 1351829) (lf 1351829)) (node (lf 16711868629) (lf 9150593986731289870426) (lf 16711868629) (lf 16711868629)) (node (lf 7986798679) (lf 8191102050933888303130) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 1117009264881107028) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 8043735279319965663286) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194702) (lf 8559964864919107715080) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326223) (lf 7453277330577507614758) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 819738699360550936) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 1053958868151468096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454243941) (lf 6272559594774731063308) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42333143932933) (lf 954846692946640920) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719399) (lf 9372062965723380514840) (lf 3288719399) (lf 3288719399)) (node (lf 16174948497) (lf 8855419056655101018196) (lf 16174948497) (lf 16174948497)) (node (lf 131407411994831) (lf 828759098391920660) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013756563) (lf 125353654517818) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 1080983764853276700) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867253227672) (lf 8855473106447699329120) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 206716307161192) (lf 6494001599448057430048) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85231410240267290920763402) (lf 1035947770391609434) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931139) (lf 9150611981338590085174) (lf 13758931139) (lf 13758931139)) (node (lf 1859683) (lf 6493974564656153624584) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 8560145025396877279270) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (node (lf 6912532515) (lf 1143997876692008984) (lf 6912532515) (lf 6912532515)) (node (lf 114912724082829) (lf 1144037459110920256) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 6272586616372495335436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187979) (lf 100059182235659) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 116553870163996) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 9150621005030519259220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129454063665) (lf 828753600967917590) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447000599) (lf 119856096297024) (lf 47832447000599) (lf 47832447000599)) (node (lf 136351858475160) (lf 1117019159478976540) (lf 136351858475160) (lf 136351858475160)) (node (lf 745549) (lf 9372063008604333998182) (lf 745549) (lf 745549)) (node (lf 140204243271870) (lf 936849888300892192) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214830093) (lf 1144037459983581280) (lf 2214830093) (lf 2214830093)) (node (lf 1630279) (lf 139646432968762) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 6272640657369000624136) (lf 15772442787) (lf 15772442787)) (node (lf 3260715) (lf 8781505956480817807402) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 7046832167) (lf 8855355973274968883224) (lf 7046832167) (lf 7046832167)) (node (lf 6375989319) (lf 8486457149184428113996) (lf 6375989319) (lf 6375989319)) (node (lf 130857656139946) (lf 7010528436916257636364) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1140957193) (lf 126450682527755) (lf 1140957193) (lf 1140957193)) (node (lf 16107577488) (lf 126450682822684) (lf 16107577488) (lf 16107577488)) (node (lf 14430134423) (lf 8855446079352376918102) (lf 14430134423) (lf 14430134423)) (node (lf 1666396739890462770) (lf 8560145016600784257046) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026202252887867526) (lf 981896878281670732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96114251527134608588390430) (lf 918834384642506806) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424664121374) (lf 828743704423596040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178761) (lf 8560081973902582349860) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 1117019160485757030) (lf 14966595743) (lf 14966595743)) (node (lf 1712327) (lf 1008926169741606970) (lf 1712327) (lf 1712327)) (node (lf 127558718357668) (lf 828759097586614280) (lf 127558718357668) (lf 127558718357668)) (node (lf 3277119) (lf 8560226095687728234544) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 8781560015069509140550) (lf 155655)) (node (lf 123705863905425) (lf 83567178907672) (lf 123705863905425) (lf 123705863905425)) (node (lf 99739700883462732043010058) (lf 1144050653250650170) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 8191246156226359771144) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 3288686629) (lf 8634085116382599184408) (lf 3288686629) (lf 3288686629)) (node (lf 132505178595533) (lf 9371972922318135263308) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332299202606) (lf 7305604288900155785236) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7674638256168252833928) (lf 1080963975187660854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1117009263874179100) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040023) (lf 9371972930014716657754) (lf 2040023) (lf 2040023)) (node (lf 16712130791) (lf 936849887898239002) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 1008923973335646294) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 9371900852629469298742) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918370892693662) (lf 6272586614173472079880) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3277077) (lf 8781442903887011250214) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 8412535036313332006936) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 981902372551442496) (lf 1679437) (lf 1679437)) (node (lf 7584161895) (lf 7231790286609372577804) (lf 7584161895) (lf 7584161895))) (node (node (lf 79174300680324) (lf 1008889885857349643) (lf 79174300680324) (lf 79174300680324)) (node (lf 4228243499) (lf 954863182198259740) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 8486511196778003169364) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452495) (lf 7674755343157132083220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182728842672787832836) (lf 131948912001035) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802505322647) (lf 1035951066443415580) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287405265141786) (lf 9372026976508780085344) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16712016057) (lf 8560036935707285307424) (lf 16712016057) (lf 16712016057))) (node (node (lf 120407194820755) (lf 1026943867054456839) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311491) (lf 9371981917422762115126) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 7305631303900850290696) (lf 6778806307) (lf 6778806307)) (node (lf 3244321) (lf 8560289140584953397286) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360931) (lf 1026904284635594776) (lf 100617059360931) (lf 100617059360931)) (node (lf 936861435992506508) (lf 1117018059967332416) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117024664621465828) (lf 6051252709085342334988) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695889) (lf 9328607260) (lf 1695889) (lf 1695889)) (node (lf 401455) (lf 125351036928028) (lf 401455) (lf 401455)) (node (lf 14295916741) (lf 9371999948313946046548) (lf 14295916741) (lf 14295916741)) (node (lf 132507192074417) (lf 6494019608349008805910) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84022336846697872777953286) (lf 125353654517824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814563866) (lf 1144042956669141020) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794653) (lf 5460866824533992112136) (lf 794653) (lf 794653)) (node (lf 3162371) (lf 6494001601647080685604) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 1080989264223535204) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 1026932871938015290) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603338648727339076) (lf 7305658325498614562824) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440941) (lf 891813893100847152) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 7046733833) (lf 8265096191712208519192) (lf 7046733833) (lf 7046733833)) (node (lf 14027448519) (lf 9371900864724097204300) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 7010555458514021908492) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 139646432673803) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 139646432968732) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 9371972927815693402198) (lf 14430036119) (lf 14430036119)) (node (lf 1859795) (lf 6125039693076896153626) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 1035940073810214988) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015575691422) (lf 1026920777310011446) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195727) (lf 5682272789415183171592) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326217) (lf 1044936279626416164) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 1144040757645852683) (lf 12819095703) (lf 12819095703)) (node (lf 1630345) (lf 1144034160575987770) (lf 1630345) (lf 1630345)) (node (lf 57731273252903) (lf 8560081958509419560968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 891817192172601406) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 123156108132496) (lf 981868287690506264) (lf 123156108132496) (lf 123156108132496)) (node (lf 120410416455883) (lf 1026932871938015296) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143297191) (lf 8560289124092278980616) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 9328607239) (lf 1155211) (lf 1155211)) (node (lf 1351106279309082636) (lf 8486529178191163850776) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 15101206733) (lf 9371999943915899535436) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090831) (lf 6493974571253223391252) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 1116992772475125814) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1026938369496236060) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950549) (lf 9150666044325327929434) (lf 16711950549) (lf 16711950549)) (node (lf 17114783959) (lf 6272631663363885400096) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715631349897) (lf 1035945571368353878) (lf 101715631349897) (lf 101715631349897)) (node (lf 15235342531) (lf 8412697182392592056374) (lf 15235342531) (lf 15235342531)) (node (lf 6510338081) (lf 7305604282303086018568) (lf 6510338081) (lf 6510338081)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 83567179153432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996997) (lf 1026940568519524416) (lf 5167996997) (lf 5167996997)) (node (lf 8121032805) (lf 8191020978444014092300) (lf 8121032805) (lf 8121032805))) (node (node (lf 139275) (lf 1080947482513244184) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 1026920777309929500) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 9371954912317672259668) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 8191048005539336503318) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268876933) (lf 136348770959418) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 1144037459110920220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 9371981942711529554020) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884563640414) (lf 7305703374689027883040) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119857170497674) (lf 1035951066443415563) (lf 119857170497674) (lf 119857170497674)) (node (lf 13758931077) (lf 9372062982216054931510) (lf 13758931077) (lf 13758931077)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 7453277332776530870314) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1116976278525181976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1080992560946430016) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098538) (lf 7010483400919983849484) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 9328656412) (lf 1302663) (lf 1302663)) (node (lf 925745) (lf 136347495383068) (lf 925745) (lf 925745)) (node (lf 117112082825364) (lf 8265123247394833252438) (lf 117112082825364) (lf 117112082825364)) (node (lf 132507124957360) (lf 8560081966206000955414) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 84023517546408279781031942) (lf 128652189450304) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 918834384642457654) (lf 35738356244527) (lf 35738356244527)) (node (lf 12839366270349736509468) (lf 6124949611188743929864) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3252619) (lf 8560036937906308562980) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1144039658134208523) (lf 4228112411) (lf 4228112411)) (node (lf 15503843527) (lf 1026937269984591930) (lf 15503843527) (lf 15503843527)) (node (lf 128108474425541) (lf 8560036922513145774088) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408183) (lf 1071957878195994672) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 8412679151501408124952) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8486484170782192386124) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 1044936278015803404) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 100064618348598) (lf 5436088337) (lf 5436088337)) (node (lf 1515699) (lf 1026932871938015260) (lf 1515699) (lf 1515699)) (node (lf 118211661586583) (lf 8855491115348650704982) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7010483408616565243930) (lf 2023543) (lf 2023543))) (node (node (lf 1261025489527685140) (lf 963886877550231636) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1144019320927797406) (lf 1116992771199598646) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862863) (lf 6493929528659879837704) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 828755801064947750) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749213) (lf 1117021359777448042) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027366537) (lf 1080987063388209210) (lf 14027366537) (lf 14027366537)) (node (lf 108203214782563847118798886) (lf 909828288926007304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 1044939579503476798) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 1080947480969052184) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 981901273039798336) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076843046387410583718) (lf 5682263784414951669772) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 819738704125280280) (lf 1155085) (lf 1155085)) (node (lf 164929563033612) (lf 8634112137980363456536) (lf 164929563033612) (lf 164929563033612)) (node (lf 123709085556881) (lf 8265123246295321624660) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192058031) (lf 8560009907512451268628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 119856096297018) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1008926169741606940) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040033) (lf 8634103170363527299168) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 7305649331493499338784) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 1144031961552699403) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 8486511180285328752694) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 8781343808202534502408) (lf 15101321377) (lf 15101321377)) (node (lf 3162395) (lf 1071957877524906022) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 1035911484024504344) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 1035951066443415616) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257893) (lf 6051207673089068548108) (lf 15638257893) (lf 15638257893))) (node (node (lf 385055) (lf 1143997877296545816) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1116992771199516700) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 9150611997831264501844) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 8191075027137100775446) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 116553870213127) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 1117018059967332380) (lf 12416639129) (lf 12416639129)) (node (lf 120410617757850) (lf 9372063007504822370404) (lf 120410617757850) (lf 120410617757850)) (node (lf 140204310388927) (lf 855785095008075808) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214830107) (lf 1117015861950873696) (lf 2214830107) (lf 2214830107)) (node (lf 125908377247941) (lf 119852807749690) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 7674584199774221926408) (lf 15772475619) (lf 15772475619)) (node (lf 3457321) (lf 909828291207708714) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 3288653861) (lf 8265060162915189489688) (lf 3288653861) (lf 3288653861)) (node (lf 7449747535) (lf 1144050653250650176) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 828753600296828940) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 117657073008668) (lf 1695903) (lf 1695903)) (node (lf 16107577518) (lf 117653516058652) (lf 16107577518) (lf 16107577518)) (node (lf 12618104422856248672278) (lf 8855419057754612645974) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974947) (lf 936849887629803542) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 136348770959424) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 1026920777309962294) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 8781280757807751200776) (lf 69825498701911) (lf 69825498701911)) (node (lf 3482023) (lf 828759099465662500) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 1053968765970890854) (lf 6375858207) (lf 6375858207)) (node (lf 14027382981) (lf 1144030862041055290) (lf 14027382981) (lf 14027382981)) (node (lf 127558718603460) (lf 7010528434717234380808) (lf 127558718603460) (lf 127558718603460)) (node (lf 3391803) (lf 7305793455477668479024) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1140924421) (lf 3473785) (lf 1140924421) (lf 1140924421)) (node (lf 58827831861283) (lf 9371909843336049639448) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 9371927886321861476428) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574767) (lf 6493929535256949604372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 12013838485) (lf 1117004865827602460) (lf 12013838485) (lf 12013838485)) (node (lf 135804116066455) (lf 8412724223781565628506) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 828753601236353050) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 1035944471588290644) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028256) (lf 8265060179407863906358) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612367) (lf 7305586267904576503816) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211535) (lf 8191120071929467584550) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777233) (lf 1117024658312331376) (lf 53328528777233) (lf 53328528777233)) (node (lf 1908945) (lf 1080989262411497530) (lf 1908945) (lf 1908945)) (node (lf 128108608643239) (lf 1071957875511640072) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 1071965575314260038) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1071971072872398928) (lf 90117)) (node (lf 87046200935750735069642768) (lf 1144050654123114616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 1117021358502264890) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 8781505937789120135176) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10268844169) (lf 3416479) (lf 10268844169) (lf 10268844169)) (node (lf 128654538793098) (lf 9371927857734559154200) (lf 128654538793098) (lf 128654538793098)) (node (lf 12396716473473078755344) (lf 9150593979034708475980) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826438291503) (lf 6272586620770541846548) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 101167016476820) (lf 1035944469373550620) (lf 101167016476820) (lf 101167016476820)) (node (lf 14430150809) (lf 9371954915616207143002) (lf 14430150809) (lf 14430150809)) (node (lf 7986798647) (lf 6494019610548032061466) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462601) (lf 1117009265149542484) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033730115) (lf 8265096208204882935862) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 8781325793804024987656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178773) (lf 7674638259462424887334) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 7527091320773662916632) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 1080980466318344256) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5167620109) (lf 963853892201398296) (lf 5167620109) (lf 5167620109)) (node (lf 4228259887) (lf 100059450884124) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 9150566961834990714964) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411994799) (lf 855785094202769428) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 126450682773515) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1117012562409111580) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 25233924214) (lf 828753601639006240) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590831888008332066826) (lf 1080983766665396314) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 9371972910223507357750) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 828750301493461000) (lf 6913040483) (lf 6913040483)) (node (lf 3326235) (lf 7453376409769309945894) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 6912598055) (lf 918817891968090136) (lf 6912598055) (lf 6912598055)) (node (lf 112713566560397) (lf 1035953265466703936) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 828747003226963980) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187975) (lf 100064886702108) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 117653516009500) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 9371981933915436531796) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 7010510428015306260502) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47830836371475) (lf 123154362794048) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638576050203) (lf 1144040757645852700) (lf 34638576050203) (lf 34638576050203)) (node (lf 745501) (lf 9150666053121420951658) (lf 745501) (lf 745501)) (node (lf 140204243140798) (lf 999900283084193824) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1946329101) (lf 1035953265466703883) (lf 1946329101) (lf 1946329101)) (node (lf 56630687883331) (lf 954875276826345530) (lf 56630687883331) (lf 56630687883331)) (node (lf 8634112179769926238370) (lf 6494001586253917896712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309867) (lf 8781541985277836836906) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046750217) (lf 9150503878454858579992) (lf 7046750217) (lf 7046750217)) (node (lf 7449731143) (lf 8634031101774372962380) (lf 7449731143) (lf 7449731143)) (node (lf 130857655943338) (lf 7453250294686092181516) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 2214731789) (lf 131950724382748) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 128649974513692) (lf 3959873587) (lf 3959873587)) (node (lf 14967038151) (lf 9150593984532266614870) (lf 14967038151) (lf 14967038151)) (node (lf 2023651) (lf 8560289131788860375062) (lf 2023651) (lf 2023651))) (node (node (lf 7896026205551489900678) (lf 1008918475777507404) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 96114251522628260181950494) (lf 954863182198341686) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424395685918) (lf 7453151213295266594824) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211529) (lf 8781442902787499622436) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 1117019159478976523) (lf 10671579287) (lf 10671579287)) (node (lf 15638077639) (lf 1026940568519524410) (lf 15638077639) (lf 15638077639)) (node (lf 1892455) (lf 7010555456314998652936) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 8560289146082511536176) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 8781695123058330501190) (lf 155659)) (node (lf 88521290481808) (lf 918817891967795224) (lf 88521290481808) (lf 88521290481808)) (node (lf 99740291179273090748661770) (lf 954875276826345536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 8781541966586139164680) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 3288686605) (lf 8855446045267516456984) (lf 3288686605) (lf 3288686605)) (node (lf 15101206735) (lf 9150621000632472748108) (lf 15101206735) (lf 15101206735)) (node (lf 110621361574202983892762670) (lf 6051252713483388846100) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1204243) (lf 1080963973643681803) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 1144030862041055260) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761433) (lf 8634112174264247173210) (lf 1761433) (lf 1761433)) (node (lf 16712130775) (lf 1044936278955327514) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094446217) (lf 1026938372113596502) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235326147) (lf 8486466144289054965814) (lf 15235326147) (lf 15235326147)) (node (lf 9371950412022486253726) (lf 6493947543058389352456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3244383) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 8633895965198249279512) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 1026938369496236096) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032807) (lf 7305577262904345001996) (lf 8121032807) (lf 8121032807))) (node (node (lf 918813498284261508) (lf 1008889888743620632) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468971) (lf 963870381587218460) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 8634085149367948017748) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 5903651740395191353366) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046450943836164) (lf 131950724382778) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 1053965465221333020) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 9372063005305799114848) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905708339384) (lf 6494019613846566944800) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 86871821664394) (lf 1026943869403299936) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182403) (lf 9150639002936354357302) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 8191075019440519381000) (lf 7181492323) (lf 7181492323)) (node (lf 3277089) (lf 828759099868315690) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 1035911484024553496) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968260748) (lf 1144039658134208576) (lf 114362968260748) (lf 114362968260748)) (node (lf 1925227) (lf 6125039685380314759180) (lf 1925227) (lf 1925227))) (node (node (lf 1302667) (lf 4295196679) (lf 1302667) (lf 1302667)) (node (lf 4362477615) (lf 126450682773532) (lf 4362477615) (lf 4362477615)) (node (lf 14295916693) (lf 9150666041026793046100) (lf 14295916693) (lf 14295916693)) (node (lf 132507191877809) (lf 828759098526138390) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517438318590189256710) (lf 126452897726528) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414162721943142426) (lf 1117024657037197340) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 696397) (lf 5534653800828964536328) (lf 696397) (lf 696397)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 1117018060974129252) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511622) (lf 1117004865827602490) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603338648727339044) (lf 7453232278088559411208) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457325) (lf 909828291610361904) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 7046832137) (lf 8412670144302153367576) (lf 7046832137) (lf 7046832137)) (node (lf 14966989007) (lf 9150548943038434689100) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 8560081960708442816524) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 139647305891868) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 954875276826345500) (lf 1466515) (lf 1466515)) (node (lf 16577650839) (lf 8855473100950141190230) (lf 16577650839) (lf 16577650839)) (node (lf 1859763) (lf 6272613645666841002010) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 1080976070084001868) (lf 13745439023113) (lf 13745439023113)) (node (lf 139650796011694) (lf 1035927976698970166) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202833862875) (lf 5903633718300100444168) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178765) (lf 8560226089090658467876) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 1144040758518464614) (lf 14966579351) (lf 14966579351)) (node (lf 15637995657) (lf 1026943867054456890) (lf 15637995657) (lf 15637995657)) (node (lf 56631493189671) (lf 8781442887394336833544) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440961) (lf 909831590682116158) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 1008889885857382424) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129206509478091) (lf 1035940071326974016) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266394310) (lf 8781650052977196253192) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269899) (lf 123154362793995) (lf 1269899) (lf 1269899)) (node (lf 164929965735972) (lf 8855464059666025971736) (lf 164929965735972) (lf 164929965735972)) (node (lf 16174948557) (lf 9372026965513663807564) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 828750302298767380) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 1144014369970962486) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1080981565829988380) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239449) (lf 9372026973210245202010) (lf 15101239449) (lf 15101239449)) (node (lf 17114783927) (lf 6493992592248802672672) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780617) (lf 1080981567642140758) (lf 10805780617) (lf 10805780617)) (node (lf 14161633475) (lf 8855419040162426601526) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 7453178234893030866952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 936849888703545382) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 918817891968040984) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1080983764853276736) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098345) (lf 8559955859918876213260) (lf 8121098345) (lf 8121098345))) (node (node (lf 253969) (lf 1080947482781679640) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 1035927976698888220) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 8486529211176512684116) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762365821102) (lf 6125039690877872898070) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295441557) (lf 139646432919563) (lf 14295441557) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 1035953265466703900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244874) (lf 9150639028225121796196) (lf 122060489244874) (lf 122060489244874)) (node (lf 1720444884563640382) (lf 7674638256163890004000) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 981871590588432522) (lf 1053965467167572064) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369674949) (lf 112155286831162) (lf 15369674949) (lf 15369674949)) (node (lf 15772459235) (lf 828752500516749320) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 7674638261661448142890) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3260783) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1143997876692058136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 1117021358502264896) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545428901930) (lf 7305631306099873546252) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433735) (lf 112159514787868) (lf 1433735) (lf 1433735)) (node (lf 7583834161) (lf 139646432919580) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 8412697199984778100822) (lf 1761367) (lf 1761367)) (node (lf 1085498367650955440) (lf 855785094336987158) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 100615582834835) (lf 131948912050187) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823350956091) (lf 954863182198292534) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 7010393326728413020168) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 1144039659006836836) (lf 6375596059) (lf 6375596059)) (node (lf 15503909063) (lf 1053958868151468090) (lf 15503909063) (lf 15503909063)) (node (lf 128108474425509) (lf 8781397851398063046664) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424567) (lf 7305766433879904206896) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 3959775267) (lf 8486466127796380549144) (lf 3959775267) (lf 3959775267)) (node (lf 16040714443) (lf 8634058123372137234508) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 7674737324360576057356) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436219409) (lf 100059853537291) (lf 5436219409) (lf 5436219409)) (node (lf 12416606373) (lf 1035940071326973980) (lf 12416606373) (lf 12416606373)) (node (lf 135804653068487) (lf 9150666042126304673878) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523817079) (lf 7305631313796454940698) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261021641035644936) (lf 1008922873824018516) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1144019320927797406) (lf 1144014369366474806) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862815) (lf 828744803935240200) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293453) (lf 7010528451209908797478) (lf 3293453) (lf 3293453))) (node (node (lf 35736342749209) (lf 1144042957273284714) (lf 35736342749209) (lf 35736342749209)) (node (lf 1908933) (lf 1117015860944044090) (lf 1908933) (lf 1908933)) (node (lf 108203214755541699262988326) (lf 936849886690279432) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178821) (lf 1071964475802632260) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 1116976278524887064) (lf 2885984291) (lf 2885984291)) (node (lf 129206509461699) (lf 1008922871206674496) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870068535266164902) (lf 5903624713299868942348) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1946296333) (lf 819738698689216523) (lf 1946296333) (lf 1946296333)) (node (lf 164929965686796) (lf 9150620972045170425880) (lf 164929965686796) (lf 164929965686796)) (node (lf 132505178579089) (lf 8412697198885266473044) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735759) (lf 828753600833699860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 123154362794042) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1026940568519524380) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843353) (lf 8855464099248444571744) (lf 1843353) (lf 1843353)) (node (lf 9372063017957162926262) (lf 7674584212968361459744) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 1008926172627337306) (lf 1269787) (lf 1269787)) (node (lf 11953868503918561476612) (lf 8855446061760190873654) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025113761) (lf 6051252706886319079432) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 7305766428382346068006) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3539301) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 1053925882802421784) (lf 15369281669) (lf 15369281669)) (node (lf 5436448781) (lf 1053965465221333056) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803303) (lf 828744804203675660) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 647199) (lf 1143997876691730443) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1144014369366392860) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 9371972926716181774420) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8560009908611962896406) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238247673875) (lf 116557292929088) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711622839) (lf 1144039658134208540) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 9150639029324633423974) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310257855) (lf 882806692772347936) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 123151745286202) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 8191093033839028895752) (lf 15504007363) (lf 15504007363)) (node (lf 3522857) (lf 936849888971980842) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 8412634115505134338072) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 7453232280287582666764) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 119856096296988) (lf 1695919) (lf 1695919)) (node (lf 131953275027600) (lf 119852807749660) (lf 131953275027600) (lf 131953275027600)) (node (lf 103367511432038389123694614) (lf 9150566962934502342742) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974899) (lf 999900282413105174) (lf 974899) (lf 974899))) (node (node (lf 118209782210711) (lf 139646432968715) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576148527) (lf 1035927976698921014) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701855) (lf 5682263782215928414216) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 7010555471708161441828) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 1080990363466727526) (lf 10805829787) (lf 10805829787)) (node (lf 1630405) (lf 981902372551442490) (lf 1630405) (lf 1630405)) (node (lf 127558718603428) (lf 7305676339897124077576) (lf 127558718603428) (lf 127558718603428)) (node (lf 3473723) (lf 7674737344151785357360) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1677795333) (lf 3506553) (lf 1677795333) (lf 1677795333)) (node (lf 90068884532267569981440010) (lf 8265123213309972791320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 8412724216084984234060) (lf 1712209) (lf 1712209)) (node (lf 69826438324327) (lf 828744804740546580) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14026940557) (lf 981884783653765174) (lf 14026940557) (lf 14026940557)) (node (lf 1515685) (lf 1144026463994478620) (lf 1515685) (lf 1515685)) (node (lf 9076798001593970114710) (lf 8486511200076538052698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 7010510430214329516058) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 1035944469373550603) (lf 10268893333) (lf 10268893333)) (node (lf 1441187619047604256) (lf 8412634131997808754742) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612319) (lf 7453160220494521352200) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244303) (lf 8781415882289246978086) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 1144046255808168048) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712265) (lf 1117018059967332410) (lf 1712265) (lf 1712265)) (node (lf 135805726957799) (lf 7305766411889671651336) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 936859785516154954) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 1044957171689521246) (lf 155653)) (node (lf 87046201075363972919820304) (lf 819738698689249304) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829174317131) (lf 1117024657037197370) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608413863) (lf 7453376393276635529224) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128654337392778) (lf 8412724187497681911832) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448525) (lf 9371954907919625748556) (lf 14027448525) (lf 14027448525)) (node (lf 110620845065368920025317422) (lf 828747003763834900) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071633) (lf 1035927976698888203) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 1053958868151468060) (lf 1499191) (lf 1499191)) (node (lf 1843415) (lf 8855464095949909688410) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 828759098794573850) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893321) (lf 981902375571374166) (lf 10268893321) (lf 10268893321)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161194654) (lf 5903651732698609958920) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195157) (lf 8191147093527231856678) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 7822239225953552613400) (lf 15235063971) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 1117009263874179136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7047274597) (lf 828743704692031500) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000833945388945089052676) (lf 1008889885857349639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 100059853537308) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906966672) (lf 9371927890719907987540) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773485263) (lf 936849887495585812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7748434236364146507923) (lf 126453166161978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1144034160575987740) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107521051) (lf 9150639026026098540640) (lf 6107521051) (lf 6107521051)) (node (lf 25233924200) (lf 7674593220167616217120) (lf 25233924200) (lf 25233924200))) (node (node (lf 85232590957989897477251082) (lf 1117012563684425818) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15369543875) (lf 8855473083357955145782) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 7010483398720960593928) (lf 7181475939) (lf 7181475939)) (node (lf 3178785) (lf 8781559997477323096102) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (node (lf 6912663591) (lf 981868287690801176) (lf 6912663591) (lf 6912663591)) (node (lf 114912724033677) (lf 1053967664244621376) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016101) (lf 7010456379322219577356) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302673) (lf 3892543495) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 119852807700508) (lf 16040583343) (lf 16040583343)) (node (lf 5704818709) (lf 8855491114249139077204) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792662138928) (lf 8191102048734865047574) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 47832446984211) (lf 123151745286155) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414164371814629418) (lf 1080992560946429980) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794709) (lf 9372063010803357253738) (lf 794709) (lf 794709)) (node (lf 140203706269886) (lf 1044936279357980704) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1302559) (lf 1035953267949748324) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 981896874993221690) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 828753600028393480) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 855785096081817648) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 3288637449) (lf 9371864807339775852568) (lf 3288637449) (lf 3288637449)) (node (lf 7449862223) (lf 8855392030659290234956) (lf 7449862223) (lf 7449862223)) (node (lf 129207784521898) (lf 8560054939110678544396) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288473613) (lf 136347495137291) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 131948912050204) (lf 3691405331) (lf 3691405331)) (node (lf 14967038103) (lf 8855464093750886432854) (lf 14967038103) (lf 14967038103)) (node (lf 2023635) (lf 8781695096670051434518) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551422750854) (lf 1008918476045942860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200551833775) (lf 981884780365217846) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658223678075989245982) (lf 8191020976244990836744) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227913) (lf 855785095276511268) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 14027382921) (lf 1080983764853276730) (lf 14027382921) (lf 14027382921)) (node (lf 61029942616135) (lf 7305703361494888349704) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 8781695110963702595632) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 8781650092559614853200) (lf 286731)) (node (lf 1008894837821472912) (lf 954846689523630104) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99740291233317385788735498) (lf 981896874993221696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941383) (lf 8191264170624869285896) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 3473791) (lf 352267) (lf 352267)) (node (lf 2885984269) (lf 9150593950447406153752) (lf 2885984269) (lf 2885984269)) (node (lf 16174948559) (lf 9371981929517390020684) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090855) (lf 6125039689778361270292) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 1080963975456096310) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 981902372551442460) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711868569) (lf 9371981937213971415130) (lf 16711868569) (lf 16711868569)) (node (lf 16712130743) (lf 8191210137324945391642) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876937) (lf 1035945571099918422) (lf 10268876937) (lf 10268876937)) (node (lf 13624729795) (lf 9371909859828724056118) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 828747002958528520) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 9150404799263056248856) (lf 12013887651) (lf 12013887651)) (node (lf 5436448843) (lf 1117010363385823296) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642341) (lf 7453151215494289850380) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112159850864778) (lf 1035911486239457304) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228243495) (lf 981884780365135900) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8855446078252865290324) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762366017742) (lf 6125012669280108625942) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876947) (lf 136348502523962) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 1080987063388209180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 8855473108646722584676) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 828759099197227040) (lf 2089087) (lf 2089087))) (node (node (lf 981871590588432522) (lf 1026943869671735392) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295867589) (lf 9150666024534118629430) (lf 14295867589) (lf 14295867589)) (node (lf 6913024067) (lf 8560009900915381501960) (lf 6913024067) (lf 6913024067)) (node (lf 3326241) (lf 7010555475006696325162) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3539307) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 1053925882802470936) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713499443340) (lf 1117019159478976576) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076604459) (lf 6272613637970259607564) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 9060220956) (lf 1433739) (lf 1433739)) (node (lf 4362477615) (lf 128649974464540) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 9372026969911710318676) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 7010555464011580047382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546404981246148614) (lf 126450682822667) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1144046255204073500) (lf 1564735) (lf 1564735)) (node (lf 696349) (lf 5682227753418909384712) (lf 696349) (lf 696349)) (node (lf 3195139) (lf 7674593222366639472676) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 1117018059967332363) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 981901273039798330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 7674593206973476683784) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522861) (lf 936849889374634032) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 1333122667527847972) (lf 8043744270026546003992) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 16040730831) (lf 8265123241897275113548) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 855785093665898508) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957257) (lf 100059450884107) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 981896874993221660) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 9150621006130030886998) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 6493974574551758274586) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 1117004867103031372) (lf 18143619768329) (lf 18143619768329)) (node (lf 139650796011678) (lf 1053942375476887606) (lf 139650796011678) (lf 139650796011678)) (node (lf 123710025195679) (lf 6124994647185017716744) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195149) (lf 8560289139485441769508) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 1080992562758418538) (lf 14966841503) (lf 14966841503)) (node (lf 1712325) (lf 1035951066443415610) (lf 1712325) (lf 1712325)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 936853188446388286) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 123156108083344) (lf 1026904284635299864) (lf 123156108083344) (lf 123156108083344)) (node (lf 120410282221763) (lf 1144026463994478656) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394278) (lf 8781695088973470040072) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1400971) (lf 83571943637016) (lf 1400971) (lf 1400971)) (node (lf 1351106279309082636) (lf 9150611964845915668504) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 14027432081) (lf 9372062994310682837068) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735783) (lf 7010483405318030360596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094675) (lf 1144014369366392843) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1117010363385823260) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040021) (lf 9372063002007264231514) (lf 2040021) (lf 2040021)) (node (lf 16577781975) (lf 828752502127362080) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 1117010364392734806) (lf 12416458905) (lf 12416458905)) (node (lf 15235375299) (lf 9371927874227233570870) (lf 15235375299) (lf 15235375299)) (node (lf 6510223393) (lf 7674539163777948139528) (lf 6510223393) (lf 6510223393)) (node (lf 3326231) (lf 999900283486847014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 303109) (lf 1008889885857628184) (lf 303109) (lf 303109)) (node (lf 5167996941) (lf 1144034160575987776) (lf 5167996941) (lf 5167996941)) (node (lf 132506789404901) (lf 8781316788803793485836) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 385041) (lf 1116976279532273688) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1053942375476805660) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8634103163766457532500) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762097385646) (lf 6493974572352735019030) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295408773) (lf 139647305891898) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 1053967664244621340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244826) (lf 9150666049822886068324) (lf 122060489244826) (lf 122060489244826)) (node (lf 1720444884563509310) (lf 8191147090228696973344) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888236565) (lf 1080987064931844192) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295801989) (lf 116553870213178) (lf 14295801989) (lf 14295801989)) (node (lf 15369789635) (lf 7305649318299359805448) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 8560081977201117233194) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 7822338305145354944536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 1117024657037197376) (lf 5436465223) (lf 5436465223)) (node (lf 1630361895557480490) (lf 7010501415318493364236) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 116557292929052) (lf 1695879) (lf 1695879)) (node (lf 7583834161) (lf 112155286831132) (lf 7583834161) (lf 7583834161)) (node (lf 52232641470535) (lf 8486484176279750525014) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507124760752) (lf 891813891356016662) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615985504407) (lf 131950724382784) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356211759) (lf 981884780365168694) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 7453115184498247565320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1053968765702455398) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 1080980466318344250) (lf 127008023044291) (lf 127008023044291)) (node (lf 125909316706469) (lf 6494019600652427411464) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 8560145030894435418160) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 7181131819) (lf 8634040080386325397528) (lf 7181131819) (lf 7181131819)) (node (lf 14966972615) (lf 8855419052257054507084) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 5682272796012252938260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 918834388870463542) (lf 9731940489) (lf 9731940489)) (node (lf 1466533) (lf 1053954470104891420) (lf 1466533) (lf 1466533)) (node (lf 122609976533143) (lf 9372026971011221946454) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 8191075029336124031002) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929301) (lf 1008922874092453972) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356162593) (lf 7822338321638029361206) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612375) (lf 7010438362724686807048) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326221) (lf 7305676356389798494246) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732825) (lf 1117024658043895920) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613961) (lf 1144037459110920250) (lf 1613961) (lf 1613961)) (node (lf 131407277777123) (lf 999900281473581064) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195205) (lf 936857586492899398) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1143997876691763224) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 1026937269984591936) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42333143965709) (lf 83571943882776) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 9150638986443679940632) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 8486484175180238897236) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735727) (lf 7010510426915794632724) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 123154631229498) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1035947767908483100) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950489) (lf 9150612004428334268512) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 8191093047033168429088) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 1026940571136852058) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953940561512599404548) (lf 9371954895824997842998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101206689) (lf 6125039683181291503624) (lf 15101206689) (lf 15101206689)) (node (lf 3244315) (lf 7453340380972290916390) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 125355399856260) (lf 1080947480969297944) (lf 125355399856260) (lf 125355399856260)) (node (lf 5167947789) (lf 1080987063388209216) (lf 5167947789) (lf 5167947789)) (node (lf 16175145191) (lf 6051225687487578062860) (lf 16175145191) (lf 16175145191))) (node (node (lf 647215) (lf 100059182235655) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 4295442460) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8634112170965712289876) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 6125057705276382412822) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238650343447) (lf 116553870213131) (lf 30238650343447) (lf 30238650343447)) (node (lf 136901614297241) (lf 1053968763756265500) (lf 136901614297241) (lf 136901614297241)) (node (lf 794715) (lf 9150666050922397696102) (lf 794715) (lf 794715)) (node (lf 140203773386943) (lf 891813892027105312) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888187405) (lf 1117015862219309152) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 125351036977210) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 8560027915313891016712) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 1044936280029069354) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 8486421091800106762264) (lf 7046750245) (lf 7046750245)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 6494019602851450667020) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7600842271574581133446) (lf 123154631229468) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 131953275027600) (lf 123151745286172) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038163) (lf 9371927891819419615318) (lf 14967038163) (lf 14967038163)) (node (lf 811091) (lf 1044936278686892054) (lf 811091) (lf 811091))) (node (node (lf 6715326495144419672198) (lf 954875280248963148) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 1080963973643714614) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 5903624711100845686792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 7231916400593078714404) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 1080990361923141643) (lf 10805829783) (lf 10805829783)) (node (lf 15637995717) (lf 1080981565829988410) (lf 15637995717) (lf 15637995717)) (node (lf 1044961022799544484) (lf 7453250292487068925960) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522875) (lf 8560181059691454447664) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 1677860873) (lf 1677860873)) (node (lf 129204361715875) (lf 8412697165899917639704) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396644407632502292496) (lf 8486511192379956658252) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 61030076833871) (lf 8559964871516177481748) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 1008906381149601846) (lf 10805715081) (lf 10805715081)) (node (lf 1515669) (lf 981901273039798300) (lf 1515669) (lf 1515669)) (node (lf 15101255893) (lf 8634085152666482901082) (lf 15101255893) (lf 15101255893)) (node (lf 8523800663) (lf 7305658335394219212826) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929289) (lf 1080980467862077524) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926222913568) (lf 9150503894947532996662) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699579599) (lf 7674521149379438624776) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 828759099599880230) (lf 3260687) (lf 3260687))) (node (node (lf 35736342700049) (lf 1144046255204073483) (lf 35736342700049) (lf 35736342700049)) (node (lf 15638077577) (lf 1144039658134208570) (lf 15638077577) (lf 15638077577)) (node (lf 131407277777095) (lf 7453340364479616499720) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 1044946176573243466) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 1071984267011932264) (lf 548869)) (node (lf 87046201075363972919787536) (lf 83566776254488) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979623499) (lf 1144046255204073530) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 7674737322161552801800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 1053937981793255562) (lf 8486511163792654336024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709085573325) (lf 9150611993433217990732) (lf 123709085573325) (lf 123709085573325)) (node (lf 110621361578709332567638062) (lf 7010456383720266088468) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14027202705) (lf 1035927979182309430) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680295) (lf 1080980466318344220) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101255833) (lf 9150612001129799385178) (lf 15101255833) (lf 15101255833)) (node (lf 17114800375) (lf 855785094605422618) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 981902375839809622) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 8855392018564662329398) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 6125012661583527231496) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227925) (lf 8560081975002093977638) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8264961083723387158552) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 1144030862041055296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642343) (lf 7010429357724455305228) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112709673787525) (lf 1008889888475185176) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 918834384642424860) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 1044936278552674324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 128652189450298) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 1026943867054456860) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 9150666047623862812768) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712130745) (lf 8191102054232423186464) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590957989897410068490) (lf 1144034161448697946) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 9150620988537844842550) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 7231844327605877866504) (lf 6778806339) (lf 6778806339)) (node (lf 3211553) (lf 8560226090190170095654) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1008889885857677336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968260804) (lf 1080989262411497536) (lf 114362968260804) (lf 114362968260804)) (node (lf 16712081641) (lf 7305604284502109274124) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433745) (lf 3892543499) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 123151745237020) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 9150639019429028773972) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1657386792259289136) (lf 8560036930209727168534) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 47832447049751) (lf 125351036977163) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414164371814629402) (lf 1117021358502264860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794701) (lf 9372063014101892137072) (lf 794701) (lf 794701)) (node (lf 1148553160883421374) (lf 8560289137286418513952) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846491) (lf 1053967666459263076) (lf 2214846491) (lf 2214846491)) (node (lf 12027664488512300269574) (lf 1008918473160097850) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731139018789) (lf 7010510420318724866056) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 882806693846089776) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 7046832165) (lf 8043735262827291246616) (lf 7046832165) (lf 7046832165)) (node (lf 14027448523) (lf 9150539935839179931724) (lf 14027448523) (lf 14027448523)) (node (lf 1071985919098699946) (lf 828759097855049740) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 136348770959388) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 136347495432220) (lf 1499315) (lf 1499315)) (node (lf 16577650887) (lf 9150611998930776129622) (lf 16577650887) (lf 16577650887)) (node (lf 2023603) (lf 6051252716781923729434) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1035940071326973963) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 1008906378532094006) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195735) (lf 8559955857719852957704) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 936849888569327652) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 1144040758250029158) (lf 14966579355) (lf 14966579355)) (node (lf 1908935) (lf 1117012562409111610) (lf 1908935) (lf 1908935)) (node (lf 61029942616103) (lf 8191147077034557440008) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 882809992917844030) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 123156108132504) (lf 963853888912588824) (lf 123156108132504) (lf 123156108132504)) (node (lf 113813212455107) (lf 1008918473160097856) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805726941351) (lf 8560226073697495678984) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 3539327) (lf 614411) (lf 614411)) (node (lf 3288637453) (lf 9371954879332323426328) (lf 3288637453) (lf 3288637453)) (node (lf 132506252353743) (lf 9150639015030982262860) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 6272613642368306118676) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1008923970718318620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843413) (lf 9150639022727563657306) (lf 1843413) (lf 1843413)) (node (lf 17114783975) (lf 6125057710773940551712) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393365) (lf 1035945568885194763) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 8265123229802647207990) (lf 14161600707) (lf 14161600707)) (node (lf 6510338129) (lf 7010456377123196321800) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 891813892429758502) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 9371765728147973521432) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1008926169741606976) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161893) (lf 7674512144379207122956) (lf 7584161893) (lf 7584161893))) (node (node (lf 112159649513604) (lf 1035911486507892760) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449468967) (lf 1008906378532012060) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 7010456384819777716246) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295408787) (lf 136347495383051) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 1117015860944044060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 9150621013826612281444) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826438225983) (lf 7010555469509138186272) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119857371897994) (lf 1035951068658057312) (lf 119857371897994) (lf 119857371897994)) (node (lf 15369609413) (lf 9372026953419035902006) (lf 15369609413) (lf 15369609413)) (node (lf 6913024035) (lf 6125057697579801018376) (lf 6913024035) (lf 6913024035)) (node (lf 3211559) (lf 7231916403891613597738) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 1080947480969347096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114362968211596) (lf 1144040757645852736) (lf 114362968211596) (lf 114362968211596)) (node (lf 1630363545429098570) (lf 828750301761896460) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 4295196683) (lf 1695883) (lf 1695883)) (node (lf 532529) (lf 131948912001052) (lf 532529) (lf 532529)) (node (lf 14295802005) (lf 9372062998708729348180) (lf 14295802005) (lf 14295802005)) (node (lf 132507124957392) (lf 7305703369191469744150) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 84023517546408279848181766) (lf 126453166161984) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 1144050653250650140) (lf 35738356244535) (lf 35738356244535)) (node (lf 630813) (lf 5903588682303826657288) (lf 630813) (lf 630813)) (node (lf 3219847) (lf 8191102056431446442020) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 1117018061242564708) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 1008922871206674490) (lf 15503777987) (lf 15503777987)) (node (lf 1603338648727093284) (lf 8191102041038283653128) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359031) (lf 1044936280431722544) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 1333122667527831560) (lf 8265105198911463276568) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 13893198023) (lf 8412697194487219961932) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929839) (lf 936849886958714892) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288604689) (lf 100064886734902) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 1008918473160097820) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 9371981935014948159574) (lf 122609976631447) (lf 122609976631447)) (node (lf 135255098540210) (lf 828750302701420570) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619751945) (lf 1144026464867303500) (lf 18143619751945) (lf 18143619751945)) (node (lf 139650795946142) (lf 1080963973643763766) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202833862871) (lf 6272568599774962565128) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 8781695104366632828964) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1117021359509012586) (lf 1318945) (lf 1318945)) (node (lf 15638077637) (lf 1053965465221333050) (lf 15638077637) (lf 15638077637)) (node (lf 108203214782563847118798918) (lf 891813890416492552) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 999903583229689918) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1035911484024258584) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 963886874261880896) (lf 129206375243971) (lf 129206375243971)) (node (lf 8781695141208057757862) (lf 5534689831825006821388) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1663115) (lf 83572212072472) (lf 1663115) (lf 1663115)) (node (lf 164929965735948) (lf 9371972893730832941080) (lf 164929965735948) (lf 164929965735948)) (node (lf 132506252353741) (lf 8855401042256591503444) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 7305631310497920057364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 9328656442) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1144031961552699420) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745049) (lf 8486529217773582450784) (lf 1745049) (lf 1745049)) (node (lf 16577781943) (lf 7231862355198526914592) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 1117010364661170262) (lf 12416393353) (lf 12416393353)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 8191047997842755108872) (lf 15101321425) (lf 15101321425)) (node (lf 3490073) (lf 1044936279760633894) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 827429) (lf 1026904284635545624) (lf 827429) (lf 827429)) (node (lf 5436448837) (lf 1026943867054456896) (lf 5436448837) (lf 5436448837)) (node (lf 136904835916005) (lf 5682272791614206427148) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 1116976279800709144) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 1080963973643681820) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 8855464092651374805076) (lf 14698602707) (lf 14698602707)) (node (lf 9372022478413690945710) (lf 828750302432985110) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954846693886673028) (lf 112159514787904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 1080989262411497500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489179290) (lf 9372026978707803340900) (lf 122060489179290) (lf 122060489179290)) (node (lf 140204310388959) (lf 8560081971703559094304) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236557) (lf 1080987065200279648) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543813) (lf 117653516058682) (lf 15369543813) (lf 15369543813)) (node (lf 15369789603) (lf 7453223270889304653832) (lf 15369789603) (lf 15369789603)) (node (lf 3424553) (lf 8781442906086034505770) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 7896125281440327368728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 1144046255204073536) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 8560027917512914272268) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 116557561364508) (lf 1433759) (lf 1433759)) (node (lf 11879694480) (lf 116553870213148) (lf 11879694480) (lf 11879694480)) (node (lf 52232641372183) (lf 8634058128869695373398) (lf 52232641372183) (lf 52232641372183)) (node (lf 132506722107568) (lf 909828289865531414) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 118209782161559) (lf 136347495432203) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356211743) (lf 1008906378532044854) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701915) (lf 8190984947447971807240) (lf 69825498701915) (lf 69825498701915)) (node (lf 3449251) (lf 8560054952304818077732) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 1053968763756265483) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489704943750) (lf 1117009263874179130) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 828755799051681800) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 8781505959779352690736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 9150548914451132366872) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 9150566957436944203852) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574799) (lf 6124994653782087483412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715085) (lf 954863185621057590) (lf 10805715085) (lf 10805715085)) (node (lf 1466517) (lf 1080976068271767580) (lf 1466517) (lf 1466517)) (node (lf 135804653068439) (lf 9372062999808240975958) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 6272640667264605274138) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122774184073) (lf 1026937272601968724) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 8043699250522946633782) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099679) (lf 7231799291609604079624) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162383) (lf 7453250308979743342630) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777241) (lf 1117024657037197323) (lf 53328528777241) (lf 53328528777241)) (node (lf 15637979273) (lf 1035953265466703930) (lf 15637979273) (lf 15637979273)) (node (lf 128108608643271) (lf 1044936277747367944) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 1044943977549987910) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 819738698957897752) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 1035944469373550656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 6124985642184786214924) (lf 1908841) (lf 1908841))) (node (node (lf 5167521805) (lf 83571943931928) (lf 5167521805) (lf 5167521805)) (node (lf 3288719403) (lf 9150666008041444212760) (lf 3288719403) (lf 3288719403)) (node (lf 15101206673) (lf 8634058127770183745620) (lf 15101206673) (lf 15101206673)) (node (lf 140203773485287) (lf 6494019607249497178132) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161207443) (lf 125351036928011) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 1053962166686400540) (lf 105015642841255) (lf 105015642841255)) (node (lf 2039961) (lf 9371972933313251541088) (lf 2039961) (lf 2039961)) (node (lf 206716307161192) (lf 8560027928508030550048) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50031738724379) (lf 1035947767908483083) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940565911115702276) (lf 8486529194683838267446) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123709957996704) (lf 6272613635771236352008) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277083) (lf 8191210143922015158310) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1116976278525132824) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1117015860944044096) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 6125012663782550487052) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 100064618266652) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 112155286781980) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 8855473099850629562452) (lf 14698569875) (lf 14698569875)) (node (lf 62129856716849) (lf 6494001593950499291158) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836387863) (lf 117656804573248) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 1080990361923141660) (lf 16711622809) (lf 16711622809)) (node (lf 745557) (lf 9372026979807314968678) (lf 745557) (lf 745557)) (node (lf 140204243271902) (lf 909828290536620064) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214830101) (lf 1144037459715145824) (lf 2214830101) (lf 2214830101)) (node (lf 8412670172895966150788) (lf 136347495432250) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 8781388844198808289288) (lf 15772442819) (lf 15772442819)) (node (lf 3195179) (lf 7453340383171314171946) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 3288653833) (lf 8633995044390051610648) (lf 3288653833) (lf 3288653833)) (node (lf 7449731147) (lf 8412670172889455689804) (lf 7449731147) (lf 7449731147)) (node (lf 130857656139978) (lf 828755799320117260) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187857) (lf 125353654517788) (lf 1187857) (lf 1187857)) (node (lf 131953275027600) (lf 125351036977180) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134471) (lf 8412724221582542372950) (lf 14430134471) (lf 14430134471)) (node (lf 811059) (lf 8191210135125922136086) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 954875280517398604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 96111964126363120197550110) (lf 1116992771199549494) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418591) (lf 6493920521460625080328) (lf 69825364418591) (lf 69825364418591)) (node (lf 3383707) (lf 7305703376888051138596) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 1080990363735162982) (lf 12819112095) (lf 12819112095)) (node (lf 13356277897) (lf 1117010363385823290) (lf 13356277897) (lf 13356277897)) (node (lf 125909249589412) (lf 8191120055436793167880) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162431) (lf 8781541988576371720240) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95668988559498) (lf 8855419023669752184856) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396716465226540220432) (lf 8634085144969901506636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 61030076833839) (lf 6051225691885624573972) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 1008906378532012043) (lf 11879456905) (lf 11879456905)) (node (lf 12416491669) (lf 1008922871206674460) (lf 12416491669) (lf 12416491669)) (node (lf 1761493) (lf 8855446081551400173658) (lf 1761493) (lf 1761493)) (node (lf 8523800631) (lf 7453232287984164061210) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715631349911) (lf 1080980468130512980) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 9371864823832450269238) (lf 1597507) (lf 1597507)) (node (lf 140202699579551) (lf 8191029983444245594120) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293455) (lf 7010555472807673069606) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293657) (lf 1144050653854679160) (lf 53330676293657) (lf 53330676293657)) (node (lf 1908873) (lf 1117019159478976570) (lf 1908873) (lf 1908873)) (node (lf 131407277777063) (lf 8191210127429340741640) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 999913478834339920) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p36312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b604880ac82c301c40b0415f80e2057a0d6c093035906ae04981aa8363024c0d8516d858a436a6b1c07103ba05fc0ae47b39ac606ec6aa417583ba01c40ba87b2a2d7022c08781b5034145a62df80368f97218c3e5516783ba082a054c0910151448603881dd02fa4482820c59b2081459602c9163812203dc054516183c21664106515f8b3a083a1ebc07507ad45762cc820ea2b7161c2c49159896e14e28abc68f0e891f8e41787e29daf3e441848ed6901b1f94406505580a64152042c0510109455624984468f3321fc3cc51538126079c8a5515183ba0372813c21f04791efe3df827a8efb025481340bf8efa02fa8a7c05320714536083846901b9452e083914988d603728a3caa306b22af2890c15d003a4372042c17701091e3e094878990aa1e223bdc067017e019c3bd886f0f1e44840a451458d7e11fa8a1c3750401450604690cca27f1d443b0513d80ce023c3aa912aa2771e6c3fd5139870a448a89bc7fb100f220440350af812a0acc06e4423812e108a3fec0bf215e052a3bbc0bf0eee1dec43f886f0ec21ff403f8007078d44d61928372884f025c213513380e60ad406e512f83a2022c89751318b1a1202897c11106124332896c0c905bd00a60148426a257114c0338385079144a603383c8a24f203c23f4029805203723c0c781017d4496033816d0295448e326840ca2430c14127511f8b2640ba88ec7651025446e3aa83ca90d31ddc05f47b5910621a437047738ee61ed288cc3390661445e033804100fd44562c98480a2271ae416f511186a62d523f0c8550fc1443e36682daa13f005c05f909f0e991f0e41787c2850f0254143510d85721ada885c07103d613940af47f790de1fda401c7e51005442636482de8ef31de405f50a1868602fc85081a0a05f02fc240902f0eed441e15c86cea20b00f403380e9036a01fc881c78502514406875837ca14f087c85350ff8eca1dba87ec5551a3d42260399088a1f7079415b836ea1f31c8487bc26d0f7221e287ac2cf06f943ce1a98376a1e322243ecc8830fb143be40c87e50ee91dce4178772a1db03e416b50c7812203e486350eb90ea1faa874c2b5049d1ee643187b8a11f02fc847807ea1130ad484447218de61c82410c8831041439e16a837690eb21dc43a477f8efe02fa3ebc3770ebf1d7c3eb50e58dfa156439a50e383ca0dca870c6232045437e07b90aa910b221c442907c8f0b1e144408762a1bb03f40be8084a1b711b406e50d988f2161a861c0f52185423606280cb2119435e03881e90632057286ac19121a703f410547bf817e427c3df47bd90fe1ef2868c21d0bda091a3d8c86f0f61433e3d4876590de1d92866c069017e42bc0a850cb910e1f5a864c1050b3a084a3b6c8810ed9431e02c80a8a18b22043df50c38122013c0544755900602fc3aa8780a1831dec05f50bf817e0f243bd90bd90de1ff285dc7b5105e200285cc38509ae0f3285bc097216b119c06e50b3a15e02fa856d0ad017d42c6437878ea15f1e3c437877aa15b1df43008148a1570244846478b90fe1e2a3a7c0690e9d42a605f908fa11e1d82853c2c1214b01cc18b824e8f3f21543cf50a3839e05223fcc06f01091e6e440879a850f0884143475190fe1fe23a5c45500da074c05f87770ef61d2c3a8880f0ffa11f42aa83c6a1431e6c84fc8810ef106be04981aea13b031416b474f822202fc3bb87790ef61d2c3a787510f4a1e6c3c78203034615540a547b3822605723c8c79110aa1eca84dc78b10fe1d8284cc20102521e9c84bc8810f09424604a9090a093025c82447538ea61ed284ac889108f220c42350938f6a02fc3a9877ea1230af414141b38126046c0d9508f90fe1dda846c0570151422e03982c12113087c127508786761caa430c0730582087c12847598eb22182842d01d0e3d420e23d8446a043024c0d9436d8de640821b5c36d01ae0daa3eac6950e811d763ae87d4a10308a411586eea0ff055c199507d8de61cd2836d06d0fad1d5e43a87570fd60dda83dc1ed06de036c2c45079844a00da3afc75f0fcd41de1108059047941d637f8734a0e70de418790718fce1f3e44387cea0df050418747978e0e1d023adc75b0f2d41b64438870a0d7040c16b47d38eae1f4c187481d910e2072834c6ef20cf00c401985c2a0cb0af413f506385760a02830c3b9088d417e1cd80170fe621fc3a4505d8832111a82dc6ff06b20c3282cc22104fd415e27a84ed0249415603780ff010940ae1c6902aa0a7025c237838d084d4146633863118bd1f7e43f87dea09f032406c820ca09b1ffc300c8550f2117de2fb86010ddd412e06780d5006d089611182250ddd41262388426a08f1b3c36b82b9208b11e406e504382321302820c46b207f07842c1503d85f21bba81dc0fd03ba05f4106503981fa01bc0c88084905321fc414421581860344108420f842a0314107503781ae084281ac10305bd40ce23e90318ff240be43f880ea05b0ae435a502b812e11bc20f4585812e0e1c81545818b0a03642c0502b887e119c20f5029847608e401b5027857e0a0a812c22704fd408e39085cb106b21cc24fc8831069122e245849f01b94086390901f8e664076438901b910e221280cc6f70e4506b609181aca02f1be43915015896612d401b501385a61b1a808c2e3069e0d12807c2d30525) (ReplayFast.packedGroup 6 0x488e25689e9104b1bcc39148238b6e16d401b456f896214ca256c4ad104a1f2c2b7920913b915be90989b11046267c2b5856e9047208c4ee84ad104a1f2c904c089011a0b4414b4823a412484c4d884ad104a1f2c044808d0a82259c24b86d5058e0a5a2b7d209095a208c43a856f0e7d48262568825109648224a6c1e5035512b625688e0920b1a7406e44ad895a15344bd456f8e261c1c482901713c512b690989b1095a488c3a1834d0ade167c0f784fd0a2225344c789e30dee489e3919225a1d60de22b7c8e10ade484c90f89b0a44715bc90989b1095a488c9048745093a167c36a81df0a264762911c70713c61bc4910d20f1091487e24b854f12cd485e23d865383de167a2b7d213136212b43298923133e15bc90d8966a41b0b4c14b456f883214dc90b8532895b022c04785530ad615bc4cf898f095a14a2329d20d0ca61b94299921d933e248e2a188e08ca7275c045808f011a1d0c39f834d0cd2194c42687dd0692248a906c9d7241a1d0c39f8473058a1ac2906c6f10e0e278c39188730fb2211c906521b8a9e238290cc399088d485e3728743242b07948f2520d811e023432a86df241a248a909c54911c148462d985daa417023c046920aa41f21d4391520d811602341a55209811e0234334868f2411482e2d28654a413194c4eb520788e61ac2902c7110e8d3c3604880f701b93b7e02d80aa86c70d0c1b14eb18846109c1c3844e9d5f3abc0e78ede9d5f3ac475781d71e193ac60ea81d103b23ac22cdc1050b353b7e0e981d11dbd480e0f081052291480603484d710c641340a851ff8b72197a1afc2a306ea1dfc3f1835ea3fb01041e491fba27e01fa8fcc2b7221d47de15c86cb08da1ac28fac1e3023606aa0d6c52d035947ce35d85e50d0947c609081aaa3df07541848148a3db12dc2b38532a3d713940b251e9822a479e0ed81aaa3cb06ac0d781230a6546460819190a2d317048b451e38066045c08c83d723c3181c30686eea3bf1cb42c551dd8b861bba8edc16723b3040c10551d781ae082a8eac6cb05bd4286389873e8723040c10580d705ad0e3e1c8838f0ddd005604682a90f7e1e0400a8803078d3fae04682a921411efe04682a906861efa76bced71fd5474e34d873ea13b035c84e51d181fe0b5a887c107221d473e23a83d6a39b115c41851cb81f242aa8e4c03b00fd471e388856f0e85471601d843900fe43fe87f80a4a32307748c851c3800a01fa8e0c1eb02b946fe8388376a37b1a9439f50d78306435c8ddc01d0ff146e62d985d8a36f07a415b9186a36b1a3c331418b80a2062a8d9c18320a946c615c82d6a2130ae4884515180e245428bdd17b090146be15b906aa35b0aac86051ab807e01fa8d4c1ed06d11ef61a182a90f321ef48d3801104f5469e1a181d10341469615b81ed229541160f69044a3471ad435991a18b7219928cfc381078d1a4634880dca33b0adc16b516d83d201c48b6519b802a0f228cac479232941161629044a33316cc33251978b721862867d0cf0405465639e9188a31b46340945193887202928c8c17f0415463e112823ca31b1e2c3c1518b89ae0542893c831224d1b863ee86e0a3130b1435a418b83161fe2343c82f0d0d461e18c8368a2fb45f41b451858e7a0daa8c1c4d30bc60f5a8c0c0530ff145fe1b583690e2245f6162873ea2f7163410951798bd245de1c083c88b37166c10851758e221cfa8b9c11302b945c624e86d6a29b124c36b513d901e11f289cc73d058a0dc2897c20122531ea43b2807e871703ec22280aa87130e2c1c486eea24b074c41851238e2244562b7873ea20b01443fc4887910e057a868c2cf22dd1ece17f87b2a17705b485150b981f602a2443c719065d0cd602c80a8865b0cb43738334910742ec1e4477b80e61dea3a7c1d30e9d1d2e045874a910303cc8a2487f88b644f243bc0ed08f921be22b911490db023c891486b811e44e2434c2ad225d219e03690d090c7117485c4859821e441242bc075229921560e49124909f1154894407f80ce01fa0d0c08b0341068e04581a2834f022c0d343c980da0f22205c08f08150f1e03683c6879b01b41e643cb80da0f2a0d2c08b0349091e035824682a301a40a8414b80d2052a0a6c0690299053e034814e829301a40a44409811e1022052c089014909ee046827a881b023c206408580e20212420c87710811ede43b87b6906f21dc41b47c791061f1a3c3c86f0f0d20c643f88688e9321fc3a4480590fe213a3f8c87f10091fbe3f887ee8fbb1fc43ee47cd8fe21f323ddc7f10f75207e418881e9097218c425484390c6210a41cc86310711d36443874c908b221c422483d910e20f23f2c7e510b120663f28818905f20bc42b482d90aa20b23d5c8550f55005e44080168feb22043fa46e190da1b82413c86b0dc11d3643386e08aa3209c2a840178e9a005a3a4c749002d45be1a181d105520d7a851c11100d2428a8b5c1c722d5013e07a804f0ff143a603990e8a1bb01bc86e50d583be4352831c09520c5419604a9064a0b3025482c441f812e107a057c091015d093e039824e8843025c2104425812e109212bc07304ad094e039825284a301cc128425580e6095213fc09504fd0a0604a8280850702541415025812a4092142c09505090576038815c82c701c40b1416580e20592055c0910155)) (q (ReplayFast.packedGroup 6 0x1f6e37a86f70de233ac9658cd90ad61d0c39f834d0cd21a7c5ee8cf10fb612c464b854d16251f6e36d86d90a6a14cc0cd8403068e1f6c32752cb8dee150c58952c982be0cda963c07102be00ac06e52c580e6094401680dca58721cc24f85c8a5831a5495fc70f0e7d4af637a871ea57712bc95cc7190ddd4ade2d285c8a56b077c92552b38c9e4254398498f8b6646644c7865ea5631064226529f8b624a7a957c66b0b56193a956c3a5076e00da955c237059e0a6a954c35906f14a9e02d80aea343025c04a91a090bf3dc47c8864d1f3120de41b885ea54b09147cb4ecb9d963df41848fc4a5473ef4738828b1f9d206e40d881d09b14a8604b80950dc6199294fc6390bb11f5638787d4a53b0d343a0529b846e173a4e0c7090e55269e4e0899b0ab2269a4e0c5550aba270294cc1411db54a5e0669295805a093a949c097012241ba946c6690e65456634686d09d0b3a4c74281b71c4941be248844a9123153c2a1896082f33934448834302f13d6e344882f0efd3aae74581b71c393a7e1ae836c82f30244049817911213a3e04880951cba06ec74f4e69851a0a247344e559caa0a2c7ad4e87812e024424b844a9d0716942e54e75812e024c2b585369c9b02547418e4d036e06ec7474e4d9d06024404a8e21036a393271bc61f0bb5143604b80930a19212e382906e8a1b12c429c4179a5160c2473a8eab037a38da0bac84b1d0e05d401580cb02ba05940668369251a14340bc833f11cd3bc62fa86ee8a1b143447382e3012e024c77887dd068e067c8ac89a49de3024c4478ef1134a067c7834ef1812e024c25b8ef10a76280c2a99074a51b00ac065815d02ca1434488417982fe05e4448484b9d0e05d401580cb02ba0594286884aa51702440498ee91d0206f471f484b92220d3c4ac47db90961f6a741c091012a024c7208eeb037a3a0a47ac34f11e93bc604b8093096e15d429d4e95812e02548da48918122024c1aac35511213a1e0ba80cb005605940ae8e87030e06040bd8503251a3bc2743c02b019605740b2817b1e7e3a1a728c6f925150d561aa8e9503763942743c17511b623ec37c82e302720334065809106d225041a78e87061e0d541a392918fb21f42778c53f11ad1f4e3e9888a91232244778528f8eba0c3a946c19f0122024c7778e43037a3a12945c30f0e461d763ae887c9e7f025c04991589d0f1be4171834f20e505d646481750056032c722c18702b9224674381bd1c890d560da81b71c4d067631e82de82eb245c477802b019605740b280cd06d2025c048809302ea4a2c0ce8355096e14ec1ac8575126905d648b88ef019600ac0b280cd06d20304048809302ea08448e3893506b23c1c73681bb1d450676048928b06aa0d3c0ce891886ab39b40db8f38833b4a2c0ce889109a6025c048808706aa0d6449a91c7123a07ec7278f3f0376149c7498f4302ee13d46d18f3d01c20e1422d8755078d4a2e0498eef1e0e07ec1a78359123a471c49a52898576089c128509ba22e426c0a45287856a4a02942c22d045e1bba941c08d053e1dfa940c21f04a149fe22d8385079a44dc206527d8b32162293dc5ed079549e608887fca4ef25ec2135275811e1174418527384d63e5a938c64b050149be37d8732a4db040c935c1df01b91b3636682d8a4d3040c933c1e101b949961599058a4c7077c90e52618066482c80a8136a30303f48c04885910a21c292fc8350e3d4976217842b1c51445688a8340a4b71b1492cc75910f144563859114a4af47ec1e3478582521e1403f4311820a03dc717430b86161b6c1885255807610bc05252538a4e102288ac1df06d244540638212a4a31e7c3b880a4a49f073c08881a0a49b0b041b4524b812a0af406e52338cc2414a2c2c5851c59488e09090210aea0daa90fc10d0222386290ec2b706d1486e0ef83688ffb01a43fe521380c200da88ac36906d60b1488a520b8b7647b638b86eea167118c2f283c89f83078c08d816493d30724859814e93c7079415e836893bb0ad416d42e181f202aa16cc2e1018e0b624ebc2750cda3f024e1c2451f1526c62d185ca933f1c34320872a92f712dc29a48e18cda1cca253c8e1094e278c2a6854912f614444d8498f857e41624b3c0fb0949248e41b8848904303ec05545298dc6176a256c41923d9129e25388732445129e90d89c3108e129c90589d6894f48742539213136223842a7854d243e259c4bd83ad20b9129e4108923095a26c42a2897b094e13442a383ad12cd12b625689670a1e152c4bd44ada436270c4ee862d1042127c49184ad13d2022c047923312f6129c268839909fa17244c785a10dba14a44cf84190cca197c29982bf0ad21ad2253c4ad13d2022c04784a7096212bc4cf898f0a531574294522f873248ba90dc9232436259c47085430a9a267c91f897aa49312c4268524786a60d22922c5b32487190c2ec52378de616cc20c8533246e197a920c3b309a148fe25883b909a148f638c84faa4771c6419852398c661c7a91bc6690aa61cc291ac2e70605248e491897b24671534470522f89224172491c4ad13d21bcc39188e10a9e259c491899f0962023c044808d10e61f1c4238299046648bc20c89d7241619544e185a124630ee42ef522f91c215244d88923133e14cc29c856d245b04540d5522b8b66197a914c4190a65) (q (ReplayFast.packedGroup 6 0x133c09b4d6b8e3e1d344384d5b8ffe42f430090c10016052a6a7c5b10bb526366f48dd092f316c42ef494b8a5e408230dc8070f5d185e30d86e30c2d24fe0ca92989163175c11e48ad915a3bcc0dd8e52915b06f40da8e46913f1bcc39848998832197a413c70f1f41207e1a9907c90370e142044705839e49e226cc4d91aba35240db8d5a89b313646a781bb1b0913660de81b51a99131e26c92fb098e1ca406980c300e6147c323863f113e22c416f8f2705aa3df226cd2fb01a2030c0b38213098e1ca406985090c8e18fc16f84d925be23c479644d980e601c426c893f129605041228ec089b303440618167042601cc03884d91fc607fc0a08f7f1d81136603980711e463adc0a0898c898f142428a84c7113213640a087050a8a4bec47b4705a5f623f226cc9890a2a15144b844c789b20344061889902ce084c456847b00ea01bc413881f02de14542008e0f07323f8c38284a91036131a40fc07300e2207a413c4d901a2030c44c8167042601cc0388f4d103f3aec1318eb289b30344061889902ce084c038806f1b5635fc6b58ec51fc6145470784a91e9a01c40378d8100ea35e40398d6d0bd2034406a8d7f0b121c144bc84d90c32186c40f85a10e7a209c1838d749b570344061889902ce084c03a807300de36ac1828141127e26247f185151dc636b46ce8da91d8a17a41848979227236926d5c0d1018622640b3821301aa01bc7f78dab1d8a16240378dad00ea36a40398d9d0bd2034c0618071213e186430d8fa10dd61cf416f833711e2368284fd2fb12053fbe44c8f4da5f64b7a44cd09f25da3d3406880d306e20354284851f113e162445c889906b23fba976c7070e55427e19f88a70a2a4bb275fc04100fe0e743fa8762827b01c40378ebe827704f409d909e92f325e42a289aea5f71c3419d92f0a5f30b541be51fd870247f2478c8f105aa242289cd1390c3540364bc824511ed3b1606a80d10e163b127f0c7f507353dfe47e8245135d3c9e7bf88989dc70344061806f02ce07fc1098daa931b263412288f89d8b1c1c2c44ebf9cf63afc6b0807100de35ce0b48d729d7f01c473d806f1b453a4e0128019026d39ee749816d02de39ea749ce9302d63ada75cc2470f220542700c16d1e8522b645681671c02035406880c30a12162475f8fe11d8a084c75c4ec58676034406a85891d8a034c1b892df1dc601c40378d7f061237fa771cec500e23c9c1318ee29d7301c40378dab1e4e3ae27f0c8ad01a2380406a85090b123b1475f8f4d1382403497c824525be3f8297cc167253303440618212a01b034406a858900e2240c94c898c9e4f059c06880c302da084c7f04ec582ce0344061807300e201bc6e78ec502da084c7934ebf8e520fe47ff48ad9c02035406980d11d7e22b42f186470a120fe428f86b51162162445c8671201922b675f851f0c7e22b275fc51f1c023afc7a68899114e380445c80d501a6034444f837106b23fbc2c4850125db15144504f4d81a60344039807106de0cb275fc2fb1c021c9c7a68ebf113e0b1c45c807500e64bf430d88ad0df64bb439a92f586ee4bce3f7888e9d7f229c06880c30426227c75f92fa9bd309646f452ed86a6227296fc8fd03fe23c27f1c98903fe24fa7d0c07500e61a5430d4f7f848a22b275fc1fb1129381e1a687969c034bcc394851f1c0e142419d8ebf25fa380275fc0d301a24bd2700c33b25be01cc038806f1d7e3dfc6c08e111bd2374439e8e0106ea0c244784f7f80e63dfc39e8fe304be3ea27bfc0711efe097c7688fd502da4be27bfc07300e23b1c7c38fa102da0dd444f4ebf86764b7c039807125da098c1358f851d7e1cf40b68f7f1132227c1a7889ca5db01cc03792ed0e7a373c1308de6a5db01cc038806f25da370c6b68dc706ea23c449f8141113d4bb6038806f04ba09846d88d711bc60bfc1848d5f02d2226296fc0d10186084c069807300de0da43cb92fd25be4bb46ce82611b414b7e039806f25bd4bf606980c323a94bee039806f25f64b7e96f8daca5f701cc03792ed1b3a09746cd52ed84c609ac7904fe180e601bc7938dab04c63d1a7c1c2651b59381e284833b1c0d383e450897303fe24ea703c0d30186381c16b86d69c0f034c061807300de4bec7038e0f1f4e097c16f8fe09c0f1c1c976807500e601c40378f831c0e35f46e685e9131a22b40a089029f07034c061807304d6098c16f8f82a5f74ba47a6c07300de4bec97e8db99e9a098c6dc52fd80e601bc12e82691b994bee039806f1c1e3e9c12d8f6aa5e71c1c395864707f24bca97cc30911313b5603a807100de3b546f7816d1e794bde12f825b1eb14bd61b48796a5e701bc6f980731f26034c06182df04be3f32978c07300e20b9c19952ef84b6383a976c07500e64bae2d88618a5d30064013823ca5cf1d9c3ff83c7000e01fa972c65b0cba184a839c1cf03a241ca838d07106f14b8e0f184e9030a057a333c5b90ccd4b863029280a5bf3cdc12f8f28a26b0b0489a52dd8192031c39e86b6a5b70e1c20f52d9821e06ec0d152d78e261d0296ac2a501ca4302969d081049d4b4629381a6a59f073c0888150a59b01a40eb877ea5970e543774cf1854e091a675c11f09e20592650c1d502a1325e91287248fb714143ed4bdd88e6195c1ca842096272c4c29f8543160d2c4e650854d1641) (ReplayFast.packedGroup 6 0x31769f88c5d0a8e14f462d4c5d98ba150464c51ed8b6247b2a1ec55327e950ee1689422a8730b441495437859e0ddaa1ac46b0822111aa19c4710b1150c637986f90dea2ea2a17c5ab0cd61942a16c2b301f20b6aa15c66d210950a60648582a25b036c89653ada75a1132a13c38708415096336889e9fc73f8c39052f5a5ea1ccaa11d25b0e4150868618400a83f0e542ec541d8a92151c57a541b8a9214f458f53ab8aae4eaaa0cc5ab1a5d505e38b94158b7a1bba671c55d0aae338aa09d4131a02150c59754138a7a1524591540d8dd21b94a065411a82214f42a38c78a82332142a08d02981f50446078541185d504629e85471819503e56d853d15b95036125861ca817157466f5409987e152457354078b6218d42ec54058e2a1bba641cc8315f2151c5974c838a9e15246414c7b98f6151c2a48af0a807500c607854f15b9500e2a3854915a931ee63d854f164d5006a008c850a9e2cc2a00c5470a922bea9ffc4b100c20174268526f993a150463050958cf64f4484a926e95ff4ffc29e854315fd4ffe64c854915f91d5e3ab871ea7fb19a416386d4a4bf497c95b44ab895612a466d53f98a9a4fe29fdc82f10014f269e48422a7f314fc2a28b18a7ef093c30c53f58cf61bec39853f3846e408a9f8c53f0a96151463653ef9c56135c718474d89521d329f6c5590e614fae2a28aae907b20f443850e18b461bd487053d58cd24f52883d1070dad443688686d6a7d31c5c19953e78fde43d29f2c0f90da54f8e24b859ea7c3125c36753df892618f436753dd83ea43d29edc7070e7d4f669e48420a7af016405753d5858e1b4a965c39325954f4e31a93bf0c2e1b4c9979088a793036c06493c8a7a316ac33d864ea79f1b3c36882b5279b041c16b53cb893a1b3a9e4c2d727794f1e32185daa78b4f149e38aeb0a8e2bfa9e3c5490a9e31729e2c54b0a8a15345774c679612153c63353c39816153c56b53c1804202aa9dfc5b10c6a176a9dec46708e61b529ddc46708414ee638a8612a76f0e342378420a76b19ec93753b38e221bba9d8c1fb03ea2a129d7c7150c3929f629e8a7ca75b109c233844ea6d34da456f53ab8ab2334a907c6f3241d4ea61a79374a74f125406e5101a2021c8a9d2c6ff06b21cca9d1c395084d35ae2d586f51ad54e8638785b10c394e6e23982bf27354e7e387861ca73b0e541c385d8a7370a0401a8426a4431bd491092aea6e3189c9c8937111154e661d7929e8367078c0d953978466177a9cac4910b3d4e4e423885d0d854e4637d86710e614e3e4d886c504b217c265eccc50ce232f29c6c66d0cf632fa9c5d0430ddd4e2625d86eea70f12ec0ac923ca70b03cc8935383a1d61c7a9c0cbf113622fb29bfc66b1985221644287228dc316ac370537d8c7e18529bdc3af0bbd4de6336836ca6ef12541d8844ea6eb489480b53738926190c1d78400a6e321d4390536f8ce249ba9b6c1db01b927a603489e8a6d721cc38f536983ee29229b3c3f503314d961fc83e10c2d4d8e3838742a6c3076c108535fa1e21cca973c2bf0d6547ae0f591ea9fd707447f547bf83a21efa961c62325853b1637d8ec49cd303b49734e559cd2395296ac08925a94a9631592a4a44707b4911520183ae48021b1c2a906c547ce23191f2a3c711dc8f1488188b2220243fc0ed10fd4a660359298a5a3074c968527b88c649ea8c9c0e7232549b615b926ca4fb078493e51c581ce4712437c0f110dd21b622f886c90d7116c43548678556219a431c06d10c521660b78858a68f08a49a3532b80c24caa990c45326414c6e0f3931aa6bb079c4a55279808649e289ac1e922694b8e08d92e293bb03fc4ee49b18c4226c29adc35920e9166e0f0859aa6b303fc86b53138bf24c4a9abc2bd20b106b60f381aca04b0aec812535588461084258838709a14d4e0c0904ea6a311e415f80dca69f087c127534d8f8e0a5a9a5c625046e26c29a4c2b504a91dde3bb8003001e495a9a3c31304a54d1610f8252a68720c400783c6a6831bac30c533f8d8e4964392533d8dda0cca99dc0fb01594ce623982bf0cb61ac299bc47903da1cf42c34cf1843a33c24bdc57512f54cce29f9332a66b3ff4803864d1f794cce2a6854b15d94cc638086f70dfa3502533ca670a862832997c7170b62184a996c0ff05bd20de41b86c4a657175c994c22104794c9e2588534a64b079c91653238b7a00da842c6f3210a1cc2990c38308561022831c22720c54c7e2eb80610479461e0f282bd230d4c7602685c7073942861b790a106d14c6e238852f0b0d4c6619f872aa62f16fc20b865ea62b025c038832b064642043778395006d1abe30b861306561c540b246ad8d5a036c35753138dc61ba48409311856a0942817c2a301e61b04817530f80b602a2986d0bd078d4b0e37a85a325861c7a985c731203a1c8a984c7570e494c1e2cb85230b054c163468616a607072407787fca603130437752ff8dca1bb419b513982ce44e296fc1d709ae052a93cc1bd24f14a66046821d002d49e607180a4a2730344061820aa13f176483ec6e909a13fbe1dc8f4c9fc749643614fa18e2a13ea329c5530ca53d362d885d89e4f21e43924ef38fde0dda771c27520213b1633885ee9ca701d403886e90dc613ea723c93b05a625f2707c8850e4137a606980c305bd374632d82809b57)))) (q (q (ReplayFast.packedGroup 6 0x516c2634243935e26d406180d305be01cc4a182d51f1219ac4d989b5128626bc37a923910f21d643dc80c301a60b7c16a8629267e224c96189ab0b66019413683f3272d019616a8629267e01d4038806f00ca090caa88fc91bca3b3c7ef83f9127e0fcc3398fdb1e623f6407681c902da010484755518bda1b1299fc07500e63f947ee85ed1f0d4b0e38e807500de17149618649267e0e6423d84009fa726d44a1955110e2406c16a80c301a60b7c2e286330e3a01cc182956113663b347bf86491f0d3b36182894301a6034403a807300e216e49d7939f131226fc1b8835926b63f4c26b8eccaac31be4a45555f8c6601d403980710e2e557c30e86eb066e0d34392887d0fde439c4a1555f8cd255764a186332aa2556e16a925aaab318c44d5955787664a7aaaac2bf2aa74a1414053f98c22533a734c4551cd10d8e0e88362a4af05a492b4affa7f22bfa9cdc65b2735498601a9260827701a409d401583a20052856c069215941ce0e3907286bf072c1af474f81161d3a6adc0691ab5495e0e494f290ab05b4734860110aa004c0029256aaa318c439246ab8e1e1aac3a05259a4b248e2aa7d2c10d2a1f5431a91a50da15536a3f87d4aa9715cc2cf521b8e7e1d0c162921aaa931c8c9f3d3e710f94896912871eaa8f187c9e549058d362412aa2c2b924d1550e2b5859ea21b44343675541818e0324359553f81ae0364359553d8cc2409430e553b8122025c22655398126025c29c553782b20ccaa9ac45d0a4e206aa99cf85271154c60a98332aa5f0d3c1bb552d8dca1b9c092552b8b6a0eac2ec552982de05a46b855278dd61b8c19855258f361d8aa51c6f32945548e30786ee943f0d4c50f4d0183da0dba671c7170c31336e6718cdb1a0130266048c58aa433e2c12d8deca8a316dc9e353318e325142677d33119dd547e173920a9cf71a4ca8586d49ae709d41494d619cf6368c6b98d60aa3b10d4327551b8772113aa8cc28906ed545e1d584b309a15456a8a8be10a822f1aa8ac53d0a8e2f12a89c68d0cc1532e13894e89eab53243694e619caa3eb4730828f1ea93216a658cb10a963212a7bc09729ed54462358588aa1f030406682d6aa1b0acc14152b9896e4ae2a7dc0db29f5542e15982b90cc154262d993bf0d1a49943305507856609faa82c1e302bd540e7e28e6d051e3d92a80c0610bb1456631a9158a9ff0b3c13754fda9aa46728d8d4c9236153ee06482d6a327011c8c954f983c6046c0ae54f7870e00daa7ac00b106153ce086814aa9e30e4c20f54ef86660cbc0f4815e8973537c9c484b8a9db04a484b8810a9d71ba429c5495818a5252a74c6690cc1528e99894a2a9cf0cbc0c38336a9cb0b041285433a86614e2382c4d70e093026604834f1761538e1a98378a9c316cc91586650442534aa6fc2e725714ef620a8446910f221c1964423a77a108a947c6f3251e2092a6ec7171f0a1bbaa66d4bf2999530ea6886eea5ef530c6d992f71e95536e1678290a9b30ccca6bc11f0ddd535606380c506dd4e2638c9388a9a71994349827ea9a30ba417580369f0b0bb47c2438b80b60e2a18ac3150ddd532606380c90d6d530ea6494c29f0b0bbc01b4de79bce3e141358dce9bcf09841318de6a99f0b0c128501f8de6407a985c6f3261553365df835d16e1336e2ac8cdaa99715142a38c68a993099412c8dc4a98f37dc7e7825f1f2d12ee38c84bb05de1bbaa62c553210941fe38c907ea6bf1bb4197434986a64d7c1a4547586a60d12520c34f14812a0ea3a8a7b0aba29ba53cca830aaa29e2a61cf7d25ee37823bbc06d0eed53065da835d16c552fe1ac835316bd52f65c48bd92022309a0adc15b24792ede5dc855d176d52ee08b81190ddd52e631b87090c3152de177832ea96b07842c454b383be0dbaa58d4a91efa098c6f054af8c5626ba82dc24520b552b610e87bea9570d4c9b74cef8dea33baa54c26104d63712a53c4bd0841529615982da9d630ae416d440f88963ac42079048a9471bec67654a18b4a193aa4fc7170c2952761ac8376a93708dc8075499a8e20a6aa4bd2f30e655256064858a8933126424380dca64716ec9915155875a4552a49d417006d52461d384d0a9171694a4548858de62212a47cf270b95483e872920f11155236030918ea91718c49f9548982ce0d02a43c371058a0b0430b474d8e9a20caa42c7c70fd1520e877847ca90318b41698756a8ff1a5496086d1234a1b3a793c8391e4d51f611b9479a8f21c92a3dc71f28f320d474154778c5e0b5441b8e829c0f20ec24f87ef10ba0ddc70386c4a8d74d8ca3585828053025c014433d867a1caa66cc5570ab23362a3ac5570ab229b2a39c5a50ca151c63e6883aa8df0b4c809945d06ed51b62d587030cd609142f8546b8f2e11e49b154698af2104429b546788e2160aa32c4732596109a9d3c485274d518e01a84c0a8c31b5c82a8400871f0e3c1eb545f8192162280fd01f0e4551763ac87eca8b7154c9ed44b9897240a299fc63305aa4cfaa2cc4790b05515e38787409c0f19a470350838806420aa2ac6270ce250ea92cd2590d8d514e16886c4a8a312e4377544f8cda508a90cc403243151362ac9390a8974ab42ec544985a61b12a23c471084151162d88c98a8871a6c24686cea8830b0c127543f8e921fcc1ce53f18b62177264cc3d32771) (ReplayFast.packedGroup 6 0x4c9629c93250a654a761bb86692539561634f8612ab07015c057554d8c765532455c065115618f4aa65581a732560c52c958106820b9c8f685410a9629ec2588a68ab0318e4ac18a8d00ca22acaa78a8b0c66560416c8fceab07296428a854b14d1560603288ab2a9e0b445455533aa6600daaa7c6950c6a553c36755459156019438f92390c3e55345454f8788f255122bfc7110afe1d0a7a8c47908e247fa6dec70f0d3e1852186c245061926367a8898d1b793d467a8825f04b63d827a8cf5104ca3e1aabfc50f077d08162c982049e6703b40748f32aafb019c075829f017d55ee25892c2aae318b4599482180b22082a89c35d05c60d12777c5b92a25390eab88eef1c8555e63649338aaef045408c8534aaeb125c22355738d1a47faab8c1bd1c854d7e0de81b51c7d0e5e20a8396a32f1b949af5009839603c43c04fa58d5a1ac423c87429f470afc1404f598e06091444647d7a0220d3c3eb4e979d2e3da47e782591f2d3a5e74b826704ba3df274bcf5904c23d2a746ce8d1f4617947d24e8d8bd2179c8044e819d0238aa727ce4f1c3d3a2635991970d693a0674b81b71d11393e74081b71d19390e72781b51c853bbe0dd8eeeaadf55bc696c62b0c6218cc696556faade34d43148d2eaadf18943178d3ca52b4a5406e556d858a1acaab5c25504a20c7484055698222052aab3d28504fd5596238852f25b5558e2938df49c1338242938e04aabf11c496d555d839205b449f5559844e17fc1285551a50a4192a94c5f90ddd54961568830aa3b0e1422d83c8aa0b047c0b2542788ce509aa5cc4030a650d1e1718346a95f079c0d54d5f83d6058a4dcc9b92a52357a739c45908c639caa2dca6318d605045be543b9652285c0ff8ae0a74316c431b85daa72f089c15d824ea727046ca82538f81fa084a9b5c46f071a0f5a99fc43b05354c7698e8c4114a607dc574531da63a2cc40fa8a8ea63b07fc0fd8a1ca6333f7429c85350bba0e1ca2352e788ca1a2a961c4190a71462e2b58534a293044c0b0512f8586095285ac1e902c5423e229847ea017187c4e04fdf86761c3439543d58b760f5430c47318dea19ec3984fdd8dd214d429c8395288d3f6e238841e9fb30b9c1974fd38b7218527c4c34d047e0cba7bfc41d0a653b9633682429dc34e4c3274edb80c253da4b3c44112cd3b462938ef89d9f17b42f38ff68fa71bfc3e99074820b076c049810521690a0e15f865b05053b3684082529d8f00f408781b501d2068ca92807e9d7b10ac98e4eb3a68e0f5c1c78035063a094a73cc10100de07b48a44e7788b60e141e34e53821e071c0d1422f850609fc117865e9c03075c8c549bf8cb64b9a4dcc16f02da39e24dac5b30cc126ce34786d0935f1a3c33049ab8ece01fa4c4c753048d25ce97994e292c73b6c7008df49287196c210430d85c60c3249fc0e9225d246e45c8559114523f61d9924291f323e42ac8912914f1f641a245eb82d605a46d640658bd626e497d80650bd626e428489890c8e131c2a980d100ea01c403788fd1286246c3959319127e229c0a089631efe4b04a4389bf06b23b841318d7492c701cc038806f1ada3b1c759826902de3af417f8e769237250c47e85eb137214244c484c701a6034403a807300e21c1c38489bf06e23dfc1ac8f9b09ae3b0a449c4d710a92236171834f061917ae44689af00ca17ac32189ab0b461bd4a5793f28bd722344d786f5295e4dac0328893108e2234a5789af01a6030c03a80730032250c16b914d059e258c055933f1f0e3f7473586690d1e17aca8e89b29127127c44689af11264d2c4d5489392362234a5789af0dea1c7c438901b137e019403a806f26e6258c4b992430766224a4b9c5b31ca650f44d9491b911a52bc4d786f50e3e21c480d89bf00ca0354069807500e226244b989ab123616cc4d986b70cf64fd477284d7201525ce24f888d269626ba48dc07500de490c9b983b312c6224e2a58972911b019403a806f111a18c4aac89ab12e64dcc2a58962911b01d4039863d0c2e209c33489bf06da0d3444688fd1d3e246a446c07500e601c438b8ce30dd60cda032cf89136a3b344d5862f1126034c061807500e601c403288fd111a26e426387090aa6186472989890a3e229c4a182df02820b54768488d80ca23f444689b480cb26d476689ab00ca19a497d8ece9f133b344d5889300ca19a44da863f1d9f55744dc488d9d9a26ac31780650cd21be44464ecd912618e44498ecd137216c40328669136a01d403986190e1e090c4df4ecd8b6201d403994b89127224c4dc89b5135e18a4039807125f623f47bf8ecd1356147c3228509114e3b1c0a089889d9b26bc44989b9136a019497d88fd0e063dfc31486690b4617c441f8de5893e4d2a449c9b5135e18a403286690dea223691c88790eb251244a1488b8b462224445888d093e21043ac938e8ce741f42ef42438c6650ea032c9b501a6030c4a182df05aa01943398243137d19ce03980750c2e18fc4dc861f0e4221c4a11901b0cda26cc76685b911fa1c5c30e424380e601d403293a11356185c4da863f13723f4caaf88fc80cb26d44a180c301a60b7c44989af048619cc4dc86f5247221e43ac80648ce70b54314933f098e154c9ed89bf0ce21ca47e84243935e26d44a182d50186034c16f80731f1219c44df82431372)) (q (ReplayFast.packedGroup 6 0x36246ee8d6f1bbe149c6a941a5834a187c4aa809b019609e4a438097063237c213cc61f12aa026c6a98727019600ac13c84071a9a059438b8319064a338c2dc872b13e135366a68d538196521c04b80930e2e0c641928ce30dd214ec39589a49a9b0e1422d85e3019a032c04984d31a9a0f3213cc727070a116c04d89550bc60334065809304f20f246a6c8010ea60dcc182832519e2361c2938dce84f30e1422d8276834b178c3938097012635a46bf8d7b0a4e11841c281a504ef10244318808834b35fc04b8d7b012635a429381a51c0a26920d2c0971af602446a5802f003610a42198d770a2a0efa04dc9550bc61c9c03680970122021c04a80931b1a36d40ba827702763abc13c8d691a9635bc6bf8d7b0a4e0aa423083851a9a35f404d840908660fb46bb409b8552149c1a1880b101a1e7c3c0809b0349353603680e7217d218e85e83c88f67200c80442798c3e36d4805817504ee178c0488095012609e46ab8d971bbe0d0c3d987fb0f360a349278dbb03760bfc6b247b3812e547470642798e12178c04b80950126118426b82791b2637741a183cb0126025c6c980951bba02446aa87fb0f360a3492787b31b6d09e62f180910126218c3fd879b1aa609e46a6834302224b426a9c8630ffe20b430084d708c2075404a80931b12044429392cf22760d742b242798bc6218c85e846103aa01b406780cd010e024c154809d218203940738d8b1b2a4a5c30b86cb1d1109de2f180970122021c04a80931aa637f46c78dd9027635d404e8dfe82771464050c097019e032c049915a813b073c088838508b6135c293920110c649fc3fd87ff0f36201c30092d1034610240a5827704f20274050813a9b6b1c246d2c61f210d36364aa8a031b1a36d44e7861f0c5e27e4adc89bd1262032c0608339116e084c4ac81ff06a636926dac9551406033c06680cb0046030430f8911252a185c334895906b24e946e3888f04c23bca6c6c955140624c44ac83531bd925566c687d5019a030430f8db525da0cfc19d82df116627244a4890112420b541a78de29167032c015815d0c5e255448688b312560d3c2848d750282264a6dace09139d363630f8db51b924bb44f88097012a375c6f88d8d0c9a37e26c6cdc9012e37c40498d8d0c3e4bb439e8e052ac626926e4d5bf1b9144ee04a80931b1235bc6ef886322764b42ae0c1112402377aadfc33b214956164f682751255429606680cb06d1372630f89cf1b921a54704c62f13f1381604b80930a6d3726066802d214a185a6dac70f0b725612393c61f0e4e36d40498d91012a376c70495bf0e1e372439e8e04ab7f024c6c880951bb624c47058dfb868637ea702ce051bf556de06680cb062e0dca705c0cd01960dba704c0931b22025c7044e05868624c26e4c0951bb6025c7028e0b0c2619342dc89f09b6b187c384872b06760334016824f1b92006c12e823d1b691c9e39395bd0c4a56dc066802d04a23724122833b120156f631289ceab7714344d255b9805e006c24e8e872afe1002704c5371c122692adbc61f25da1cac06780cd005a4a8438686b704ae35e670585e71b911c9e4f280cb0056187c284851f02be26444578def1af205043939087120d56d624983af0c86113c2f090c7229941f61dc907d246150563879414979f2f3c563854515812f3e2a4854d179d56ce01984bd295f14e4a578532ab632b94574936f15c156be60d854915ad56b65848545165d56ae2a4854516012f365e685430a7e2b025e6cac50a9a2f32ad4d5a917c2152456255a98a8614f456355a7964a1524681540fa81e15242a18c2eab4b151c2a78ac6a92f025404b9198a837506c595854319f945d62ba9174a3130d4ca4b94e2936311cc8c44835906a26c2ad1c10d03ae052aad0c52f207d0536086814cab3f10c4543513fa27e39daacec7510fe5566e22a90331ced56663b680a4ab2f0754a79559581da445a912c6f9244915f62be91d2ab27189c54955919f0e1b3aac7c4a10dad560634c86d094f32a0c53c8a8eaa8b1c5c19b53af87a64ebaa38c5b90cc14df69ce8420933f0cec4cf48ab8b72201634f86608f7707b42c1443191562a2cac08a8508621a7c544862f2b1d10c621887bb11562a2cac08a850c5e1c3c1688237146a201454488399ae651c474148058b7219849cb937c88631eec1a084308f775604542823711562a2cac08a850c5e10c419d8a8d148e51e44558a8b05aa5604542862f0e1e178c3968a890b721a7c402883b10721eec43c826d2a8a08fc37b861d07a629ba402c62f0b9e172c36c871f10f21ee43ac826f04da1b1436380ed222e0abc22c8761100a1a2aac7ca47146a08dcac6c2751d0651c4807443188622a3431f92ecab1708dc741558985824b4a95dc36702bd3c9e1c9852b084d10c62188a891e4e4aec5135587a97600da95dc5b90e1e0b9c377869f23fe1d0439f83671ea214ac53d8583257614fc5344f2788622a2434f85b90cc2560454288ab151618b452386f904e21c7c43987d9202228d2218cf272b022a142d288ab151618b451a827508621b6c37b8a6f2b0e20cc11b85caab0f432c422958688630e64ac08a850b4a22ac545862d0e3e21cc43c88470eb21954201843114b2111c23d9013148d3c9eac08a8511562a2c3168f27256d561e13a834b0caa066c292897b14f5) (q (ReplayFast.packedGroup 6 0x33494a80970122021c01580950126187c97689c10e561c2c950892502ca162c35b82631ee23e547608f911cb23be47c78f990bca02720a5c26304d609a47a440a19262239c05089f1013609a413580cd0182025404982d704ea3d4c7d58f0305fe3a3a050c095292e273c312862f13ca3bbc4fc409b819e033404a802d0136525c050833d04a222bc4f889e5126209e40a582e711ce09d4477818b065a0ccc39c86b691df030400d808521ba393213cc09b01420cf445789e5292e24c44f8802d019a094404a827504f122b61d7953a8317062c2f385e51ee9062e7e185e91ef5052e06080910036024c81c818b11ce052c2f48797a516393c0da86ff8376392a19ec09b0142187c997950f067a1bfca4b8095133e27c449882751baa0b3c4ac46ff867a525c04a86ff13e227e449882d104ea375237fd497019e033447786b2867b525c30f833d273227c44b6950f0dfe27e449880970122025416882751cba3ec4219842f1f5e0fc47d946ffa80e0fc436b40a1aa1e028213ccddb0bd237020a5c8ad1d010286852809b292e02540a580a1122227c44ac8931069e09d46ec40a18136052c066802d0c3e028437f8257129e245c4aa85e9126a371a050c09b019a00b430f80a104f21c1c3cb85b127ed1e5e9b1861f0f2e525c06780cd0d621b5c46485970a92247213cc09b0296525c06780cd0c3e1bfc35b82790da2241a13cc0cd0136525c06786b7005a095c13c8d78920f033406786b713be27ac48389d90cda0d6470146ff819a2522050c09b0296033430f86ff12aa252404d9497014209e44ec4955812a024c6ed8dfb1b2109e62f48278929316c43848619269e353a37fd497019e033406580230182187c3838797252a4bac35886d70dfe1ba4490c3ed0bb11bfe30f8797019e0334a4b87070046032c060929525d61ac430f93630dae165c06580970126142429c946a829725240a5427781220254730414b92b22444498834f1222008c06580cf0182033494a949713e2025430f814b13ca091413a8f728297030400d87f90046032c06780cd252a16c430b86190cd21c3c0c686fe8137026c0a58949139e18944f28911019e033406580230182025c04880950126187c94a86170c5e19a44fc86951dde280c4f885a506e625640ba86ff297e4e940c588891dae3fa47c58f071cda127c12e852504ee1732480c6e726811bfe4888a030dfe0334065837302ea24c44ac918903de05e447348df9202237c0bc89209293030400d851f0ff1249604b80930dca14e20a5c09b0c3e052c19ec70d0182006c19e87f88e4f56ec4c1414b939e0254312862f13ca27e477789f1139e025449889590296543c167823704ea3d4a0a5c01b005a08f204dc7270296026c49288ef2b7924d604a80931b820d0c6c348ef8c3e23ba492c61f13ca23be19d92ec8e4f052c04d872713ca22be3868da48e4f026c39385e90c4a0334065802d13a624841b7894906a609446e3414b81361c9c0a582790bd222bc47789d9019a032c1b980a091df025c04a8662915f27ac4838669129e1e8e1ac93a5111e15963f7943684f303340168257019602540498dc11b0e0dcc6e381a58686245c47783591269052e066802d04ae025c04a872d029609e46e08dcb034a374c22d83850bca0aac345886310a109e639680cb012e00ac04a85e913ca241c13c84d302ca147c45781411ade35ec6c182a708b60e14326868b27f642ca13cc5e90ac9052e0a585e9138a279413c85658a12264213cc5e9120e032c04b80910056134c0b2851f115e05046a58d7b08b60e141e490bd102618bc13089df1ae23a548fb8d7d01ce10bc23f414b819a00b412b814b02ea35b20a5c0cd005a095c04b8dcb070a116c0488d510126361c04a8dc10e5a01b406780cb010e04440e782791b9e1cf46e382a90686052c26985650b06148c0d387a30f3e203405f840d01ca039c3258dc323ee37322b2c5970b3237346ce80e7036e3faa0a5c0951b82024c6c38dc70552073c08880971b96116c0488d5100da032c06080871cee1ffc85e86012182052c07181670416367213cc0931b0e073c04b8dcb070a116c26b85270aca4c344154139812e025433240a182ea03340168257019e025432586b7014204e40d285e9120e27ac1ae8924834b37043268dd2827337643268e02814303340168257012e37f46bd8dcb1d1a0c24483409b819a032c4aa809b01421c5c1b940a18142354c0d28139013625542f18727019a032c04b861f132e09e430986e90b7213ec1b98305138e355470684d7132618bc4c54d558122021c0498d550c9a3564709809d1b31355604a80932b8236224e3c9c70c5e27b213cc95504f2265e0508d53034a04e404d89550e4e0334065861f1aaa1ba427d8373210e025c04989a5132e135c70685251b2d355630f861901362554adb872b12aa02846a9861f14062694adc89bd0aae37d2050c097012614dc4aa80a1012e024c30f85390dca1ba430995b904f3033c0668097012a468a0d2c9550bc61c9c06780cb012e0244017801b034a09e46a58d7b1aa6148c2868f3f0b1209dc6bb9293077d09de1c2845b086609da6a9c955019e032c2c385050b1509e604d89550c3e139413c4d4d836e080a13cc0cf0196025c015809302ca162c19294eb19c5069604d8955012e0254049861f034a) (ReplayFast.packedGroup 6 0x71403c8e1b1ac605fc08d81631c32074488a8e2680f3071c0e681cb1c3238c47138fc109de13dc03c95891c3d01e67e084f5230e388471594f903063524269816700f2461471a407980f249ec00391fa80f3118c2f6808d055e01c403583c904be096c3fd8801217a200c7118e1d0ea61da4433830500f243044bf816702fe47f403f8e1b1c5200e40e381cd039638647188e270126046c7e084f709de08949118389006d01e607480791c364a640858d6292ff53e470c81c71107464470d47b38f6638cc12e8e1d236638923d9c3f71c520fac1fe8e2b1ce617b41c0888307ee38a404682af00d617b4433846307020c148908e1b1c4a4d6471383fd07921ecc7174977830638924bac5fb1de125ae06e890523a611ac36a49699c863a12279cba318960d3c5fe44e789ce2da41ae8bbc89cf0d641a98b5889bf139c26f86ee89db13b4279908092cb23bc5208a5291df23bc5174961a99a30224afcb6706ba2eea4aac4f90ddd25464a88ea9086638ba4a8c439085638b24a7c16d029d25261c090b2928311dc9fc8611006a0f5a385c08d0e1524de2b891d2926b01841df492b8856423a493d0ef08fd24963468fd2923b1ff46ad890d80260f1a483c8fb1ed23e5c12d8df691f723ec131825d1b6523ee7a582691b8923d6a5894c691df287c51048e391a2234e78782631b352346134825d1b3922b61a9835916ad1d5615a82d68e4f0bec0a5c98d0eaa052c393898d0eaa052c6d8489197122f641a78c268eab2634133826904ba370a393c2611b5d199e60980a315c1161ea8586930da114ee0e092aa880b15342a78c6084f31d544b4409f895e5012011c023080a148c4484023804614ec202949704f210a404f4279920e25ac9cc827885bb0ebc2f04279804618cc31589de813f148c13c8167019a032c060858705ba0da40ba8667123a027c4684667a92e008c31989ec813f025c04a8275013e25ac4868407069e3efa202c4050a1a008c318862b133a555c4d04405916e1012280c3392469101628080230c66199a04fc275012e0244043809501260b4c04f88f51f59027e13a8fb11e063b2472e8fad080a073c088809f06a20d3c856466792fe152c4b54587a92e09e404880950672241c4b588e32b0a028c72f4501812e024446988ad11de15148378023136e18b44d642798a0209e446480230c3e1c9c2c386671346189c6a789a08e4f09e4a4b88c90e4e23ea48ec0230c6624aa280c7270a0209e4a4b88c911f7008c31988fa923309d448bc2d30fad1406464850111c6241e31980228ccf09e446482ff0ccd140613c94971192008c015801b026e22cc319958511b225aa13cc2791192140401148fb91c6561472648ef804625fc316897691bf405c836901091a323444a88941126e245c46dc27511b3025c04880950126028c7318e41080e067c493475589261d52469c0970122124c22548c991922246448809711b622dc2a0915511a5232628688b7916e15342a7854912be3a1c4ba48b791ae152c2a288d31d0e2372448c5490a862244743899a91670ee4a9d47978f2e259429e89608f2f15042a3899a8e4f032c060820a8ccf525c060801b0ff2033416d8023012a18ccac28dd704d63eaa29dc2790a0318cc4e442798c62008e01185010cce1e5c13c853b1349161e286802b003604da29dc50d012e024c29084df09c614ea13cc66711ce148c3338797116e14044de80cf0196030404981f7041a22cc4f882791406161c2ab87271de922ce3338797116e14044de81f701960304106809501261c9c77588af84ea24c23cbc5170cce14044de854513051d5604b8091075e112213cc667292e3a544e789f90c42279434f82788e4f067c49846678046033c01786670a120f5a385c2a92159199e011850107a60f6c1f487090c3e1caca8780cd005a0cec12780cb0a3e00ac0af8515019e025c049870b0b1214dc3338de68e17006c06580c104260cec0668369005604dc3ea950f019a00b419d824f01960da494f82fb11be052c4594667934e261c2a188d88a0314642808e8712da152c2a087268a231a549e54501819a032c288836f1cea26944988501234227c44ac89f9019a030404a809305ba0b4c13a8f03033e239a288c501234227c44ac89f91262144473a89a50cce101c4b693990c5e273a333c95913f203340608097012a0b7416982751f6114464f889f9019e033404a8a030d660d4c4eb45018046033c017850507ad0cf613a866b1f6d09e604b80950ccd069637386eb0c25062e13a87d68143468c331409b9e7205b4769402381360284457802282773aac73f409d9c923b9c0dd8e8a8047027401180cb019e0304066929504c604ec1b49363067e0694015801b026e062a0d2c0cf0196143428885010b05062e06580c1041602440498797019a032c1b4817511a223244618897069e3b0c0b58e9c827704ec04b80930a6e008c06580cf0182033494a826303160dc404b80950126069477b8f771ee6149c48c8941069e23ea0d2c0230196033c06080cd252a098c0c5817501260dc47578067012e024404381a51dfe3bf471f8ead1df6117407084d705521d5473b41a582ea0334065837104c6008c06780c1252a025c0d28f9d1d863e6c29384d70a12261a0c5c0cd01960dc404a80931ef23e7c0d28f00813b008c06580cf0182))))) (q (q (q (ReplayFast.packedGroup 6 0x179412893472ad638ac11584df139113b62c28e331a9203a471381c501ae019c2768305269e4e5c12a8e1d1c4218142ff8e2b1c6a118c6a887652355182e8878e2e89db16147198d4901d2389c06c80d70c1638741328e231c4a377c71a82b11bba38ac302825125123acc71084d309da0234718846513d1377e06291089bbb071415884631bba135c71881e71c32487c04590ac9bbb356c4f4808d1baf003c71083cd0bc64a22305c5851c66352407480d7043e4b849408e2b0bc617fc71a846323fa4c7c71445859a9203a471381c501ae0344065860b1c6a376c1348e1d1c4a087c9a792871bba0c7418983050bc6182471586ef1bae38c40f38e19243e42ec84d87950c0238a4401876716ae01fc25f8007109e0f24717845b0b09376e6e38d488c1735243058dc784d6388a305cd4901d2371c70c81e71c6211946ed8e27038a035c06880cb00ce09a470e8e25043e4d3c6eb9287060a0c741898e2b0c161bbc0918b571c52445c84d94f50ec1377606b86112501375e07481c5018a035c26b84610eee215415882a31c5e38d48ea8e229b8f376c6a48dc71c56118c6eb8ddc9b8f35246eb81111bb635246ee84591c5e371c0e280d71a924d3c182909b07b238a26eec1110116071406b877a9bb7352415582a51c42388c9328dc69bb30c141274dd7843e371a6eace2f020e09947114dd38cc23c9a4d0c9a10ff1372e23b83d69b9307a40b24dc784d238726e1c2a30562388c71a810708da44ca6e0c167029207240ca8e1a916303fc3aa41ada626115415a80ed035a370401c803f00823874714821f116106b603687610eca1d441e485e32512094412a8e2104520c9419586ef1c4e35440ec81d11c6206b470c4dc181da115403682b500fe059c9c98e19011636d42f185ff079238d485e8db7064a389c15881d1218136de127803102c136d615a928704aa2d9c70e4db3820645426d8c4530706102a4eec3eb1c650f961c283c8809b38941f28e2b07fe38cc8a78e1d009a0fec71743e583220ffc7198e25229e40e470e801f07ca099c9fc8e230d9e27724efc6c11255064670f83ff1c66277c711819120aa097470e4daf87ca38ba6d2c5e31b2e38bc15d8e21056a388c1618e3500d20a749418d51105e42f460486890d7a38cc3028d99879638aa604c0db01ae1cb43978c091c61365e15d8e21011a0ad471182c31c6a01a414e80db01ae03cc22c86bf0f021de43f2879b0d0a1a24326872d0e5e38b4718858b0a4614bc70c921f1b2b0d0c0d3401183aa01a4184800d218243343d88011048d0036005800d1d71364e26985e307a638ac036911a9b230a7415a82b71c3e389c10e83091b1f091c3c892ce9b1b1afc9c24d8b86ea1dfc3f18305063645bc70b8e1902da42b408581aa9b1307240e58e17064a389a6c3c5ff1c66032406280c70182361c6a48d5713d5361e2ff8d8384d238ca6bfc11d29ad264e07f8d49020e38bc062845308aa115c22c8e2d1c5638c471a84f526d62d9c4c94d7d81fe35240838e2f018e096c70f8d7d1af609426bec0ff1a92096c70f80c71afe38ac6be82509aff040c70d80ff1a9205b40e4808d00ce041c71780df0192031442a84d72356134c71887610ed21d9441888191aa20aac7138e35232a1cf435c91310b1135f607f8d4904b6387c114822b006a032426f83d69af7114c22a84571c5a38ac71884ed26d535e60b3816d02ba385a6bbc4f51c6135d622b911e9ae338bc08083e31a9235be1358e329adb07b439e865b0a72162a6b4c0ff1c460fac719826104ce387c6b2ce25214e38726b1c3ff1c6535662f185e90d6a1b247194d5780de03fc06e4d5583960a8c4184d53835638626a8c08d055243026a5c1871c4933ae236873d1813165c2c44bd984be387a5d1c2631c652e2612f8e2296cf096c5acce250636387a5abc38924252906712831b1c2d287e079806d08a6023c40990c11256287c3608e32945f07ac0af4a1f853a0a7c15082a51c42387caac8e3493f303f41328d4893db38744f5c2671c452676230899d1c61277e712914f04b238724ebc3811c510a0e0c99160809b09a41338d491c460fd4714819320aa387402689d700de008c7c38e310702115403691d903b6077470c8e170116044426b83c70ff61fd400b8ebd043638b41418e2093af064c30f80fd08f638d42778e2320aa387412e8e1f056a1b3c16f4191832238924e9c0f30d8212024d1c65b20c526464d18e1f043e03cc42890bd105e118c03689910bc64a249408e2105824a0c71381d51c2e094c4e7c31b1c4926464c8884e93931bb437285e30bca0e3c71549c788e23c9a4e2c1550661270618b8e24937b0e141c18e2b07be38a24dbc3051c42278c70c49ad84c2097c7198d4913460ff471749a389de38cc12f83ff1a9126860cb8e24887f10fca13499d88b611547168e2f012e39e24cdc52f20a5253608d894c932f0984719499382ca33ac08e91e093230e0471484ef07e638ca4c6d2891c41262e6a48983a50225fe1328e1c89df0a9435f80f308aa01b4135826104ce35247128e1f1c3a453c8538e1b1c4e072c27790b306fe003c1c28781205e449c71687e50b2610a48f98e310c96511a277c2671c3a09ac6a48e25229e386c1308e1f214e389c0e580f3054a11540368801217a20bc86091f3011a192c8318e2080f3) (ReplayFast.packedGroup 6 0x505a6c7c2af09ae17b46c74d7d88b2118c22f8e2f1c5638b404b88569307388c161826b1c6617fc4c1498d855238824a7c1d500d206440b68d7d1b6a1d843b287510f16253c0a484d30016004c6b18e35128238ac22a884f1aa2178c4c64db5832201fa6bec1d500d206440018007000a00fc0a48e1d0f2a42c494388030bc6213c71586111c6a358e22c82b12181220e71381d51c2e072c44145f588c617b41e4447b9c5611ec2f28d6288f738ac1c08455079242f4409886f0d76358a0d6ce291c560e0422a806d012e06440a784710bea38d46da8e1b035a01bc07f8d57226642bc15b8e1f1c42389c2f681cb10c635420d6c09708e217d471a8db51c3638ac714847b029e352420081ad0bc617b470f9287056a44cc9898e1d00c64a249a482511c4200c46be8dd3262a385a0d6c38108aa01b40c891fd0792059c0b688031c4a385c27281ad1abe4e4c70f83191c320abc713808b201136d671584551c5206440a7804d0206352489985991c3e17b48fe8167042517d62388e2b1c5211ec0a782b91aae100436485f5206a386a2fac6c9029e11c415c8d571a9211540c88db50bc647f40b3816d1c2e01c4272910b1abe0074019811f0bea53726dac041070211540368191267246547108e27011a072c15490c10ef21d9488b816702da385c6da910b1c3e042c94c4951832211ec716895108a611f2709c477029e0ae46ab802313b9382615c90da87fb09841fe8e329be326b47114d7b8cd20f0436686169ab7356c1e347e18ea633c2305c3e91c55064607680f11af5053e0c88e2b029e0fa46a4414f832238ac0a78e1f0b0b0f9c5d141918b0a38bc0a78e1f00d6071406c80d708aa064470b81e903c607ac0ee8e271c3238c470d82ad0116164c07890c1017e20c485e87e1101e38246a48d7508fa1ae43058e351c26178c2f486b51c661cb41f98e2912a24ce41228df09c270f2413183811c660fcc714460b8b0a38bc7048d49029e387c03581911c2e077470d80f108aa078c70c808b038a07a471382ad21821d9485e860b0bda383603f8007079138262c28e2f08aa064470b81e31c32022c0e2814f1c3e01ac0ee8e1b01e207a471382ad1c0b43044dfd0bd1bfd06462c28e2f08aa053c70f806b038a064470d80f1137e135c71881ed03ce389c70c921f055a0c2404590c1215a42f40b68e039a9237fe1ff83f51c6645e471449bf8b0a38bc0c88e1b01e211540a78e1f00d607146ff8e2703ca38640458e032236380c2c28e2f0322386c6ff8e2703da38c42c9845501e221546a4814f1c3e071406c82af054e38d471083f5079638a43ff90bd105a204c2b1847d09021cb44a886b9137d380e2c28e2f0322386c22a80f110aa35240a78dfd1c3d37fe2c28e2f0322386c22a80f110aa35240a78e1f055a00446fec5e91ac506462c28e2f08aa053c70f819103b607840ef8d491c3238c471380ed09ae21a22c2c58507f635226fdc2611c3d37d606b910e8b0b053c70f8df51c66035c12f85849beb053c6f3c2631c3d378e2dc865b0c29377e6e88e2c9b6f03bc0758d7b9c3601346a44b679382389a4ebc60504a126862308df489db4994710414f818a035c2768e171342053c4eb824f003e25de4bb87f893af13b452049a189da385c06280d702ce26846a487f9003e273c12749a189da385c06b860b1c6a38944eb831b269d13b606b89a1060a13b46a4814f0c1605b471a8e1b13ae076c0f0821f2502487c71893f90bc638ac70084d708c21e5440183ca9343031406b824f003e087c4d081670ff2352430589d71c69268606b824f003e03144d0814e89db03141ff84ec8b0b443c71144ed9c6622c471182671c4a387402983390ff109562318e34829f071406b8d490b0a38cc0a7928104a24a2412a8e1d13ae3884182826516ce38d404682ab1c46385c7128317221e13b47178e1b1af603b40ed921f2159053e2c28e331a92019c0e280c501ae178c2ff86051c6a38ac231814f1c2e07a40f181eb03ba389c70c8e311c360ac4397808b01d21dfc41786890d720b446ee414f8b0a38cc2ff8e350c0a38ac2318ddf029e38c40f681e11b6d377e6a480c501ae093c10f8e1d04ca0b5c7114db789da386a0a7ce2b09ae178c0e28305029d16166a480d704d209ac70e8e251c464d3c18d83171c2e16148358e1a93af387413482651c66377c711414f829e21463ca88031be9182e428860b1c3521466f38e3302ce035c0b68e171c4a214470f831b04aa36dc127860309c24202428cde31bce38cc0b68e1707ce38ac07481c500ce07a471382b103c6386404590c1217a21441f989d7079121462f68df88c17378c6f38e3301ae07740ed81e103be385c70c8e311c4e214470f8dfb01d603b43058e229bf721a426b8df987ce38aa6f3ce250c3e059c33480d704c6387c4288e170636093c12a8db7045613a49dc4de388c6116471589c987c238ba428c16d1c36078471884651c4a01a406b8de701d603b47118e2f221e38cc4e48de310a242f46fa83e11c5537d626b83ca9bcf077c71382b103c238c4397846503b6386404581c501ae02fc3c087e10fca378c7198de70d12178c12a9289060a37c61b18e209bcf035c35c90351c461afc1fc8e2e9bc7077c71382b103c238c43978465018a035c4e486890d721af46eec2df1c45272606c80d70bc6)) (q (ReplayFast.packedGroup 6 0x42c228821900f238ac1f28e3508f211cc7188e2d03a6149c1c280bf0f021e7c40686598346153c20443e5935a0f9203cc98d1c3e086403c8e2108a202dc713806b02363864045832b08ea11bc23b8e311c5a38d40e985270f02203443689bd1a92097c1f2ce25236e388a10cc0c9016e389c4c68e1f0322060c7178e3508d238ac4d68e230432352486b8e248433098c8fc8e3280f302dc71382191c4a0c6403c421988a203244c68e1f00d6046c70c808b06561dfc3c0882f101a07e471a821908de38ac2f689ad1c460f9432584f9a2261a121f2c0310501086608d8e1901160cac228898d1c3e01ac3c0880d03f200c41408e2d1c6a1144045832b00d61e0440690c1217a192c10c85271c6211d471585ed07c90866228840d070a0e0c7158e2907be0f745d18d4883f31144018847708f211cc7158e311c5a149c1c28d86816f263470f806b02363864045832b021600c40e880b7030608643cf84f908a211dc23c84730f0238ac7188e2d101a149c9688385068607e420644f9816e263470f811f023a00ac27c89751c6614960a7826104c6388c6ab8d4889f300ac012814f01ba08643cf80b70306046c70c81d1131a387c08f811d021600cc018849b09f2149471689550502412471085231b29149601980b709f235c4715818302363864045832b03a2263470f806b023a047c0158025029e037424d8781101a08643cf810b00620e1432c82811c420d0c29281a68cb301ac0a7864b081a148c70686ef0cb21f02706c73709ee162a27cc0b70306046c70c808b065607444c68e1f00d600cc08e811f005600940a780dd09361e0440682190f3e042c0188e311c1a38b429392d10686388414086590c961bbc20683851c5613e46e54e0d9c3225546edc535084d2556035864b0cb61f06a568e208937126c718846108ba38ac7168dcb1c92255224dc14f1ae238ac22a8e2f0936116c716449b8f82126c251944717ba1a3c37784f70b1135c627a8dca843302dc0c1811b1c3207444c68e1f00d6022c08f811d06560094015814f017e114406e82191c6235c422a84531c5638b427a91e126d535c605b811b1c320744045832b131a387c0358183017e00ac012814f08a2037410c8e311c5e452c08088539c46202e12f8d488f831ac435a86570e6e1bba10cc45708c238bc71581071ae2388a0c1c0250056053c06f819101ba11b471740b7823638640e8898d1c3e0cac0858025005600c40a78e350306037c0c880dd1c5e11a423584671c5638c471685ed0e5e149c05b885310164b9c43581f98c960a0471040b7832238bc2358e3108ce38b429380b70f3e20b40d185610b1a07e49a98e1a830738d408d8e1903a2263470f806b01160cac6ed8e4d218242f40c184d309d249ec715418382363864045832b03a2263470f806b1c9a1e04406877f105e1d4c0c18e31043217b42f38e2b1c664dac1f18e2d07ba38bc29393211c510866397898d1c3e0cac018814f25ce192c1408e2119e20c143e081628307393401991cf1c5638944c68e1f0bda01ac08d8e1901160cac0e890c10eca42f410c8d5f02ce060c7068d488433263470f85ed00d6046c70c808b065607443bf8753060a33c41238e21043226b470e92651c45393608e811b08ca118c22f8e311c5638b482b936a9bb738d44c68e1f00d6046c012802b029e393438a870f0e2e058c3e08ddb08a2119422c8e311c5e122c2c44ddb8c96178c71a8e1903a2022c195877f017e20bc3cf87ab0d161cbc7188f5102ce074408580250056053c06e858b0b12148c2c68209034e386c1a982068f83046c70c81d1131a387c035808b0656042c01980310502388410e83430f8209ec712864d030638b46a48ddb017e1e7c12f81a71c46148ca7d84269c9b38d408d8e1903a20d344c68e1f00d6022c08f811d0656042c019801d00621bbc2dc85b10502388410e83430f8209ec3268e2d1bb602fc3cf81a7047a148c70e9049046e38c43a3872f17f9376e01980250056053c228845908424e9c71747c181160cac08587c1218a1e7c3bc81a708c6117c2918e2b20a638b24c6c9cf1319361e938840c86570a740188e4d0656093a428ce2f020e04046ed432b9cc638d46c38e2b0656393405e810b029e0c141778e790bc6182434f86a11cba4e2408f84bf1c2e162c71888511c0139e6726829d1ce700c41284e639c9a0a74018824f0562398c7134d879c9a361c5b382ef0656393401982b1055238d471086110cb24e246e54e63938239326c3ce4d053a2636018824e8657393414e8031049e39341958e3505622d9a195ce4d053a042c0188d8708ee11e42398e2b1c6238b47318257060a0cac70b84d71c02413473b432b8062393414e8e6304ae047c19583251c4e55544c64e639b0e1aa42f184731c5a11e471884771c56393414e810b0062053c1408e210552389c1b99135060a480470b4d879c9a0a74012802b0062053c06e82811c420aa471382511b0e3592730c2511cbb1824a914e4d9c3e0ab471382a71c4200c48324e4b8e7e1b8c32f4e4988e6195c93b44df83b201e418c8e2684533924114822b09bd392601a83d726d6372c7168e351c92387c1f3821f1c3a38cc1f482691a91392604784751c62064403582af07ce38cc35d82631a92013470d8e43839a35d2720c6492ade38ca71fc2ed281a) (q (ReplayFast.packedGroup 6 0x11cc23c87811c5a38c4401838509ae0f1a05bce2300f2385c0bf8e1f03f20c247138305016e1e820fcce23016e05fc70f83291c5607e4713835f133a202a1afce2303f2389c6db87911c6a05fc70f80791c2e073c04583291c5601a4195810b004a00ac0a78781219a200c26984d71c6211e4822873d19d649f46ff810883f302dc6db87911c6a05fc70f80791c2e073c04583291c5601a41958025005600c40a7879b0ef21dfc434835f100e1f8c26984d71c4238c40fc828101ba192c32d8e2d070a103429194950b061cb42cc836106ea386a3cdc3291c560094015814f08a2115406e8e2f0202202a05bcdb70f2238d40bf8e1f00f2385c0e783291c56042c019814f01b60b1415f8e271c420c241a180b706be069c230845b08aa148c7188e2d1c5e109c353859721b11e460bf8e1f065238ac6f8879101b60ca4715817f1c3e17b403c8e17039e042c0a782b3056e3884713821d1b220d0c1848d8f09a6219c3e08e310f5e06443cd8e2f260e069a3c8c3291c5605fc70f85ed00f2385c0a7879110a206944aac30910db0da4713485180f2385c0bf8e1f0f820c2471387910f411f061948e2b08c601e470b81cf0656022c034878110061dfc3a9817f1c3e17b41f54791865238ac231817f1c3e17b403c8e17039e022c034832b060a069424dc77f0f021d4c40183eba336091a0d2c3291c5601e470b810b004a00ac0a780df03220374717846b08ce38c49008e2c82ff00c40d2817f1b6e4c44711417f834a0fac018849b05760b0415a8e211c4e388c0bf835e8937069473943eb865238ac012802b029e1144231846108aa38d47188e2f0586452c06e8101130635220d2c031034a0b041b9c9c1049d0d8e39e9494834b06947198363032236dc7178e23056a443a1b1c5e31c4e069471985f90bfe0dcc1948e2b1c6a118c03c8e17039e022c034832b02160094015814f0efe1e0486687e31006134c26b8e3106c60fac711914b07fe38bc6a4912b1c5a0fcc0d643eb80f2385c2f18e27034a38cc2ff8e350bf20dcc03483291c56118c0e7832b01161dfc3f1810b219a134c1b1803106be09fc710435f865238ac03c8e170116073c085832b219a135c71890ad02ce01a41a1835f22ba386a1b1c1cf0576365c7108e2f18120d8a1b9c3291c5638d423180791c2e073c04580690656042c0198031029e0c141f28e231b6e093c9cb87790efe1e0406d8e210f3620bc4018343034e148c33084271c5a0e1432692d1079a1a2c71884d323bd0696713819b065238ac03c80250056053c30f81a505860dcc228845510a203721b9c0790652066c30f81a50586060c30485e31c2e073c0458e2b00d20cac0858033003a00940158031029e1dfc3c080bf0fc6200c30083731c024b3c71884d308f20f241c28e2d07d61cb42c584bf29ba093a1f5c363134638820d2d52d034a184c3748124865301e470b83290936387c1848e2707d63524182814f0f220da23d0c14f06d11e4615b8b8889370fac6a4849b06520c14018860521d2371c71943eb8936178c194830500f2385c018804d1c3607241f58e270612387c12783d30f210fae24d80250056053c1e883eb1ad238cc06e82b7058237ec71147919b2e36ba39cc309230a389a2c2c0791c2e0094015814f234a041c71391330612387a24dc329060a126c01882528937161470f432980f2385c034832b0652114423a846f08d211dc7188e2d1c5e38d40eb808f03221e0440c83db07ce38a471986bb12550ca61f48d490b0a387c1948e2307ce35ba194c031029e0ca415a849a8b0b0fa42c28d488bef0f9c719432980f2385c034832b021600cc2fb82b5056e0acc70f8e271c4207540468329218206444e446598f2233c22fbc0791c2e0cac08580250056053c06e8d5701be040c6a48e1b02da07240a490ad0c02000c4d5449b9afa38d4308825087cb0ad41b9c0311bb10ca685887b102a2460c6784219a19a05fe1828252816f1e843f1830921a101e600e8079018e02dc71a82b91c460b0c70f825f12ee352205bc0b700f2046c70c808b023e047419582191c460acc15a8e211c3e0ca40bf87b31a92098c71983730bee38aa1b9ce1f00d6118c3bc81911af638ba0bfc32900f2086471182b51c3e01ac08d8e19056e389c1598e21068602dc045832b1c9a1de41b98e2b0bda1ecc7128d4901d201f470d817f14710dce03c82191c460ad470f806b016e046c70c808b06560ca47268779032238bc15b8e27056638841a1811d0cd2036c01983d720ae48141f18e311c661cbc2f38c008653046c70c80790432388c15b8e27056638841a182b51c3e087405b80db0656042c01990c50f3609ec0d3864b0c9a148c2138e2c8433086470f83291a9200c408e811f04d638cc712831b04a6180ca94432980f2031c00e89768433097c4d682611a92277471540b780f2036c08d8e19004a00ac0e381d11c36389c026926d058235245ec8e2280f300ac03c898d1c3e14947198df9016e389c4c68e1f04320f9471a42198066046c08e811f00f200ac012814f01ba263470f85251c6625d424d80df016e389c0358e1901160cac08583290dde0dcc39e8e3103a602fc3c0879f101a086471686571bb50dce0a7837306323892194c73906520dca10cc1d3070a149c32c4079816e389c4c68e1f00d6046c70c808b0656) (ReplayFast.packedGroup 6 0xcac08582c5057e389c71081d506124502084c13f1c3e003471883291c56053c2698109032236dc0588e2f1c46036c2cb858505720acc2c18e351c4217b4678861b03f104261948e2b00f2385c269813f1c3e003471880b71c32042c012802b021207240ea81471c36389c026859907ca35241e68e351c5a17b41c28183240638bc12f884f1c461ffc9348601209e370471241838b32031c9b04109827e387c1948e2b0482389c08482b7058a388c4d68e348213042418282410f42389a084c2411c4e0ca471584d3027e387c0068e31004a00ac0a78183043238d41af847919d60f9439e9045064e35646fe810884830ca471580791c2e134c09f8e1f00d20cac08583090306086471a835f21821de485690bd064e0f0c09f8e1f065238ac03c8e1700d2042c120801700f6380a193c0791c2e0cac03490c10f6242f409f8e1f06520fac7154219830604fc70f83291c5601e470b8069065617b424d83291c5604fc70f85ed0cd2003471880b71c3200cc012802b029e023404784a71c4238b4238852f084e0374a4a865d273d060e09f8e1f001a38c405b8e19065238ac019814f01b6060c046808f1c4238b415f852f084e38d42c5865d0bda4e7c25341838306388c063813f1c3e01e470b832b02160074856816704be1fe46a44183827e387c1948e2b00f2385c034832b05720acc71a8e210bda02348498cf0827f003471880791c2e01a4195814f027e036c15d82c1056a0b0c7108e271c4638d404681d51b6e1e0440681f90432386c0c184d30b32160a0c1c1830bc601e470b8069027e0ad47118db706560aec710808d0582389c0ea90c1217a0ca46cc4219827e060c0068e31057638841618e35011a0cac15a8e231b6e01e470b80690582389c0ea8781101a07e441887a50efe1f8c06d814f06ea0c9c6c98da483070034718813f057638841618e35011a0cac15a8e231b6e01e470b80690582389c0ea8781101a07e441887a50efe1f8c06d810b0062053c0c18e1b06ea0864193c1d509a6160c2c5858d0e5a081c0a0836083f302dc70c83291c56148c297886b1c59060e09f82bb1c42023419582b51c4636dc03c8e1700d20b0471381d50f0220341618e3501b6003471880b71c320ca4715818309a616641e6903f1c5a148c4354183827e0ad47118db700f2385c1608e2703aa0aec710808d0656042c0188218827f04fc1948e2b00f2385c08580311ce6178c1e587ff0c02093c1828ca116cd04fe0c1800d1c6202dc70c83291c5601e470b832b0062134c193813f0cb238d41b98d4902da386c2cc83cd1c5a07e443f4659816e3864091812100623982193c183001a38c405880b71c32048c09080791c2e0cac0858031064e35240268e1b03920dcc71a8e5d06be095c18290ac86e702dc70c8123065238ac019801d004a00ac018824f04a253742fc8e33116213bc711432780f2385c2698183001a38c4058832b021600c4193877b03aa389c018837287cb11e439e927c879b11c4ad04327801a38c405b8e190066053c04780031c5a01fc238852f083e1da42c18429103206962c6847c8307003471880b1016e386403c8e170656042c012802b0062053c717920308d6386c06e81c9020235240b6818309a6165c2c1852f1c5a023c3bd4183865238ac195877681630094015814f01be064406e846b1c5d0036018800d1c3e02c41608dd9001a387c05882c100f2385c0eb83291c56135c05b8e1902460484195810b006238043ca880303064334046808f001e388471683cd0bc6418c12b865d064e1bba0c1c031034902c60068e1f0062389c05881831b6e388c15a81a5834a07e62f182508307389c0c183291c56042c03c8e17016238043ca88032162003470f81d709ae02dc70c812100d20cac01890cd1aa2003c71083cd0576178c1af82571c6a0cc491d87130e5e26620c1c3291c56042c03c8e17016238043ca88032162003470f81d709ae01a41958183219a35446eb4183816e38640918db71c460ad4ab585e3034902c60068e1f07ca388c6db830500f2385c0eb83291c56135c2a980b71c32048c0188253049e3e846d2400d80f2385c00683090162389a006c1f91c460ca471581831c6a17b432c80791c2e075c26b832b0216069400690cc816302c470d81f91c460ca471581831c6a17b432c8553016e386403c8e170656042c012802b029e0c1471289e306e238849ed808d0e0a037c0c880e901ba38bc6a48739891a4cb2382c1d709ae52243fe40b183f2388c1948e2b030638d42f6865900f2385c0eb84d70656053c38280b1001a0044182886c8e0b07e471183291c56060c71a85ed0cb201e470b814f0e721c140d24659865238ac03c8e1702160acc15b8e211c4e0c2432c8e008e730ca471581f91c4601e470b81d709ae0cac085814f23b61ff20c1c1f91c4601e470b81d7065238ac26b832b0216053c15c818306be4334382c30512a90d7e018808d011e377c71041f980f2385c0eb83291c5601a41958db704be35241af8e351c0a00c40fc435f865226b471541f9811a023c7108e2d02ff0afc6e840b7816e1e4471a817f1c3e01e470b81cf01160ca4715832b02160094015814f0572060c0fc80dd1aae040c0838d491c3638bc0b684550e0a42b471883050e7107e63c88e3500f2385c0e7808b065238ac034832b08a2)))) (q (q (ReplayFast.packedGroup 6 0xcac71781911c4606740d6806701b6114423a846f08ee38c47168e3506e6137c0eb8e1686e7193404687810fca13e2159c2b31c450cae7118147065506760a3819d06571b34719419da9f638ac0d681471c6601346a4814f1c5e064422a832b1c5a44ac85e8813033a388404a91331c3e0dcc35c847f24ba4cac12d8e1c833b0cac7168e2b1c5e53ec0a38e33029e0ff470f82b5033a4b121fec1ad009a3524153887f1c4a0fae8ce888286e7053c6f490ae865753ec0a780972266387c0268d491c4a096c17d8e1c85b7086470d42b385660b5a0d6c1471c66442471a81ad1c3e17b471581470bed06b62f1814f056a53ec9624147828e178c0d64147809a35240a380731bcd051e011804d1a9200340a7826304d206b470f8e1d1c4a44cc844821f063a1144189814716ae38a41e88e2b23fa059c19391d91c350aae8408250835b01346a4826304d2387c9438e1c809b053c03783ff1c66008c0d68e3506e601341558e2305720fac34b80dc855701340d68e3507fe38cc011806f029e0b6c717846d05550b6e02683730bc60b6c71581ad1c6a0ffc719802300de053c22a847b05860374239832b1c5a204c1c28862809b0dcc2f182db1c5606b471a83ff1c66008c0268e1b00de003406380ff0202388c717845507fa387c30782671c3a3894029934f043e0c4c6c480371cba2d5c1bf83931c520f2471690bd143d0ff61ff8e330192031c011852486e70ffc719802306e6387c1fe80c7019214921fec2db1c560ffc71983731c3e17a40d68e350046013470d806f029e0ff423d8e23016e0ae41b08e2f01ba38b422a8479070a38c41e4903110dd11ee70f83ff132d0ff61ff8e3306e6387c35c83eb04c2388a1f5c1ad1d6238d21e1c0550ff10dce0d68e3507fe38cc011804d1c3601bc0a782c3225e4a249408d891c4238741b980dd08da38bc1e186b90d8237721e1c04d1c3606b471a846d1c5e11e47188191011a0b6c715806d1aea0a7ca7d8e2286e70ffc71980ff13d50b6e1ff8e33035a38d47098e2307d60dcc1ff8e33035a38d47098e2305b6031c9408dfa86e70ffc71981ad1c6a384c71186111bf50b6e0d68e351c26388c23b83ff1c66008c037814f055703741618dfa835b0ffc71981ad0bca182a0d6c1ad1c5e0fa4715846307fe38cc1f88e2907020f2440087530556387c1b98101004601bc0a789ad1c460b6c71087b31c2e0c2471382b70e7203721b9c10107fe38cc037814f19e209847108e2305b742bc15982da85570f0c25383e91c56118c1ff8e33035a38bc1f88e2907020f24401810100da008c0268e1b029e4a2471082ab07fa36243c08db706e6388a1fec3ff1c664d249a289ec87d7099c70e43c387d238ac23183ff1c6606b471783f11c520e041e490bd00da19a4011804d1c3601bc006814f0c2e0f0c029821f006e16ec30986af0e2e385c8449397211607247118e211c4e36dc6a843c38cd20ffc1f483c30c2d0f9615290c087870ffc71981ad1c5e0404011814f13da0dce89982b505b7123416d41ad87d238ac1ff8e3309de388c35d8191009a386c1fa8e2906be11ec85e8e31102606b44958e2c86c311cc15c8d5686bf11548bb432b809a386c22a84791c620ffc2c989d31c650ca69438e1d1b0608a611489d683f3064416082bb0586389c7108e3503aa02346b1410988ea138c1eb83e7005e38cc6e3814f048244ca01cce250072388c15a82a9011a0c9c6c480e9060a01cc0a7831b03f2385c717810913d21c2c90f809322a6215c9f74109820e053c2288109226500e6154808d064e3624074830500ce053c13582651c4a38cc70e8d8b043e0ca403f8073001a00e40208e2929ee0f74716845b1c550ca61ba800d029e1d843ef916f1aa50c9e0b68a40848309049a44315a3d638c2120c1031c36041c71782199c4a07e6182831b062e385c4a78e26830f0c5c1b441838b66177a0a8c18702be057427084eb062901e60c181011a92054403c41839c660544711846d029e060c70f825f07fa35220c1c2c30bfe4b120a8c2b9221e38ca0a3c0e91c36051c0ca8e24828f0644717814f01d2432470d413f839a49d205bc1071c1102c66a480b1016e4bf471140b18212053c05882b92295042604b80231c5a38cc22d83e31c5502de0398bd88163352403cce2304be260c70f4011a69e25fa006c033065238ac05b8e190242048c006845108c6118422d84551c6a38c47168e2f0a5e109c20f86570dde1cdc248931a801b02dc70c80791c2e0cac08580250056053c0068e31021200440a38e3506be11e406e80b11c5e0c448a981011c36388c6a4816d260502c60a38e35027e387c0068e31004a00ac0588e1b009a3e1c42940b18022051c71a835f001a38c40588109027e387c1948e2b00f2385c034832b0392215486089bf1a91051e0068e31002202c408480b71c320ca471580791c2e0cac085801d004a00ac0a781471c46454c71781511c36072442a8d491aae03fc23887f91c5a059c04787fc82a300440068e31004a051c711802b29f649a20a3c3291c5604fc4d68e1e8023042409f8e1f065238ac03c8e17065605440a38e350bda004471382b71be1054606d8109027e387c0068e31065238ac03c8e17021602cc0c88db71c5e388c2c282b90566054471a8e210f2617b43f04147821204fc70f80791c2e) (q (ReplayFast.packedGroup 6 0xa2473243cd8922113a1b9ced91d4a0cae0b58df28653155467a432799fe3364689431d83b64e3a18ac1e728cd0c4e827858886231b94376833085e7533c33042db81ae09420fcc07303f10aee33489b48567484498c42a186ba0b8c0a0928e84f709d4a89425586b250da120c3f120aa1b5a114c6311a3d08760f685888433106433241918152031c07d905d0501061ead6854d0a9232ba0a8c447217211320a7c6eb0dc60cba084c45703b220c205ec2c524d502c608a902080f303bc1f2404d91de25941ac835d146100fe01f8fb5051a3d8201fc28f05163d5a01cc0f1239900a602d94f680231ab435a84730cc9003607488928017104c8ff400788863b7a002c0050052032406380c1000e387c15082af0a4a388c71a8e330d920b62003c00b1c36001405e8029018201346a4814f000e389c1518dc31c4638bc10c803e801700a40818e23000a0a8c71382a11c3e27e46b24005801600140068e2b0052032406380c1020e38bc0088e1f0a4a17da005c005001600e470f400b805201346a4800b1c3a3754008c00d1c5601346a4845708b238c471a861102110036026845508c611847178e35016238c2005c21f0052031c0268d4904a2002c711826b1c664b842ff82551c55002e01480c7029e041c6be8e2f1c6a11543088e2a800b001470f800d000f00a4063814f030e3892002c00d00f2385c01480df0192031c060804d1a92019c12f852504b6388c7198e1d020e040c7178e1b02da0724005883121821d8485e9117002238a40038005215a091442783dd1c55002e03c8e170052040c70d81c9009a35240b6808d011626dc00540118052037c026807f1a91003603c8e170052037c0268d4900ce389c0ea80111c46040c70d816d001a387c1848190801b0044711800d1c4e00fe0268d492112387401f802900f2385c0818e1b02da041c71781d501be019c9cb8e211aa21d946da4011809a35245ec8011001b389c0a8800d1c3d06762cc83cc801b06740458e19001a053c0d5419d860a01e470b81d50052037c063804d1a92019c86090bd216208a40ce821d1c4638a413582651c66387497092811c56178c1af422980f2385c014804d1a9200340a783111c3642ec6a9421d809a352401480c3018200340ce8e231c4a0c4c18e897f03f3087c5ab419d805201346a4810305b5054618280791c2e389c0ea802901be01346a4806702a2064612d82631c3a38cc0058831215a1d848e1400b805201e470b80df009a3524046800b1c42052499586011c52055e3b3911682a301e470b8029009a35240b68e1b02062e2203cc02901be01346a48067001a053c0c884d302ae040c70d80790ea207e40a88d79064e389470f831909d2389c71581cb055a4d0a0a8c19d1c3e05440fc80790052055c0818e1b01be01346a4806704b6387471283191c4e072c1568831011a13b20fcc02902ae041c717819108aa115c6bb8e2a835b164c2b1419d939e05460ab8191005201346a4819d1c3e090438a8150833b06440ce84e91c55067603c87510052055c0818e1b020e38bc0c884d301be01346a4800d08aa49ec73b83cb1c6a38b42f185e91c6655e471082a70eee073418a415180f21d4401481570322134c063804d1a92090484485e31c3a4b4c2788e2b13260f2a03cc02902ae06440268d4900f2387c120871509c242048748b5900f3203c0268d4904c6096c7198e1d1c4a00a40ab81031c36041c717819101be032406180c1001a053c27484e109d6139439481511c56089471885d308aa01e42c9847d10de38a421486b912a239041ca85b90841055e0268d491c462f64006814f02ae273c0ae41578322055c71180118052031c02680111a9100e601c8e22832300340a78d4b02bd051e0c0815e8053051c0148e1f007301344054029809a35240a3802904ca387410f80cd00e600341358e331c4a0f9c71580390322180c03c40399c5201346a481471c4a09ac7198db700520a741618e35057638841608e2704ca38740ce8e2f0d7e11640468067029e0e040d6934500720c6c70d8e17032a0754418880f22f506b60268d4900ce00340a785e30bf2213c0a890bd03f2385a0cec147009a352413583f91c650646039804d1a9200341328e1d1c4a087c9a2831d00f30bcc5ab402980e6051c6db804d1a92019c0a780291c5e42dc716808f032238ac22d838504d6099403c8e1d1c4a38d494090a7269e0c6c15285e31c4e385c0ea90be832300a47178073029e11a406e802307c638ca014c147009a35246b78147009a35240a781911c5611540ce85e30bfe180c2fc8e35054a1afc1328e1d1c4a2644853934f06361a243428e270626385c325872f0dde0754718887f1c5a11c42958028833b051c026898a832318141144147809a352471181471c6606741958e2f0322387c15a8605065106461958e2f1c46067403a814f07fa064422c84531c6a38b415c809701b9064671181471c6606448848e348323388c0d682b31c420a9c1958e2f032201346a4806707d6023486087b119e20c141fe8e25033a01d4006814f043a38b404b80dd056e389c1848e451c2d087671181ad05663884153832b1c5e06440268d4900ce0fac04690c10f6233c43bf87c30f021f9410e83730c9a0adc345827b06ba389a1f5ce2507d6388a1fec2b31c420a9c0268d491c4a) (ReplayFast.packedGroup 6 0x430c6f9832b1ece34ac07c82651f9934ae195830305d61b9c91a8f41218637cc07481991d4a3b640b480ad1a0634ac0da8f0923e207949ae8fed0e860132695cea51be600f46a2432b80b202a407b8f411d4a03d46f9816f007a03e47e680df06563b648fa8f09021e06d40e3909906ea3fb412f86911f250cae75280f51be600f4195810d066a031c06280df01ee01fc7a08761039221643c581491e120c140d58031049e0da46954d4787424ef26a2cdf31d4a3b641b9810d0f0934ae7c991ef1fd921fe046829f218121b643f886c9a2b206c89b8e769a1b125c36b844b01f2340a292c2cf046e1492681c44b261e111a67ec47325b533d6389856b0e8533c620c91fe99df0d3c8df8f5899d725ec9488f5899bb079c0d74cd78d1a4f7a66ac6f50c561c7a669c6391a9d32c61a98bb8995f11cc20f4ca183ea0de25dcc37921d61c824c2cabd0a862ee2188c6a323fd0b0618882c1130932768a386078c0e2ba41ae8aa498b3117c8664bc7978e152455f4c2f97e615245684c298a8e153c5964c099a8e0b5462c4c0183f64aa24bdc34f068d1c4658585491961181e1a9834f157515d62ba897b0e221d0c3038b8897c33a642f58eba97b747c483481aa97b356bc2a6854515b92e8e1fd844e9483125c36b46078e3212dc2ba917512f61d0c520836506ce14cc23991f5072a2f7432b81ab247a00c430385c32b6a1ac25c6c1ff03ea2b1a5c4c1e50d250ab615682a91ee12d9e5ee853296b353541084a41896e15d44bd87110e864ecc279c1e523e1139e27384f294731b9c3769552946304746e44a1f8dd61b9c376928520c63e8c30a49f986ba43924f6c6f90de62e324f5ccdb1a2926460e3899090d31bec4344777838e1dda4f4c1ed19d51bf637e93ec882b1054ad949dd811a55f2413c8270fa9275e12f92729037116c40d49cf885636c24e4c455233d1a46192869086c3025c1b0414783ba051a4e0c5b91b7926fe0758f32937b03848e449b7856e52ca1eac71507a9259e2338966935b06d472949ab8e5a528a4ccc71d133115f6388857c934700bc930401580da00524cec2ef29b1209e413947e93331bcc67742ed85da505a053c0a726ed265e07b8ede862b14bc18a499380ba41e24c8c0e31a9926360e79568931714bc8244987857e196c14349858dca4cf24c1c1d90e5e3d6a4bfc48d0d2e0f449e94977892225961d7844692ab0d3c47745af8b4616bca1f4171828205c24a8c6432b1d253e2bc91d286270784189478f8f1e02fa468c5b125d6184c16188d0911719c4445939091df0b8c42547358dfa0d4c87992f30e69234e92d871e91a311e435948b18fde5272453c6430dad224e0fa901921d6538a443c4b127fe463a442c49f0b95220e689819f169921fe43f8d3d0cf6350a43fc66d0ce234ea436cd411a8e19ac6a2409b813637b2435c88702b921a62d5867b0be1219e8f285368ac70b442b148638d3e47fa42bc713065e4aec1994855893a1482429c3af2485214620c9325097e04dc02f8057256120de332865f057e1ad2412d5910dad2036314946c85570cc419982c10555202e7918ec102da37123fec2c104ad1f8e16a8fce8fbf47d419844b985ce12e23dac2e30f691f6e22a847e8f87168436c928d0cc11f0610c86e925851ece1a98825110a21f42c887ef29c51e860a786148f3707ac2c4479386a643923c8c4e527251dfe22a88548ef70724101477782de3b1a3a9c4e51abd1ce637582ef05da512a385c4b108324c9426841918b6608640c192b1044201640c846a98bfe44ba2b8c70f0ae21aa439f4705803e00c409b46db858246a2366c0c723ad1abe38787428d2745f43a1469183d24932345c467083d1a2622e92528cbb030406582108cb309d4a17465185ce547ca4940ab80ae02aa326c4bf097a40a230dccdb1a55183e01a827f050a0afc98b460b883246d2302c5c10431180e30186051b42096c790460584ca09646ce46039e26366c12f8f0e8bef011c07181b724a2068a2c2c031003a08f22b1c62f0ce220dc9a54525a932172a27cd0531bc63bba12ec4f904ba234c29285931b7114967a782631b750976468826904ba373c2c98dcc89f313e478f8f6d0b263daa27cc4f90a4a096c79485931f5114966d685931c2113e69778fa689e31a3c3a044ef869e07d491244edaae63bbc81592e489d718cc91c82d521ed11de349869087770eec26843eb85ce0ce4098830287cb1be41f5847707ca2e3c96b84eb07ca2bfa275c3e50df22e3c6178be1069a1bd467d86f719a21b6c25794df0b7233f4a1b8275114e1fa21f2c47707d61bdc37a86db0de2448c3a0898519aa261c1a68bdb1852137c669954f07ca0b541bb87e90fb20d1413889b504ea335a23bc3eb0de611dc68484df8db2126a0b8c72502e21d6c43d449b8c6208dca4744778de61bd468686f719ba1bc431c85b107a6184a1fec2e7067241fa1f5c6f307d60ff4681445187a64baa1fec6f30dee141466e43eb88a20ff41f5869507ca11dc67e86690db2126c362885d108e194413a8be089370b4c617447b889e112c1c3842688ef19a423b955b0e4911de37b850518510fae37a8cfb0dea1bdc1f543fd8dee1bd431983e50d2a0ff2228c6f70dea1a7c1feccfb07d7335427e8c9d0a9a2c721f2c7db19fd0a2604b847124cd00fe01f8e6b1cae))) (q (ReplayFast.packedGroup 6 0x1c7a45fc07300de238a450c3f90da91cee059807e827b146c09e4215867e026a09ec0650a2e151447b409b827a1cec45f88a10a1e04f439d88bf114213fc04d813d117e22d403288a30dee233410a8894917f1cec46688bf0a36019428b850b12e21bdc46a821583f6085245fc73b0136145c4c0473b827a097c2a6889484bf151428d8064842b2334039806f042a3c8c6d1825f2201131e0e68202827b059c26391391d2604f2263c16701a2030c105809b119a0354068807300e201bc76a84ff0a1e01940ff8eb7098e26540a084d7121e258c19692f10e761622263c07100ca07fc75b806f00e6202c26388bf065a4bc41a686f1244d22fe2a488be898f0c249ba409ba5f6034404d87071af2154c349409b81a6026c32380c305be18fc46680d100e601c41b888f9098e233404d863f0c8e034c068837111f2035435a80c305be2424481867111e23f42484c8cd013618fc32380d301a20dc447c80c305be0d6410948f980e624244fd89db06b2270a263c91305aa3b2a109c2d51f89026e46680d301a2030c039807100de4bb41b885190a12019426388f90a3e246c10981ff1016026c1848eb69afb127436a4d7b8cd61b0a6bcc519098d16be44c86e9245116b62d685ae9aef01cc038834105ce55126bac4b1075a134249dc51b06812336466854d1276143c2a480649ae3197c33282bf2acd28e615e8a3892470ee484f475d8b6e087c2ed457f86ce15fa186c34f061a1d7466a400da00a3fdc230800c8277248ca50400d9fee3d148008edd001a37da04ec09d027535be58c8b0f0aba2cc26b4c09326d9027604e81bd036a38f26b2c7cd1ae5358e2ec823c9ab710e4023838106be56741ce491d923a003c6ad494b822a252a6acc52b08e253c222fc59308bd1f8e31987e29aa70b3c62b4d4d88c60f2a4f6c6f713d9250e4a18b069a9740542684d498702352a52ad3312a65277e1fa805314aa0ffc6a489df043e014c037934504a2054c11e80cd104617626a4c3ff14aa35249a2821f29ca0fd4029823d0672549c2ec4d4b80da118c85f4d4987ea014c4ef4d458e2e3202695d4e5193b533c96b4c8185ce4462633c6ef185312fc25e803687270e4ca8f4a5580a61fe4063928107ea277e94f9026936f1d042c54943a666153c63248cba6662baa462c387075e26d4210479f88b21afc240478d81b2107a251c4a30da91e266148af70a9232023c1c4731285181e07989de8a0f02549a844f58116449222fc45301e204fc89e4373993a181c5694343a816347a195c6f524bd084680b901d2749057603780512b0d04ae2a78a5481cb319c2a6854b15f1038e25884bf026d02fe22c8d8c80933a9407191f51e12043c02482e7246a0cac7378043037604ac09487830f0e1e243cc876f0f5202fc9ab8fbb05163f3415b91af05ae3d0406f81c70406151c93c40bf8376043c0458fed03a2469c96c8fbb0a4649948129059057e3f347c9832f01ae036c14e900325ae03940358719017e162c2328ffe825747d478481bb02ce04ac7a0816f1be641541ff8fcd20021b5c0ae8fed05160dd47dd8ae520b20afc35e900282bb1a441308f9282570774366820b20b2040c7dd828b1f99012607191f51e123a94024803100660474181832b1cde05740b3812b03d242d43a9917e8257059c8fa8f090376010c0878fed03a208443ce879f0f0e1dc409583431f760a2c7e690551be603842a580a48687059c8fa8f09011649948129059057e3f347c9829d2006039403580bf08ca1d4c7ff4211a3ea3c247f681d1234e06847dd860720b20afc3a2874109ee357a0aec1bb0086043c09487830f3205747e6926506e63eec0f491a71fd905760dd810f008604a43c3876f0f061e6407280a5051610a47dd902520b2419415f8f931fda400c03581d125aa119422f92d91ffe3fec2918fda8093038c8fa8f091d4a01240da81bb1e8239bc0ee80f70422057428381648093038c1a18167009201ac46588c5117a3e4c1a786911fd90d0e0ae8161238207a40ee857f0b3e3fb47a08c9d2639012675280e323ea3c24087804906060cac737804302521e0c3c3879909ea035c0e281e920b206847f683431f7513d60b283731f9a0a2c7dd822120b2419415f8fed2006074496a846508c63ffc27a8ff486e749947dd91a7243a3fb2024cea501c647d4784810f05ea0ba47b3804902521e0c3cc8d451cde430c6f982651f9a541c7dd91a71fda07a490e40e38f1a3f341b980e322ca430c7b382651be51e361b9809101c6431c7b38303246a458c37386eb0032016c2ef92631fda1e3411b84e68f1b1d047c3874286e739bc1b98f6706060ba43c68fcd2a0e0a347dd478d9cde0dcc1478f6686e73a94737804301c63b640868d2b1f9a040c3aa8f9306e626dc7f691ef0f1a425c09481bb1e12479c2c282d905ae190c88349b783be0adc4db836905ce1c4c199437382ce41541b94d2b9d4a39bc021808901c63b640728d490442409482c9065057e3e4c06b829d1fda400c0ea83091a963c240dd8d2b021a46348514d4b81c63a9476c810d035e34ac856845f08ca352a6a4cd491cdd352e7ff852f1ff534ae0b390d306e5038e7528ed9021a3d040b481c91a5639bc02181bd01c604a43c3876f0f5202942a382029a930a2c7dd4d459ece0c0c147828d05d23f34a838fba9a57) (q (ReplayFast.packedGroup 6 0x4f3a6fcc5891be7079c29c4d978dd216042c481eb03ce365c7ee4ac3958615745624df1948203e42074de98e3a4ccc828854f15fb150457e4de7932613426eeccbb0a9a2cea6dbc69707a2185a449c6311125341623c82b901b9224e44985051b6d224e38e88932add2a4e1d08446912718cc6728ddd15261c5c59b8db7188e40640fa887d0fde0de41a688930e8615ac2a18d04912718cc6ee8ce5166e311c5498d3711262fe26efc12f006d377628d8db69bb30b3c8794dd78dd218526eac54d0a7e2c6a3d0c717056e0ae43d04dd185de54c26e7c24b19c537361a9901e9b7330a43284db79b7215246db4dc983f643d26e3c113066526764ce94ee9b87483c5884dc1938236f681288aa9b7756ac2a68b269b7318cc68d4db78c662cda425d3a527fa52723e9c14105c60d743e9884a868f0d7480d90cb068e41d23e9c7d10fa61f641a3c553068e066c9934db584e21f0a6d7c6a10d460372142d285050936b611b90e09b4b1a3c36749718e7e25c4367409b89e2026c39f4d9d8b4209c410c48459f4a1d02419c833108a51ca6ccc1330a01365e09283bb006d365637794650992111a6c9c0c7206d36463a281df2141363e06480d90415363694486649a2b149c68a4d8b8ae61d0a6c4c3650d5523be1a781ff20e223ba6c3c0f90159352e2d180a30a49006600c8d4a8a0f00642834d69803235a2633c01918cd30a600c8c2894ab006452a49938032264a412c01910491ce600c87388c9b0064326428980320a226c1c019264535fe00c94c29af30064aa646518032194223bc01908ed35de00c90b6805300640144b5780322d5a6b2c0191db502de00c80b6817b006405e496b803225aa675c01929b9208e00c882293ff0064aa7410580320412482c019120927ee00c8f8693eb0064a7b44b9803212e24f9c01929a1126600c849893df00647c249e780324e9a4f0c0192559276e00c92b493ab006485749a38032268a4e5c01924d1270e00c924a932b0064936498180323c324bec019208925c600c91a492bb0064823492d803240a206ec01901b9122e00c848a806f006401b491b80324052489c1f506f9243e2b592288c1715ac8c594a70a6d08be34784190c16226411786e3057a13c2484c68f22ae1cfc37286e30e2614d44f189ae827b1a3c2b580d1027a455c3728713135e278c8c5455185c625ec1a78e5120e60de408881b903461e642a84903833e33aa47cd50f0da123c611089ae919b1b9c37582e909e241944d7483b8b7254f202dc05b22c51ca69a58237059e359441d409b81360af411787292aa1026e8da809b135d22e64d988950d9d22d600c868f0d9e26cc74a8e4b0cbe469437184f0912b006438992d7234a1cfa3f0c03128c51ca637294f11ab246f2393c6a704fd0cf602b84d085bf0b5470342098832485429b4195803230a47bf8036827b15ac37486e30a66195c06840d5803245a2069c2092a8503462b5873e81874be4a2e9448813716fc7ed407584e20aea039c69f257d01c6125949e80df044c0af40659afe057a013c3810735009616892588033026c3938729027a00946bb834d0bc60d04182861f119a034c061807500e60064013806507e618e431e89cb05be27d416a823d286e51bc11b87e91eba3d7c7a487c706be526c3f0880080cb233404d87270e5204f40128d77069a22e2012c0d5027a034c06880c300e601bc00c802705ae08f4012820b0c05009606180d305ae225409e88cd00e201bc012801903fe01942878137059e26e206ac0d50c861c9a06ac7270c3e233406a89db01361ca44f0872510fa1fbc43c875905aa19241f980d301860b7c09e834105ce2254039807100de50dc97c9449069a26e419b82ff0e26060c4f3866d13a90356393809b0e52192406980c305be187c44a88cd00e201bc45a82d511e208cc17f85d3137203541bd87e90fda1f1c3ac900f289209c4334866106790356466872701361ca432488b505aa01c406980c305be2254037813d11e20bfc4dc823306820b9c06a8073069a0cdc38986b5032a26d413892f9290a403a47bc2d52201065604d813d0e4e1ca41a082e700e601c41a683370e2623340ca83530ce2090c49648f181a6030c16f872701360fcc3948649116a04f41a082e701aa01cc03881830d620cf41a683370dc6177a19ec0d3004e0a0446682d501361c9c39488f113de0cf449648f1919a1c9c45cc61f0aca1c920cac8cd05aa1c9c04d87290c3e27fc0ca89f2916b026c17e87270c3e233404d872913ea1c9443e87ef01a6030c16f889500e201bc45a89b921e922d616788cc8e4f026c06980c300e601bc16b8726913b1c7c2b2c56510f9225644e813d00ca152444a48a3a1d6335244ec09b027a146445a88cd0a0a228c37b872310fa1fbc1a082e700e601c41679437069a0cdc38988b921e62272471c66b289113ae08884ea91ab11541e348bf8c4e0652275c52303450cfe37684d084bf0d3ca8c9010842b19240a541958dea065209ec09b067204f20cac66b11a504f609e825f032a08cc19f82150df222fc28b88cd00ea01cc4be8e470c6613ac469900d0cd218e430b48bf8186034c16b807500de4dcc321851712ba45c42a38064867f4ba40ca421584be026c28b833f1301065612f813d0136085428b8981032a233446a86f90a3601940fd88bf27ce) (ReplayFast.packedGroup 6 0x14840388e2d0b621c5c30f81771c2e176a0bbc02300e238b41db83a513de1a6438b817707aa185619c8dd112590f5630f871725d616c430a83d1242255b41ea41778e2e01c42d88e2d076e0e94011824b006e054ca5d8e2b16b235140ef81768aef16c438b80230c3e0f4c975824b0aee278470f88d1270d15de2bb85dc9c5b01c42d8861f0bb138ae0388e298b6238da359c24d0d65248603885b10c3e24825acc92d02a60ce40968c8116b20662713cd8f0b3d1a660388e270c3e1a649e59171093a441c16b94c90b66484401184b90cd2187c908910705ae03e4835859f0aa6525418082fb29c214bc98589690c562d0a713c0710c3e1a648b8849d220e0b5c83580230e724a7c38b93bf0b620edc11c8c670a0a52542cf4e258ada167a711c54f18e1379e30f952b0046176437486e31bcd38861f686d29c3f16cc25d469980e2008c30f8699076623f4a9586e90b6e08a2709d4fb22190bce94482f28d3301c434c8e1318c1386e011861f1c35387619c861f0bb60fac6c54e1b93c237a641185d898c337a43158c609bd337a42a5862b18f93866011861f0bc251444f0414f8b6e09440a74de98c5632a26c5c0230c3e37a40a988228d331c7403893bf0d32555c6c585208d33187c03885b10d324a7c1d293bf0e2e008c19c892d025a054c9b394b319011a6638b8699049a185270bc3df13be4baa709c61f1c230ebc8dc849305ba4e6411d844f1c0b02a48638f549c074dac2244dffa87607d40fd8a869bd31bac6f44dfd8046187c4118b570bb137eea6793ce9bd31b8c6cb4db78b6e377a6cbc3331b2e0cc22c4d4350b11365e3ae94e49b1716c401184b8996730742a68ade990b1c4c1b38d8a95e7152c5794c618a8a151c63048b98046187c34788b880e301c464286310c56143c659854d166532160388631095e01c431585491665310e3158c4298bf124c26e4c0f806a008411e4a918a9e317a449c6311125268e3158a9086870d0c67c4901a64e11c40ad48938c5634c2257c62b1a2d056e258932482ab246c3774081818a517a038c0810a2e0204449815502b612bc0118135025e360c173861f0d2a268c0388dde895f0b9c0118135025e360c38b84ae82b7055417380811126008c0ad89010faa25061b383650919240638b84af0dd21e6e1f684d082b7056c0aa80811126008c30f88270a1e13fc83d415b82aa0b9c040871711261f540ad84af8d2e1e6c25786ee8f37143c2c0415b80460b9c04081550b7216ec28785bd11261f5430f84ff02b6365a27cc2fd0665055644981550926127426ec63118f5133626686ee82ab224c96081550c3e53f436b432389961bba0aac71701020b9c26e86970646224c30f815522aa0eb4227804f0802414c27c90251ddd055604084dd09fe224c191850f2582187c36b871701020b9c34b8dff058e1c8c43e87ef02a91376449808109fe0c8c173861f09ba4c9c9c9879b2a8913760408893258213fc191850f0c3e1e6c2dc80810b7637fc449861f1b6e109c8aa872310fa1fbc26e82c702a9137626e889289f71a3436744dd8c3e1b5a191c89325820b9c0408717093a124c26e8669064613ec34bc4b10ddd13eea08901f2a2a0d4c607432381020fb401186e90b7a0c8a26ec0810e2e008c30f936504960f841f686130dd20c8e2dd82299bbe13420aad4012a2a43cc60740819126008c040850b02aa0c8c0f682290d2a0d9424684fa84530c8c0f684dd0d2e08a226ec32303da187c26e8dfb1b6d1376aa3858886470ce417387170faa320419781eb04521a5c6fd42298a3616220bbc33909ba14020aac8930102142c9608155069a146c0bb8dfb0cd2407c1918545045115de4ef840082ef224c04092c102ee13ec34c8dfc82ef224c040850b02aa0d34960849d092612840bb8dfb0cd2407c642417786720b9c38b8023066645b49b2415586720b9c38b802319020cbc0aa824d091a24042bb89df02ee1402480c9411bf515de0a982e70046187c20081f902f61402246c48d0942037226ec9df03310f5638b94e6864718c465d40819126187c1918de90e3a148417383d5010215dc1e987170c3e184c26e8e5c8aef15dc1ea88930c3e1e6e30486ce8aef0f5412680811bd2224c0118493094203742bb8c5c87ab02046f488930046187c480879b043a380c34a83d48f370b9c3cd4e03843a07b4492c36501b91e6e38b87d50f360cda480c61f11260f4c30b89010d2a1a642728d012a8902066f4871d0102148227dc61f0d9d0206449861f01020c8e246815b8d2e1b3a040c61f07a6020444987170646056c3048023049637a43468a552572519427d8c5d07621124027840089f70204449871707a60c8c0ad86091bd24ae42498c5c82b70f4c12680230c3e4ee4374815b01ba0f5625086ce86471bb419184fa8103224c6f483d3270e1c5c011861f124a0f5430b8ce30d321ba46c1815b01ba12840408401076210842998afe9bd337a42a988931c061a54334930b1c0137a6449849d0b3e224c70182e71c0a1a6483586970d1a187c5208e5d1bd2383625e84bf0842479c29b4e098042268a702c8931c061a5c34c849d0d2a1c5c2cf82e7093a008c30f94b3066e36cc36b4dff8de637fa701d547112538063188ddc9bff1bdc3188ce89bfb0ce41738717065e0ccc0f4836e9bbf04d46ef4dfb8c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153462d4c63956e2d145728ee3159d093e161875d049d316e3188cb6973718c468d4b578c662e6a594cb290c4e55c24a8cb570a9e2542505c54b1415310e3188b3696532cfc3118b3691974ccc465854f0a86316a581cb030a8a15345944b03995215245814af38a7a2bba202cc43080a2bca57ecafd160a152c57a4afd8a9a153c63148cba6662bf446548df91be31925cbcb970a922ac25bdcb7b0a9e2ac25cdc62b167d2c1e5cd8b070a9232b25cdc5450a9a2cb2548cb9b187a15445f8489391262a443168c6598ca153c583489391be18b470c44dd875a113a1a1d3ab068512be3118a70809312bc287861f18d2012430f84af1a421372257c62b1126375c257861f22e21274024910720d6550c6db933324dd375e30f84af1b6e4f1237fce4f26be1bfc7744db789260b741d78db69b2f3864548469d86e22f64a978bce895f224c2578d970c3e1a72257c049095e18c4ad54b8b8dea2e2a6ddc9e12485224e30f80491126127436b91b12795365e38e8e0095232a445804c43880a2c0a449c61f1126310c02494011a43124c27f83ad22aa33ee227936b2841310e449861f188631a647e83b30dd2178462fccfb09a1310e02486311886317c30f8dfd1a412e165a1854d1985224e024861f1126365c9e28e0318d20b72449c04911262e146cbc493278931a602c8e04895f18c425743a3876a0e8c4f94b838c2e4edc29986e51bad2d8e6cb85490a9e2de2512c97f1616152c57d497f8a9a153c6344895a78615342a58ad48afb28942a68a04885b2a942a68b6286e322545c1854915510126024955706e2143c26e43718046187c24983ad22aa113c8618401079e414c2589249026a27cc05491e127c90126038871d0046187c6dd939912fe27fca0393bf0e2a4f141d28239093a4f2c8b884210afa441c334909d20d60dc46ab859f0a36154c3a983411dae4c2c18080491ac210b45324dbb8e3a36ec700c6311c3936ee011861f0926209c7008b851b764f825c2c61f17b237f403888951709387670c90510a9e2c0270cc54d0a962bc26fed01710fa1fbc10893d52939260e23289829bcf017401b4dbb8cd201c480f863109cd365e5538547155d2dd6a0e8b2a87a30f442c147158e2a2dd42a78aa88e2b15342a58aa688a31c542284c119822153c56f4ca7ab5636ec6534d2180e22ac42a68549170a143c5cb4b8580e218c45c2469da7c21a74520849720d60b5c9f195431be12e2e37b86f9171533ee0978de698eb15042a38cfa8d331b8c34c4c6f896a24b257bcc6f15ee15045904c6f8a9e150c63a4c458ad63112441c883180d3116279874296ef153c2a18b7696cf311413a8bbc96af2c6c2a08af0938b311413d8bbc92a3150c63748df8a9a152c57b48d18a9a151459848958a9a4faa2bed0892b02093a1eac27511bd05de0898a2e80e301c40bb83d50afa0ecc389802305ce08e411d891b0dde16d411446998dd215ac5b380d08c2b0d9c4e243d582ee1c4c03880230c3e0b9c70f8e1912a2387c0bb8c8505ce0f5438980710c3e23445ab86150baa01946fe46159c3e05dc038895111a22d5c1ea823b05ce1c4c30f85d90d321ba4690861511291a6624883cd009e1a62690c2e70e26462c9c98dfc96af08e417387130046187c19c8d210baa2d5ca6b8d969a4308ec69048d19c3e1854038861f05ba05dc70e895111a22254389856b01a20fb43a1859f06ca363c3584e1f80e238a4011861527320b9c8f6864d112938662d9921123721bbc11c83a5075e2d5c32682f3023e0cdc70bd0651bf726d48cc8c5d8d4a107a4a8c07102ee1c4c173871d07aa254462e8dfb0dde08ec11c861f1c36047c6fec2fb1b2d37ee11d85d50a42348619c8d2098bb0f5438e807112a23874290495180e20b9c8f6802312a231743268e2898c352ec09b4951a73201c24a1c62b197d225699988949173047c19848958c66250a30ac3d502ee1c4c038871d0046187c4ff88950d360b9c45c8239047637ec6fe80330c2a386401189ff0e26225434d838f1a9e187c3a18e171c3e07ac963848d18c2254245cc177004601c444a869b13fe0f5438e861f1c3a22e470cc9410e7a1b5c4ca859f0a4122e601180710c3e05dc2ed82dd1c3227fc2db8dfb05ce22e4389833702363f74999862b24dd387e38985d50c3e008c39c86ef1a9e27fc3a18e17023e07ac0af81f929cd385e940833698c3355c20048958046187c36788950da10f5627f83d48afb187c25dc3b30bc10f5625d857d0a0a0f522bfc713108a385c3a0457d80e205dc6a784bb0c3e008c2bf848d0dae15f406e80f91c06141463044bb82ee1c4c03880230c3e16c41e984bb25d6092c4f084b927e1385e16183369c070ebc2274db78dae431c2274d4f86ca1a7496b469988024dac1c78449019202a20bbc1770a1e1a646a786330c5632fc2a68b3e9b174f442a994b89a9f18cc03886990c3e353c11d82390b621c5c9cc82e70046319c4a186990a7e152c63a492385fe00620bbc07102ee0ecc2bb823b0472008c00c807102ee0ecc180857683d316d46db414f8bb2248c37186eb0dd20aac089815f01ae07a40a74d4585b223d2690c61f1b1617625acc9e71c061002490c40101920f5a0bbc1770d320f52468c0710aef187c2f043d58c6618ac65f85451a4105de03895570e3a01c434c89210aee) (ReplayFast.packedGroup 6 0x2c9a1abc54b19250d1629f8ada842301ec28d821085bb0ee40f48d5518de134211ac51700f5084603d851717b107f66f8895c83e72c3c2a18cd0837f190c16e407b809201ec0df8b6d14561c9443e87ef059e244c55a41bf80f6012437c871f10fa1fbc0df8a4d286e0d3c51d41bf80921be438f887d0fde01ec0df9437069e4f7456641bf80f62b8c0df850f00f62b8c2a48c3a837f153461040afa86e0d3c5e9407d87524ef203dc04900f601f4510872510e621f43e387ef059e43d4a3e8a29140a15f42a781c114460a6c11981e880fb01ec02480af0e4a21f43f781bf059e244c03e41bf809202bc392887d0fde21e44218873108e1f1c03d81bf059e43d4a1b8913162207f40f9834d117a230c4608aa306e609d46b9835113fe471c14b823515662aac5c585ab078a19543bc84352b3106fe024872510fa1fbc167947d12262ac2057c04900f651f45b48aa5085a153c2a18b61068a2d9203ec72510fa1fbc43c8759156e0b5445f944f0d8a0ddc5598667157501ee38e834100921be438f887d0fde02bc03d82d900fa0d5c10882d506fa06e40e081bf1e0a399c750908d2459084610886f90e3e21f43f788790eb20b5450e88bf0d8a50dc3338a1686af012450c854d0a92154203ec6f90e3e21e43ac88431412293c4068ee505a22bcc5258a530d8a150c387866901a2291203dc07b015e012437c871f10fa1fbc43c875910861c741a0837b0b760b6416a880d0fc61b141ab866f0c7201f22ddc37b00f602bc02486f90e3e21e4421871d06820b642dd8895101a4e6433e854d183d16ee38e83410a1e0b6437c871f10f2210c406867d0b76152461c467d95c216ee16886391f9d0dee1bd80af00921be438f887d0fde21cc3ec93dd18c50dee0578ae50a9230f42878c8880fb129c1ff83e707e637847e48fc700fa35221abc35703e60dea277c2d11f9d01ee057807b1bfa16ec4a180490df21c7c43e87ef10e21f3c43c8759196613bc10882d512261b1459d866922462852277c04909dd199e1a6866928ad13be59b84ef17f1154637c871f10fa1fbc43987d91432153c51e85430aa116ee287807b80921be438f8873093e01ec333867d1d0616ea33ece01140e152451a466795e6282203dc71d00920d04057820f0cce19f43d08f450c920ffc1fc83e707e6178c6d18f411e7a3cec03d835f07021fec3fa839d0d3b10a463d467d8df21c7c43e87ef0cfa2c1c16a869c8cfb1be438f8873093e3a0c43e87ef098619f416a8e01171a0df233ec6f90e3e21f43f788730fb238045488ace8ccf5584701434583d20ee41809248815f1c741a083450d72012432180af0cce163424e850f22e214148009107213a543ca7d867d20d60b5c6ab8f4501be03e46fb81c91ce205b44de87670ed21eac40c82030a9e120a333c71d0682190c37c871f10e61f641078f450cce2d9c0fa81fb0a9a29a25b3cb6703fe15145064b679dc62b1a333c6430e3a0d0425d9557268a4a946ff40af8e3a0d0402483450c8602bc24e850f22e21414883909d2a1e53ec16b867d20d6355c6db80f91e8a37dc73881c902da00ec49f80a3148502be1a286430e3a0d0402480af0cce2bcc38e8341041e3d140fb854d1835199e56e854515ad02be32184bb2aae348411d9345015e4a943338e70938b0eac4f943458df201246fe871f10e621f43ec87ef1c0a0d1465593dd07aa2b221a2cadf177a2d9c4e282e3068a0d2c625834d0336067c618918b0ad6386637287429c0b37f402486f90e3e21f43f787a121ea380e56f8549186d380680b887d0fde21c43e786f9069e223412c83769bfb1be4024871f10e6127cac54d5f86a64ed2656cc23183e19645da4af38a92291a505c54d141519f676e852110aa058c6af81dd0b3d0f162d5867d078a17ba0f4d231116607a483e4aed95e62bb2655cee3146d2c466558aa4942b28545888adf12aa2b223d0ccad27624da461b43bb8dda0eea15ac2b50f411e7e079879e861b1bd4186488b8df6222a0d6c4570359374e2388dd2840b03c4102477f81d21dfa622c6e7188912ee32184ba88a318e42284dd783ca06ba6b6c497089d28c615b903486430c845184d558966524268cc4791ad902fe15280be911718bc4454cdf81de355201cc1cd007106b60e681ac840b07341024cad95be28540ff8b2699572abc0ff8a049203056c21080d9245a2402622c6ed188a462a0aac70f02a932a61ac8ff0952315242a1854f152129fe53f853d15153226611854d15c905566c1815498ff32ac2a48b0497d32b4c2a18be898e7569c29e854316612e0629e854916352aa6554854d0a7e2ab2554cb810a862aa2634c6ed29220eea1e7c3cf1a31317e43e87ef10f21d64169929d28910eee1748ddf077627ca62dc35326f1310e809859525f12e6e664854d16912dd62a68ad896af15ac90d954295eb2d5c58f854115e92d5e2a1854f18e52cd6a0e8b750a9e31fa37ec66d0df929ae66f8549162116ee542854914290f3e2a48b34874332242a78b3a872f16ec1e783a1097a0e5a4a1ca6b0a9a2852108c66d042115de2289441288901263198b9b00920ecc2bb82390476008c48d8c5e80932e6c024894316ae4e6446f49438092310c2a6894298872e6c9cc804911bd2e6e0248c4318b6143c2a48b9a9727150c5c94c658066108262dc0491886)) (q (ReplayFast.packedGroup 6 0x197a4dcc9b91d2236840b58eb4990f4eb402b90b90152111c06493a298ff0e2498046938dda1b9c6b88387188a107caaf80d90d2531f639b8fdb0cbd2ad620f955f1569306605480f9183131b64a88b3518da2852595c35304691eee3478b2b01361b543719507135d122634784970912318c4d786e309e21eec39f4c63a0b2419406b8c5f8b06455a595c09b0d162caa558cab11bbd310e06a87270dde00d4821472781aa00dc965865f0e4e19921d3c3a7259605425fccc5f0e492ed62868bf8972721c480d8c4310e2406c43c8759176a15346318b9298e331c45714b9b988621c480d88790eb231c45da8b9b0a9a52ac5c94c758b4229325c7cb8f0e4931c66bd9083244131be2d185f098db1bd4a3d4c6398b652ac1a9881f080a2cf42d7836c97272e4c5698acb0ce25122388c8d10e212f261a28b131792250e4a18b758a9a2dd2621cc430a9a2d345a28acf1abe2cfa621cccd0c1e37345ea4c3f995a30825dac60f28912e4e5da854d15792e3e1a28c5f16252ca667a8c850ad620341b2920710cd2abe6318c6c84bf2e4c55b41b980f62abc104866f179a2aa41a2834f202e4ea4439887d0fb21fbc4bd837703720b4c12f90e1167d2abe6318d968f8325ec3e0901094f72f3c5ec8371194e30fc58340af815e31ea487cc7b121e02be057940e921f1bd450a40af95ee230448780ae92ab2e2c391887d0fde21c43e788790eb2503cad48aaf0a92150c0f98a7b12aa2e3a557cb29155e14f46218b20955f07cc55789551425026e347809a98db365c03d82090cdd318e44a88df0e2a30fc6318ac10a9e2f0a631c54d0a962afa61fc6f9121f0d3ca4042098ad6243c1048e1883ff07fc0fa8b2e96130e6438547d38fa62c524afc7ef194122b658488ad12bd30f654a8ba117f623bc6734c1b8d1a16e464c47c184e2066c3e041f783ee2fbc0ff8b2e983353242514c0d990e153c59c4bf981aa1a5a5f7ca5103ee2b9a5f0c49309b92f4e50d854915192d6e169944921e652743388b5a97930b4c8798bcc978b2f041718b729767101433888de8b5f154c33485ae9763438450a4b8d80be015c1e64b7780be10025bac53f16492db686183f507992c2e5128b0b112926162dc90251cba19821aec3730a860d7461a8be9069e2e521aecb6d06b20d744c24b6da2222d925b3cd070a862ce2587c54f16a12a8667b8aa102822ec237fcb0f143517ae37f85eb1acd27163468eef2a0e1b423a9d4f902c21d4c0b18033023e14d406c81dd272a107a1dec3bd13890c462dc831120b219925a9c34717652d465a8835d06b22eca5a8cb5106a62d82548c27517f528f61b9940328021524456460f947a4e3465e45bf8b7e183c5484b0997ea31041a78b9c8d6b031c06486b4947b33349bf8cc891230dcc2a688908f2f28f4651854316110d161a2879691232244a60835306b22d4a595c6e3158929363328a4d0cbd2c7e0c189f51ae107de0fb81f5187d2c663108a9e9623031c0544b0f951a07ec5284b0b86b21c52580cadb15f12bce03d8a8095df15246364adb8a8631da562d4d30cbd2a06540854114c52ad63528744956310740ad4a3b947632e2555d0fd1a112a8e13f801094cf299c2a6853f1421193ea5094190c9d2a4620b866494d354ec06a4a53a86614d20b6cdf71e8a05b476e49eb9696150c688461b99b6186c4f5855519ed1366051829a813b027426c46ff97c205bc0b68e7c8bd717ac6c0425b8d1a20ea04ec09d04b61bfa2f4d3291ddd179e9cb86a9136917962f285e70bd23fe22f2cf8f0bca3e62527d329149500460088660949b0afc13f4a4b8cc2198c04b80d4851b3d2c72c828d1ee129160198021026d04ee09d8e82800b00f401d8004924703a41034329847208ec491432786520c9a51ec54d0a7e2c8a51dc54d16710c9e6708d290aba0c9a194ccd906520c9a515c2b90d6128867fc8f990bd2401a41ec83d0e3d285eaba84272092363c9f140fb81f641f250acc7518e214f463e4a058a8e15042a78b1881f70ee4a8b93ad00b202a406480fb084e41824a1cb0b0a863292460c8c10a9e150456248c1978a150c55f4235846a30342a18ad4917b2f242a78ac881a33214389856b01a2219c23984210c1600cc0d5480d8e2603423cbcad70a8630623bccae90a9a309a3a7cb75182d19f624f8847256e4864a50466f9baa326c2a18b0081a732142b88d890932034c06e46678a8615045774655a416360c67545bbab3e2a3a057cb77154e1504556407b80f6146c05742c385861d022becb610a9e2a922bbc2d5284515469b5844686f32abc2a18b8e815f02bc03d851706e10cfe11b82cf10710c3e19f830285bb31fc2a2854d16550846459813305b902be10885770df21544024871f10fa1fbc43987d900f6144c57e80af0a7e15341878b1f159a15ac1a7837906ee07bc16993e318c515de2a882110df2012438f887d0fde15dc1a794368aef2b342a48bee815f1be4024871f10fa1fbc0574551842201ec28b8c210a9a2b8a187c6f90422012438f887d0fde21c43e7901b10e61f6403d8167159a2d241b982e312f64044a718e9f26b643cc187829f01de11943a743458a9a0d121eac6390aed08d62a7854115b50846108851b00f5084611a821107aa2f3a21ac9e30e8910b61dc83c5847208ec00c43a98a1a1e5a1bdccf90a86) (q (ReplayFast.packedGroup 6 0x54340d78275112e2b420d7ce5f035e3ee2203cfcb1cce06be20381ae8bbb560c2a08e750ad61a6457c95770a1e167c52283f907da24b42ee454185b201ec580823515ee0b547338541035d166e1808182891f030c1808194886b0bf4061441b92060cfa108cbff15a22f2c6a58bbe8373347459c81fb189106be59180a318ed030e06181af060606e41088517086a106c19f418b80f6062a20dc5850d1e106c484848f0af6014c0b281991b26166c83586d4886b29ec0c340af971602ba19fc07b030d08460dc81af0606030c5288211030e01ec21a8afe835f030c0d7851b067e29441178a4e8317263c0c542e396e231346168bbf05c61c0c2d1874d2695263e2a4898e94a3030c28d8ab6931f2fcc4c78d24922f208c6dd418b859e062a19fc0c3035e146c528956f15e601eca048917185e0cfc6704af3956e192416c8419167e2bcc0c34b3f956e106432482d914f62bce25894af032e00c42c2825302952ade28b93c494a3030c28d8a5100f62ad41088186956b01ec6414a9b875e0642528c2fb032906be06181af0372197c4818a4f80f6145c0c3498f9a461ca468e49038d1e124c36a94fb213a160c8ab82b721411e3634789b30d9e53ec84e8107233a317a32fcc7d0d1e026c37189af0cbe1e348ab84711fb6160c01a80d704fd062e5688ab903162d1a47bcc031a1e240c69d489797fe2d7c5f38bcb1806091420380a31f02361c72d41af835e06e4a09434f85a231520dcc51b018506be0d780c30372145c53d4209869e439a0dcc0c3035e145c0dc41af85f6030c28d8c7d032b060c0bac3f32421030e0ba81af06820c0c061819504121614607889711ee35d429048f780f60394478c4b1194252bca218420912f1a3c24793ff0a41123e2c28a4e84130c0c44b81958ad606542c281a9092e4f8c5ab91e714a106a62878c64832b15ac32685332b6a04f457c8c6526aa123caa140c386820c0c0ba81af032a55bc0d4820900f6030c5d64209aade1924107858502c2148492493ff110e0fd41f683db2652292c39b800c835316140b0856b11e208240d448f18a1e06e4072419586820c0c0ba8195112f33dc29044358832263a0cac341060605d40d7864d0ad6462c7e08195035301ec48c8a9b2a860fec6b0419586820c0c0ba81af0c9a462c2b5823b04720b649a285b32452065437781a90de210d433486a70a1e122caa1918111ea550c30f80e503de225c4698ae5156e2cfc1868ace91a70b4446948978a9a225c6118b8717aa0c3465f489791ee225221ac435136905d6049801b01220304065817504161fe41a08d6112d2225a477c6251a751a6e6b98ad08913187c8dc804886f72e041bd442d99062ec463d41af86820c0c0d7842d0a41106e347841b0b0a303c47884930daa431c932844f00c2292a20dc68f047216cc4da84890836318a216c341174210b46768cf70b0a06c44779155156a1a6c21348ef80f6083c9eb823515e625a44774cf7847208ec679c3b3003133b65d0868f11e22ad65f08493218e1b52478c09b0f761b8c478442d974210b455a8c7d80f6504a5d0d517181d10b6216895528252ad69a28341156a16143248d4500a6035499482c2956b08e411d898f1bf600649ab8ab4835f0d0418181af181e545c3a981af06820c0c60795170b7e232a0d7c1af155f143c3a94a1789560fcc50b475380f61e5a0d7c3410606143c0d785b30b8208f403080590ea635b43dd47538f2e0f3455741af8a1e0d041818ba1035e08f42c2806100b2130437783cd18f906be1a083030a1e2e840d7892c89131eec24489af1cf641620d7c98f068233b48dc875307fe06bc3728a9d1ac2299a0d7c75307f204940d781db2a9533b61d78e1715692e861108239135e06e43cb4a919a6a2a5462482d31371245e69a8a9118922fec48b8ba099c32d1c2a48d2481a739d440680d30d3e0342663cb391a6a2a4454a81f505a63caa5c4c70f17121e5a357c5710e1e1aba62ec4b11aea1434a0a8dde971312445ab46af8ad6182c5c486ae896f12dc9d946e1998e15345a346158e261852255c4ab1a1905e6174817918d112ae824842727c6036c34d8d9084af31245fd8d2f19722e8462e8d3309561c0c17186e082f3095c0bc44a3942e35b434791cb094602a266dcc7f0bbd336621390491c4d33465a385431a1d2a6e6c78cd083ff0eb42878bad1536504c38580c3923250240ff88ef01861524692866b1a45334636686b11b2132f600f80a899572d042a78c8a99474c94210944701b248b429a4a91952234ca62ecba11a663b8c5fd491192024b2c0ad48db8e260cc451787428ffb27c4473893112da236c4d246a59ae2198418786a525b50b0e5258c5d0cc905e60ba90a511ce24c40bc891084af095c3fe82c298cb04f457c88552a852be62b58d8f1c1a182c2998c6523cd2a7e57c8541164523be55c8b1515a223bc5974a9d8b32486a54dcc3d0c422ffc6268d2319da2e9c4778a9a94a31b948c5477d8efa42443a04919947e2a7c5168a5112322a72650c3f3249130f661e8c48975b301454f8c55175a33cc4778d26993709fc83280d701b61a9c4db8746987b30f468e4c7d80421b8c63e8c931c9619843c687449927008400f86a70d4a09fc20f8664991306bc0f281e70e8510d621a85348f1b419415e8369006a1e3220dc41b0d4a) (ReplayFast.packedGroup 6 0x2db4a9d83cd26d610043248d4f126e03744c080f92a861234a3286d4835f01c40d74573813a02bc38982e70a421bbc34c88ca876b1494057871305ce0ed484085a50bba018481343b5813a0f6c1f983f50a4a02bc17383b5282a185c34a857307620b6411e814a8ae702bc38982e7071224d42b943b58a4a02bc38983b50762463c04e83b50a420fb41f983f5015e321429282e70e260854367914d1a1a1a3c8ec954328c90ed604e83f5015e1c4c17383890a4214943778699126a55fc00f85c30f76085204ec4d1015e1c4c04e90810a4a0b9c1da8d2b1cba08f42ee45e7818a50a22eec0af246a0c5c96b409d813a134212ec713066e08968858742813b02bc389809d044a14941da823c813b143c268879b07ea0fcc1d683db013a185c0a5869505b1027605784d1254e1c4c1738389041e149437785dd20ce052c16382d9213a53ec4788bdb02be160c19b834d013a09745978add00924c222eec14b1b4a0b622d2ce5d299d149605782e70e261bbc2db91ed1a56149492085208a4b02bc17387130dde16cc8f6852501a256d45944525815e0b9c38986ef0b6a47b429285a50baa13442ee88552796372ca3045dd815e169417387130dde175426885dd16da232a2eec5a50a4a0bec6a245a58a4a02bc17387130dde16d42d985a50956174628788ca8b4b17841fa857385b2052a292c0af05ce1c4c37785b50b6617442e9867307f233644bb88ca84fb22843244035806a02bc389877c80e701cc2958862806b02bc247803509621484642880d0ad6196c4334035815e123c29290250e26326c00f8031006a09f426084c90ae62704287878d0af6169486180a9217224822d2c095089a113c9cd89e706ce4b5a2bdd56f28261c944398a151bca25422b9c0af0e26150434f83e71075150605787130c92143c481809a8a4b0254057871309de08843268c9a89df1ba4251c5df07e6176a247c7132aa2559c35392d6842b0b6410a448d8d1e123436a434f859e0d3a21ac293290a50da1e8d47715cd0da69b58368877720cc74143699b96198a17ac22523b90bc665c862f19950b8e4778d3284af016417041798e1e4afc64c87410c2607b41e840af815e15d40bc41af93d618bc5b3417982f202bc27f8afe82f31414057415b953e153c56d40af82b606bc057818702f201ea0adc1af02b602ba108c6e90c9a177a0cfcc051696350c62a8d1104ea067c1678f0282b7056c03d8b890d5e1e5a0d7c1af015e1f5485289ff258207b438786db06d2036c15b850f0b06221c28b83410c7a3a5a0d7c50f035e084428b8256857b14342d883bd0d2d095e16c8341041e2eb448c82d103ee3cb2108c07b035f02bc0bcc69f0e1e16e46de861d07ce37020adc0730ae61a7ca2b8369057a51c2061c07b01c902be06180af035e056c03d86ed18fa1054a9c83bb030d056e0d7807b015e056c06186ed0dce3b346228179126e125c74382f105ee0bd423d8c690132430c12b82e319a223ec2d2852482f3030c62281af0ea6030c0ad81af00f6192416c80af0dda1b9c766821109de1b9c54e81788423144c1a041af81861b9c0ad88cd0dda3b3417882f5091d02be0d78ab5035e030c37682eb015e52bc04b93c505d22ac41d19248815f06bc06188cd02b602bc64141af82b6030c62281af00f6254411a84a3059e0844312850f0809084611b8839042107feac1803e835f06bc0ad80c3119a192416c82e9188a1b9c64d86ed1d9a1bac21a81ff09df0be474b44358186311446541ff89a21a945d080612afd06be0618c450682144c465415b8186056c17a81ae81f748fc07d41af8dd64dea0adc0c305ea056c06181af067e01ec37585df077a14343fe41af85d60ba437586e70dda060c1db8b1e82b7056c17a80c282b7030c0ad8c45155d056e37586930305030e0d781ff0186056c21a818685c731241718c24886b01ec11793c482b7030c0d7818702b6030c0d78a7a82b7030c0ff81af02b50df611c891682b7056c0c3418b84a6179c3ae415b80f62a6c9e240c383fe06bc21a80c30266083c0ad84ef06fa30f4641822f0602062c11b8bef1e290df60618435035e07fc0ad84ef0266143409a812f00f608bc3478909156203544d7857b04fa123436786d50c3e0b1ca018b8b0e3e21cc43e849f0fde0df43d0934b1bfd13be286841b826a04bc41188fc82b704cc16c841b0c9255bc0ad84ef1759056e16c815b00f610642a094028b373a5c9cb912f149515067e782d50f11106e286812f083601ec6418415125a07a220dc50d156208e4203c3b3030507fe0d781ff080e106c32f44a380f62eac62988f7168d101e0ff81af086a030c099865f0602124c5f0804f23961b5489792f683ff06bc57f81af018604cc20384a312aa07fa251c90f1905101e0618407060207a2203c0c3086a0eccac1859b0a8106be06181af080e143c28d856b2aee31945c68136880f146c28784070c920b640d780c30ad655dc21a81370e0a01741298e96835f146c0618301080e10d4061850f0e0a2914129848f035e285c3478b8d27960fcc25141af886a101c28780c30e0a094c2478a452b061eec0d7448f85b2192474b44078a36030c203830103d2123c3a9856b2aee04dc24883af00ae113a247c3af0305101e21a80c32b06123c2ee81a9035f01ec58082352792334416784072692)))) (q (q (ReplayFast.packedGroup 6 0xaac3f094e481b7038c05782e7006a0ce430a871304a2218411c928104763204a6780cd01b6054c3a3892d104626dc25e86ee84a302bc01a80e30a020fac09684a3045708ac41180cd04a1038e057871305ce00d419c833302f602bc173803506721c4c19980e30c9208f616c818511e9038e01a82d901c608f212ec82318cd08f6057871305ce0ce419981850509038e05782c105ce1c4c01a83391ba2140411c823b04ba2ca411e86150356174c633865d012225a407142c1806a08f428d8afe850b0ce447a425da92e1c9a11ec517006908c6861814a844b514412841af8c8617820aacc7b046e10b2071c8d70a8a237204dc3f5071100d604d80350a0a15d457f409b89fe00d605780e31a9e00d404d870502aa09440aec63d0d2a23e44134155844a026e05780e31a9e00d438982e7025e04d404d82fd074e215c46d83670d22143c0aa92c118ba15ca0aac0af05ce1c4c17e84cb0555026e01a8135025e02bc071871305ce026c488815d25821f54704836702aa092c825850f0b05057601a80af0e26038c6a7815504a2132c8404155815e0b9c3898035025e0bf4a77409b826a04bc5da809a81c705542908231035e08f401a8155015e3214916825d190a09343828a450e26203473a918b01c618242ff861102ba12645bb425d806a02bc0d782e70e26055411e8215148a16e4428938a844b14840578225006908563cb8049171d06be0aa8521015e08f40d790251156055410a41af815e08f401a81550e0a1c4c17381af1156085429041af84fe41940d7423d815e00d40aa87051a5608c6057803502aa1484112c71305ce321403784f8835f0cdc06b806e8353525c496818282ab02bc16c8035026a04bc38982e7099e132c377850f035216e4a0a91ed2416055411e904b0122025c06080cb0a1a1fe42c1822508921cfc1fc8e5d029506a628780af05ce1c4c01a84cb0dde133c16c8135025e06bc324956f231e08c4534825d035200b401785c284bb02bc389828505b2013c01f41a9815e00d426581af05ce04bc09a82d90a1e1924ab78713231e08c426786ef14d21c4c0d4815f0afe0d944f38b59080202a4064838e8463560c3898231050a00fa118c7130dde0ea406a41af815e143c1738713006a132c3778135025e08c441141a98e26035c1b38844833f00ac01784c082f31f3434d409d8c8645c201ac09d0dd206bc12e8521096205e425a81b1015e083c01a82d905824e6440281a900e2067c3178cc7189106a601a809d0dd206bc12e852109620b044029399035208cc18d41798d2a18f40bc42c184ba00d40d788ab0582089405742c184ba14840d483a919ed09760d780af190a06a4119809d0dd200d412e8c0f0b0a0b0428784c1092208644068cf50ad6550c3348695069a219c0f78403058601c417886e10a9a28ec1e88b4a85870b0c370813b14750b0e64b874f19661bdca3c88d318a10b060d4825d0b0a303c0d7809d006a02bc28784c11156034212ec1af273206bc01a825d015e03442e8425d8d3e26d20d7c09d035e148425881a9046600d412e82c1062e0b0c690956f0637504c1bd947928350c5e119842c858302bc01a809d0dd206a40d78521096a1c4c17386610d4e149212eccf7046322cc1d441af835e06a4057871305ce16141188cf510c20ed2118c1a9035e02742c28c0f0a1e13020d7c09d035202bc38986e9190a019411c82fb0dd20b9c4ce82c104a106a604e86e9006a02bc38982e7246a13bc0d48805035e083c29084b10992322412e81790d2a0b6411283891b2a0f84671831b046201c418b8a908463083c2f59413281e2fe453f4225844a08c218bc62f033d09760578713013a06bc29084b1006a1ba40d4880509de0b9c30f83f907ce08c46ca85dd273d08c66418b3528fa31ea0d7c035013a1ba405781a9100a13bc91a871305ce32146c4857100ca09742878215035e33d473a856b082a12fc18b80dd10ce187411880a713e906be37488050a2208545b684910ae23624642847b130206bc2f58a6684bb06a42b880af1b12321401a809d0dd2201428783f307f2085430e8393088d085606888ca8353027405784ef0dd200d438982e70352148425984b1099212d410a953b05863484ab782d907120da49d6848b090a125485c801f04ba0d9c492425da5ae533c12e448b888e10046ca923286d3148469083690cca10044b3803e8713013c5d142c3899212c437480af0e260b9c2a083f91b2a111c6e9873e842b06a40578215044b01c46414215815e027427781a90a4212c401a86e9096a12cc161857b1a9e13241c4848b0e260b9ca21838f041e232410a82251501122e1fd91d10dad089638984010bd6250411243898c3e320c10acc6d046e31ea0d4c09d015e13bc37480350e260b9c64281a90a1e12442468b6d07120fcc10a89af148212ac8ec9542842b02bc389809d0dd23214032923505ce122c2bf83170429122e05780350e260b9c10c8c7f00620bcc10a41a9891606a42e8448b815e321404e84ef246a143c46580d1101a33d473a86a7062e122caa190d504290b0e3308c930585197e11789028ae7179c2c182d7019e25aa292d281076b0beca77409d8ae60ed4057809d0a42321429282e70e261bbc24685b91b12482c2b8861d8922111c1e68cd91302550a246c491015e321438982e7088e) (q (ReplayFast.packedGroup 6 0x34053836b0a060d0409e412d92a222f46cb834716f5038ea0084fd144900fe30f9211009100d601f803500f6484430f86f30e3e21f43f7871504aa2252053cb0f06e500fe0068a25006b101c03d402d806a03940168035001a320c289896106d60d047b28237181900b601a80e5005a1bac1de85de806b00d401f80a681b71a3431e93ca80ab0034512403f8a2e00d601682eb05d21bac373800d00f600d401f8ac500aa04c477793970c7a378a02ac02d05d201ec0068035007e1b9c02a825b1dde1a344e283e30259015601682e90dd601ec0068035007e2b141a0836b05d6094c5858ea300aa3f9c06d8e6d087a070c2628aea81b7361c86192f680ab27d402a80e2806b00b417b834107460c3a016c02d006a0392016c035014e00b2061c19500f500b601a80c30059034e661934b1975030e00e8031001a030c01f80e30ff2128407f83ff0dad00d6016812f01a500b601a80e5006a00b400689ed19a6224444a8d970c622272061c00d00f600fc31e89c4807f0d041b582d91122237c1098894806b00fcac1802d001a04cc0b080db02b600d4061815506d60d044b08e6d1da6516c0518a1b0fa62ae2061cb4f192a2a84061813a806b0574016803500f50576016803f02ba036a0bcd5a5178d0576258813306820b6403d898525ee0ffc74b415b8c7248449f883ab120105565af8ad1147e2fec5ef8bcb028208dc09dc0a31c71036e016803f01b604ea0a9c68d1dde55cc9cb902b0c2d04ee099800d06d60d0409d896116ce04f611b8f64827701ecac1803506820dac16c835d2a05036e016803f01b618e4294403f805a00340698cd3007e0392061c2371a7100fe03d803513da22449e28a250e2a237c44a88931c1e489416a92590aa6485a01ac63d0d1a16e43688587279a13ea016c035001a1c6c01680c3007e00341b58b0b05fa3d9411b8d96826304dc382805101c7094c1a0836b161654847b240d5944a034646f8ee515f900fe006871b005a00d41b5819500f6258401f945104ba008402f82111945030e09a869701aa2442053c51b278900d618180d1006a4f1201fc2d90d5a0d3c4368fd6805b038c01685d1014e003438d80c3067e00fc098852081c7029c2e88ab5001a04d438d80e2825b541c36a403f81aa00fa061c0a70c920b64061812d0262063c2cd412d85b219241a0812c81c70354191402d814e003438d80db005a030a06dc135104613342ef40a7806a055401a80a681a70c0c068c5170681029e1818341001a1c6c55a8517005901ce1678fac807f1bbc26087e125962b1201ac93b060500b62d98cda801b00d4285802d02ba02bc01a802d007e01cc00685850e260b9c19c8d4f25020ccc068832f069a18540d58887129e0e3c0bd8185028e034c05380db0c3e008c4a0840081b708cc9e28493089e111c20090c7080609f4334813a814f303c119806107da0fcc1df914d0d9e0b1c86386690896100c053807105c6193c426896902f1029e053818681a702bc01a833905ce1c4c0168d4f001a4a041998073007e221c2c280d10cbe4f12068c56b027a03440a393e2814f4c245ec400d815e1c4c01a802d007e140417383390c2a48b40538133129e0e3c0398d4f02f6063419982ab25124b1437484a1135e4f14006844f0802472c30f827d0cd2061c58182dd194e4af433e8872801b02bc01a802d0e260b9c01f894f071e140409983390c2a48b4053818d02f60ccc6a792c5094232040c483f30d9e1cf40068071030d029e4a7856b027a182c0c493e2807f00d40168073007e146c057871305ce0ce46a78c0f0b0a18542b9873f0d1e0bd428b84c0807f02bc173803506721c4c2808153007d01ce057802d00e6353c94080af0e2600b41738035067208ec6e88333030a190c1be950f050901ce01680af006a353c11280af0a020ce438982e7007f05ec199402d806a142c03980af05ce1c4c01680a7007e00d4813801b00c2016419c86150582056c12680d301b64f12039c03f014e02bc016824b00e61c4c01a82c102b6034c2d8823b1ac60ebc9e240a7805a01cc057803505ce0ce411e93e880e702bc01a83f301c61c4c016803f0582056c06983f900e6409c02c844f278901ce07183e7015e0b9c01a83390c2a00fc2c281ab0c3e1c4c01682c102b6034c119832f06ca01cc45580a70dd24e7c334873d0a6e100c09d40a78dde463c29a95391fba15e405380dc82770b7409d8ca682b704cc44382bd249104b61a28b130fc6056a071c639005900fe01680af006a14041f5812d05b2067c071824b204a07fc01f8db883ff02bc01a82e7005a0fac2808133033e038c125902501a61c4c2fc85ff18ce1bbc39f8dd301224f1422683ef0895038e05780350672140417380e280e74244039848e833f02bc01a83390e2609441738615005a14040ff824b0266067c09683eb188608520cfc0cf033e160c2d2873e807f0244011803e84a3146c01a41ff815e0b9c01a8339005a1404071c17b27d1036e4f3844e805b00b42858034805b02bc071802d10c2087c64e402d815e00d4071815306720b9c30a8501245a04cc06d956f0c924a24389818d02f632041b294e5005a146c0ff94690c0a279c1c784010732061c58182dd0656329a0ffc2d92ade19240ff41538a0204cc38981530d221d04a6787e12101054e19c82e71902) (ReplayFast.packedGroup 6 0x62638e80af04110096128807b031216e438e80af01a6009444c8219095a19a413889ed0e3e21cc43c87d90eb2096c0cd87c12892301a0cdc7d917822f141a58779033655ea018c71d015e034c38f88790eb221cc3ec849f004a01ec0c485b9043209c444c866904a200c4a5e825b04be1f042a68ad284bf234c62b425b975e51245b9425184a2096c390887d0fde0aaa128c25b0e4221f43f786f300f606242dc871d015e034c12f825117920d7470784fd15862edc2a1948117c9097e12d872110fa1fbc06982f705e2439c12f425b80f606242dc871d015e009444c825b0cd212c4448836c85d70d74873420995d2150c61a41898e3a02bc17580d328621c7c43e87ef10e6127c03d802506360c3c18b818904122fa218bc0c30b424fca187d34b17510bc638e80af06e60d4c17842f796ca150c55242eb85d61c7405780d328621c7c43e87ef004a0bdc155d40f04aa0aaa17bc07b01861ba491485531c1e22b42a4837285d70bac38e80af01a61714324836b05ee24ec65442f785d60c3c38e80af01a650c438f887d0fde21e43ac8b5b04bd0bae187871d015e034ca18871f10e6127c2e2864905ee0b6403d836b06ba0bac7ea854305a230ca187c0250e3a02bc069807b01861ba491485531c1e0bd444840d38c62009403d8cd7062e1c7405780d3061e31ca18dd34b189d0c3e18b871d015e50c438f887d0fde21c480d80250926034ca07884b01a60c5c187940e862f1c7405780d30a1e250c012871d015e143ca18871f10fa1fbc438901b0926034c1a2884b1551034e03d8025083255cc14c802500f61c7405782f528621c7c438901b10e6127c2e2831706360ba446880d28637009403d871d015e0bd45ec43178e3a02bca18871f10e6127c17b830f8e3a02bca18871f10fa1fbc439849f269643d455981fb17310bde9a58b6a85eb143c160424b8f8222643ee866904950bae37c871f10e2406c5748abd05d656c2178c54316a90bae2dc825085d34e942d7935a85c71be45ce8549157500c625884190e1652bc1cc803118ea1722161c66927bd0aae1bc854905550b0620c84b109fe0eb42b792c303ce162215ec2bd0a7a150c59642bd99fe152459042ab8a7a2ab214cc49708324174142c3f31a1909de258825b913248a433494c484a31c8443987d91d3e532ca8940258c621c742e280af004a500451e80a72805038e6da951280ab156458640258c621c7400680250a1e2892012c0250e3a0034379850f112a237c5859480804b0094016823300f61c74006805515f625fc2a190e118f232349ff85e880ab00b4119872110e621f424f87ef0b9e0c041cc82ab0532492407140258c620944287802d04660154379872110e6127c2e784370049094601693d70e3a0034119825105f613f44f6836b0e3e153c4398373093e39b421e85ce84a301ec016823321c2036c2024025804a237a11ec68f2795029e2b28720805b08f401f80a70e3a0034016807107421c8443e8251117900b638e800d06d600fc05384e7005a543c13b424b911e4e9211ec03f1822029e142823d1b321c74006825b00e20aac1258c15014e126c87a86d92705092e142823d1b320b9c12d80710e4221f43f788730f8e127c12582bd0a7632c215ed3dd1465092e11a82372696172c1258c1285571c740068ad515f6094c55f428584b608f4142871d001a01c451282998e4221f444a854d0fde37645e1428584b608f455f80710e3a003457d872110fa1fbc6ec8ad484fb19a46be425d846e0a6212dc23d00e2096c38e800d28021c8443e87ef280637640bc425b8a1e08f438e800d00e2153c2a58a25112a2b04129c72110fa09463f78dd88497168438b8696849316e4675423d8c6208f412482510df21c7c43e87ef0e3a02bc12a824a84a31c740578aa716fe2d8c38a87210a2621f45a8895f1445092e4b7871d0059092611e863116c2063c60a872110e222545a98234847b1c74006854f047a18c438e82490df21c7c43e87ef04aa23ac01642498e3a230c016423d8c621c742be86f90a9e225411a871f047a21c41a38abc847b02bc574422b84e251d2095ca0b02562832112ca0515d9085631e8c1a842714f433342118d2e36520a7c3b9029d07fe1588982838703c472141ab838e17da0cfc1db264d06560e28582831f1c7400641838c62060a0c4cd130a862d320c1c6331a6d05ee28684b119d505660ac82aa82eb092c19b415d896249248f48a5282b70d5c6664155a96e28bc196413d83d64c9a008c249002104c62c786c281ab3d947c582591f89030e20c8899106e1ad42368d02807f334c09881af0306030c38e800d007e035409e872110fa1fbc43c875910e6211c5e48b93187e15345728c7115c104f638e800d0e4a21c43bc8b8520362e6a098c03f01860ebc0ba80d5278e0e9438e800d0dd24f640988a2481ab1c7400680d4827753ec36a41318e4221c480d88cb15fa1014a1e853280ab1c7402a412daa1643b2061c03f03d2030c1d981830976143c3c48179166a316ca0140e3846a50dc59588c081870ecc4bc81e90e3a003406184fd2801030e0618d99076619cc09a812f0e3a00342ef82e70dc6208c11580cb1c164b22053cc1503ea299201ad49700f500b60168035014e18c427f8d96814f00340718721014e21c443e87ef025a04c4a1b88948263))) (q (ReplayFast.packedGroup 6 0x25347c5448f93a60f747cb448d820e3e4c06f880f08fa275c21c83dd1f190b767be80c705160b7497b447b8112041c7c98f9508ae123423d8038891b041c7c980df0917203c243c47d08720f6c7c6447b80ce11361f48dc4887f3a6c2168f90887b061476044378cb628e44e3897525b910d69948f70885b06dc4a58ef8882b07340e581c91f2a3e2c76084e513d10f4602f8daa82ef059c405816f09ca05dc74d4107820e3df40808dc504d60dc61fc8f96862f371479189bd02ce202c0b78e9b00de134c27483d11f1d0b7682c8f7085572534760427b80de3a6a12ac4e51d81092e93c8e9a845f3c8c6e2880b02de45cc74d4213a1e2544a098c66d026250920c3c2130496329c0128187062e2c1c9e28aff055619a4117871106e22f641ac825505d20b7433d8b030c761b4416383770fd21f6413d8bce862f0aac334822f0e224f1457f86710cda2c0c67882dc85572f64117871104260dc49d28255911e1fbc1178711042609541b8424b845e1c441098371278a2bfc5ec82ab030e01ec2d9824b179d0aae18b8b0327420bec155422fa78a08bc653831727322c0a117caff278a003411b822f160e18bc168821306e22f645e78e072b1a1f5c2e58d9d05b908be1178ca7116e27fc581831784260dc45ec8bcf059e33ba117d3c515fe08bc16e88b7042600940c38d7916062f643948bce8627362c3984253985233aa109d3c515fe10545818bd9179e094c19d870d0e56187c2168b0705b60c5c42e885b10ca211c80d87ef0cb252aca1b82dd0e220d3410985b306264d8a16dc70d0676142428f82da885b2f645e782530e1a0cec1754317a78a2bfc4719449062e0b7220acbd90e2e2f3c12983a3867618fc3954253830e003403882530e2104966c786cd1ad2454409242e3821244f2115cbff082a2d04655822b046608dc69781e90a9a3302115cc4d06a62d041718dd9059e1fa43f387c70fb2406c6b98d3b04560e8c69187c709b2322c24f854d0536330404c8d6d07320ee42e68d2e874715245a042e3989a0b3c6ec87e90f8e35cc69d87e720360d4c39689e51a7a0b6480782710536026417185b3136a466433489b125ea4e9472a89ab09722e9a171cc4d1bb21fa43e38d3d201e09c41678d731a761fb43ac849f1a5e55bc1d182e30b951096006886c882b00346a0441386a60d2a203d39926f910162978fda87df02348d643eb8cfe102a1f1c6bb08fd0f468cf83cb1fe617b47c642ab8e120aaa1dfc9730f250e9e17d803e874718bca2943898e2e0cec15542f78c66234a159c049289d0566167815882eb1bb4372817482b30b44623404d812e0e9c9ce804d084a107c06480d905ed01361d386d7273a02bc1c4809705664c6c29883bf009a501c2d8806119d64224a84842108e62e0a026c3bf05660e8c84e939d02b247d4916804c82b346e4a7d8420809b17549329287273a0e24a7d8421118a542c1b0906b05f605646b0804d04c50e8e8fa928707450016002807e877f0e9c2ed8bdd0d9d0ace1df85db012e0acc3268534877f4e7437485b3288e14d2131cded1f16098c7f843099c760c2472c42b38a5e356415980af074e0e2404b86cf220e2f742ec838700c235fc180892d05ae54b427b8080815f0e9c04b86d70d9e441c2398bdd0bb2176c96d80af076a0efc2b688251aae0c0417d8ea71e163d1442c8df6815f14bc057859e877f0e9c3678bdd071211cc2ec86d70bb6095c1c3842109f6141404b851900c20b1c88383b50aa635644128d7f06020bec38d896900e20ef65688b15169e1cd457343b5a0d6167a1d3c3a7277610fca0f43a787da46e21d1c2fb06590e261c484f10e0e00321c4c389070e0e542ec83938c8200321c4c421288e11cc3a2437d86fa490c32185b50b664eec200437da48a4eda1abc06d011e116c860416189d205820a9c63d09da1c5c0a9434386ae0d0c674422b8dbe08ac3e14379893e1f1c94d843d05350bce21c903306bd0046944801105e50dce229842b10ed0da63c5875109ae118448692de86cf010403f959501d23c921aed4f90a163f021abc34315550d2e1678434868f03148f8433f80ce01b46f742258dca089219ccf8f08c23e52199c07106d901cea87809512b2280c49882f106a601ca178c8af13e100de178805d047200dc25c42f185ce0c0c11c823b006e2952155c6370e5505660ac93670bb10666173870d05b60aac17382f0806f1ba42da803682b30ffc0cc40558aae015201bc71913de056401b425f8e32097a198c8b90ddd0cae84e94fb0b150c6e9cc831a864715342878cb8863712444bb83af19f5084e2d98212862f19a42d988988627465c2958d8c861f55bc324834f05b21ab44368fe485ef11dc36742db85ce0b6c178c3030b0a53bc430928106620bbe06b815e85d7191c39542e38b4253a2155c2ab025e132c84094ee85b71c14155c2ab29ca371ca7742ab86620cbc16d806e84bf0bbca9b419f8626067a12dc0c90826121c681425194de14f453642258dd21bb44ce413da72604f41044213883235c20c4ca05031108262588a52833704dc91a4189844a084c57740d39b5e1982057c1031ad100c641a92bc804b18c438e80af04a2034c01282e30061034e38e80af04a2034c0c4819b0df21c7c439887d0fb21fbc1758c07110625ea0cdc2510e3a02bc55d85431729) (q (ReplayFast.packedGroup 6 0x39640408f8f001e37140cd824b1e46041c7c9845501be0a1c4de816722b90b2626989c8850f00ec3b187690eda2064052854908f9092e007827b1cb2041c7c984391f1a030406480c701023e3c0cd8f231396092a0cdce591b8a041c7c9845501be07bc0cd81770f52204c1438f8d059211f44c88429085e0b7677c95651f210b2608385951f250aae06f80c524f2029440d843e850f07048e2427b801e020407a80f702ee06ac7c680f904970fcc47a41ad89a613943bf8ec0835703dc79180f91efa03d46e281071f263e3c22a806d01be03240638041035647f403f85e30ec21da43b287f1103206b435c86bf1f3246543588f8b0c96072c6a889cf1ee2196c7c841ad820e3e4c3a889c909a603dc79180f91efa115403680df125612047c8858d062a3be404581c719be01e443f8f8b1f3210dc7b841779e4605dc6e241ab81ea0e64083840081030f9c0408e5901ea02e607c88f48103032400783e71f2e0f6c7c684e3020e3e4c06f843901723df408180ff1e46371412581451f3202049b5838f1f221cdc49586b92059051622c83e281033e340838f93087202647cb800f01be03148f0860d035a3e44224845308fa163404085e725da1a7c39e85230a5a01241978ef918d654145be81ab028a3b02125cf23102620443b2876d07be092a0d6c44f1ab102e61f382c707d223d2007c1071f263e5400785931e4603f40818dc51efa02e47c783e713ad02e606280c70192041c7c98f950b263c8c4c08e5901fa37140818f7d04f602e47c880c5018e03240838f930b263c8c4c08e59011203f46e2806702063df422b828f05163d2c7b88987050e3e6432582a50d7e02fc440855b0d0e205a05cc1071f26164c79181031efa031406380c91302396422b8385020e3e4c21780df018e0a3c1458f4b1ee20a1c325840b0fe2203c168847e801f3e5405c8f8f001e39640d68f2301fa040c16e427b88723e341f989d6835b022403681071f26115c06f81cd035a070c01c90c1101e066c23e8dc5087203fc7c68f7d0d820fdc7cb41ad835a041c7c9845704f6371407f8f7d053e3dc41558813102242f440382c91f220e142178e770d12102426b8ef90a4606ce0d98ec08593031c32d828f050e3d2a155c1071f26037c23e848113a610a421786b91f2e107c7c8427b820e3e4c22b80df0336204c21d847c833701dc0f781071f26031406090bd0eca26f40b3880b02de08bc74d811300de134c38c84e1139223547c6837f00be133c4c9819a835b01b40838f9308ae037c7cc82ab1efa040c07f8f231b8a06b47c88385085e11f422f881310220c5c40383ea835b3e641558f7d01fe37140818f2300da041c7c980c505920bcc4378813101e1d9418b8829137a1a0c0d68167101605bc269827a85e70aac7be81031e46073407f8dc5020e3e4c22b80df019219d433c82f31f1a0c5c409882b08fa1584214852325b50c5e06290bd0eca35344d089bd09a63b040b3816f04f50b2679181cd1f3202240838f9308ae037c06281c30072430435d8761217a3e5c1f983168557022403681071f26115c06f82a50f3e203c418810909ea075c7c582ab1df1003e05c8f8f00da3e540838f9301f203dc7be8f23001e3e4404782c91f320a9435f81c285933e441c280f71e4603e47be80f51b8a01b40838f931f2a115c06f866905923e34953842908fa117c40882a3100e3e2ca9a92151df10b2602083730856204c408845f295209943fb8807053e0e741dd89ce801f03dc79181cd01f23df403681071f26115c06f800f08fa12044e9879f08521ae47cb8f99083e3dc443f83dd217a0b2220fc783267217ec96543dd87020fcc7c642c9820e3e4c07c8f7d0f3e3e6422b80df08fa10a45ee84810d7203dc79181cd01ea371406480c5078e213c26984d70bc63b0499c86b51ee21cb44ee882d0ac2148ca78841f0dde00cc3898164801f03dc79180f51b8a01b40838f9308ae037c409880f217a0b2401c800309ea003c0b3880b1df20f1c269939281733e5423d83dd1f2202e472c82c981ea03e47be82a5053e3e647b8898725ed02e67ca847b07ba3e440838f9308ae02e43b787750eca20642458f7d020603fc7918dc5137a0f7c0b78e9a81733e5423d83dd1f220e3406080b91b8a03fc07e8f7d1e460a9414f8f991ee21e0c32d842920a60a3c93c8f4b1d3655dc1108de6817302e406f82c91efa040c79184871d3605bc0de90cf1379121e0838f9308ae037c1ef87691032121a1efc077018a0f7c4de43dd820e3e4c22b80c5091a204c4088765100e1db41ee8f7d01f2040c07f8e591e4637142179279137a3a6c1efc167101613a403743dd820e3e4c1518f8b091e3e341ee89d707be3712247d3210a46149c6eb8ef8891b041c7c980df08fa10bc2158e591f1a03e42478f7c88f7041c7c98f9508ae11ec72c80f501f203dc6e28f7d091a274c2458f971f220f741b98f8c891b37140338f23020e3e4c22b80df101e000c27a816710163be427493928917041c7c980df08fa10a4245400380ce204c40787650072000c03f448ba056041c7c980df09021e7c4e986b91f323e5c2fe8bdd26d612dc35a447b820e3e4c7ca845701be022423d8ec100d2075c418848a88f702240838f931f2a115c06f80c9018e030423d8f2301fa36cc6e28f7d00ce123427a81091df2) (ReplayFast.packedGroup 6 0x204c147888105163d2c7cc8f710442261c15f82811f22192c6d840459efa371421c8047011242f44eb826b25ee09940228e9b00ba02140408e9b02ce009c2618136810b3a6c033810b022604547608ef9039e02fc1f38f8f070211541e489c9073a1c042d68c6f110a20fa022c00f1e4605ac760804501030f9c7c74045870227241ce84d30b8a16140a3401b9cb2011400d801d00a63d2c1ff8f970b8e3a5c040808387d23e3a040c439008e003c79183c10702356c1ce85e50fe627ec3a88f951392135c2698077828e3b02022c167008900a622c84571f3227ec7ca400f82ce00040078dc500523b040b491051d35011600087f88053003c6e282f302ce00a40078dc5008a0fec7c9404581e24e4c26981e325c60fd43c88f8f1f1a3e5419c89c90b2642f440989d310de11f47be86bb08563e641b08f908053003c6e28167000200a40224065800201168dd83f51f1a3be474d81b522163e541fd83e91f260ce4078859300ca00e60278e588053003c6e280010109003e0b78e9b001e035c03b800106020b5c97b400f82de3a6c0b381ef00ee202c007811302be21ac0898077000213fc09b805d233a4bda007c2e7001e396403b81ef02ee05bc74d880b0226059c11794f92292058477c84d3067206dc7c7807705f23d2c08b8f8d07020f1c3fd876d051e464c7be8f931bea241a007c6eb0dce01dc0f7816f1d36202c0b3805705ce452427f8c608003031400780b10002396407a80390002396407a8dc501f23df40148f9501623c8c0838f9301be02040228f708103019c0e6859308ae023414f89dd03861eac16a8206808b003c063832e8073059c173822e800300a47ca80b11e4607340838f930b26115c06f808901ee11f4408880f102a1db43d58081040a080c05281670002011401d80391e96371482a82cb1ef9020607e8e9b01623c8c04180c5036e020207bc1071f2610e407b8f8c81fb041c7c980291f2a02c4791859308ae037c02181bd00ca3e3407b9483014903de04181071f260324214842f25b63e42058c00f019203140638981020639641118f7c810700a400786ed0a6a0d1c00740658872520c8c94029801e041c7c980df016203dc79181ad00523e340328dc505560d9c02087610ec61d9c3cc876d0f5603f477c8083232624fc1018e590b1a03e42f38f7d0a460dd40d18f8b0222066a041c0291f1a041c07b8065055637141b3876910321d9c3d5800f01623c8c0d68f9301be020c72c80f91efa03fc2f3858d0f3e081c7cc837506c63e2a07fc0831cb203dc79180fd1df206d474d8057001e00a47c68065055606ac0838dc506ce1d843f88f930182148c9908f91071a27ca07ec0291f1a041c07b8065055637141b387610fe2003c7c980c5024240849ae80fc810700a47c6810701ee01941558dc506ce1d843f88f23001e3e4c06281b702ca3be47c881212042148c990406581ee3c8c00780c501ea396411680291f1a041c7c980f51cb210e407f8f7d001e02c407b8f23035a464c3b587750f3220644408f9900ca0c8427983631d8213ac77c4065820e3e4c07a8e5900523e348c987710f5603fc7be800f016203dc79181ad0dd61b9c06f80c51f160dd40418ad9040201940aa8ec102822a92014c029050d08b60db838e835b072c0e48f8b03370c847604165837a092a05cc7771df100a607b8f2302ca3b040e480770556019c00781071f26037c1ed8f8f08aa066c07c8f7d035a1d9443f8f71045a02e4047808b1f223be409080288173003c03b80f71e460f6c7c7819b01f23df403381651d8207240838f9308aa037c15581ad0eca21fc7b880b10dda02e47c580791f3228e42798d18835b01dc00780df00fe4bdc01e81ac817301dc07b8f2307b63e3c0cd80f91efa041c7c984550556019c66f876107e602e20b2c00f0162031408e82e702c90aae07b80b1001e1bac37380c502ce01944054223851e0a2c7a58f71044609fa07bc0c5018e03244c08e590182272c07b8f7c81fb148c1cc40f7801e1b9c37680c701f902c60838f9309a603dc7c682ab01623714aca87610ea2272418b4399a6423e421c7d1f11df10aae15580b181620c5e2718f8e816303dc7c680f51cb2011c0838f930872134c4e487fb100e1db405842ab89ca059c8ae880a81ef041c7c980f708aa0f6c7c740fd8516559c7b840b99b8a26f405c8e5881ef134c00781071f2603dc27184e51f1e3b0418b80fd1b8a39a430082aa81fb0c5c7c7800f01be031c07f80fd1efa3c8c0e4891d053e3dc4197c22d04fd0c5e1fa8167001e37140b58e9b022f045c1e842ab931a13cc77c41ad85f23a6a07bcf8b0182032406381ad1e46272c7be82a301ee396407e8dc500ce0224269800f01be138c2728f8f1d82075448e878102d6200c97b8e9b1cee088c08b8d651f2106b60d6828787ea37120d6c107035a3e4a07bc1071f2603d407b8dc51e4606b627181ad1f1d09ee2298f90849710b474d40b181ea396407e8f2324f23a6c06f80c5014a0aac0db8523010302c477c400f801e041c7c980df01023e3c036845504f6396412580ff01fa3df479182871f1a10e402383171f160ffc7cb86c10fb6204c40890bd100e1db44e4835f0556134c2f2852306c50c5e07e8f2301fe3df404481071f26037c15181cb224e1b04179c3ff1f2d0a1e1fa824b84f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10c0078001020626f4214842f0eca3e441c389f5080a08847ca8f7108ae032c79180bf14623e647c581d907dd058608383f5008a026400092f7294a0a32099c1291b8a3e4c07380151d36010c04c800f22060012094c3f5020f3e4c7c691930ede1e1c85e800f238a371400a8e9b008604a400a8e9b021a043c7608ef9030a4b8c9c982c91f1d011608380830d723e4c00a8e9b008611540998f8d08720112099c3f5020f1ae47c980e7002a3a6c021800f1b8a47147c689bd02061d843b48429085e1e6440c8f91012e004c1ed8f8f08aa12042c681331f2a0c54aaf8ef90a4626b40838f228267003c43783691e463b040a3811b026502f600a8e9b001e134c27495a31d81001e000800680270e1c2698097001e000404483db07ea0fb41f98f8f1b8a0cfc7c98f9701da26f422a80ab0ec2204c3a883c70796004c2f2816108e63b042728f9501963c8c05e91508197005474d81bd0b26032a05ec0bd053a04247c54161801e39a43008455012e005474d80010efe2634acb92df1e463be47c58f95051210144be82b708523e648a28f7c820f005474d81bb021e1d843cc81070345055600a8e9b1df206ec6e2803d00ce043c045800f00023e348e28f9308ce0f842ce84a51f1e0fe41c089bd1f2e1d843a887990e9242cc10b81071f32068c0d08bdd0d96148c13984230b0e09fc7b841078002074c0e88f951f1611c44ed8995020d04ce21c8f8d01ce005474d8ef90376043c021800f000204cc3c28dc4826705f41e1401b81fe05547c780151d3603a40b087610ece1d443d5801b037a048699d8e588037119c007800107da3e340b284a507f23e5c4a48f990d9610540998f7d1aee048400d4165801e16342cb8203039a3e520b0c0e9002a3a6c01e800f00fd055600a8e9b001e0fec6e2803d01d244a41fd8dc501d2005474d8ef9038e06d400782030a7a1dda09bc0151d3610a422092791cb104ce00782b9058a3df47c5812181de450a08cc4d309ae045c9c98ec0822f135c21e40df802a3a6c00781eb03c2079c7608f231df206d43bd4081856a23d2023d595223a0dca01dc47526d6266c29783e71382162a00dc1e51f1500560008015022e371406f8e5900760384040858d001e0f841f383db00fe3e4c7cb8f8d0ed21d9400d8819008e051424180b19efa3e6435c8eb081033e3c0008015022e371400785190a3600340588f930b3a0fb42cb849d07f23c8c7c683391f2e03a48fe85e3010217948dc86ac8163005400081171b8a163422a80ed01623e341f98f970156204c24089d30d721aec7be8eb11f3102c600a858d001e02c208bc18d220904561f88dc4822710a4221827b08f9032e070800f137a032c3b38f950f56131a083cf7105163df2081c9bd01c243fa07fc3fb1b8903f623580411f1e008c034800f000203a40e4955d222e47f43b085e50f3220c44f4829d1f1603741a881e7249e3be2042cdc5001e021207bc38b1cb1037e00090aa819703c4007803b137a1d8c3b3876d0f56029492a899108520b72001c1cd01e2003c409881500061d943d589bd2356248c72c82cd1e96431c7be40b1ab2a1da440c801b10ed005600a8186815737140078765010b26f472c88f5218e241a00dc0010852006a02ec38506ae547440d840b053a19d4291864b1f324cdc7d2402794b6298c3118a5c802b00547c984c30002133c2658f8d0a2e13fc02e8429004e44146e2408180be564c54a405f8c462c62013c00f01da0104aca87630ed21fd440c802707360e7c7c7837f07060f9c7c88f97012e4dac0a285c71f323d2c8f1860d132501762678f8d002a3e4c261800f00be3e3c1c08081010a3714020805d2b29021628b8001220902062678f8d0002006a02fc5150a2e133c7c684c3001e00041f483e71b8a3e5c07680412b2a1d8c3b487f51032006c0078a63073e051402486230c5a3e6452e868d14c101767f08762803710e40558e58802b133c7c6801b002a0fec265851709fe0fe428a8dc51f2e09a47a5805d010246e402f40819f22003c0248a630866208472c405f9f2e22d44e0956e80bb020402f856e8037133c00a800f0002119c25283fb0a2e13fc1fc83e10a2a37141be8f971f1e09a47a580850d164eec982801b00ba1a3c2f2818f0455017602e84cb027a3b0426b8f95043a0cb438d918e810b003c00a83f91f2e145427f8517010a0124546854714c5021620e800d0103003c2c08a791f29017e6f99510802b10a426184cf0266083c7c683fb1b8a0054791401b94e612bc53b401581d2010400783e100fe3e3c3b187f5004d003e0078f2302ce00548af8f92802b003c79181670002082c00a8167009e003c79181dd1d8200546e2816b21be3a6a00ac01b1f1a0f6c00d8f8d07e639640078f230162076c77c81e11f2a3e3c07e80851d82135c07b8f9100363e346e2816b1d36133c02f81df1f160204065802901b201a4073808902ce3e5c06f8f8b1df204dc3828a450232376c0bf864b002a3dc207ec01b1f1a059c00083c281ef10bc68a40df9f32179435d81fe8163003c0588f22817f0ae423991508163059c000820a810b003c79181670002459a040c01b1f1a02041f98f96810300040b3801b1f1a0f0ca58404581ce249c052401b8036059c00783911e45006e72c8f7d008e1fdc00d8f7d1cb20114023c4391012) (ReplayFast.packedGroup 6 0x6c22e81cd002a3a6c007800100ce00f4074807f0ec21d9c3a887f1027e1eac14e820301ba11b42348f991f1e0e1473b951d0aaa19fc20640398036005474d800f1d820fec6e2803d01d201fc3b08369008500a600d80031f22005474d85270eee0452013c0151d3606f407b401d82263b7a00dc01b1f29002600a8e9b037a002200dc01b1f1e000c7c880151d3600e4013801d09a6139473b80291d81009e00a8e9b00723e3402580031f22006c7c7838508b6003c2c685970a32146c7c980f10856011c23e8dc510260ffc85e87f71f2e0d7c1ce85e30b8a017caba80268073000c7c8801b1f1e0e1422d806d011e005474d800f00020fb41fa83f31f2637147cb80f1007a01fc01180ab0ec21e743a8878b079217944be8f8b0396337c6a88f710a0e079c0f58ef91d82043c0da916b2aba1f5c0a4401d80063e4400d8f8f08b601b404780151d36003c0008f8d003a11ac1fd83f91b8a3e5c07491fd222e008c2f28761082a20c414e80dd03ce07ac77c8ec1036a03f200ecf8d00063e4400d8f8f070a116c0078f9301e210ac00e83ff1b8a56548fe87610ed21d942f187510fe22064990840b0fb6148c35c866b0b023e6439b8479032a017200ecf8d00063e447c9842b01e23e3c7cb801d1df2079c01c87db1026204485e880706be4c842f2852328b100e601180010d821aec7be8d051f3100767c980f1002a3a6c007801d036a043c02594ec803b000c7c8842b00021f6c30381450161006e0018f91001e0f6c7c6838307c23e4c078842b07d20f9c6e28f972b2a001e75f8769103218bc49540059bf21602001c0151d36001479180031cb206f400483e1000639640028f23002a3a6c0de8009000e3e34025800f003610a41fd81031b89000e05684411f26001479180391f2a164c22b801d1f1e03c4214847d07d2000c6e24039803a3e3c0028f23015a11047c980f1002a3a6c271803907d20f9c9b58ef91b8a1ddc2919053017e16344e085808073138c0f3803a803b001479180ad08823e4c00a8e9b000e3e3400780651df2022c08781c7036a01a400e8039012e000414e80dd03da3e2c15882ad1f32196c65e828080d3115403680f100961e3a032c0cb003b02b42208f93000e3e3422a80051e4603c421480151d36003c7ca801d039a164c101847d036a204c0018ef9217a371408c89c8807302b42208f9308aa001479180f10852005474d800f08e210447ca801d039a164c101847d036a203c77c8369036500a68269256803b001c7c6800f0f521d94aca8dc501061e9400780071f1a1ea43b295951b8a42f47ca80051e4600544e48119022e0da4009c0651d8100160038f8d001e00040028e59003a119c220859d07c212947c783fb07f201b46e28f970026035c14e80391f324d942f2894908c6129c8fe80b3005100e62208467012e11dc9e084208053371485e90c101d63df412b88fa8027007423383e11f1e001c7c68097002a3a6c0078001051204148a88f9506723be476084d7021e004c96f401d800e3e3404b800f00023e4c03480391b8a019c07695950ec21e6403b801d1f1e11bc1c6936b07ce0204760802901ba0a246b481c503be3e5477c909b1f16115c27a82b1055a0d6c7cc865b034e148c21340298002003c04b8f9300d200e400e8f8f08de4dac1f380811d82001c7c68dc52b2a1d9406b8f931b8a03b40338001010a3e2c0ea88f5005227546a88f70810b265447a4081830207740b1808122a1007600780071f1a00e46e295950ed220643b087510eca03b40338069000a3964000835f010a3b040a3818101a607740b1801d1df2022c05d81d303a23e547c5847105120d9493e40bb88aa025c00090c1053a03742398f990cea0a943ed8f7d08520b82042c45500d201dc00780071f1a00e46e295950ec21e2c3b280ed00ce000496f8f950b320c541448ef9053a022c0e790c080ef005474d810b021a01da034c0071f1a003c03487612b2a371401cc193007101a626980071f1a1d443c589c91f1e138c05e8f94807300e4002c0071f1a005474d806909a600140c980851f1e0fec7c9800901ce10e44e48455037642f477c8813034a0c72042c3e9000b01a404c80071f1a003c6e280e1000a138c7ca80bd0c02055a002cdc509a6001c7c680151d36003c7c780050ec21d443c5919f01760ce4a79825480d300540038e9b00d23be40dd800907f637147c6804b012e003c081842902a901a60038f8d002a3a6c00780d31d8204340ce8f9500d20f847c7833901bd01a60698ec1033a3e540eb80151d3604340348089000e3e3400780011f26039c08384571f1e11bc6b483e907ce0a748548084820f115406fd2df09ae004e3ca8803233d001e00a8e9b001e001c72c801307b63e3c1f68f930012039c0de81bb1e463be41fa8dc5000a1d840698ec106d206747ca40d38236051a056c0010159032e2978cdc817f11d41c684270c9640ac2148097002a3a6c00091cf017e037c0f381e103da1e9c3d287ad1df23c8c7c5876d103206d409b87bd1f263dc49cd847d08b23e6205fc5b901ba162c06989c30d5502e600a8e9b03ba078c05c8f22808b44fc03f404387b23e3a004c129001223d40048f7d020e058403085d7051610d2004c1291b8a041c0b08061002a3a6c099810f1df2024c0868ec10012042c0228f9301ce)) (q (ReplayFast.packedGroup 6 0x1c7c438901b0a8e145c37e944d00ba1434258805f14be2a6403d8d75072e0bb46ef405f8e5a0bd428b8a430f6628ca02ec5170a7a152450840438e5a151c28b80490c5a00ec52d82f514f900ee1d984888073143c28b803794b2153c509402b876618e48dc401b8c8600dc021809d093a550c01c93bf0b62501c1ed801b0dca1bb425f861903f203043aa401b803600ac02180370a321274aa18039280e0e9428d93bf0602027482a806127ae16c402e95390a7233ac1ae90fb21120d046b08263145a00ec184405da73a017201cc037008600e42cf85692219006e321801a80bb00ac0218039288e4eec2cf401b805600e401b801b0bb21a642da86e9280e4f642998569093a443200dc02b007e175c28780390092010c18082fb00363d1428d82411bee05bc095405385f60892023d5010bb500de01b8043093a167a01bc519001a1414195809c805700ac1c98043092e00acaa1954b27c63a1c01c81fc805714640df804327c6154c24b8e87007200ac2258d6d081e0e1c4e3898b08e217542eb8061006e3894520895d221a0b1ca6a8ceb00f625841808355077900ae24b8039218e00ac36b404584ea104a021c6430b3a1b5c883906a807b16d42ef40398b66214c01c403b94c6028c50d4039813a190c01c85b32a1602bc24e823d1a020ed201cc5b30cca48ac3649265242100de2b3859e806b54248ac402b892e175c31a844f00b23062014c66d1fc500761a990e680370bec2eb8ea6802b1bd441e85f0801f17d42f6898910010026439887910fa127c3e383790f721fbc94d829b04de43d402081c10205000e00d8451002a00dc00d8001060a000c2698093012a021c0488097004639c46fb8fbd1ffa3c2c07082a70012003c76e9007039e044462c40098006006c228801d0002003c2748008801f525c06780cd00361144284800e803b025c0118ffd012239c4a4b80cf012a276447a9335145647dc13c842f2001006e00a800309a6087c00d85e307a60f54182833f003a024c04a8091012e008c7388df71f7a3ff47fb8f0b01c2547422d87ff217a18049678edd064a3fc4013c1d11aa1007600d85b1002a087c25c83d4803700549a29281019a00da00ac015278e16dc9df81af0006006c0a594cf1c41006e00a93bf242206bc00d83ed1c25006e284800c802b334c00a92110a1200fc21240158a12484400182d9003a005400d8e1504ca3dba00dc26b04ce36fa00acfe51bd609a47b1400387ea000c2f04013a9aa0cda007c00d0d6d000e4ef8509001e000ca4b80148007004c1d280031259004e00785090036004a00ec00d0d59006e8dc89df002b00341fe836b006a01ca009c00300a637a2007c00300a61fe406088230bb2000c02987f901820e94496400387ea000a004cecf1441000e2858002800f258479c400393be0bec12f845100a614243fc9055020246e400694c90da601ec436834f1fa100060048dc50002000c7c8800f07c20f9c1ed8f931f2e3e34076959508560e0c003400987d2000600d80131f1e002479180031f22005474d800f00023e4c00e903b1b8a00f40768044803b00047c9801b1f1e000c7c8858d003a430c72c80e7085e566a00ec0011f26000c7c88f8f08b600746e2400180123c8c2ce80091e46004c0ee80010302083200ec0091e46000c7c880151d36003c01e80ed008e01fc7c68769103211f4214842f132e396200dc4d300123c8c00980150002051c0c0802b023e047409240139f1e002479180011d82006c00984d705063e52009c0031f223e3c76080131cee005474d810d00063e441c2845b001e00043fd87ff100e1804205814d25be2634acb83051f2a3be47c5809312fa278c42f401b9d823e3c0018f91002a3a6c0078dc5007a006c00e8e768037009c6e280131d823e3c26984d71f2a0024791859903c2005474d803d00063e447c7838508b6003c00d8f9301da01fc3b087690ea21fc440c951d1036102c014847e80373e3c0048f2300063e4400790410036148c222881b1cb220243b289bc804f005474d8dc5007a004c760810d00063e447c7838508b60024791800f1f1a037c0138f9509a6166401c8f932082148c40d8809217a1fdca8e839d0c4a0dc201cc0091e4607840018f9108b6003caca80ed0ec21da48fe87f11032273c990892b005319ac29194591f31006e0048f230b3207847c780031f22000423590412a2212941fc85231f2e206c0118809120a42f42f2951c8027000c7c8842900263e4c00d8f8d08660482013c04b233e00763ff88030c021da439d94f28037004c1f68f92802710a40018f9100123c8c217842b1cb2265c7c640098036009c7c9859300063e4400780131f1e00247c680470899004e00980091f19004e0018f91070a006c0138f930b2603c422e800f0856011c23e8dc51026004c85e88d48013009c0048e5900363e4c2c980f100020fd41f980ab10260072013c01b039a000c7c880151d36003c0138f8d009600a41fd83e11b8a3e3c074807f0eca0d5a014c02901fd004e00d80150232135c08b8012805302d400a8e9b004e3e3402580031f22006c22e800f00fe1d841f08f8f23fa0da476083f9005200e47cb8f7d004602dc2f2403980063e440f18ed1017100a600082a3053e0a947c58f711f3202548b64027804e00a477c80930072078c08a80031f22) (q (ReplayFast.packedGroup 6 0x569c5ba850f1949017e02f850d1166239ca4b89a512da0bc446c405f80be0ecc1e2867280bf0c040f4805e811312d4268405f81ca143c641400980be0224439800900e701c43924009801201cc021893280e7022443987d100be01cc046808b0df222343eb82610e3d022e021891480130224439805f00121c8430f80cb01160234039805f0de60d2433480890fd243cc16386bd0da2242a065c08d00e6017c379808910e61f4444687d704c21c82004c0cb0012152446340cb811221cc02f807311da1c8444493a50fd2009448f801b293a1af449440898112010c03980e1019502263e3807300be0224046803f0466536a065c7c700e6022404694da80e7017c044808d0196254c067804312b60b4403988730f8e0a5411982370199033e02f88f30df2032c4a9923910e61f1c90440cb8196233a066c03f128d032e06689470036032a066c05f0086256c012807310e61f1c066405f80be033c069893c819f153406b40cb8a92251202fc089011a0b3c02f80e7052d017e16780cf01ae032c04681fb03ea037c02f87d70011017e06580cf01ae07ec0fa80df059e022404680eb0086017c45d40eb8a3a032a073c7cb0fda43d206fc89b0a3a23fa067c0cb01160224046870d019e1ae4169920d05b21f2c3f68377069a0cec17387df1e09033e06f80cb0086033c4cf80e181160234167823713a2247c0709246819f27f449482cf019e03863af90f281bf032c386833b05ce3f7c30f8089011a0b3c14887c90f961edc3f6826d1f120dda02fc35900bd035e467804311d20b3c044808d00be0d4c46340d38a2a032a067c08b011a24a492389528197255c06789f70112023490680cb0f89033e47280cf0a9226ea065d0cb0195033e4ab80391402006c4e6808d125e08dc20940cb925e255c045808d248e032a066c089011a0972065c043140103060218c26817f00940608187008602fc173823721c22d0c38b8c730d2e168424d40c1804a01cc439849f0de601c40c380bf0b8a00ac0608ad5281e522c94d8b0915c50306012807310fa1fbc439849f00e21bcc0c380bf1bb2522c94d95a902f22c2456640bf846e171405f802500e215240218187005a0304439887d093e1fbc74185cb0b4202b4a078c4104ee30ea060c4df0e3d02fe01280710a92150c0c390e1181e02fc38f86f1110e0f9205fc549030e21cc43e849f0fde172c2d080ad281e02fc61c40ad815a43d205fd3ff02f500ae2a7802b04661a7401280710086151c56e8b31059e01cc1bc8872812b025404b80cd019e028205ec341041e3d1405b80250f41001e1b5800681771984657866481734a242d28662816f07dc37f40b189a635bc2ac80b0816b01aca9240b3993e150c58240af809231cc3908873093e02bc0f989a72836062463981870092562c7728343064e106c07d40b18aaa2c92057c54900a9010e00685190085003e157800e8087010c00640ad8f8e14ea055c01b030d021e28c818680ef192c02487210cda021c43c854906da4214151854f0eb201dc361409d85aa021a04cc33b0331023e354824e810f192c159408581ce4952041c5bd1b9d002e350800a81030ea40c3407f9fde053a03bc0f308ae0b8a039c0710e4101a638f887310f21f1c3ac900f00ea5122032c3a5253d01861dc891b0451017ea1b934d0fd100265dd8009030e14545f9800d2b5205e4160807a8013017c5f9800d00e22fd4390887310fa1f1c3f7800917d600fc11982cf21ea0a6c0e08ac68013017c5f98071001a2fd4390887d0fde2b1c11b82cf1226002202fc33b0e1a0bac0308beb17e218bc16a82d9046e3f3c31f8bed00be158c5fa406186761c341758bf105aa19141c482d917da18a47e7405f97e20b7c9c0405d916221f2021c515030d00ee3388627284500e628c800c806f0eb4385402980521454287851717a500ae214802c8053145c01b8029143215240154037805613fc28b80370c3e008c0388049007600945388a29134628dc777882704e200e41098a96807328dc4fc8a96806f1454006802b09fe145c3928871203615245078a1d14121e4c503402b8a2e143c27f8a6f203200a4545802b00622a1401c8be10132291c43987c7255500c62d988fc8057145c2878029151600ac5429557150e23f437186eb0b42145427f8a6f0dee012438f8871203621e44218a89001a2a3c33d886927ea00c41b685ef09aa289c1838d6a80631cb433d886927ea0db411f8a83069a04f419b402b8a2e143c27f8a6f0dee012438f8873093e2a240148a8b1d0608cc0158a87005a124c161867c8057143c28b8a890092145427f8a6f0dee1c7c439849f1d0608cc4238029151600ac2019155005900ae9e8805c8053143c28a8517008601742878517008600ac544804909fe29bc80c887120361bdc45488a500525094a2788e108ae0a8c0798109101e11f421480388057145c2878515008613fc537901910e2406c0158a8500622a1c2dd8431146a00dc53c881f148d00de28b850f05ea00da018c03100bb003454740318c5a00c411993710aa62a0c2589229005900ae28b850f0a2a010c27f8a6f203221e43ac803b00562a1c0068a8f0ce2514a021c0430a2a145c00685491439010e021872d0a8e143c27f851700ba295c02f8a7505ea094202fc6f30e3e21c480d88790eb204c202ec6f30086) (ReplayFast.packedGroup 6 0x54ec27f804b00b2006410f805280971374374812d0026198425a937b0362145c32584dd009e004c287820f0196010c27f83ad2a76111c20b80e3060600a4261842900960f9c04486110295012e2c0802b018a039c6ae8da91b0a369c6cf804b00da0e04087821b0109039e2c08067137e09944dc8f351e623bb4795831908c2086c3df8f2e818b3c4478c8f1b1e3a366c78b8ee71e260a7c1c080ed0e9502a678a8da304ca3cb2009c0e7075a134425a84472a76137420b80e30a2e13fc009827f05de02ea009c6e5003e089c05480c50025039e1d684472a76137420b8517009e015c86f80e70a2a143c12492892396377c09782210352032c30140e789ba015c1d684472a76105c071851709fe1b9448d822700ae02a4846801380de010c00940e38dda0cf44f74089875a13fc1f0855080df01bc044815e81c302bc7a3409b832e026a06fcaa71b922de2047c03f0c9a48da045c01516d1021e1ac87a329960d2a035c08f01bd00ae0158515010e00aa032c70d074500ae01580650a1e1e5a032c02b2825017611b94fe808f190c708402b80560174ada804700e621f43f780650086022c5f18dd91861011e0128047002a2e42023c04700bb00ac032806b01c24e6402e82bd0a1e2c4a070c02b00d600fc11c823b008616fca4b85b300c24e641d7818700f32a8c58883cc80d70dec287866e80cb010c045802500e621f43f780bf0a1e2f346ec83448057010c04586f300562bdc460923910fa1fbc6ec8234805700b4119804301161bcc0c4801b12a24384a458af502a600aa023c04700f50176021808b05a23b9401d8d0a808f16cc00d8853031100ae7118b1c802b0054182802500f61be40158c2b0086312c02380030e4612a443988710fb2406c5de84e701c61ed2023c015060a00940218c4b005630ac5de84e70542483c5248513186d00ae1828025002a2b7c27f80238a9a000a00ac043060a00940158015061a2ff200ac02b060a009403d80470c3e00540218023030655cc34693e10832347c29e808a80470c14012802b00860e8200ac0230c3e0c140128d311a5a1a3c00a89b30dc60b1c4d782710fae2fda023c6f9060a009438f887d0fde0b3c02184e706ed00ae023806b058e187c01586d1060a00940ac806a80570c1403d802506b200ac023805d00ca300403582c702b2187c34691711a2d01aea4e80658fd621d480b405d804a2ccc3198b3701b608546e18b26808f00ac1ac830500f61be438f836d1c1e21c443e87cf0fde0ddc152846506b2192c95481cd01de011c8738684808f1f94417804700ca01ac185402b86b20c14015805d058e038403c827d06d9038602e8305004a056202ec5e30df21c74070956f00ba1c7a070c30500560d6437c875700f3187c9e586690c3e0d642f186f90e3a4bd416391712add00ae315802506b21be403d871f1c1e21c443e901b0fde01e4600855716360ba40158af080f31be438f887d0fde21c43e7887910860d641b686811c1e26a459392a906ee07d40f880792162091482d830b0dbe0b9496f85f281bf4e5ca384075a8a601d4a1c40c18c6601a205dd065204a4bfa058c3ad0891023612282fb0001005e1a0801680ab02c46b78055162d009e1b5804d29c1005e05b8006802b1b444b887408007003c0018c1d002a307c05d80df18460b64168862f067618fc7e7400f8006307406f8c23002a307c05d830512723094039807110e621e4438849f0f721d6440e804305a2309ca29823725361b1c37986790cee19a481190f904de168436e85a70b5208fc0768041001e091c9d787af0f62305c00b80270abe050c26d40038006309405d8015016a307a001c0bb0676005460f80030175005606f8c23002a19c4060401581be178c6118015184232b4423885d0119005605d80e7184a1c340218c2701be005460e85e3184616cc008862928a6216c80d936f069a0382073c0bb00e621e43ac80df184601c4a2940158182037c61180bb002a30942e285e305b5038619d8fd8802b19c431085a3002a00ec12c90e0817702ec0438c248177030406f8c230176515460f40bb8176307404380251849037e0c380d78036035c28c8c2481af307406b8dad183d035e0c3801b183a021c6128043184e1bcca4580db184102ee56b93990a9e302a01ec3ab007902d61d38002814702fc68f40939dca2bd2004c009016901de0048076810b002482f4079801201e2032c0092599005e0048016808f00243c0402780124302001c5b10c72176431c83db265e4e641d2800300460edc4f787170b62020c6338cfd19a6386c1988ce3049a0fb4013804329fa0dbc453953e804f4d5c8cc40038c7216c42ed863900060fb47a640038b6218e406b8ce313be011c7fb8083004e000c200404781ae18e40239210804f18e406b932e800718e44ef8df707da40040018ffd08e6101a001c0ed08aa18e4001806d0bc654741c287fb0ffe42f4403876d0c02019439c8a1f063e024c7de8ff1004e3c2a032c3b30c7216c438b91ed00ca278463f80910a4639c420480a301090196182810b023e048ca5d8edd1e163a9c0e7816b0291011e31c85b101064e6438b94972372011c032873913c2319c19893570175035e31c85b107b61762069c2d11aa5033ea1b8344819b1c5c67186b30c25032e05b80bf0f41023631494528117)))) (q (q (ReplayFast.packedGroup 6 0xc44812942d007a15b406e80f507e6052a01ec0030b7200ec10c801701b6124420c844b285a409418886a300861c7429b90e31276035201dc007006b0014015c01f0cdd005e1738016804b007c63d4017800e005c00185b90e2e007c01286971b2d009600f8950802f000c002801701b6061a00bc0050086000c00b85b90e2e1bbc0398871203621e43ac8071000e007c0068025007619a401a802b113d00ee2dc866119e21f84260811f017500ae2a9800d0922001c021801f000616e409c80170e2e1bbc03988790eb201c401a8333069a090c672855d0056106482e8537076230a428d939302e900d6a298d36802f000c2dc809f0a0a061a003c003007e02d4035929f0c72001c17d82d907ea23d2003c0350007000c0068017007e08e401780030602020467981868007001c00280430006005c00d8007007a1534664803b199900f65a48b4d00770b4445f93991709001e021807b0a0a005c05a89990a1e000c00d815b007632440038c8c8077010c00180170036034c01f823300f601cc43987c710f21d64024933f0d8d00765a6854d1999001e33582f68007005c00d80070006024c57b4003800e00ac00b801b000a14fc00180b3013a2c4a003c017007e005c00d80430076175c31c850f01a2001ca9d864d00921c84438901b10e6211c00e854d007a0c4c65f403d8a9a331201dc0170a0a143c03d801b016a0c6c01bcbb30486237a00ec01d0a9a00f416a809d00762cf200ec0490006183c2bb4007802e4e6400d80490e4221f43f78007007a090c6ec8ace800f0124390887d0fde21c480d8043003a00dc01e8dd90e5e001a01ecae31dca2b9201bc0490e4221c480d95b10092029a00bc01f002e00142878c7a802f010c03d8187003e377400f8d97092200dc2a68cb51dca32dc06b801717a100de248801f15be005c5644033a9c201341a6906505761cca017c23b007d00a628b8186803b2d245668ae3003a2d12012c491082e2a4a010c6e30e26030a00fc0bf0a1e00940398873093e01c400f80210052562c94d8895245e2b8a014c0210b8a0054012807310fa1fbc43c87b910e61f1c24f8071046e4a6ca1b934b21ea0b3c02e92ab0b960de4149826d008203a405285a905521dcc1234021804a01cc43e87ef10e602b4011401780e20d4c00b401f804a01cc43e87ef068a010c5e680cf06a6250a00cc2852ae9005e5dc86531c1d004e012808a802331240218d3917f6004467380131a3a06e41df401386462ce2008c0110a0a3472008c549167100360028186800f2b4c9fa8aca800b1454006850f000e0094002837b008613fc00683ad11664e640f4871b047208ec030891b003205441ca903c800f145c2878005001a13fc02185810c360d0405b820f1e850016021850f075a492427f800500262f82002c005273200dc1d69249024e143c014800d09fe145c00880170682032c0034017804a0124392887b0eb629ac5cb83cf02e205040b98067002e028c68d8077164d005e2a48591166e50ac59d4011833e0572002c037000a0fe400884110a1e0eb49248517001a13fc00f9327008652d400b401fa3d2010c00bc07b002d00464b291550c91001628783ad0a2e13fc008804f000a10040218020800b143c25884ff090a11042b78043000900465f0850f075a492428b850d001a04d40978de92ade02f2006c3ad0a2e0034248849305b200bc008850d249212c428a83f900860b9c09a812f05ea195410780cb2ade0c3c79b80bf02b10046017851709fe0044032809880230034248804309fe160428b820f005600bc06580111e86150c02a401185fa0bec0178517001a12440658493008613fc2c0820f05b212141d684d107f60f841fc86e9002242e4220801f149a0334ab780e1061d0046a9d84d10dd2355403193ad0032020cab780111e3e3cdc12c8f28805f00341d688b3005e0ca41d683f90bc100be006851709fe0fe403f402189624dac2b78475000900360178021075a0034287851509624924286851705ce07a409a812f05b2083c06586550c9255bc78f8f451e6e026c7c1402f8042003401483ad0a1e145425892490a1a145c27f93ff00860b9c17f812f027a19540178c0f26521924ab78033009e41549514033880205b482783d6805f01f44964021801a2f841d6850f249213fc0218013a11a48b4104400d802600bc8aa8021084e003409d402f8042004c017951b12ca109c0648335075a4dec643907c805f00840258515001a004c2878517075a13fc017809720a6109c20080d9225a187c324802900de010c82780cb1c7e377c4dc834f01a656a4658940e805f0eb422340218042355426e800d23961b52010cd5509ba437c014804b0a2a004c2878517075a13fc010803d05fe010c02f8581211a02bc0378962804312cc0108033005e012c28a8013075a111c82984010ca21922025c517009e1372006c515001a004c025805117c218f402194c921550146025801309ba010caa090aa8097004c1d6804a801b004c1d6800d0097134437286e90dda0842006c013075a13fc00684010996414c8aa80b10122015c8f180430ca21ab2006c51700a2013c3fc8be1001a5502009c51500260eb422384dd0096134402b8053025e292a029c3ad09a2437c2878517009e195c096830126f6032c17e80a88097132c28b84dd075a) (q (ReplayFast.packedGroup 4 0x7c002801b0cdd004e0028043003e004c6ee80430006004c002800100e621e43ac88730f8e01c401f823300ea0072009c00300860014003800d002600ac2d9803f005e08e41d780788027000c16c849100860254000807310e2406c17380070e3a030c04784190042417437485c10c9202e4225948d0461000600b8013000e0054000803f0466010ca18802700522b842a78c13000a008a014c0030b66021a013c00700062dac0608ba4802f004c01f80030086011c3218026802b004c01f80070006062c046801500023354438901b000e000c009803f0472010ca188017008e190c0194017a8aa0b3c5b740158026000401f8233002a005c66a887d0fde51545b78dd916b9005e009803f04660054021801b008e2d8a000c013007e08cc00380432862000c0008ba915762dcc3158cd5059e01a4439887d175e1f1c3f7801b008e136406f4001802600fc1198007008650c400180010036034c00a8c4f018234fa00ac62b048a43dc66a40018086004c0038003031600a400394310e3a0d0498e8001048a552462740138086001c00f80150026139c5cf88a3286d002e2878d96800f001c00b800b003e00545bd400b800a061c00f8007002e010c27380070006002c67880348017124400180db001616e409c86a30076106410c905d0896) (ReplayFast.packedGroup 3 0x21042d586b91dc21b1407980290df64acc84a88691d8a11840ec800922790036006802280230074008854f00410046002802c80030004008402f800208aa016c0010dc100ae000879680530004604402780020392012c00110d9008e0008c8280430004647401f80022d2a00ec001168d005e0008cce802b00045eb401380022b9a005c00115a1001e0008b4e8007332c000c043002600042878a25002600042878015000e00da000c015002600b400580030466000403988790eb221cc3e3807100ea1e22005c013004a004c00540158026000c00a8025006202aa00ac0130036002e00f800a8027000c009800d0532))) (q (ReplayFast.packedGroup 2 0xec4861805b018e03e41f9859f0142154c83b888b029600bc9cb82270b72094a005c0270056106400c800c8013001c004854d002a01140074009801601140094007801a00e400b854d000d000e001854d003d0016017800d000a00ac01c84290d7216341d789770322100c00880250c524abc423885d1092) (q (ReplayFast.packedGroup 1 0x32000c00d000e000400d8003004e4e640024007800e004411b8008800f009c006825b0b8a002c001802b08324a4c01c80070922351c82e844b1a06) (ReplayFast.packedGroup 0 0x6061c28a800080071464000c0010a1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36312 : (runProg 6 (evenMask 217) (s36312,get4 s36312 0) p36312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h46 h64 h84 h90 h94 h100 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s36312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z7761 u28 28),(R u1 Z3 1)⟩,⟨Z779,Z4731,Z779,Z779⟩,⟨(R u100 Z1867 100),(R Z5580 u93 93),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2647,Z6854,Z2647,Z2647⟩⟩,⟨⟨(R u100 Z180 100),Z3868,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1072 u86 86),Z4881,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2055 u36 36),Z5735,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2842,Z7055,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z367 71),Z4348,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5015 u78 78),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2271 108),Z5821,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3032 57),Z7329,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z579 108),Z4582,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u1 Z1663 1),Z5465,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2448,Z6762,Z2448,Z2448⟩,⟨Z3390,Z7582,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4800 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,(R Z5613 u96 96),Z1920,Z1920⟩,⟨Z2667,Z6889,Z2667,Z2667⟩⟩,⟨⟨Z265,Z4010,Z265,Z265⟩,⟨(R u7 Z1135 7),Z4903,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2075 100),Z5765,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2863,(R Z7118 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z430 65),(R Z4400 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R Z5033 u78 78),Z1379,Z1379⟩,⟨(R u108 Z2291 108),Z5844,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7412,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z620,Z4632,Z620,Z620⟩,⟨(R u100 Z1739 100),Z5497,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2507,Z6782,Z2507,Z2507⟩,⟨Z3447,Z7603,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z921 20),(R Z4825 u93 93),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1954,(R Z5637 u96 96),Z1954,Z1954⟩,⟨Z2703,Z6920,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z318 71),(R Z4063 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z4969 u78 78) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z5781,Z2131,Z2131⟩,⟨Z2897,(R Z7217 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z503,(R Z4440 u96 96),Z503,Z503⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5049 u78 78),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5868,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7448 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z667 46),Z4672,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1765,(R (R Z5520 u93 93) u96 96),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6806,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3522,Z7659,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z977 20),Z4856,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1995 7),Z5712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6973,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4103 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z4986 u78 78) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2219 108),Z5799,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7263,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z543,Z4524,Z543,Z543⟩,⟨Z1578,(R Z5432 u96 96),Z1578,Z1578⟩,⟨Z2425,(R Z6738 u28 28),Z2425,Z2425⟩,⟨Z3351,Z7520,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),Z4702,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5559 u93 93),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6829 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3610,Z7725,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,Z7822,(R u1 Z9 1)⟩,⟨Z802,(R (R Z4738 u78 78) u96 96),Z802,Z802⟩,⟨Z1893,(R Z5586 u93 93),Z1893,Z1893⟩,⟨Z2652,Z6866,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1077 22),Z4885,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2059,Z5742,Z2059,Z2059⟩,⟨Z2850,Z7061,Z2850,Z2850⟩⟩,⟨⟨Z386,Z4358,Z386,Z386⟩,⟨Z1358,(R Z5019 u78 78),Z1358,Z1358⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5827,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u121 Z3046 121),(R Z7357 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z585 108),Z4594,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1694 65),Z5472,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2452,Z6767,Z2452,Z2452⟩,⟨Z3417,Z7587,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4807,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z5617 u96 96),Z1924,Z1924⟩,⟨(R u20 Z2673 20),Z6893,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4023,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1143 7),(R Z4956 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z5769,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2868,Z7158,Z2868,Z2868⟩⟩,⟨⟨(R Z461 u26 26),(R Z4411 u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1386,(R Z5037 u78 78),Z1386,Z1386⟩,⟨(R Z2321 u61 61),Z5851,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u108 Z3117 108),Z7421,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z638,Z4649,Z638,Z638⟩,⟨Z1744,Z5502,Z1744,Z1744⟩,⟨(R u57 Z2516 57),Z6786,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3471,Z7630,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,(R Z4832 u96 96),Z954,Z954⟩,⟨(R Z1973 u118 118),(R Z5641 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2714 u84 84),Z6932,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4068 u78 78) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u22 (R u20 Z1183 20) 22),(R (R Z4973 u78 78) u93 93),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨(R u108 Z2164 108),Z5785,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2911,Z7227,Z2911,Z2911⟩⟩,⟨⟨Z514,(R Z4448 u96 96),Z514,Z514⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5053 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6713,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4684,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1788 u36 36),(R Z5536 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6811,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3530,(R Z7690 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),Z4861,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2010 71),Z5716,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z6983,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4119 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4990 u78 78) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2224 108),Z5806,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z2961 121),Z7294,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,Z4536,Z547,Z547⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5437 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2429,Z6748,Z2429,Z2429⟩,⟨Z3359,(R Z7529 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z4707,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5565 u93 93),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2623,Z6837,Z2623,Z2623⟩,⟨Z3615,(R Z7734 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4743 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1899,(R Z5602 u96 96),Z1899,Z1899⟩,⟨Z2658,Z6881,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3918 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u22 Z1097 22) u30 30),Z4889,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u100 Z2067 100),Z5749,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2854,Z7071,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),Z4364,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z5023 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2280 108),Z5835,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u121 Z3056 121),Z7399,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z589,Z4604,Z589,Z589⟩,⟨(R u65 Z1701 65),Z5482,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u46 Z2458 46),Z6772,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z4813 u93 93) u96 96),Z859,Z859⟩,⟨(R u46 Z1929 46),(R Z5626 u96 96),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u20 Z2681 20),Z6898,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z302 7),Z4038,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z4960 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5773,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2874,Z7185,Z2874,Z2874⟩⟩,⟨⟨(R u90 Z480 90),(R Z4416 u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1390,(R Z5041 u78 78),Z1390,Z1390⟩,⟨Z2339,Z5856,Z2339,Z2339⟩,⟨(R (R Z3232 u61 61) u64 64),Z7437,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4655,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1751 100),Z5508,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z7637,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z4836 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5647 u96 96),Z1977,Z1977⟩,⟨(R (R Z2741 u54 54) u61 61),Z6937,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4072 u78 78) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R (R Z4977 u78 78) u93 93),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5789,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7246,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z519,(R Z4456 u96 96),Z519,Z519⟩,⟨Z1555,(R Z5420 u93 93),Z1555,Z1555⟩,⟨(R u46 Z2370 46),Z6718,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3322,Z7499,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4691,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1797 100),(R Z5545 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2589,Z6816,Z2589,Z2589⟩,⟨Z3574,(R Z7696 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z4870,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z5727,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,(R Z6999 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),(R Z4318 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5006 u78 78),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2230,Z5811,Z2230,Z2230⟩,⟨Z3018,Z7298,Z3018,Z3018⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4554,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1604 u96 96),(R Z5441 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2435,Z6753,Z2435,Z2435⟩,⟨Z3376,(R Z7568 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z761,Z4716,Z761,Z761⟩,⟨(R u100 Z1857 100),(R Z5569 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2635,(R Z6842 u28 28),Z2635,Z2635⟩,⟨Z3620,(R Z7739 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4748 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,(R Z5609 u96 96),Z1905,Z1905⟩,⟨Z2663,Z6885,Z2663,Z2663⟩⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),Z4894,(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨Z2071,Z5761,Z2071,Z2071⟩,⟨Z2858,Z7080,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z422 65),(R Z4392 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5029 u78 78),Z1373,Z1373⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5839,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u121 Z3060 121),Z7404,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z593,Z4619,Z593,Z593⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R u108 Z2487 108),Z6778,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3441,(R Z7596 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨(R u90 Z899 90),(R Z4821 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1937,(R Z5633 u96 96),Z1937,Z1937⟩,⟨(R u100 Z2695 100),Z6903,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z314 7),Z4046,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z4964 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5777,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z7199,Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4429 u96 96),Z493,Z493⟩,⟨(R u90 Z1423 90),(R Z5045 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5862,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3255,(R Z7444 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u46 Z656 46),Z4666,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1755,(R (R Z5513 u93 93) u96 96),Z1755,Z1755⟩,⟨(R u121 Z2544 121),Z6801,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3512,(R Z7646 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z971 20),Z4852,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1987 7),(R Z5652 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,(R Z6961 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),(R Z4088 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z4982 u78 78) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2212 u44 44),Z5793,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z2939 57),(R Z7252 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,(R Z4464 u96 96),Z535,Z535⟩,⟨Z1560,(R Z5425 u93 93),Z1560,Z1560⟩,⟨Z2407,Z6730,Z2407,Z2407⟩,⟨Z3335,(R Z7512 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),Z4696,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1845 100),(R Z5550 u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6820,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3591,Z7705,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3862,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1041,Z4875,Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z5731,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2834,Z7042,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1322 90),(R Z5010 u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2235,Z5817,Z2235,Z2235⟩,⟨(R u57 Z3022 57),(R Z7322 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z575,Z4570,Z575,Z575⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z6757,Z2441,Z2441⟩,⟨Z3384,Z7575,Z3384,Z3384⟩⟩,⟨⟨Z773,Z4724,Z773,Z773⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5574 u93 93),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2643,(R Z6847 u28 28),Z2643,Z2643⟩,⟨Z3642,(R Z7753 u28 28),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7762 u28 28),(R u1 Z4 1)⟩,⟨Z780,Z4732,Z780,Z780⟩,⟨Z1871,(R Z5582 u93 93),Z1871,Z1871⟩,⟨Z2648,Z6855,Z2648,Z2648⟩⟩,⟨⟨(R u100 Z185 100),Z3875,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4882,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2056 u36 36),Z5736,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2843,Z7056,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z368 71),Z4350,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5016 u78 78),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2272 108),Z5822,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3033 57),Z7332,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z580,Z4584,Z580,Z580⟩,⟨(R u1 Z1666 1),Z5466,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,Z6763,Z2449,Z2449⟩,⟨Z3412,Z7583,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z4802,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1921,(R Z5614 u96 96),Z1921,Z1921⟩,⟨Z2668,Z6890,Z2668,Z2668⟩⟩,⟨⟨(R u22 Z267 22),Z4014,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1137 7),(R (R Z4952 u78 78) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z5766,Z2076,Z2076⟩,⟨Z2864,(R Z7128 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z431 65),(R Z4403 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z5034 u78 78),Z1381,Z1381⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7413 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4640,Z621,Z621⟩,⟨(R u100 Z1740 100),Z5498,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),(R Z6783 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3449,Z7612,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z924 20),(R Z4827 u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1957,(R Z5638 u96 96),Z1957,Z1957⟩,⟨(R u100 Z2704 100),(R Z6922 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4064 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z4970 u78 78) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5782,Z2136,Z2136⟩,⟨(R (R Z2899 u54 54) u64 64),Z7218,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z506,(R Z4442 u96 96),Z506,Z506⟩,⟨Z1461,(R Z5050 u78 78),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5869,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7450 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z670 46),Z4675,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1779,(R Z5532 u93 93),Z1779,Z1779⟩,⟨Z2556,Z6807,Z2556,Z2556⟩,⟨Z3524,Z7672,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u20 Z980 20),Z4857,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1996 7),Z5713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6976,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4112 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z4987 u78 78) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2220 108),Z5800,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z2955 121),Z7290,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z544,Z4526,Z544,Z544⟩,⟨Z1579,(R Z5433 u96 96),Z1579,Z1579⟩,⟨Z2426,Z6742,Z2426,Z2426⟩,⟨Z3352,Z7521,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),Z4703,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1850 100),(R Z5560 u93 93),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2613,Z6830,Z2613,Z2613⟩,⟨Z3611,Z7730,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,Z7832,(R u1 Z12 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4740 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1894,(R Z5598 u96 96),Z1894,Z1894⟩,⟨Z2655,Z6868,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u22 Z1079 22),Z4886,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u100 Z2061 100),Z5745,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2851,Z7068,Z2851,Z2851⟩⟩,⟨⟨Z387,Z4359,Z387,Z387⟩,⟨(R Z1362 u28 28),(R Z5020 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5828,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u121 Z3047 121),(R Z7360 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z586,Z4600,Z586,Z586⟩,⟨(R u65 Z1695 65),Z5476,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2453,Z6768,Z2453,Z2453⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4809,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z5619 u96 96),Z1925,Z1925⟩,⟨(R u20 Z2675 20),Z6894,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R Z295 u78 78),Z4024,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),(R Z4957 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2869,Z7173,Z2869,Z2869⟩⟩,⟨⟨(R Z465 u26 26),(R Z4412 u93 93),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1387,(R Z5038 u78 78),Z1387,Z1387⟩,⟨Z2332,Z5852,Z2332,Z2332⟩,⟨(R (R Z3119 u122 122) u128 128),Z7423,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4650,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1746,Z5504,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6790,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3472,(R Z7633 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,(R Z4833 u96 96),Z958,Z958⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5642 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2719,Z6933,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4069 u78 78) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u22 Z1184 22),(R (R Z4974 u78 78) u93 93),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u108 Z2166 108),Z5786,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2914,(R Z7238 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z515,(R Z4450 u96 96),Z515,Z515⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5054 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6714,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3318,(R Z7491 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z4686,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u36 36),(R Z5540 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6812,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3531,(R Z7691 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),Z4862,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2012 71),Z5723,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,Z6990,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R Z4120 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5002 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2225 108),Z5808,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z2962 121),Z7295,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,Z4544,Z548,Z548⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5438 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2430,Z6749,Z2430,Z2430⟩,⟨Z3372,Z7559,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z4708,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1854 100),(R Z5566 u93 93),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2629,Z6838,Z2629,Z2629⟩,⟨Z3616,(R Z7735 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u96 96),(R Z4744 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1900,(R Z5603 u96 96),Z1900,Z1900⟩,⟨Z2660,Z6882,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3947,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z4891,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R u100 Z2068 100),Z5751,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2855,(R Z7072 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z415 65),Z4366,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5026 u78 78),Z1369,Z1369⟩,⟨(R u108 Z2281 108),Z5836,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u121 Z3057 121),Z7400,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z590 108),Z4612,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1703 65),Z5485,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6773,Z2463,Z2463⟩,⟨Z3428,(R Z7592 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z4815 u93 93),Z864,Z864⟩,⟨Z1931,(R Z5629 u96 96),Z1931,Z1931⟩,⟨(R u20 Z2684 20),Z6899,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4040,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z4961 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2875,Z7189,Z2875,Z2875⟩⟩,⟨⟨(R u90 Z482 90),(R Z4419 u93 93),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1391,(R Z5042 u78 78),Z1391,Z1391⟩,⟨(R (R Z2342 u110 110) u125 125),Z5858,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7439,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4658,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u100 Z1752 100),(R (R Z5510 u93 93) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2538 121),(R Z6796 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,Z7638,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z4837 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5648 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6939,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4080 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u22 Z1197 22),(R (R Z4978 u78 78) u93 93),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨(R Z2927 u118 118),(R Z7248 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z522,(R Z4459 u96 96),Z522,Z522⟩,⟨Z1557,(R Z5421 u93 93),Z1557,Z1557⟩,⟨Z2401,Z6722,Z2401,Z2401⟩,⟨Z3326,Z7501,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),Z4692,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1799 100),(R Z5547 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2590,Z6817,Z2590,Z2590⟩,⟨Z3575,Z7698,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1028 22),Z4871,(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u71 Z2019 71),Z5728,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,Z7017,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z344 7),(R Z4319 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1316 90),(R Z5007 u78 78),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2232,Z5814,Z2232,Z2232⟩,⟨(R u57 Z3019 57),Z7300,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4562,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1605 u93 93),(R Z5442 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2437,(R Z6754 u28 28),Z2437,Z2437⟩,⟨Z3378,Z7569,Z3378,Z3378⟩⟩,⟨⟨Z764,Z4718,Z764,Z764⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5570 u93 93),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2637,(R Z6843 u28 28),Z2637,Z2637⟩,⟨Z3632,(R Z7747 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4749 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1909,(R Z5610 u96 96),Z1909,Z1909⟩,⟨Z2664,Z6886,Z2664,Z2664⟩⟩,⟨⟨(R u22 Z261 22),Z3991,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),Z4896,(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨Z2072,Z5762,Z2072,Z2072⟩,⟨Z2859,(R Z7097 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R Z4394 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5030 u78 78),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5840,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3069,Z7406,Z3069,Z3069⟩⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨(R Z1734 u36 36),Z5491,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2489,Z6779,Z2489,Z2489⟩,⟨Z3443,Z7598,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z910 90),(R Z4822 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u46 Z1939 46),(R Z5634 u96 96),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2697,(R Z6907 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z315 7),Z4047,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z4965 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5778,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2884,Z7200,Z2884,Z2884⟩⟩,⟨⟨Z496,(R Z4430 u96 96),Z496,Z496⟩,⟨(R u90 Z1424 90),(R Z5046 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2347 u125 125),Z5864,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3256,(R Z7445 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨Z1756,(R (R Z5514 u93 93) u96 96),Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6803,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3515,(R Z7647 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z973 20),Z4853,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,Z6965,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),(R Z4092 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z4983 u78 78) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2215,Z5794,Z2215,Z2215⟩,⟨(R u57 Z2941 57),(R Z7254 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z538,(R Z4467 u96 96),Z538,Z538⟩,⟨Z1564,(R Z5426 u93 93),Z1564,Z1564⟩,⟨Z2411,Z6732,Z2411,Z2411⟩,⟨Z3337,Z7513,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),Z4698,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5551 u93 93),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6822,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3594,Z7713,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3863,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1049,Z4876,Z1049,Z1049⟩,⟨Z2030,Z5732,Z2030,Z2030⟩,⟨Z2836,(R Z7043 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z364 71),Z4340,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5011 u78 78),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2241,Z5818,Z2241,Z2241⟩,⟨(R u57 Z3029 57),Z7323,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 Z576 108),Z4571,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5458,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2443,Z6758,Z2443,Z2443⟩,⟨Z3385,Z7577,Z3385,Z3385⟩⟩,⟨⟨Z774,Z4726,Z774,Z774⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5575 u93 93),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2644,Z6849,Z2644,Z2644⟩,⟨Z3644,(R Z7754 u28 28),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7766 u28 28),(R u1 Z5 1)⟩,⟨Z782,(R Z4736 u78 78),Z782,Z782⟩,⟨Z1874,(R Z5584 u93 93),Z1874,Z1874⟩,⟨Z2649,Z6863,Z2649,Z2649⟩⟩,⟨⟨(R Z188 u84 84),Z3880,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4883,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u100 Z2057 100),Z5737,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2848,(R Z7058 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z369 71),Z4351,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R Z5017 u78 78),Z1341,Z1341⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5825,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u57 Z3034 57),(R Z7343 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z581 108),Z4590,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2450,Z6764,Z2450,Z2450⟩,⟨Z3413,Z7585,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4803,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1922,(R Z5615 u96 96),Z1922,Z1922⟩,⟨(R u20 Z2670 20),(R Z6891 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z269,Z4021,Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R Z4953 u78 78) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2080,Z5767,Z2080,Z2080⟩,⟨Z2865,(R Z7132 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z436,(R Z4404 u93 93),Z436,Z436⟩,⟨Z1384,(R Z5035 u78 78),Z1384,Z1384⟩,⟨(R u46 Z2304 46),Z5848,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7418,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4644,Z623,Z623⟩,⟨(R u100 Z1741 100),Z5500,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z6784,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3469,Z7622,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z926 20),(R Z4830 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1963,(R Z5639 u96 96),Z1963,Z1963⟩,⟨(R u100 Z2706 100),Z6923,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4065 u78 78) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z4971 u78 78) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2154 46),Z5783,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7224,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z509,(R Z4443 u96 96),Z509,Z509⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5051 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5871,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7451 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨Z1782,(R Z5534 u93 93),Z1782,Z1782⟩,⟨Z2560,(R Z6808 u28 28),Z2560,Z2560⟩,⟨Z3527,(R Z7688 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨(R u20 Z982 20),Z4858,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1997 7),Z5714,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6980,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4115 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),(R (R Z4988 u78 78) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2222 108),Z5804,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z2956 121),Z7292,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z545,Z4528,Z545,Z545⟩,⟨Z1597,(R Z5435 u96 96),Z1597,Z1597⟩,⟨Z2427,Z6745,Z2427,Z2427⟩,⟨Z3353,(R Z7522 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1851 100),(R Z5563 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2619,Z6832,Z2619,Z2619⟩,⟨Z3613,Z7732,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,Z7847,(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R Z4741 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1897,(R Z5600 u96 96),Z1897,Z1897⟩,⟨Z2656,Z6871,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u22 Z1082 22),Z4887,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u100 Z2062 100),Z5746,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2852,Z7069,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),Z4360,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5021 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2278 108),Z5831,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u121 Z3048 121),Z7367,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z587 108),Z4602,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1698 65),Z5480,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R Z6769 u28 28),Z2454,Z2454⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4811,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u46 Z1926 46),(R Z5623 u96 96),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2677,Z6895,Z2677,Z2677⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4030,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1146 7),(R Z4958 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5771,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2872,Z7175,Z2872,Z2872⟩⟩,⟨⟨(R u90 Z469 90),(R Z4414 u93 93),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1388,(R Z5039 u78 78),Z1388,Z1388⟩,⟨Z2334,Z5854,Z2334,Z2334⟩,⟨Z3211,(R Z7434 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z647 u78 78),Z4652,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1749 100),Z5506,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2521 57),Z6791,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3475,Z7634,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3809,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R Z4834 u96 96),Z961,Z961⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5645 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2735,Z6934,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4070 u78 78) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1187 20),(R (R Z4975 u78 78) u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2171,Z5787,Z2171,Z2171⟩,⟨Z2923,Z7239,Z2923,Z2923⟩⟩,⟨⟨Z517,(R Z4451 u96 96),Z517,Z517⟩,⟨Z1553,(R Z5055 u78 78),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6715,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3319,Z7496,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4687,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R Z5543 u93 93),Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),Z6813,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3534,(R Z7692 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z4868,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2013 71),Z5725,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2827,(R Z6992 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z341 7),(R Z4315 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5004 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z5809,Z2226,Z2226⟩,⟨(R u121 Z2963 121),Z7296,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,Z4548,Z551,Z551⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5439 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2431,Z6751,Z2431,Z2431⟩,⟨Z3373,Z7564,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z4712,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5567 u93 93),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,⟨Z3617,(R Z7736 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4745 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1902,(R Z5607 u96 96),Z1902,Z1902⟩,⟨Z2661,Z6883,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3974 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u22 Z1099 22) u54 54),Z4892,(R (R u22 Z1099 22) u54 54),(R (R u22 Z1099 22) u54 54)⟩,⟨(R u100 Z2069 100),Z5752,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2856,Z7073,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z418 65),Z4367,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,(R Z5027 u78 78),Z1370,Z1370⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5837,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u121 Z3058 121),(R Z7401 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 Z591 108),Z4614,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1704 65),Z5487,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u46 Z2469 46),Z6774,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3430,(R Z7594 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 (R u20 Z876 20) 22),(R Z4819 u93 93),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨(R u46 Z1933 46),(R Z5631 u96 96),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2693,Z6900,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z305 7),Z4042,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z4962 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5775,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2876,Z7191,Z2876,Z2876⟩⟩,⟨⟨(R u90 Z486 90),(R Z4420 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1392,(R Z5043 u78 78),Z1392,Z1392⟩,⟨(R (R Z2344 u110 110) u125 125),Z5860,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7441,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z653,Z4662,Z653,Z653⟩,⟨(R u100 Z1753 100),(R (R Z5511 u93 93) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2541 121),Z6799,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z7641,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),Z4849,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5650 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6950,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4082 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1200 20),(R (R Z4980 u78 78) u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2200,Z5791,Z2200,Z2200⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7250 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z525,(R Z4460 u96 96),Z525,Z525⟩,⟨Z1558,(R Z5423 u93 93),Z1558,Z1558⟩,⟨Z2402,Z6725,Z2402,Z2402⟩,⟨Z3328,Z7503,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),Z4694,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R Z5548 u93 93),Z1805,Z1805⟩,⟨Z2596,Z6818,Z2596,Z2596⟩,⟨Z3579,Z7703,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1032 22),Z4872,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u71 Z2021 71),Z5729,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2832,Z7037,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),Z4328,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5008 u78 78),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2233,Z5815,Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z7304,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z573,Z4564,Z573,Z573⟩,⟨Z1614,Z5454,Z1614,Z1614⟩,⟨Z2439,Z6755,Z2439,Z2439⟩,⟨Z3380,Z7571,Z3380,Z3380⟩⟩,⟨⟨Z770,Z4722,Z770,Z770⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5571 u93 93),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2640,(R Z6845 u28 28),Z2640,Z2640⟩,⟨Z3633,(R Z7749 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4750 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,(R Z5611 u96 96),Z1914,Z1914⟩,⟨Z2665,Z6887,Z2665,Z2665⟩⟩,⟨⟨Z262,(R Z3994 u93 93),Z262,Z262⟩,⟨Z1129,Z4899,Z1129,Z1129⟩,⟨(R u100 Z2073 100),Z5763,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2860,Z7098,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z427 65),(R Z4396 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R Z5031 u78 78),Z1376,Z1376⟩,⟨(R u108 Z2287 108),Z5841,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3071,Z7408,Z3071,Z3071⟩⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨(R Z1735 u36 36),Z5493,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u108 Z2498 108),Z6780,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3445,Z7599,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4823 u93 93),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u46 Z1942 46),(R Z5635 u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u100 Z2698 100),Z6918,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4061 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5779,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2885,Z7202,Z2885,Z2885⟩⟩,⟨⟨Z499,(R Z4431 u96 96),Z499,Z499⟩,⟨Z1430,(R Z5047 u78 78),Z1430,Z1430⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5866,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3257,(R Z7446 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z663,Z4668,Z663,Z663⟩,⟨Z1758,(R (R Z5515 u93 93) u96 96),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6804,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,(R Z7650 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z974 20),Z4854,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z6971,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z333 71),(R Z4096 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4984 u78 78) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u108 Z2216 108),Z5795,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z2945 57),(R Z7255 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z540,Z4514,Z540,Z540⟩,⟨Z1566,(R Z5428 u93 93),Z1566,Z1566⟩,⟨Z2413,Z6733,Z2413,Z2413⟩,⟨Z3339,Z7514,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),Z4699,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1847 100),(R Z5556 u93 93),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2610 u122 122),Z6823,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3596,Z7716,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3864,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1062,Z4877,Z1062,Z1062⟩,⟨(R Z2052 u36 36),Z5733,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2837,Z7051,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),Z4342,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5013 u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2269 108),Z5819,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3030 57),Z7325,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z577,Z4578,Z577,Z577⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2444,Z6759,Z2444,Z2444⟩,⟨Z3386,(R Z7578 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z775,Z4727,Z775,Z775⟩,⟨(R u100 Z1863 100),(R Z5576 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2645,Z6850,Z2645,Z2645⟩,⟨Z3645,(R Z7757 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R Z7768 u28 28),(R u1 Z7 1)⟩,⟨Z783,(R (R Z4737 u78 78) u93 93),Z783,Z783⟩,⟨Z1879,(R Z5585 u93 93),Z1879,Z1879⟩,⟨Z2651,Z6864,Z2651,Z2651⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R Z1075 u93 93),Z4884,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2058,Z5741,Z2058,Z2058⟩,⟨Z2849,Z7059,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z370 71),Z4352,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1352,(R Z5018 u78 78),Z1352,Z1352⟩,⟨(R u108 Z2275 108),Z5826,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3045 121),(R Z7353 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u108 Z582 108),Z4592,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1692 65),Z5470,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,Z6766,Z2451,Z2451⟩,⟨Z3415,Z7586,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4806,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,(R Z5616 u96 96),Z1923,Z1923⟩,⟨Z2671,Z6892,Z2671,Z2671⟩⟩,⟨⟨Z286,Z4022,Z286,Z286⟩,⟨(R u7 Z1141 7),(R Z4955 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨Z2866,(R Z7135 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z440,(R Z4408 u93 93),Z440,Z440⟩,⟨Z1385,(R Z5036 u78 78),Z1385,Z1385⟩,⟨Z2310,Z5850,Z2310,Z2310⟩,⟨(R u108 Z3107 108),Z7420,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z625,Z4648,Z625,Z625⟩,⟨Z1743,Z5501,Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z6785,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3470,Z7625,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z4831 u96 96),Z943,Z943⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5640 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u100 Z2709 100),Z6925,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4067 u78 78) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z4972 u78 78) u93 93),Z1182,Z1182⟩,⟨(R (R Z2160 u44 44) u58 58),Z5784,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7225,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z512,(R Z4447 u96 96),Z512,Z512⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5052 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5872,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R Z3263 u125 125),Z7486,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),Z4680,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u36 36),(R Z5535 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2576,Z6809,Z2576,Z2576⟩,⟨Z3528,(R Z7689 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z983 20),Z4860,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2007 71),Z5715,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2771 u125 125),(R Z6982 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4116 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4989 u78 78) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2223 108),Z5805,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z2957 121),Z7293,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,Z4535,Z546,Z546⟩,⟨Z1598,(R Z5436 u96 96),Z1598,Z1598⟩,⟨Z2428,Z6746,Z2428,Z2428⟩,⟨Z3355,(R Z7526 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),Z4706,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5564 u93 93),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2620,Z6836,Z2620,Z2620⟩,⟨Z3614,(R Z7733 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4742 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1898,(R Z5601 u96 96),Z1898,Z1898⟩,⟨Z2657,Z6876,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u22 Z1088 22),Z4888,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2064,Z5748,Z2064,Z2064⟩,⟨Z2853,Z7070,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z392 1),Z4362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5022 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5833,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u121 Z3055 121),Z7398,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u108 Z588 108),Z4603,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1700 65),Z5481,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2456 46),Z6770,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3425,(R Z7590 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4812,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z5625 u96 96),Z1928,Z1928⟩,⟨(R u20 Z2679 20),Z6896,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4032,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1148 7),(R Z4959 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2873,Z7179,Z2873,Z2873⟩⟩,⟨⟨(R u90 Z476 90),(R Z4415 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1389,(R Z5040 u78 78),Z1389,Z1389⟩,⟨Z2336,Z5855,Z2336,Z2336⟩,⟨Z3231,Z7435,Z3231,Z3231⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4654,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u100 Z1750 100),Z5507,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2522 57),Z6793,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3500,Z7635,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z4835 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5646 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6936 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4071 u78 78) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u22 (R u20 Z1193 20) 22),(R (R Z4976 u78 78) u93 93),(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨(R u108 Z2177 108),Z5788,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7241,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z518,(R Z4452 u96 96),Z518,Z518⟩,⟨Z1554,(R Z5056 u78 78),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6716,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3320,Z7498,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z716 7),Z4688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1794 100),(R Z5544 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6815,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3572,(R Z7695 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z4869,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2016 71),Z5726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2829,(R Z6996 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z342 7),(R Z4316 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5005 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z5810,Z2228,Z2228⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7297 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z557,Z4552,Z557,Z557⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5440 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2433,Z6752,Z2433,Z2433⟩,⟨Z3375,Z7566,Z3375,Z3375⟩⟩,⟨⟨Z758,Z4714,Z758,Z758⟩,⟨(R u100 Z1856 100),(R Z5568 u93 93),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2634,(R Z6841 u28 28),Z2634,Z2634⟩,⟨Z3619,(R Z7738 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z4746 u78 78),Z811,Z811⟩,⟨Z1903,(R Z5608 u96 96),Z1903,Z1903⟩,⟨Z2662,Z6884,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3976 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),Z4893,(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨Z2070,Z5758,Z2070,Z2070⟩,⟨Z2857,Z7075,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4372 u93 93) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5028 u78 78),Z1372,Z1372⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5838,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u121 Z3059 121),Z7403,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z592 108),Z4616,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨(R u108 Z2485 108),Z6776,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3437,(R Z7595 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z4820 u93 93),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u46 Z1935 46),(R Z5632 u96 96),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2694,Z6901,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),Z4044,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z4963 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z5776,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2877,(R Z7192 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R Z488 u78 78),(R Z4428 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1393,(R Z5044 u78 78),Z1393,Z1393⟩,⟨(R (R Z2345 u110 110) u125 125),Z5861,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3254,Z7442,Z3254,Z3254⟩⟩,⟨⟨Z654,Z4664,Z654,Z654⟩,⟨(R u100 Z1754 100),(R (R Z5512 u93 93) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2542 121),Z6800,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3510,Z7642,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z4850,Z969,Z969⟩,⟨(R u7 Z1986 7),(R Z5651 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,Z6957,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),(R Z4084 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z4981 u78 78) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2207,Z5792,Z2207,Z2207⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7251 u28 28),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z529,(R Z4463 u96 96),Z529,Z529⟩,⟨Z1559,(R Z5424 u93 93),Z1559,Z1559⟩,⟨Z2404,Z6728,Z2404,Z2404⟩,⟨Z3333,Z7510,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),Z4695,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1817,(R Z5549 u93 93),Z1817,Z1817⟩,⟨Z2602,(R Z6819 u28 28),Z2602,Z2602⟩,⟨Z3589,Z7704,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1038,Z4874,Z1038,Z1038⟩,⟨(R u71 Z2022 71),Z5730,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2833,Z7040,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z362 71),Z4330,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5009 u78 78),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2234,Z5816,Z2234,Z2234⟩,⟨(R u57 Z3021 57),Z7320,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z574,Z4568,Z574,Z574⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5456,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2440,Z6756,Z2440,Z2440⟩,⟨Z3382,Z7572,Z3382,Z3382⟩⟩,⟨⟨Z771,Z4723,Z771,Z771⟩,⟨(R u100 Z1860 100),(R Z5572 u93 93),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2642,(R Z6846 u28 28),Z2642,Z2642⟩,⟨Z3635,(R Z7752 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4799 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z5612 u96 96),Z1919,Z1919⟩,⟨Z2666,Z6888,Z2666,Z2666⟩⟩,⟨⟨(R u22 Z263 22),(R Z3998 u96 96),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u7 Z1132 7),Z4901,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2074 100),Z5764,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2862,Z7107,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z428 65),(R Z4399 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R Z5032 u78 78),Z1378,Z1378⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5842,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7409,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4631,Z609,Z609⟩,⟨(R Z1738 u36 36),Z5494,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6781,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3446,Z7602,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z4824 u93 93),Z917,Z917⟩,⟨Z1951,(R Z5636 u96 96),Z1951,Z1951⟩,⟨(R u100 Z2700 100),Z6919,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4062 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z4968 u78 78) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2888,Z7216,Z2888,Z2888⟩⟩,⟨⟨Z500,(R Z4434 u96 96),Z500,Z500⟩,⟨(R u90 Z1436 90),(R Z5048 u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5867,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7447 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z665 46),Z4670,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1763,(R (R Z5519 u93 93) u96 96),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6805,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3519,Z7654,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),Z4855,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1993 7),Z5711,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6972 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4100 u78 78),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z4985 u78 78) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2217 108),Z5796,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z2946 57),Z7262,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z541,Z4516,Z541,Z541⟩,⟨Z1574,(R Z5429 u93 93),Z1574,Z1574⟩,⟨Z2420,Z6737,Z2420,Z2420⟩,⟨Z3341,Z7515,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),Z4700,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1848 100),(R Z5557 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6826,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3606,Z7717,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4880,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2053 u36 36),Z5734,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2838,Z7054,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),Z4343,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1328 90),(R Z5014 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5820,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u57 Z3031 57),Z7326,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z578,Z4580,Z578,Z578⟩,⟨Z1659,Z5463,Z1659,Z1659⟩,⟨Z2446,Z6761,Z2446,Z2446⟩,⟨Z3388,Z7579,Z3388,Z3388⟩⟩,⟨⟨Z777,Z4730,Z777,Z777⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5579 u93 93),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2646,Z6853,Z2646,Z2646⟩,⟨Z3647,(R Z7760 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36312 ok36312)
