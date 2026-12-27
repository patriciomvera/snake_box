import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s37596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 10625756950164884652048) (lf 1035947767908483083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819325111) (lf 1035945568885194816) (lf 12819325111) (lf 12819325111)) (node (lf 105784551419033653416149022) (lf 666609716033650700) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9731907717) (lf 3408215) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 9150548916650155622428) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 9150566961834990714964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 855766399552307222) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5436088337) (lf 85771235622940) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 954862082686713908) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 1103503965503078436) (lf 130305886822541) (lf 130305886822541)) (node (lf 1933488) (lf 891803991053746214) (lf 1933488) (lf 1933488))) (node (node (lf 1319063) (lf 109955995140107) (lf 1319063) (lf 1319063)) (node (lf 93696104730989123407855638) (lf 8265105215404137693238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 7305631303900850290696) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3187075))) (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1117019159478976576) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 7305649320498383061004) (lf 15101321437) (lf 15101321437))) (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8264961094718503436332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 9150639020528540401750) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 7305676349792728727578) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 1035922479140667403) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 8412634130898297126964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 1103490772705525816) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 855777394668585002) (lf 1859763) (lf 1859763))) (node (node (lf 102814874558611) (lf 123154631229504) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558581) (lf 981886979388473402) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711868629) (lf 8191102041038283653128) (lf 16711868629) (lf 16711868629)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 8264952078723155656732) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 8043744296414825070664) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 891789697402585100) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046280383705464964) (lf 3506539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8043681230626878980140) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 1103475376321282056) (lf 13490495625) (lf 13490495625)) (node (lf 15906726061) (lf 891800692518862880) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 963869285632622644) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 5682227753418909384712) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7305766438277950718008) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279038238836817932) (lf 918844284475113544) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 9150566947541339553850) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 2040009) (lf 8781442887394336833544) (lf 2040009) (lf 2040009)) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 1008892084880932892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 9150620998433449492552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 828743702276407316) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 9150620983040286703660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129207314800843) (lf 134700107366420) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 6789167522324991524902) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832446984211) (lf 1116992772206690358) (lf 47832446984211) (lf 47832446984211)) (node (lf 99517816152213) (lf 1035927976698970166) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 666607518621007880) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941693) (lf 909834882237677636) (lf 1941693) (lf 1941693))) (node (node (lf 8117414155484147122316) (lf 1117004866834595916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 981896874993221696) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867162) (lf 8781541966586139164680) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522845)))) (node (node (node (node (lf 548869) (lf 3440941) (lf 548869) (lf 548869)) (node (lf 10625756967207516209168) (lf 1035951068658057312) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356228145) (lf 1026940568519524416) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025195735) (lf 6272586616372495335436) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 13490069641) (lf 3391835) (lf 13490069641) (lf 13490069641)) (node (lf 101166882275492) (lf 8486529180390187106332) (lf 101166882275492) (lf 101166882275492)) (node (lf 113812943986883) (lf 9150593983432754987092) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720617126) (lf 82470352060438) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879456909) (lf 1053928083772227612) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 1026919677798383668) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097464460) (lf 1103486373450989606) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811091) (lf 8781559997477323096102) (lf 811091) (lf 811091))) (node (node (lf 1220745) (lf 112159514787904) (lf 1220745) (lf 1220745)) (node (lf 105015642841239) (lf 8486511180285328752694) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038103) (lf 6272631650169745866760) (lf 14967038103) (lf 14967038103)) (lf 3293443))) (node (node (node (lf 1597575) (lf 3309881) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 1117021358502264843) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 8265060189303468556360) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 7453232280287582666764) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 3539301) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 900814488306450476) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729796874311) (lf 9150639022727563657306) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 882790194729222170) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 14161207443) (lf 14161207443)) (node (lf 1450159) (lf 8412670159695316156468) (lf 1450159) (lf 1450159)) (node (lf 16040714443) (lf 134702925938750) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 7453376411968333201450) (lf 2007269) (lf 2007269))) (node (node (lf 837755303000948874) (lf 126452897726528) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1405158271937331252) (lf 7527172404258653405242) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1843415) (lf 6789167505832317108232) (lf 1843415) (lf 1843415)) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 819740898383806492) (lf 15369281669) (lf 15369281669)) (node (lf 55530505150469) (lf 8265123239698251857992) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731139018789) (lf 6272586620770541846548) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 3285391) (lf 385041) (lf 385041)) (node (lf 1351104630041640972) (lf 9150503889449974857772) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979639883) (lf 1103490769484300296) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 7231871364596804927524) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537312389) (lf 1026919680415924276) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 8634112153373526245428) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 6789032397843495747592) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 891813886658396216) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638235) (lf 1026930675263766600) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559979) (lf 9150639005135377612858) (lf 105016045559979) (lf 105016045559979)) (node (lf 50033349713947) (lf 828737105206640648) (lf 50033349713947) (lf 50033349713947)) (lf 3326231))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 1116978477548437532) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 9150539935839179931724) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 891794097059708948) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 3539321) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 7527091336166825705524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634058124478226456714) (lf 1103489670912180246) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911023) (lf 7010591501604692099110) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044239291965446) (lf 102263910039610) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002839869819446395028) (lf 7822320307239519846454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 7305586267904576503816) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577847487) (lf 1071964470836527172) (lf 16577847487) (lf 16577847487))) (node (node (lf 4228128799) (lf 1053958870097805396) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 1053954470104891456) (lf 12685058205) (lf 12685058205)) (node (lf 15101305051) (lf 5534689831825006821388) (lf 15101305051) (lf 15101305051)) (lf 3277089)))) (node (node (node (node (lf 548875) (lf 3211569) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 1117015862219309152) (lf 15100813457) (lf 15100813457)) (node (lf 4362592305) (lf 1026943867054456896) (lf 4362592305) (lf 4362592305)) (node (lf 14967070935) (lf 7453178237092054122508) (lf 14967070935) (lf 14967070935))) (node (node (lf 106507) (lf 3539291) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 9150620974244193681436) (lf 101166882259080) (lf 101166882259080)) (node (lf 127007486173379) (lf 9150621005030519259220) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755017) (lf 7305631313796454940698) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 792721505079361672) (lf 819749699509993516) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819226791) (lf 7527172400960118521908) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 134701315325990) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 7010555475006696325162) (lf 2023669) (lf 2023669))) (node (node (lf 1515657) (lf 116557561364544) (lf 1515657) (lf 1515657)) (node (lf 135801968320663) (lf 8634103147273783115830) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 6272640657369000624136) (lf 122609976631447) (lf 122609976631447)) (lf 3514795))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 7453250294686092181516) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 3178857) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 981879282807078956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 9150639026026098540640) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690250) (lf 84669375315994) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1220629) (lf 98965106720820) (lf 1220629) (lf 1220629)) (node (lf 1450129) (lf 8265105214304626065460) (lf 1450129) (lf 1450129)) (node (lf 1071978770998051014) (lf 134703328591940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 909820590197129258) (lf 8121147495) (lf 8121147495))) (node (node (lf 981886983751221386) (lf 128649974513675) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622839) (lf 8265042167208377647162) (lf 16711622839) (lf 16711622839)) (node (lf 15101239497) (lf 765686708812726280) (lf 15101239497) (lf 15101239497)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 8633895967397272535068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571876035) (lf 9150566955237920948296) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603336999258325028) (lf 7453178241490100633620) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385031) (lf 3359091) (lf 385031) (lf 385031)) (node (lf 103915460059301) (lf 8634031084182186917932) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385788735498) (lf 1103512759717183496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1648378493627318350) (lf 7453250307880231714852) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 14295408773) (lf 1116991671687872523) (lf 14295408773) (lf 14295408773)) (node (lf 31339638579221) (lf 9150422830154240180278) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 630578719991365640) (lf 14295916691) (lf 14295916691)) (node (lf 8121147449) (lf 101162049732664) (lf 8121147449) (lf 8121147449))) (node (node (lf 88521223348365) (lf 1117002667811340360) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 981894675969933376) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287405265141786) (lf 855758701360300040) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 8633995046589074866204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 9150593979034708475980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214755541699262988326) (lf 7231862349700968775702) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8264961099116549947444) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 134700912476192) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 828753596270444582) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 1026922978950807610) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930791) (lf 9150485880549023481910) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832804037) (lf 6125012661583527231496) (lf 14832804037) (lf 14832804037)) (node (lf 16510730430) (lf 111057654382666) (lf 16510730430) (lf 16510730430))) (node (node (lf 6375596059) (lf 1008923973335646294) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 1008922871206674496) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 6124985642184786214924) (lf 15101305045) (lf 15101305045)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1117018059967332363) (lf 2885984291) (lf 2885984291)) (node (lf 4362543137) (lf 1035953265466703936) (lf 4362543137) (lf 4362543137)) (node (lf 1843297) (lf 7305631306099873546252) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 8633886968994110799916) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486430125394151096454) (lf 8486511197877514797142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843598311496) (lf 6789149501329412243482) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1812127763) (lf 94567328645164) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 8486403092794760036404) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 134701583761450) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7305739408983605051434) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 119852807749643) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 900822184887844922) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 7231871349203642138632) (lf 135804116066455) (lf 135804116066455)) (lf 3227913))) (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 8633850931400998748188) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 8412670170690432434248) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 828739302619283468) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 3359083) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 1053936877918748716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12101532526851584983048) (lf 1103458883646619656) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1071985919098699946) (lf 828750299346173984) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801122309) (lf 900818890849321012) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 9150548929844295155764) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 16442523728) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 7305793455477668479024) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 136347495432203) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 9150485882748046737466) (lf 1531963) (lf 1531963)) (node (lf 2040021) (lf 7010555456314998652936) (lf 2040021) (lf 2040021)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 918820090991345692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 8486529204579442917448) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260004) (lf 7305631310497920057364) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81605370723245044590002182) (lf 3506547) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 8634085127377715462188) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 1103490769752735756) (lf 120410282221763) (lf 120410282221763)) (node (lf 1648378493358686254) (lf 855774096133701668) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 117110136348821) (lf 100064886784054) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363446580124630417428) (lf 963870381587300406) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569923) (lf 5903624711100845686792) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 104460584615998) (lf 2007277) (lf 2007277))) (node (node (lf 6936696433977169445004) (lf 1008918475777507404) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221082) (lf 1053952271081603136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 7453376393276635529224) (lf 122610245066955) (lf 122610245066955)) (lf 3391773))) (node (node (node (lf 9740205138888510980100) (lf 3473749) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 8634031075386093895708) (lf 12416589991) (lf 12416589991)) (node (lf 1630279) (lf 9150621000632472748108) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 747680008495218710) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731785) (lf 810733703893778460) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 837768491032854580) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920104516) (lf 1103486373316771876) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1949932) (lf 7305766428382346068006) (lf 1949932) (lf 1949932))) (node (node (lf 10134659209) (lf 1116994971229945914) (lf 10134659209) (lf 10134659209)) (node (lf 34638307680279) (lf 8265096208204882935862) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641372183) (lf 7453178234893030866952) (lf 52232641372183) (lf 52232641372183)) (lf 991329)) (node (node (lf 1318945) (lf 1035945571368353878) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 1117009263874179136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 7010429357724455305228) (lf 14832803997) (lf 14832803997)) (lf 3309863))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 90117) (lf 90117)) (node (lf 10625756967207516225564) (lf 1117012563415990362) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 1053959967663112256) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393756454942) (lf 8191020978444014092300) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1122437) (lf 3424599) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 9150566931048665137180) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 8412724220483030745172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 891795194960723990) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436219409) (lf 954848891969896476) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 963869282075672628) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464516) (lf 134701181108260) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974947) (lf 891803992664358950) (lf 974947) (lf 974947))) (node (node (lf 1237129) (lf 109960491499584) (lf 1237129) (lf 1237129)) (node (lf 105015777091751) (lf 9150548930943806783542) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 720650712538939400) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3195139))) (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1117021358502264896) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 7453223273088327909388) (lf 15101321377) (lf 15101321377))) (node (node (lf 42333143932933) (lf 3424613) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884532267569981440010) (lf 8412535047308448284716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453701) (lf 9150593986731289870426) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 765696604417376282) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 1035922481624170540) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430800) (lf 8633995059783214399540) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449862223) (lf 134702523088952) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7305793452179133595690) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 125353386082368) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 1008908577555349562) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761493) (lf 747672311913824264) (lf 1761493) (lf 1761493)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 8412526031313100505116) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 8265105225299742343240) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 891789699013197836) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980976582794) (lf 3539307) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 8412616112101741101100) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 1103478674856214536) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941733) (lf 891800694129475616) (lf 1941733) (lf 1941733))) (node (node (lf 99516339626131) (lf 981883684142137396) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550856883) (lf 8486529193584326639668) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 5903588682303826657288) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 855785091249979448) (lf 2023655) (lf 2023655))) (node (node (lf 1279039888305586188) (lf 954873081225707592) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814563866) (lf 9150593969139103825978) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1117015867253227720) (lf 7305739390291907379208) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3227927))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 1026906483658850332) (lf 12282290339) (lf 12282290339)) (node (lf 125907571875973) (lf 9150639012831959007304) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273482311) (lf 7453367392674450538516) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1433739) (lf 3449251) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 9150638997438796218412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314768067) (lf 1103472078725873686) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943791) (lf 7010528451209908797478) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256632915856606773254) (lf 1116992772475125814) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996881045) (lf 1053942375476887606) (lf 103915996881045) (lf 103915996881045)) (node (lf 186922681647172) (lf 6124994647185017716744) (lf 186922681647172) (lf 186922681647172)) (node (lf 1810621) (lf 909834883848290372) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615890572) (lf 1117004865827602443) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107373) (lf 1008918473160097856) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 909801896888844296) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178785)))) (node (node (node (node (lf 548871) (lf 3457325) (lf 548871) (lf 548871)) (node (lf 10805813393) (lf 1035951066443415563) (lf 10805813393) (lf 10805813393)) (node (lf 35738356228129) (lf 1035947767908483136) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101321435) (lf 7010456379322219577356) (lf 15101321435) (lf 15101321435))) (node (node (lf 13490069641) (lf 3440987) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 8634103132980131954716) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007083520195) (lf 8486529211176512684116) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 6272613645666841002010) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 1116978478555529244) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 1035926877187342388) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 1103489671985922086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 999890383050244134) (lf 811059) (lf 811059))) (node (node (lf 1515669) (lf 116553870213127) (lf 1515669) (lf 1515669)) (node (lf 100617327796375) (lf 8634085132875273601078) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650887) (lf 7305649318299359805448) (lf 16577650887) (lf 16577650887)) (lf 3318163))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1117021359777448042) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 8412634141893413404744) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 6494019602851450667020) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 918828887084367916) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453641) (lf 8634103170363527299168) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 7453376403172240179226) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 8486457135990288580660) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 1103490773510832196) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 891806190077001770) (lf 2007253) (lf 2007253))) (node (node (lf 981870491076804746) (lf 126450682822667) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416639157) (lf 7822320309438543102010) (lf 12416639157) (lf 12416639157)) (node (lf 16711868617) (lf 7010528434717234380808) (lf 16711868617) (lf 16711868617)) (lf 3326221))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 7527091322972686172188) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 8412697192288196706376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339076) (lf 7010456383720266088468) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647185) (lf 3309935) (lf 647185) (lf 647185)) (node (lf 1351106279510409228) (lf 8265096202707324796972) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 1103492968507588616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 7010528450110397169700) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147990677) (lf 1053941277911760948) (lf 12147990677) (lf 12147990677)) (node (lf 12550824083) (lf 9150620987438333214772) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 7010393326728413020168) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 891813888269008952) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 1026930675532202056) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559963) (lf 918844280247222336) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224275530) (lf 8781478916191355863048) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162395))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 7527172387765978988572) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 9150548943038434689100) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 909808493958610964) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 7822239241346715402292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058123378647646346) (lf 134700241584150) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1958095) (lf 7231952430489609371686) (lf 1958095) (lf 1958095))) (node (node (lf 84023517546408279781031942) (lf 900822189384204346) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 8043681236124437119030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681532436) (lf 675614716265152520) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577716415) (lf 909835983359918150) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375612447) (lf 1117009264881107028) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 1117004865827602496) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 5682263784414951669772) (lf 14832853205) (lf 14832853205)) (lf 3293473)))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 123156108116112) (lf 1035953265466703883) (lf 123156108116112) (lf 123156108116112)) (node (lf 4362592289) (lf 1035951066443415616) (lf 4362592289) (lf 4362592289)) (node (lf 14967070927) (lf 693631313797922828) (lf 14967070927) (lf 14967070927))) (node (node (lf 221195) (lf 3211615) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 9150638988642703196188) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 9150639019429028773972) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 7453205266386399789082) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 837764098019508268) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 7822320306140008218676) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 1103512761730449446) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 7305703380186586021930) (lf 2007267) (lf 2007267))) (node (node (lf 828750302433935496) (lf 117656804573248) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 9150611981338590085174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 6494001586253917896712) (lf 118211661586583) (lf 118211661586583)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 7822194192156302082076) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 7896161336625625464904) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7010555458514021908492) (lf 15772459235) (lf 15772459235))) (node (node (lf 112710479126669) (lf 3228009) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1008900880973955116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9150621013826612281444) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071986469458690218) (lf 6789149504627947126816) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 29139004465157) (lf 98960341893131) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 8412679166894570913844) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 134703462613062) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 93465468338218) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 128652189450304) (lf 1286173) (lf 1286173)) (node (lf 1515701) (lf 8412616119798322495546) (lf 1515701) (lf 1515701)) (node (lf 16711950549) (lf 8191120055436793167880) (lf 16711950549) (lf 16711950549)) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 9150404801462079504412) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 8412724213885960978504) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727093284) (lf 693635711844433940) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455107) (lf 1103463281961631756) (lf 113813212455107) (lf 113813212455107)) (node (lf 1648378493627318318) (lf 7010555471708161441828) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14295670933) (lf 1116991672963498036) (lf 14295670933) (lf 14295670933)) (node (lf 31339638464533) (lf 900819985864589366) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 630578721601978376) (lf 14698602707) (lf 14698602707)) (node (lf 8121032761) (lf 999900279326097464) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914654638221) (lf 1117002666804314123) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911211163) (lf 1008916274136809536) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 7305793433487435923464) (lf 122610379350171) (lf 122610379350171)) (lf 3293467))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 9150503880653881835548) (lf 11879637157) (lf 11879637157)) (node (lf 8412670170696942895236) (lf 8486529206778466173004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 6272640665065582018582) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 117656804573195) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 8412535051706494795828) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 134700912672800) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 8191183122324250886182) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145171) (lf 1035930175722176523) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930775) (lf 8412634131997808754742) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295802005) (lf 6272586614173472079880) (lf 14295802005) (lf 14295802005)) (node (lf 16510599358) (lf 1071967769371410506) (lf 16510599358) (lf 16510599358))) (node (node (lf 4228112407) (lf 1008923973604081750) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 1026937269984591936) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 4362477601) (lf 1053967664244621376) (lf 4362477601) (lf 4362477601)) (node (lf 6510338129) (lf 7453205258689818394636) (lf 6510338129) (lf 6510338129))) (node (node (lf 1269899) (lf 3342687) (lf 1269899) (lf 1269899)) (node (lf 58827831894059) (lf 9150395803058917769260) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486466154191170060422) (lf 9150593984532266614870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598295112) (lf 7305658335394219212826) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 5570224147) (lf 954857688331354156) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 8633977045384704884788) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 1103489672657010736) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 828755796904312874) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 119856096297024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 918836583665762362) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3309887) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 9150359765465805717532) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 8486457146985404858440) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 828739304229896204) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 3391851) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 1116987273641459756) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1103469878763061256) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 7453340377673756033056) (lf 1941739) (lf 1941739))) (node (node (lf 10182981046450943836164) (lf 918833289358835764) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 9150566944242804670516) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 134705073422430) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 882802289357127728) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 136348770959424) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 9150503897146556252218) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950537) (lf 7231916385199915925512) (lf 16711950537) (lf 16711950537)) (lf 3195157))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 954848888547180572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 8634103157169387765832) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 7453205263087864905748) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187979) (lf 3539315) (lf 1187979) (lf 1187979)) (node (lf 103915728511117) (lf 9150593961442522431532) (lf 103915728511117) (lf 103915728511117)) (node (lf 129206375243971) (lf 134699570298892) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 891802891542118436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283269) (lf 954863185621057590) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 981884780365217846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 6124985639985762959368) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 7453376426261984362564) (lf 2007261) (lf 2007261))) (node (node (lf 8117288054694580748428) (lf 1026932874287022156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844155546) (lf 1117002666804314176) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 891787498379329544) (lf 122610245066907) (lf 122610245066907)) (lf 3440925))) (node (node (node (lf 9740205138888510980100) (lf 3490133) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 9150539909450900865052) (lf 11879637129) (lf 11879637129)) (node (lf 47833655337027) (lf 9150639015030982262860) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941351) (lf 7010528442413815775254) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 810733704162213916) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 9150422829054728552500) (lf 7449468971) (lf 7449468971)) (node (lf 1495237412451287052) (lf 1103489671851704356) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15973843120) (lf 855775195645329446) (lf 15973843120) (lf 15973843120))) (node (node (lf 1237141) (lf 1116994970222805003) (lf 1237141) (lf 1237141)) (node (lf 34638307581975) (lf 8412670160794827784246) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 693629114774667272) (lf 65427317907479) (lf 65427317907479)) (lf 991297)) (node (node (lf 53330676293663) (lf 1117010364392734806) (lf 53330676293663) (lf 53330676293663)) (node (lf 11732417495893935570974) (lf 981902372551442496) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 1117012562409111563) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819292335) (lf 1117010363385823296) (lf 12819292335) (lf 12819292335)) (node (lf 12913153249393488019486) (lf 666609717644263436) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 13490004101) (lf 3490135) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 8412724189696705167388) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821735768226848774) (lf 8486511196778003169364) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 891795196571336726) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9731940489) (lf 963856091224653852) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 981883680853590068) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 1103512761596231716) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 909818389563260966) (lf 974931) (lf 974931))) (node (node (lf 1515671) (lf 112155286831111) (lf 1515671) (lf 1515671)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 720650714149552136) (lf 14430134471) (lf 14430134471)) (lf 3227907))) (node (node (node (lf 1204359) (lf 3227961) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 7822338331533634011208) (lf 5570601027) (lf 5570601027)) (node (lf 15101304993) (lf 738667311682322444) (lf 15101304993) (lf 15101304993))) (node (node (lf 42334217805837) (lf 3457381) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 9150404810258172526636) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259987013) (lf 9150612001129799385178) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545428901930) (lf 828747000811290650) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403111059) (lf 1053936880133685292) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381414416) (lf 9150503893848021368884) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 13893198023) (lf 134702523285560) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 7453367404769078444074) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073885339) (lf 125351036977163) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023607) (lf 1026922976333267002) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101255881) (lf 8781397851398063046664) (lf 15101255881) (lf 15101255881)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 8633886960198017777692) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 8412679177889687191624) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 909804097522712588) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 9150485875051465343020) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 1103483072902791176) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 87967910199328) (lf 1941709) (lf 1941709))) (node (node (lf 117108525670547) (lf 1008905281637974068) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 8634103146174271488052) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 6124949611188743929864) (lf 6107603027) (lf 6107603027)) (node (lf 2023639) (lf 7453367412465659838520) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397525) (lf 963880277192015879) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 9150611983537613340730) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 7453313342881852227592) (lf 1794139) (lf 1794139)) (lf 3277079))) (node (node (node (lf 73735) (lf 3539277) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 1035913683047809052) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 8486457149184428113996) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 882786896194338836) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 3473785) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 819754092523339828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8043708269824413548682) (lf 1103473178237517846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958119) (lf 7453250308979743342630) (lf 1958119) (lf 1958119))) (node (node (lf 10256777031044682629126) (lf 102263641604154) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 1116992771199598646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681647124) (lf 6272568599774962565128) (lf 186922681647124) (lf 186922681647124)) (node (lf 134156258083004) (lf 999906875724660804) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 2214846491) (lf 1117004867103031372) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 1026932871938015296) (lf 12685107357) (lf 12685107357)) (node (lf 990912328639266970) (lf 999873890375827464) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211553)))) (node (node (node (node (lf 155659) (lf 3522861) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 1117015861950873696) (lf 15100813469) (lf 15100813469)) (node (lf 4362592313) (lf 1053962166686400576) (lf 4362592313) (lf 4362592313)) (node (lf 15101321431) (lf 7231817308207136849932) (lf 15101321431) (lf 15101321431))) (node (node (lf 1646729) (lf 3473755) (lf 1646729) (lf 1646729)) (node (lf 101166211170440) (lf 9150611967044938924060) (lf 101166211170440) (lf 101166211170440)) (node (lf 127007486189767) (lf 8634103163766457532500) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 7010483408616565243930) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 1116978477548142603) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1053941275965259828) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097415308) (lf 1103490771497566246) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 679987) (lf 91266445082662) (lf 679987) (lf 679987))) (node (node (lf 1319049) (lf 116557292929088) (lf 1319049) (lf 1319049)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430036119) (lf 738665111048454152) (lf 14430036119) (lf 14430036119)) (lf 3326211))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 774704902110019612) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 8486421118188385828936) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7010528436916257636364) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017453136398098442) (lf 3408231) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816082649251) (lf 954857684640202796) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729259986953) (lf 9150612004428334268512) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 891797393983979546) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 819754097288069172) (lf 14161240211) (lf 14161240211)) (node (lf 1450157) (lf 8634031088580233429044) (lf 1450157) (lf 1450157)) (node (lf 16040714439) (lf 1103492972534120516) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 891806191687614506) (lf 2007221) (lf 2007221))) (node (node (lf 981886983818403978) (lf 126453166161984) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12416639157) (lf 7896107285733515526202) (lf 12416639157) (lf 12416639157)) (node (lf 1761481) (lf 7305676339897124077576) (lf 1761481) (lf 1761481)) (lf 3162383))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 7822239228152575868956) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 8486484168583169130568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339044) (lf 7231817312605183361044) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 253963) (lf 3342703) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 134699301863432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 7231889378995314442276) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295474325) (lf 1053941278180196404) (lf 14295474325) (lf 14295474325)) (node (lf 6863008549520194945170) (lf 9150639001836842729524) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698586323) (lf 7305541231908302716936) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 8781541992974418231352) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 1035937874518523976) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399648923) (lf 954873077803057216) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558297154224275482) (lf 7305766411889671651336) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195163))) (node (node (node (lf 1122439) (lf 3260753) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 8412616103305648078876) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167502018) (lf 9150566957436944203852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 81370840432660) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 927837190414745734) (lf 3219847) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1433647) (lf 7896026217641687826484) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 1103472079396962336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958063) (lf 7305739406784581795878) (lf 1958063) (lf 1958063))) (node (node (lf 12282159251) (lf 954865384912748602) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424645268) (lf 8412616117599299239990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916741) (lf 675614717875765256) (lf 14295916741) (lf 14295916741)) (node (lf 16040845503) (lf 8781560015069509140550) (lf 16040845503) (lf 16040845503))) (node (node (lf 2080595991) (lf 1117009263874179083) (lf 2080595991) (lf 2080595991)) (node (lf 851282596235411612) (lf 963886874261880896) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853197) (lf 5903624713299868942348) (lf 14832853197) (lf 14832853197)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1053967666190827620) (lf 1335331) (lf 1335331)) (node (lf 35737953509409) (lf 1053965465221333056) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967038159) (lf 6272613637970259607564) (lf 14967038159) (lf 14967038159))) (node (node (lf 352267) (lf 3244383) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 810742495222071340) (lf 58827026571307) (lf 58827026571307)) (node (lf 127008023109831) (lf 9150566962934502342742) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 720660608143589402) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1543675923) (lf 94567060209708) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 7896107282434980642868) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 1103489672254357546) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7453277332776530870314) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 117657073008704) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 9150620988537844842550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 6789149491433807593480) (lf 135804653068487) (lf 135804653068487)) (lf 3178761))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 8264916049926136627228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 8043735289215570313288) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 7305739392490930634764) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 1026915279751872556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729796874249) (lf 9150639028225121796196) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071986469458493610) (lf 747685504442744864) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46731190509573) (lf 98965375156276) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691421747) (lf 8486466143189543338036) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 134703462809670) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 7305739412282139934768) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 136347495432199) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 8486403096093294919738) (lf 16711622837) (lf 16711622837)) (node (lf 1843413) (lf 8781415865796572561416) (lf 1843413) (lf 1843413)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 3490121) (lf 10000375941) (lf 10000375941)) (node (lf 30239724199971) (lf 837755296893321244) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311491) (lf 8634085142770878251080) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 6272613642368306118676) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (node (lf 103915460059277) (lf 9150548925446248644652) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416455883) (lf 1103475376589717516) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 7453277329477995986980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516339626117) (lf 100064618348598) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112869924) (lf 918834384642506806) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134467) (lf 8781280757807751200776) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484920) (lf 1071957873766760504) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 103914386137229) (lf 1117002668079775816) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816351084699) (lf 1026930672914726976) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 882780299124572168) (lf 121510733439179) (lf 121510733439179)) (lf 3326235))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 8412670146501176623132) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172895966150788) (lf 9150611993433217990732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 6789149499130388987926) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 126452897726475) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 8486322028001467220020) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 1103473179177041956) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 828753597881057318) (lf 16040911055) (lf 16040911055))) (node (node (lf 963870385950048390) (lf 1035930178205564986) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772698647) (lf 8633995060882726027318) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 7010456377123196321800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 15973728446)) (node (node (lf 6375596055) (lf 1026938372113596502) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 1035944469373550656) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 6493920523659648335884) (lf 15101304989) (lf 15101304989)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238511067168) (lf 1117018059967332416) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332689952801) (lf 720652911562194956) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 3514795) (lf 1400971) (lf 1400971)) (node (lf 58827831861283) (lf 819749694476828716) (lf 58827831861283) (lf 58827831861283)) (node (lf 8486466157489772093574) (lf 9150611998930776129622) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1925227) (lf 6789167515727921758234) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 963864887586111532) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 9150485879449511854132) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 134701986218032) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7305766430581369323562) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 123154362794048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 954865381221597242) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255893) (lf 7453232278088559411208) (lf 15101255893) (lf 15101255893)) (lf 3293449))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 810733699129049116) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 8634031099575349706824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 855760901994168332) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 3441003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 7527172396562072010796) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 1103472077786349576) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726117) (lf 7305793446681575456800) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312403) (lf 954862086109429812) (lf 10537312403) (lf 10537312403)) (node (lf 12550840499) (lf 8412724202890844700724) (lf 12550840499) (lf 12550840499)) (node (lf 12396644407632502292496) (lf 134706147213416) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040055) (lf 891809488611885104) (lf 2040055) (lf 2040055))) (node (node (lf 1279039888305635348) (lf 918844280247222279) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 32439015923739) (lf 9150539925943575281722) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843401) (lf 7305703361494888349704) (lf 1843401) (lf 1843401)) (lf 3293461))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 963856087936139292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 9150611991234194735176) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074083391570215076) (lf 720657309608706068) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 8486529189186280128556) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314784459) (lf 134699570495500) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943847) (lf 909817290051633188) (lf 16040943847) (lf 16040943847))) (node (node (lf 7822230220957683957892) (lf 1008906381418037302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 1008906378532094006) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8043744303020015894674) (lf 7305577260705321746440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007229) (lf 891820483728162884) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615939732) (lf 1035940073541779532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846779546229620890) (lf 954875276826345536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 8191246156226359771144) (lf 122610245001371) (lf 122610245001371)) (lf 3473693))) (node (node (node (lf 1188989884648439812) (lf 3539285) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416508041) (lf 8265105201110486532124) (lf 12416508041) (lf 12416508041)) (node (lf 47834058006599) (lf 8265105231896812109908) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 828744801788035094) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 837755301926486044) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 900818886352961588) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1103490771363348516) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843120) (lf 882796791798988838) (lf 15973843120) (lf 15973843120))) (node (node (lf 10805764233) (lf 1116994971498381370) (lf 10805764233) (lf 10805764233)) (node (lf 65425170161703) (lf 8634031089679745056822) (lf 65425170161703) (lf 65425170161703)) (node (lf 12618104422856248672326) (lf 6125039683181291503624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 794689)) (node (node (lf 53330676293661) (lf 1117010363385823243) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893935505438) (lf 1008923970718318656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 286725) (lf 286725)) (node (lf 10625756967207516225552) (lf 1117012563684425818) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015844192430) (lf 1008926169741606976) (lf 105015844192430) (lf 105015844192430)) (node (lf 12913148743045081579550) (lf 8781316788803793485836) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 828759099600830600) (lf 9150593952646429409308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768159698950) (lf 8634085149367948017748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 8781541974282720559126) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805715085) (lf 1035913683047514123) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 1008905279020466228) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 1103483074916057126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 909818391173873702) (lf 974899) (lf 974899))) (node (node (lf 1319061) (lf 112155286831115) (lf 1319061) (lf 1319061)) (node (lf 105015642841255) (lf 8412724203990356328502) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038151) (lf 6125057697579801018376) (lf 14967038151) (lf 14967038151)) (lf 3252619))) (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 1117021359509012586) (lf 12013854883) (lf 12013854883)) (node (lf 6644342851) (lf 8043699260418551283784) (lf 6644342851) (lf 6644342851)) (node (lf 123709958095008) (lf 6789149493632830849036) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 80999653353768227677749252) (lf 3506533) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 837764092986343468) (lf 129204361732267) (lf 129204361732267)) (node (lf 40136939708425) (lf 9150621008329054142554) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 7305793443383040573466) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 8265096207105371308084) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 1103489673596534846) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 882798992432857130) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 125353654517824) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023605) (lf 1116994970222854202) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950551) (lf 6494019600652427411464) (lf 16711950551) (lf 16711950551)) (lf 3260685))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 9150395794262824747036) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 9150548940839411433544) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 76972793921548) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 253969) (lf 3244399) (lf 253969) (lf 253969)) (node (lf 1351106279510458380) (lf 8265060173910305767468) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979623499) (lf 1103489669972656136) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941677) (lf 6789149506826970382372) (lf 1941677) (lf 1941677))) (node (node (lf 117110136283283) (lf 1008905281906409524) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 9150611980239078457396) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 6272523563778688778248) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 882806689014251576) (lf 2023607) (lf 2023607))) (node (node (lf 88521223397517) (lf 963880280748900424) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559987) (lf 9150620990736868098106) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909840411) (lf 828737103596027912) (lf 52232909840411) (lf 52232909840411)) (lf 3293463))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 1053928081825726492) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 8634031101774372962380) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 891794095449096212) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 3506553) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 7379517383576880857140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634004080183119200394) (lf 1103486372377247766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 6789194543922755797030) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777044238822162438) (lf 102258876825611) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 7527172402059630149686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 7010438362724686807048) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577847519) (lf 107759119499332) (lf 16577847519) (lf 16577847519))) (node (node (lf 2214846487) (lf 1035944469373550603) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 1035940071326974016) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 74773770665992) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321)))) (node (node (node (node (lf 286731) (lf 3178801) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 1117015860944044043) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 1117012562409111616) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 7305604284502109274124) (lf 15101321423) (lf 15101321423))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 101166882275464) (lf 8634112140179386712092) (lf 101166882275464) (lf 101166882275464)) (node (lf 127008023060679) (lf 9150611997831264501844) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 7231844337501482516506) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 1116978478823964700) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1116991671687970868) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 134701315129382) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 999890383721447462) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1515681) (lf 116553870213131) (lf 1515681) (lf 1515681)) (node (lf 135802505322663) (lf 8486529194683838267446) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 8781388844198808289288) (lf 122609976631495) (lf 122609976631495)) (lf 3416479))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 7379472334386467536924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 8633995070778330677320) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7305676342096147333132) (lf 7181492323) (lf 7181492323))) (node (node (lf 112709673787525) (lf 3457383) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167022243) (lf 963864884029161516) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729796874309) (lf 9150621011627589025888) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207851638955) (lf 891797395594592282) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7748434236364146507923) (lf 837768496066019380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 9150539922645040398388) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 134703328395332) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 909820588586516522) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 128651921014848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515703) (lf 8043681238323460374586) (lf 1515703) (lf 1515703)) (node (lf 2040023) (lf 7453250292487068925960) (lf 2040023) (lf 2040023)) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 8412535038512355262492) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342723) (lf 8634058121173113978952) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134550210374361710628) (lf 7305604288900155785236) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 385035) (lf 3482023) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 8486457131592242069548) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385855918090) (lf 134699302060040) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 7305676355290286866468) (lf 1957999) (lf 1957999))) (node (node (lf 12147925125) (lf 1116991672695062580) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 837769590544482358) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 7453115184498247565320) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 909828286778523704) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 1053952273296474184) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911276715) (lf 963880277192015936) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 7453340364479616499720) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244315))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 9150485866255372320796) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 8634085144969901506636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 7305604289999667413014) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8043600170231632674868) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1103489671583268896) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 7453313359374526644262) (lf 16040943847) (lf 16040943847))) (node (node (lf 14429642899) (lf 1008908580441292858) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 8633977046484216512566) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 5903651732698609958920) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510730462) (lf 108858631127110) (lf 16510730462) (lf 16510730462))) (node (node (lf 4228112411) (lf 1117009265149542484) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 981901273039798336) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 6051198665889813790732) (lf 14832853149) (lf 14832853149)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1117018060974129252) (lf 2617548835) (lf 2617548835)) (node (lf 4362543153) (lf 1117015860944044096) (lf 4362543153) (lf 4362543153)) (node (lf 1008928926708973774) (lf 7231844329804901122060) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 58826892337187) (lf 8264952087519248678956) (lf 58826892337187) (lf 58826892337187)) (node (lf 7896134315035445444742) (lf 8412724221582542372950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621353597059760200) (lf 7305649328194964455450) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1812111379) (lf 94562295316491) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8412616116499787612212) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1103490771766001706) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7010591503803715354666) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 119855827861568) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 9150639002936354357302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 7010510420318724866056) (lf 122609976533143) (lf 122609976533143)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 8486276978811053899804) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 8265096218100487585864) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 7453313345080875483148) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479093893) (lf 3342697) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 1035922479140831276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532530700077023300) (lf 9150639029324633423974) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1062978719843958954) (lf 7231916398394055458848) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 46732801187861) (lf 900818890580885556) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 8634040095779488186420) (lf 3959857203) (lf 3959857203)) (node (lf 44535388905489) (lf 1103512763877933126) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986798679) (lf 7305766433879904206896) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 136348502523968) (lf 18143888236557) (lf 18143888236557)) (node (lf 2039993) (lf 8633977048683239768122) (lf 2039993) (lf 2039993)) (node (lf 1745097) (lf 6789194527430081380360) (lf 1745097) (lf 1745097)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 900805692213428252) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 9150593976835685220424) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 7231844334202947633172) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647215) (lf 3473779) (lf 647215) (lf 647215)) (node (lf 103915728511141) (lf 9150566939844758159404) (lf 103915728511141) (lf 103915728511141)) (node (lf 129206509478091) (lf 1103489670241091596) (lf 129206509478091) (lf 129206509478091)) (node (lf 1648378493627121710) (lf 7231952429390097743908) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 117108525670533) (lf 100059853537291) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869908) (lf 954863182198341686) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134419) (lf 5682263782215928414216) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437688) (lf 891817185193279550) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506572181645) (lf 981896878281670732) (lf 121506572181645) (lf 121506572181645)) (node (lf 855787295844221098) (lf 1035937872303685696) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733373595) (lf 882780300735184904) (lf 121510733373595) (lf 121510733373595)) (lf 3375389))) (node (node (node (lf 1188959098322862084) (lf 3424597) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 8486457122796149047324) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167501956) (lf 8634112166567665778764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 127008828350631) (lf 7305658333195195957270) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957261) (lf 136348770959367) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 9150404814656219037748) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 1103478676735262756) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960177) (lf 8781478932684030279718) (lf 16040960177) (lf 16040960177))) (node (node (lf 10805764245) (lf 1053944576715079738) (lf 10805764245) (lf 10805764245)) (node (lf 34638307680295) (lf 9150503894947532996662) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 7305604282303086018568) (lf 1761367) (lf 1761367)) (lf 135255903944894)) (node (node (lf 6375858207) (lf 1035945568885194763) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 1053958868151468096) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 6789068428839538032652) (lf 14832804045) (lf 14832804045)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1053968765970890854) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1053968763756265536) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 7010501415318493364236) (lf 6510223393) (lf 6510223393))) (node (node (lf 1663115) (lf 3375461) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466157489704943750) (lf 9150621006130030886998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 7010528444612839030810) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 1026915282369413164) (lf 10403094675) (lf 10403094675)) (node (lf 1369121227842879504) (lf 8265060178308352278580) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 1103489673193881656) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7453340383171314171946) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 123151745286155) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 963872580610555962) (lf 1515577) (lf 1515577)) (node (lf 14430150857) (lf 747672310303211528) (lf 14430150857) (lf 14430150857)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 7822230220953321111580) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7453376395475658784780) (lf 15772442819) (lf 15772442819))) (node (node (lf 7526974222789667537028) (lf 3457387) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 1103473177297993736) (lf 13490512009) (lf 13490512009)) (node (lf 15906726093) (lf 882793493264105504) (lf 15906726093) (lf 15906726093))) (node (node (lf 12147925139) (lf 954862086377865268) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 8634085131775761973300) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632502259728) (lf 5460866824533992112136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 96764003221552) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305635340) (lf 918844284206678088) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629418) (lf 9150548933142830039098) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2040033) (lf 792708306576998408) (lf 2040033) (lf 2040033)) (lf 3162391))) (node (node (node (lf 13221798021) (lf 3440973) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 981870486714056732) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377215173) (lf 8634112164368642523208) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820014244) (lf 6789149498030877360148) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 9150611975841031946284) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416439491) (lf 1103489670777962516) (lf 120410416439491) (lf 120410416439491)) (node (lf 1958123) (lf 90166933454884) (lf 1958123) (lf 1958123))) (node (node (lf 1237015) (lf 1035927979182309430) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 1026920777310011446) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 666607517010395144) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 891820485338775620) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615939724) (lf 1117004865827602439) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 855786745484361882) (lf 963882476215304256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 891787499989942280) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490077))) (node (node (node (lf 1188989885118226438) (lf 3359063) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416589989) (lf 8634040082585348653084) (lf 12416589989) (lf 12416589989)) (node (lf 56630687899719) (lf 9150548947436481200212) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 7305766419586253045782) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 85766202163211) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 918833285130879028) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 134701180911652) (lf 121509793800333) (lf 121509793800333)) (node (lf 1949872) (lf 7453376409769309945894) (lf 1949872) (lf 1949872))) (node (node (lf 12416458903) (lf 109960223064128) (lf 12416458903) (lf 12416458903)) (node (lf 93696104730989123407855654) (lf 9150539923744552026166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 7231844327605877866504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162371)) (node (node (lf 10625612834976808796176) (lf 1117010364661170262) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732412989545260630046) (lf 1026938369496236096) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p37596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eaa7d3c4331f4d3de60388f78a18b0b743b25063a0c601da81dc63f006d1e663cc88dd10260c8a72dc81d1017233c4054e1b81f640ea0edc6bb0e0107660ed876303b1204640881b7036a37fa408ce1b0372396a3ffc8110ffd430e3668502a183219c29e432185e60c8224fc073093d20ee36f87748ff3226441d47d38fa61fe242dc83d10b51f2e47587ca8f1300643c487f8a17f04540b150bd806611d285dc03508e942e6297909aa16f05b40975049a0920a8a7c5c09d1f151ece15e902e84b701a412d40d98f66036285ac065203d42ce198909aa16303b4084810f03c5420e42487948f5b036484187aca15f0ca407650ad8f9a212a855cfb70d1542a62048322a14f19bc46988aca14b186c29f505da0ba081a83ec42920f901fe032879500fd409e81380d8a0030bdc800485991da2162851c09d060603b2274c09f09d1428608780ec80f7019406c87ad11d61e5403d80072009427e19780eca13b186c301509180ca4242814c0d920520592848d091090113b604f84eca13701c418280eca13312c429c509780ca424284ac40f14ad424e1bd900ea123002403c508f807602aa3dac0d90f6a423644c88cb0db1422e8228800a11303ec28c9078a10b144403284292109421e03290858956120a840c79911ba204c840508391d6219c29d508188220c8a3dbc7b701b141fe0328164a0fb1a7c2684f958c3a3e5283dd04510d541e6256878780ca1e1a83bc7ad01b14016802825a91a723bc469870ea0df0194837507581f241ce032807ea0e3062c0ee506f807e01da836c0f905e2403a835c77d04014136032904ca0d3103c191502d8c3a14fa807c065205a22643fc82590026001c807502d80ca1e743e3902ca04f409c12f4839919220e2833d02b0f9d404e00c80d920261e0a402c8991009406604e901890a720f442947d391321f4a7f5cfeb20a11ebe3d780d8a02b0eec06c901503353e5606c853f1f2a1eb2832c3090df1418e82381fe814f019407880a700f2418682287a4a0bf151c2ff85cc853f025414f482d91de20b282ed02b0fcd416e438883d0f554166533877b152540e604c810905b240e23c4c8990f113ffe06c8fff00f122264778888a0af1ed406c487591de21d282ac33706ad414e19b83c0a0a30cdc1aa504f86060c3c37e504d8966010403d4ffd820e3ff23c5c1050f15412e0cb903d866e40f2824c0d920261ffa3fec8eb0ff91fd646e87f4a08f1f9c822c8dd0f3140ee034903aa087019c06c902902d541064078322a07f0bd4191503d86aa3f8c1e0482b91e220aa81dc03d00ed1e8e47687a2a0131c3c804889ea073015c05e503785ea40ba819c8ed0ffd409e81387f4a04701a4819484d83ca06dc3f8c0d901521eb447587a08f17026402780bc8f031fc43fc87810f161e5442890228f631ec406c478781b21eb43d887810f0e1e544269023a04601ea81ac8dd109940ce10d825aa06310a42bc8486a05f03643d68781101e0c7a3e1c06701f603643d687b10f021e1c3ca87c3205b01dc0028162902323b44085025a04a0362815c8dd0f8540a63e1902791ba1ec2812c7b31f5a058a40ac78b1029408e00484829ffb02640e88ffc8f7f23ac3df502180ce00fc07c901f80ee03647ffcfff0f291f4646487d0a017402c3f8501d83da058a80dc8eb0fe11f3647687cca033087c15c484991d6212280bc0d9202b1f34809c8ed0f5d40460ff80d91ffe1f8a0d6c09b03591f163e288c90fed403e0b18077201b1efc805c8eb0f291eee47687baa01323c44685003813a400a7d2c09f1f49401e3c587f8917723bc45d50058ff203643c587b4a0070c3415a41b1813606c2800c21b04b106c609281b09fff23ac3d64ffd80aa02f27fdc09b03613fe637287709fc73f8c4154ff7844e08a43924ff5811a0a3a7f9c17107313fc6059850c9fdf065c0de4fed86ae3fae470881991de20627f3c72d1fcd3fa639b847f0af93f9e19d83669fcb088c01b482391e2208a7f1c8f1102d3f86395833d02a60d9a7efc5450ac9235646a870e90ef238c43b4887910e23c43eb478f825a04ac392457f8b9a22243c788810afd3f7639e87578e4e1d5a3c9c793110e172a7edc88f113a20ca7ecc5630b963f5e4398fd591e2221a7e9c4c7032e3aaa7e8c70f1116238c46a4fcf8afa21cc43fc8f110fd3f361ec83db06920aca7e5c3570f23207c3c8887b0ac9206e471881a9f9300c401986429f8f17ec059820f03bd3f16116830f05653f0e18682b09f830c2c1594fbf8a86158a7dec01f006611ba7ddc3d907ba027410f830d05650b4610f82d105613ee62cb858f025d3e4e2198f929f6f027c292843309d93ed618f87f111d6203a7d9c3e307b920de47588369f6301cc24c8749092d3ebe4278fad91921f127d5c3e1067a0d927d4c0e501d200da111c22104461c927d3c0730a4a125a7d2c52709d93e8e37c870106123e8629780ec9f3f048c2ae4f9d8be614227cdc74519353e662f9850c9f2f2aec1f18ba69f2b23ac4334f93813e14942724f918e5a091c32f423f849e08fc01b4f8f8bf60fac3b24f8d8bf61d927c5c30f05693e2611282b09f0f2384450c8ef11413e162f987649f07131c2e74f818cfa3de27bfc12d03553df62a78551006d3dee19c83f1077d3de6112830b04e13dde2ff85470b953dd629a847f096d) (ReplayFast.packedGroup 6 0x24c04b85fd0c16183450089f70a8e17428d9d1890c4d46c609b81c0a35f203416451ad87961d924f3d1931416024c04b91910b9e279c2a3859d13ed46ae04980970bd217c4500919113cd46a638986b0a34f20ac1e251a590c222328d1c3370789468610f82b2a33f025c04a9194a33b1dac1ec519b83fa06fa8ccca230ef626aa352c097012a1b3c36f86a4a32f025c04a86c30d76284c50e91958c5a1a9a8c9c77d13551a963528a1ca32315142e747778e8a1dda8c7c06910a240d4803918d8f62003c12d518b812e147444e51898132041c07651878ec21d8c28151858bda17928c1c42b0976125a8c0c059017d0ffe1dd83fea2ff13a4276842d1f3145f621484ad22e545ee295858f22ce176c1078616a2f3010407d84b300f145de31c86b0a2eb17d40f15173890645c68418078a2df013c05f516d8aa6177a8b5c125035145a6366850aa2cf176c7bf516586e6058a8b1c725044600dc31a8250a2c3103c0f49062a2bf07cc1bd8162a2bb16240ba515b81ee011c27b80aaa20f1af4883503b835206b409685de8f131e2412d46418c8240ea8acc0330242048c24f91578ce619e439251558ec21be28a9c5f90ec945463a3876e886b10dc21a8724a02b025417c9014a29f0fa41b25049812a0be41dd9048a29b17cc281514b895a19a403e9149a016096a88dc37b2235451e280846ea28b231444585caa287183c8a0c6eb0edd44fe33686d4a27b15142e5513b8bfe080289cc40b20c544de10b906f2016096289ac33b06c9438e17b90e2a26714ac24f51318a2a2272897c307080d44b63a2860d0ee544ae01d84b109ee01e4894d0610151449e35f86b6a24b1bc43b751238d761d92890c6330cad447e35d911d8dbe1ad2843c2f7043602540349086a23704540b187c7200e400288cc06f01d9445e17d87b0a22b17140cf41d7a0720b7c0eb511387d61b1c174511188421202370c6e101d9443e36287648fcb080405487a30fc944362808472a2170dd480e510985e2199c36a4fa1862a3e82883c6330d6d441635d86b6a207411c10051018b0e43fe2958496a0d741ac3cd50fd866e0efa87dc4f7015141ae3f4906aa1f3150c869506ba0d607fa87bc6ed01d943d62c38496a1e700d423850f18e4e1d927dac2f10cce3ed412d50ef8af205aa876cf7b21d720d43875087a0ae401c4029086a0cf0594833819ca1d30dbc20350d1a1a2101a873c7610e014396215849ea1c7086c80d87fd210f096484382a2a1c315dc330849ea1bf0f74203419b8772066a86ec5f70ec9436e1118250a1b3402c80050d7a08a01e286ac52d08561262869c78d102d434618a876ea183227486050cf8842120a866c7450edd432e18a82e58a5a03b2170c2e50ec20b82864c057020e0b740e9c1d3017943161ba90bfa0021f1480e5099862a03b20ebc1d503ae1d92847c57d2113221446b508786de41fe1dc8406a0fb41148395077a08a01da836c42b08e541a680680768a0310c4217872485bf015c16f8501018140c616f90c4a05b01dc806901ca04f101c18a90218e8a18343b7439b8b1a125a1c9c3930e3a0e6a802c069200923c60349026909b03cc42648ef812e42223c0c06b0f0123b60f3902091d703f484c48e38a2a40b246ec2f320d1236e04b907c91b3146c81840a78122029a46ac1e7217d233e0f3907e919b079c83648cb8a26421a464c091211d01de032807680fb019403e407980ca01e20cdc0930335096603482588157024405542a1812a0a820cec0930339067e049819e890701ac24144cd812e1332240c06b0901121e0358486890b01ac242425d80d20972130c06904c1097e034825e82d7019c0b5416580ce05920b3c06702cd05a6033816882c7019c0b144cb812e132a267c097099d02a604880a8815b024405642a3812a0a8a268c09709a1231647188d49107238c44148a391c6228a3ecc8ef0fb11e1646e878491672374459482591ba209244ec8eb20ed1dfe475877e90af23ac462484391d6215a41ac843106920864218820901b210c40647e190861f82447c89d111d221644e888490f7227443d4863913a218a42ac89d10a91f7e44e87de917f233c45f48af919e22ba430c8cf10c1229646788a48f1b23c43c648b991e222e2455c8f1115520f641e88cc916f20f445b489b907a226a438c83d10e1226644c88ca916b226445a4829913220a23f7c8990fdd225e4648896904f232441347e991921fa23c1c8ed0f05211e47688468e1f236c38748d791b21c3a468c8d70e1d1e36468870e80331e3400c47858f0a00623c1c78300311dfe3bf8018a0c703e40329062a18f0eec0f782f907f140060349000a03b0464033901c9fc30f847f04fc5813a3f127e0c09d1f813f0e04e8fc285a3027416844e5813e1392062c0990189030604c80c08cb31ca432c43698e5a0da21b5c72d06d53e060388f8089cf027c27344eb813e13aa138c07104e10ae604e82b88563027415842b3813a0aca15ac09d05693e2604e8f88856f027415b449980e612620bac06f02e902fe04c80be817b026405e40c38132030a32bc7290cad197e394865e8cb71ca432d465d8e5219722bac72b0ae90d9e396836686db1cb41b643658e5a0d927bfc09b1efd06ae04d81aa8353026c0d441af813606ba24dc07309351276039849c892f01cc24b4fab8e5a)) (q (ReplayFast.packedGroup 6 0xbfc12d52e38a72435e86b886aa5c33ea424c52df8a5a126296ec6390d714b6e21684e4a02307a42059010a5b31d1c3b852d7817a030496ac3e51f194b4e2e3819ea5a3019c0fa9056838f041c0e380bca59f07cc08a9164a59b10ec39252cb8bba3e4a964c2f704c14b1e18282cf044a0aca2c9c1290b2605d2833c1ed023206d483352c5a5821c92961c11f1ff54b0629486a90876139a95fd1bb25494af645f86a0a57722fc44652b9a2fe3e7295bc8b9102d23a626286a08c8f205c410878d11d2191c3aa52b58c5a18bc63948878b9a221c0df52b38dca4ac63a1876ea55f152c956c74d0e490d66222856b10f221f445288210ca21c2c1ac52ab888a4aa6316864aa54f05c43a685ad25411c1638287071f954a962fa8626a5470eb48fc52a18aa6177c8ef859aa53f110c349864aa53b11148e6529b8c62195a94cc68f0c56192c27c929790c6229a8ebc6590cae017c8eb51d19036228c8e88356a3bb18b48ee86a0a52b18b4949c89f11721a82948c3eb0d9a02ec173446388a2118c01b50bd803e42f2947cee11dde1a7c77b528d8c5a4a2e32691d3a3a622a2944c099013a1b2c12582e8a293452403c5287811a0a42942c09f013a1c648824ff98e863fe276bc3ef0ee13b264a98137121d39c676b8e7106ea3b22941c73f0ead3a3635d8e8ca503111c93fc8d724fb21ec2b1527b90f6235a93cc6c30ec949de2fd85089c2b17a470a52718be61b1493852758c9a49ce452881ca317090c1705041866a0d5a76cc51d0f693b4e8c590409c7b38f41608ed89c670b0415e8e329c3f387c15f8ed2a4e3027c04c85089cab18b43264e15813e026c30585e292df02744b78e15036e06e472a4e1592de026404e8df3036a3852937c72106d549b626386a0a4d71b3c934c62d05321a8a933c4c70b95499604f809b0bd64972931c81f10f647b2930c62d0532131c353525f904221f292ac099013a495292ec54d0bc9496e2fe8772a4b317f42e6495d92ba00ac0ba80e3080e16bc4dd877d24af44b450852558d8e0b9a745c299078a1a8c725c8bf10613926452864a92df026404e809b1c123a2c0dd8e4892bb25bc01581751c960fbc896877912b945f628c917ca23b154c30885e69d1b027c04e911c9c97492c92a80e3080e492c4b7802b02ea027c04d8e4b24ae154c2c485e69c9700ac0ba81970b52026404d8e0b01b6084c74681bb02f6392a92bc77b133549563bd8900a4a71de44d05061807601e483088c8a4a3026404d85f5041a077a4aec9a107e22572927c9bb249b1df4508524b8132026c0bd818103b125be01581750b5e25f42d4896e9c2706ec0da8e12a4931b7c37e496f8ef225ba923c1b5036e37e2922d00d02c5490e02c80c08e131c0c384857ca48308ac1168724a47f1c9411683dca47b02541779056a47701a410b877ea4730464814523789ce13b42f691e2a46b025c28d889ca4670bf40fb87b0a463053c1b6522f82120b3c060522d87a606a2915c52d093948a618182cd244f087c15852259c76010c73052238aa6284a910c62d0ca1276e90580ed01360f724e4c9c9137e11144ed49c9888e11044e4521f89e613c46fd521d97ee1dec6495171a2e2120290dc52d0edd3a1e0838e009cef3a1474386671ced486628984ab22e2121290bc587086e1dbc3398498a42b00ec27980a8a427171c26552118cfa09c23d3c7d10f4e02a2907d07b0a7541de83b87a4a41b1a7c36b520b813a0c3407652098d7e1aca903c115023237aa814c0672051422e845829ea40b086c14f47ff80be00da18ec2ef063a1ffc14f520385de086415e82a0a40314843328482a3ff04940ba51fd8b0e47ee295849ca3bf14948ef51f986760fa41b351f787a60c3420351f587a63f0a8f9c1090181210640d8840a3e317ec05d81e2a3df18ac32651ed8a8615928f5c8ab113d47a60a58366a3cf17c43b251e58e821d5a8f1c5530bc1478608f81a8a3bf10cc24c51dd8c96476e45188bc943b1b0c3804477943a13ea236c46d004611da8ecc05909fa475e216846ea3ab1c6432c51d390420d528e8c70b0c95473e19e83dca39b21d4450864b0e12158a8e5c54d0ae94726125836aa38f091c1b451c582e2470e3a6859aa38321dc2b5442f8e3e196432b805f085e11ba8dfc33b06d146f645c8806a373119432e51ab9fc641528cbc74d02e20e5a8c9c6330d61427e2f684dd0bbd288e2f78a12943b22e442e4a13834a1782505c637006d28060498097232215144fbc88b13cf21dc2b249ab82ae15d2490c6370c6a00da352c54d0bbd0f0e35283c291eb0c9c84f43c393ce464c505860f0786223445f9197101623d40478091012a1bf418b89ab13ee1dc418380ed065e0b1c49049f78e7a288a4f3c9e70d4b0f0c44688bf0d4917461f187648787464c50585d107861c6c3b786eb0dda46ac47a808f120f189c10880ec87870f0c4839193141617448d588f5011e25cc4f3c9f70edd25ce37686eb2376189a1e1d193141646ac2e8862703f225cc8dc83c313ee1dca4b9d1931416174404980910e221ca43b78a130dbe06fc50e87dd117e467a1e1c3ef2326282c8d585d113ce28042f08093012202543b281bf07961f5c4b9882b0785288e3bd8a22a377083c07651b9812602448cb88c3236f1f840df91b583f2189a8ccc15906d527de39e91988ba3) (q (ReplayFast.packedGroup 6 0xaec3de87ef046913fe014801b09fe3862737d32505a914ce0fa857902c90b56299807305aa3d2c25a8f4885bb0374014801b017e11bc0d982dc85ab063c16a4e6d9eba12c42598f6e9c8709fc32c4e41896634aa481c1f30d110b5629982d500e63b0403984b51d850b762af813a85ab0b746ab8533096a0b546ae80f9007a3c64039806f1d090b7616a85331aba01cc7a4806f00e63a0c0f3811501f200f4250807722061e543cb86190f7e1eec467813b0aee157c1db85c285ab14cc6ae80f901ba01cc038806f004a006c0d981bb036a0b547808e831c823ab40f380bd03520aec1dc82dd20720b3c76d8f2b20de085c17b908a85bb00940d483b900de01cc74180711e023cf44818e1b21261e547ab87fd245a481479542d59aba06cc29984b505ba06ec03982d51c8538662b8846e920b17b428442d585aa14cc48280dd003602fc05e86cd004a06ac2f6807309fa4ccc3b2490581ba006c05f80bd0d9a00940d585ed0942140c7338764920701cc01282f105fa0bdc79b922d1e250b760da80731d5d0b562998d5d00e60374038806f0036240c70c81b3036a39b425884b5120a383c74d8ea7017e02f427e82d505ba3aac7508e97012e1444737933b85ee23b2736c0731c82073c7564e199cda18642998d5d01f200f4039806f1c323a0c78cc1e7220538662998d5d1cda240c30c80f9007a01cc03784b5120a01dc3cd87e90402079c0f28e6e920b01cc0e78e4292071d8c73686270bfa1d842998d5d026212840148025003602840dd890307ca07647fd85dd1f3a2414258933b037603e40398f5b09e63862482c07300de3c6474149038a6616d42d485bf1206241448585430e6615f4440888510ea239c3aa84b31f7d39b69a78d57076e2676736899ca6a3039c1e58406a69f3574098806f00da064a78cc07100e63c040f380f901ce009c1f283eb05623cac17b9093201e43a47ab457b81f2440a0e7c0dd004a006c0e78f19017914ce036807300de35a46ae8dc30af6063c6c081e7022a059481587e71bb604046ab8201036606ec6a6806d00e601bc6b481e7022a05943e3881501ba006c05e82bb0a664d3c6d64533820201b4039806f1ad2079c08a816520561f9c3e0903300e2366c012809505ee086c814829f0a660ee410081a9036a35da9a7c0dd003602f415d807100e601b46cd82cf1b7a0bc407f831ea65706ec995534d812a086c3c1534b80864cae07980a8a65300a400d85f1265515ee03680730af6370c2da818f1aba15ec03680731bb63604080806f1ad2079c30c8cc9269617cc36286270eca1be49a6902b0fce08040dd93291a994d36036807300de35a408a80711b36457c3b68dcca6530374039806d004a006c0d981b5265202f23f2c1bb0fc94d2e2508029003611bc9a350778e3e15d26eec5f708ca15d438f86568af701b40398dc3076e01b40398ddb1b8601bc6b4818f1b02377430e857b141a41dc21f93469bbb01cc03685771aba04c425080e91bba4bcc6ab86170b8628342a685eb0e6615d421f9077a0ee1a449a4d2fd141141de3aa9077097135fe6bf8d83094636029a3c07300da4d249a38dd2a69337546eb84a31bcd4d1e6ed84af1bbd37562548dd4a68b0dec4665103a20601da9a1c2c301553d767ae84b51ebd4d06361929aa67f226c3e4533d85323dea99dc5b508dd4ce61f281aaa66f21f4410835ca64b12ac992533581f60bc444e90290f2a001403b53339a6612c4695533184364012997c23306ba4cb69398652a0470bdc811532b8be611ba994cd771e330f8c0d44e698d8e1d92733c02900361cac39484729abb35747348e671e3201b4254818b1b8d4c9e384866e9cd33574039818b1cd23d24992c4ad1ea139a603984ab1cd14c8e014801b08e61b242374ebd9d7a12ac75f4f1980da062c6e44e6d8ef62832733cd5d1cce01cc036818b1b8639a625a8f4a9ccf35740c58f189abf20648204d5d80e601b46af8d5d1cce12d47344d5f9abe12ac2568e6c9ac31d543c688de9abf01b46b08d5ea643213c81a8fad0f6200340b24dd5894a375298fc6310cb13e363968f8ca0ef2154473484d81262132344c2fd21251a1634487190d093cd600884869e3301cc7a44e919e320afc79a4e19807641dc0544e0f9c1e3a440dc8e189c1f06ec0da8e0ea63b1c34383857ca4f31ca493c531b89ba1ac298cc6cd0176143298ac21725dd4bf63a192fca47303a401493149adf10a42654d5983da48e26abd2f31a871de43be89b69a8335046ac8d3f036e355a6a0cd411a8606e46b74d41837606d46a053178466194a98ac6c50d76139a479d0290b4623ca8f2c07300da370c2548dc89ac301cc0368d6087630ec48f24d619ac212a46ae5173802e001c8b94d6d80e601bc0368d6d095235a2989c07300da36142548d80a6231b0c32b530f808201e422688470f2d4c36315864aa6171e544248480a6131b2c3b24257a0de1e5412b889ca60f434c1aa5305a3a647ba981c84708954c0613087c502d547c61f591f0a5ff08c418b828aa5fb01cc03886e50d114bee1f087649f1b0fa47c652f98bde1d9297bd25f20a94bd6038806f06760e62979c3b71fb94bc63188686a1131cdc8448fe8a1231e6c42784ab21214bbe17890048f031e0412d52ed8e3e1c8c11752eb85720acc1a192e987c60f62973c21725cb) (ReplayFast.packedGroup 6 0x1b1c35d86c51d5213a42738e8300460312754ce471d52030275fc05704a13ac6159830f06061bfa757c4e909ce15342168574942713a427380350872284c15b4ead850a1bfa755c08d09853aa60108023056603ac2734ea78a523a863af876f0eea1c6c74dc3d30bc13a5e33687809d1306942f14e838ec21d7c737c1a51cd3178439183dc9ccf024c04a91a29c8f037c07082b3006a139a721c52f061e03b270cc52b0b0e460a6f2c71d07ad378e11982c89ba306943bf4da38b6227b26c6d19f046646bc4614d7b86860e526bcc3ef25b135b61ec83df07c63f120e9c10703a535ae8b9825c9abb18cc35e86589aaf1c8c1cc4d51867a0f841ec4781a2e61e02504c21b259127c630891e293b3016c0ae48f3888e488246ac5430b011fbe2558e6c8fcb0f741668fba8f7b32442238c788f77085c17e82588f1304148b7477f8a9a178229ec7250a0214ce31e803689ff108c27884ca88fb08947e0444d85fa0dc4478404d809a12bc324844c88f7454420342dd8d7e18fc26d86b085b717d41f58e6885ab07a489c42cf843a09c212ac059017908d633692e4839f17ec0f1401980de01b400c81cf1ada35aa0e7c2d5003201bc25584ad1d1104d62fb85748267183495940638a8a158a024c2310ca5006e3f9825a80330b546ae87ef046a0b742998049095201c40368da31aba0b543f7823505ba14cc024818f2626128416e802900360b6c2da846f09de357416a87ef046a14cc02493232652142430c8e6700da00640318097012635e40e7876480c704040f3851300c6430200cc2d51aba04543f7823505ba14cc024851305b61284014801b0b6a11bc277847d08f604040f3861900c6033c16787c90fda23541008255003204d409983b312790b3e16a810109de186428982ce88fb04040f3861908f90b6e16a8d5d0fde08d416e85330092144c0c78115094200a400d82db0aee168c23784ef2626079c0808d5708fb059416787c885b70b546ab89f108fe4d22167c8710a790126250818f022a01b4031802900360b3c23984710abe16d42d184ef05b6378c6c18097085211f406480ff1b7e09fc6f38d8d0cd2012410b878888fb079c2148519012e0454036847d1b7e09fc6f38d8d0cd2012410b923b200a1ee417e82f70276374470c8db088fb079c2148519012e03a4036806305e2391c23e857910b2379427f84ca85b701c40368d9e859f063c08a84a100e201b4031802900360b6c04880431bc6367c6c185190852079c0dd80f30f7613bc237855f0b6a16e409d82cf0f721efc3bf825511a91eee0218091022a079c07987bd265513fe2e2861685b712840c7811500e201b46f18d9f1b06354428c842903ce1eec6df82db02ca1f2442984870cd2379a16dc06d0aee15e46f287e509fe063c0368d8303ce01c46cf8e6701ce009c2da93230eca0b6c73783af0562101c6d8911b1ba11eee25084ff03ce01b46f18519012e01c46cf8e67022a018c07f82f11c8e1eec81285770af20dbc1bd8de51ba21f9430c85b504024c8c0da876526a235ea3f2c4ff1cce03a406e801b0c2e4bcc2e1856d08ca179406081cf261114ce16e82350fde063c6ae811505aa04c425080e901ba01c4036802900361f9423784e509ce157c2b885b50b4627646cf8d8303ce28246df853305e203fc6a880c1017e0fac0ee85dd1bca147c2bc88f294131f9400d84a105ba00a423880e909ce18cc35e8e430fdd276616a8a091aae2762504c07300e214d44f8847f1412354e36e86848a67010c2e281151b06079c0dd813b0f721efc3e58533033a37942ee8d7a8fcb0b7411a87ef031e357408a82d500e201b403184ef09fa3a0c6a987e51b3e360c0f381bb01e64d2c3dec7a50f4640ac23e816501ae11ec3de47e59aba010c11a87ef031e03dc98981e71aae1f926a9c23505aa01b46a94e8380da02446a9cd510952354a1e4c5dd03550b461e482d09cdf1d743b080dd00360f8c96b4e4783ce03fc814447d8f8211f43d74805853e201491e4e1b86de47da70cc06d004a06cc0da922d1af50b3e08a9029113a15dc3dc82ce8f771f9c3f1902b113a11f623e816485bb08d49a342cf9d0604ea11ac2d51aba00f43f7818f059e386407c8e47046a01dc25584a700e23bf401e8115094203a43ca87970f7e210c3dd8533119e0b74785857708f611f427784fd0c2e3c142e284ca846b386c07c84ad0956129c01e81150942018c7b38edf00ee085c3ca8797046a1efc27e88cf1ee211ec04b87829c37018c70d84ab095a09fc79f4e1b83ce03e408a8e1b05e21e5482287bf2036233c23f847d2319391e25584ad1cde391a741c55f0b8539be07c803d00ee06ec0f380f920d5386625584ad1d8923362538f66859f12ac253818f094203a40148025059e17a42f993290bea18840d584e51d7e3d947548f610af2171c83342cf8b6a186425384ab095a063c4668f3f1ece128425584ad01ba01c400d8f0d1d8a38640d981bb1c8e476405e827f1ee20b3c76f80970a324cec7994e1983ce03e401e9102919b03ec2da8619095a12ac253803d031e0454250807100ee1e543df8f671e1a3b1469c932322be079c46691030eca3d641b781b526a23ac23f7c06d1cde47946e347bd8086024408a81e7265603cc3d287a120561e1444e825502c508d606e8029003611c406082dd0c8a)))) (q (q (ReplayFast.packedGroup 6 0x486493992a896472f9c5aa8aab0d1a48641199274963f04dc5af8ab517ca306419a8735243202943178b1b902e207c3c687df27512a5e95984c5152e2a665918a99168a2d2422380a50c5613ec42f88a310ee192c346868f169a2c6c2d58fbf166d2a5e95984c5276e2cf43168b1f088e2a5c05284fb10ba22e474dce9b0d412a5e54d8a95236645443be84e727762a5a58fcb2515fe46cc8a8877d09ce2c7c9ddc4390bd217841e590f0967b2c245a3877d0e4e46cc39e9151167a139c2f48439087643c41e38724a77322fc3b786cf0d414ede3bd8aff16122a5458580a5088e1a349dac4fb252e4aa29d9c6cf0df94ec602b80c4a75f08cc19a93ad8746474c4794e6f8bde0f9473752cd88724b329d5c13709f6217c43288770fc215a49d4d1b10a8206542f053a78baa207a9d2cb93074230729d1d3492366139a9d0c0a509f54e7e2f0939d8e2a1d92593c5e9164d4e6e18b8700a71b08cc19a835a88ef2a6c5a3847716494e1e3a58d7a88ef02942238477232948ce8d984e7006a413e82782b2a36714a437c424d813e4794126931909ce00a447a8700849b0f8c8f29233049a4e349c3915f236647629c4c33527114e1e1f191e5246609349c6938723664d929c3c3e324664e34262938323664d849c39399a71e4e463bc877b14c14e1e9598137272a4b947cd8b65066a4e449c38c1ca7234e444799397a4e60d6a7cdc1370efa32bc5c6862f0e720cd41d09041103a205c45f878d0d42150c3678f9b0edd4e5609b87790ef62d7460983350e6a4864317881d102e22fc3c686a10a861b3c8668bfca727229c454882110f647468e8835aa72308c419682e2a2e70e9c8b951b3813e17a497184e7005223d48d982e6a71b037c075832709ce0b9c01180bea70f0cb412182e2a3a31c342b44e9b8d9e1be22eac87b0ad50aa694b84fa849b47941f1824d0baa3a6c9b3424da3ca0f8c2ea91d10e524e1c9b291d10e524e1c8f282a9049a48cc262829326c24e0c7bc9391271e04dc9c9877d195e2e34317833507424e34353539398422d9431783350d4e22f440d904106b60e7c118832d05114e463bc877b182629845ae862f026e486495b86a6a3a30a4c8f29233098a4acc9c18e9b23a24d969b291938ef2464a8e8d36123a24b948e08137271f2a1c3be8a68a383470460b8b8d195a0cd41d09195271b4adc1ab51c18efa4702972cbeb0efa31c274dc3e30bd24e1c97287151d3547463bd877926c230445308b5d18262f8c8ca8447026e0e8c34691d11179470660e9195088e470445e538b8cce0dfa9c4c23106a90936126931f00660b3496984e6849b18c432c8657049a10b47d484e6a70f17a42e853858ab6069c2f052c58a6a43ea2eac7270e7a4544878876f079e1754962538388024e063a38772a6ff0cb4380537d888e3efa9bdc7490d014de6219852509cd48ce2f781a524654dde4988de58ef6253a11ecde50ee502e647a80b9047a0b8a05cc8f5006e02e41734a01826e28029bac7450e494dce19686fca6e3050485b536f8356038401984ec935717dc23389aaa6db27444b083a1003144e64db8955227225fa895c1a7055217dc8958037016a4dae233850ca6d33f6c1e25367a2be476299bcc0f1842305c6028b650a8a4cda9b2cc230efa32c29b0d36126c71de43bd8b06a6c32d043be8b0ea6bf2d343bd8b0ca6bb0e9c5fa535b917e46529acd25f0ac54d5e1d383a316bd4d56098835681d300a407484eca6a710ec276535191ea1bf29a7cfe321f94d3643d88a6a6971d0c3455349887610b432b5347887e195a9a1c397267704940d553379eee0cd43178fd0a667238440c887506ae1c342b2532ba66e15924f3c9e711794ca614782cd05193e7e7cf8724a64b00dc1a593238aae1c9298cc73d22814a8e31692a325553f5e2a291911fae158a971d2e3228105ce2ab817323854c4e08187aca5cb1dcc971c7110ec94b4e29486fca5930c3495f51e9a3d23052957d1a31fc64142951d1db0d4d32163be8c84a53304dc8f65289888a3efa53fc50d087e29fa91dc77d0ef632c259fcb0d0efa2cfa919c5e10e2a1742911c3a1208148661d19040a42f11a4126865ca423116c2614a7f8ad6158c09b85430b5229fa902c8c5117947a61d38cb0a3cb0cb47ab51d999121dec5f851af98ae1dec5e951938ef630528c6c445244145ce1d18b62a2df4cdc2b5516583fa06f28afc77d0ef22fe28acc22506160ae28a8c73d0ee534ee19582ea99e733cc69d861d1a7144e61d18018a2570a94076511b8e521d92881c0fd25c542a62c59216a02b07bc80a504983de4122848c0fd212138ce17990a89c3f38cc70f50fb88864a62849c1030645422e0349232a0d703f490c43ff85f20ffa833c52d22b135b63908d6c91ab1ccc46a4fc5807a01da7e0c04526853e26034934c9bab12b46ea4f6783e24b4a7b2c72b255d3d8607b90fa9ebb0c1c8504f5983e645927abc6c50e013cfe07b912a91c7040447148dd81fe237246dc51911b5236603588d8814f00ec0534e898bde3a226e8c5eb1ba113fe28884fe9e6f0fa48f44f3380864caa78cc5fb26313c3618992109e1717bc91148c981e22322782c6bd23250b4618682d09e030f9c9444efd82964a8a76fc6ab1f893b6e1858f889d531b1c35d86c51d523b6c07080c301823a0c01184ea9db7) (q (ReplayFast.packedGroup 6 0x18bc19a90f8920f17b4394876511f2282c3678aa327064acc2628907146a2902527c62f20c929063bd8a9114a62a0451cc62f0e720cd42a19204920f17b450586ed27064acc26a809f098a28dc3bd936d120e3e6a51bc1370e521d948a88fdd07960e7c2f0871f0cb2195c118843f22dd25162f687290eca282c37684d5013e251451ad1511fba0f2c2f0871f145f196450ac27f0e0125169b09377120d23e63a289f107961dca2d5c3c70bda2a8c9c192b3049a16ac47c8a4514722a2c5338a8f14a208cc3158a85103a22944058651087e2c9a47cc5ed14161b3c55192b309aa131447c89450c5a1a8445e88a3142a39bc5164a158ef61df47378a3b146a28dc2dd8a71145d251650586cf15464e0c9598a89149e298c3178739066a1dec3508a8d117a45448788b45118923e604f88f9147a1dec3be8a47148245443138f5d0e0116ae1e385ed14161bb455193832566135412684c5128a04dc5c78a1514fe2ae460f8b63046618ac39c833506b6207440b88a50f1a47bc2a1868f0d1a300c5ec85ab184529fe09b93830bda1df453f915121e20f2c2f0854122c616fc5c54a7f8ef64d945cb8ae30c4e0e8411981f914ed285609b9383183628545c8877d244632ac40f862710f6462453f51d38c561ce4646c33521a6488a5c7c1370bda282c3679383256632348a890f1079617842a08b8f23a630645af862f0e720cd4902d2050d412e3e09b9383171e474e31689e6971f04dc9598b8f22c71e449114b8f971e18bc4f3c9e70d4142be19a90658e721e32646c13725663234832862d0d4222f440d88a3215e2aec9c68b64a15f04dc90c8e6f1539419660e8c1916be18bc74dd2bd2431323609b92b30ef6323431686a1117a206c4519223154a39be1198a96991b32cc9d28b930c5e4af48204a0b8eea1dbc38d8711235a17824a2c4d5013e282c8a884030b7e25144988c6e99070cc438049458efa027c4a28c7781da0cc47ab4a0b8bda13549b08627013e4ddc50586ed18df2b2c3804a0b8eea3d7437e44698cbe19642348a0a938700644e14c67866a0d525bed0650e012d262f6845b1692195c32f83e5034a2de63908fba96e71d2c1cc4b4988b6143432b878b0e424844039872908b6143432b865f0e3e1c6402b9162964f3d5c286831701420b2a568cb8d14962b6a565c33101d92a8e1f281a5273d2a5e3169221087e143437c870101421b3c18b86a1237a0b2a53cc0b30416077a53bc13706ba45bc40f843f0fbe143405081c294eb1d4c3264a718d1e4aaa526c331215d28ce34992aa90bf0b048ca43c7849a13149599383152e4e8c42f83c7146629e453b8a4d14b629d451f82330c5e2a1440e88a5117e1934350868d0d9e29ec518c73d0edd0f1e12693a310be4e0c51883c715a2319c5be8c8d17ee08cc0528a85103a202c9cd82ca878f4e0c26283c717e62ab45ab8233066a3a6c40e8355073e0e8c7ee8bf8878f4e0c262877b078e1df453882331d3620745428b7f16e62de2542c33507420d52538cad316e62b2a525c335074208cc1aa43c7991e1c9c8d9873d22a2139c21c843b0e4a0f1c87885e90efa320a518d3a310be2c043bd8b2f0e4e46cc39e915109ce10e421d8725078e1df459390f090bf093454b93832566217c5518a3114e228e45478a511516299c22382330c560cd41d091d30ca128c654b9383098a31bc5188a6314d228b452c862d0e7a08cc3b788f30d9e4a4a518c4c527062a5c637877d149618b45188e9b150a08cc479889f11721a84367876f0e5e1cf43a28a5315020cd42a188d0950b28ec2df8a3494972a5c5468b73150928c63168a31149629cc119833507421cf45a4835498df1dec5318a2d16eb29649d78a4895472a5c51e877b0efa291c5b98a40952f17bc1f28e6f25c6284a42fd2b3049a131454b8aa310be2fa455c8c1b183e111c11980a50c562b6627d92970ca1217e2629383158e04dc3be93a916ea111c56c80a5275613ec2f4885f1716206c9114ad995c62dcc56c4b75a7064acc5ba8c7718f631bc19a92230e7218ac8a885e910421c3c8788b458a822d129d4ccb516e632aa563c74f158e1dec9b28be9157217a459bc447014a4eaa563c77b18352a8e1268a97026e4e0c2628b3715462b1c9d493b98c5a2fac5aa8aab0e7a0cd4119876f06b61b3c95ed2bd10392b1e2628ac72753111c74d88790ad53a6e31688bf1d352b1e3be862d27064acc2628ac7046648cc39391b30e7a139c3b7843908761b3c39286a1066622f495ac81b06b548ce5bb92e518f20cd41d0873906aa207440b88bf0f1a1a842a186cf204231aa563cac9158e2dce8d991510bd2139c8788439168b0f2c2f04aa3898a09349c18a97166e4acc5518c1d18321cf4317876f0d9e1a8445e88c31182206c3f0886316892a8e26292b32706093454b8137166e2cf455180a50366027c58d9233236645442738403006a00a4019802301da0944062815d1bde37cc15e8b6d866237d258dc137274a32cc5c98f9b0c5e1ce419a90410bd22c6a551cadf15ba2a8c39e862f16912cf695a8c75167a1cf45a4d3b910392d1609b8b3d154602940e184fb08822d1460e8b5f20820e7c7ee4b4583fa488c5c98b6d0b762e1a551caa324462ad259ecb7324462f9259bc13725661dec9ca85e9163e18b459184472756029455b8a9d0d1a) (ReplayFast.packedGroup 6 0x2fd431783a3049a2fcc3468a6523ca284a532c73517de13a48a0874517da151c6b048f9849a28ec11e9383038e09342628a650d8a479447c877b0efa323c5698c89046617cc4f4c9e9152d29969c184c509d2450438e872f0e8a1dec6408c8f16fe31fc31683350742151c46b870f118a223c41088bd0b9e0d548ca819504660a4c7d98ad2946b0d0c1ef423d9296071e1268a3b049a03a404f81c722a24c642018c7709d1071e11e9383049a299436291e5146a17cc31381f9038e4b8c1f2935f163e308c55c8c1b14ce45cc5384b1f8ef62e5c5718cb5163e2a4a538c23314ed299611e93832566093427491410e5e1d14538935f14ca1dec8b98ab91836307c6068b63046618ac2a28b2d866a4c1a532cca1196e2e5c65a8c7b0a8618ac19a9280946b4d9411ec24d047a28d436285f323ca2992593c545159d2c7e11983a114ed2a3e54792a89637150c567c44525562a3e93e88a6946b093411e84e909d603ac8a0803500661c7454782b3146a189c8d9876107ba08340d54a358ec617d451a4acd888e1752563c545156f150c64a4a8f849a29c62748a398d8e28e211ec24d047a28ee3618a3a920f1b0c9d1423d849a03a404f8907047a454498c840318ed08f612689070d8a4e0c95980e9013e13149b0823d0e8a1dcc8a0876f080613b436780ed085a2a6456685ad148218b435088bd11462adc6108a7117b5290665689e78efa307211ed361049a241c8f29383256603a42628ac709da2a7c01a842d0d9e1bb4159823d151e18b435088c1111e2b344f38a81150e3ddc54149e7826e3e6c4f38a4118412b369ca9390951f2a2c5478cb30e722e4a563c6c523652ade3be8f9b150d08f636283e525aa08f438b8a9913b52a7e276842d006a1b14074809f0eea1dbc201871d0e220acc07692d526de1bf41ee81090ec6143254cc5fb1fe1241e9c192b3049a131427484eb01d6450498c80350e3a1cbc3a29361120e1d8436382b307ba06545478a99266e4b943be84471fae328a54cc7790ef6301c5448be2951f2a2c656877d266d2a2e3bc877b18212a262238fd690bf218445f88f310be13ea53fc545088a158a532c6272366071e074809f09da45fc011810703a64b5c0e380bd0e2e0f7496483d894a3017c2394a45888e473251fc26b270d11de8d9847709d128ee9a491b309d928e619692d2946f041c05e4a3583560f7223bd1b308ed241e12691b309d1219638887130d0111de276917f0be6189c878802303a50936262824d0eb21d7c36386c30d8a11dc9599383120e256c51a8865147e284c53d4a35965a284c6494865a566252c5098c9116fe31a45698c8f17f218bc11980a5150a219440e4a138ef62ab45f98bf516ae270e119868d066a0e8c982494b965e1dec5804865901622fc16586a1062e1b3c37f4477849a1b1436186c70ebe1d6426292b3120e256c23b886520b22b1c63d8cb5166e2b8a432ca99148911de12686c70d8a256c3af8759120e4e0c3618477129621944e18a8d14e6294c534823311e627a69398a8493871dec5ba8a6292b71d7c7418ea7142521969c186c50d863aa491c86c70ec21d7c04f84c512b62b2451d8e83034a07844328293026247024adc6c70ef61de451688651565252e3af87590d8a241c91c809f26c22194523877b147921963af8e8312e63a8223bc24d0ebe256c1f787590d8a241c9c192b30d861b1c2628477026e21944a589c30c5a08cc59b92332771270e09b8b3d183a029458d494b826e1dec58f862d166e2c8a432c13710ca2b7c5648aa515c22aec3168447066a488c39c83a1103a205c45288bf10464aa49c586a090cb1dec9ca85a9146911de95986c50d861b1c3b0875f12964edc9b08b25168e11dc0528447052613ec7348865032a46da4adc6c524721b1c3b0809f0eea08f429486ed1c8e03b24a5d3b71535241e39e915126321dbc27392c1087217841e887248f230a4c8ca45d5826e4e4c91045aba74e41021e5c5d5114d0f1e1358684849b027c12683c709b213542f6938514161b3c37685ab0f220f2c5a4890713d22fdc0768701021e189c49ec77d190d241e04f8907131a31ba483d2b32706241c04f83a1138603b449e8701021e189c642493d8742270c04f84c50c5e1a8445e881b150a08c42344907813e256c63743cb878e17b43c885ab14161b3c12684c507962fcc5fb890915590f2e1e385ed0f2216ac50586ed09aa093404f83cb13d231ba1e5c5ed14161b3c9c192b3098a241c8a890f1079617842a0893d066a28dc4848c8b0c5e252a51bcacd159e18b44a5c739240924f62628a9f12122dea483c4c5127a241a4a2c71b0ee524f6484877b191d242631682330d42476c54b49078ef62b4a47cc77b16fd1e462d583c70bda282c37684d5013e24f463745ab878e17b4551938509b2093404f85ab1692241c4a587911212299c3bd894515251e46394876511f24e0c09b8a3714722d8c6018791184528e609b877b172e328493192229297252c9af89459fba285423449078bda1ca43b288f914161b3c5519383256613144a2890714a229745328a3914912946394876511f2282c3679383256604dc51b89e71482300461087918a861e4490c4a41866a04dc31787390d4222f440d88c52432150c60249e796c22d64317854313cd28d609b8abb156e2a7455792190e6a))) (q (ReplayFast.packedGroup 6 0x4d946a18b65137615141a484c7066a0654506843f1fad28363619341257a1ce4610434b8b222e3419a8a0d142232ac1f28ea10d860d240ca81a12472222c40d835504622dd432c863708c50d26361920516f20d241a5846286af4d942c88c6f258a15143bd877907ca2d746428be30d860cd439a84c706ad4b2637586f8a58b1dec3bc8cab17e10d5e95e843f06ad4af65bc8657032a18a47e88f82a56b123c9bd528b8d864c7a8b7c6c30cbd293e9b08c6f256a293c3bc8b2322de15143be877926ca131c9458bdaa2df1de49724a4fa56a31bc2c88cab22de2e346388c5722ca328c65883350882018c63884c710e63f542e585fd2566293c657516f8ef6301c3bd8be316ba0cd41d1877b26ca131c1ab844117a50d5e1f280631fae21e443e819510c220848b784fb06ae0d540508131046207843af8658a56b32ac8af8cab23b14a5e4708754a5271514949528b888214d49455293888214d4263928b8ac613e493ec86110f148e6638916519463e0c658523383ba078408380c0a43b15147c14edf804200d4237459187ca1ca41ce8b7b0e8e10041a1938325b21bac76f86170b221c92908c053051548168b78fbb0cb1476e124865ea39b184478551c188aa19728dcc3a716ad46de58383a515e146ce22d8656a35b0cd439a837ea2df1c8431b89c2a2cb328c2a28c88a2c715a46444aeb965e2c041d28aeaa257321475050f9803224da156cf6507ad08be013822f055a03b2832c4970d09416604d802d138503a607485029ffb091c1b54ff187b20f6c04e8f649f37026c04e83da9f2f14bc30b4f8781c2185a7b2c349069600da754c09b01320782753c7350e662d62750cb8d0742305a74dc30305652e06399873517010e761a184010e8e2a7c1ce4e838c2e39c629787709cdf0f5c76f87249c8f119421684e69ac31ca41a486370e4932ae2fc8c8787ca49e2386c5410e1a4d542ba4b798cae2de432f4c8587460e9c5ae4c778d0e1a0c296849698df1ca436492d4972306542e74b8f868610041ec4b8b85262dee1a1840107ad2d2621684ea967b220c4454b3780aa02f24f4c0e90b6a02e407485b926c9242636385d0817303a42dc80e90b6a02e2154c71d228102e69b080b9121213ac01984e9270645043a281750e3a4acc154842d087203a450589e895a32b5c6078a4b170928ee5688c1693d313ac01a84e901d609c40198529035627a4363937293d310b421c8023006a131454b8251138629043b185750b6e062c97289e90efa30849628bda93d32b6c5c68c570466110c7384909a6c202e407489090e36153c8a084ec921302e415480e90d8a1cac2fb87650ba228ec59184c52706290431683b913d21df45b28f97066a08cc48487dd0d9e222c3b78f770e8a30124f4c6c5182e2b6c5c6823313d12c8e651877d181d2c7e02a810901790aa61548b36953f11f41eb4a398bee02dc9b549c387ba0f6418682b2855302e407482a9138613ac21c842d0b6a4e44505c5f9029a15d2483c3431ec90aa605c89c309d228e405c89c309d600cc0d984e9035610b421c803501d216d407589070c5a131415992b32706450438e83dd0ec615d42db81310ef61de48d78ab31646029415449c381d216d407485f70d8a241c316872b25664e0c2e8877b0ef2304c5598b5d0d1a08cc19a83a32515241e05c8906927b1c841eb490781d216d451d8a8a8fbb206c451835b153e1942154c44305524a7a0decf870ea902e64e18907127a270c36180e90a9a17ac2f08195270a374404f84c509b213542328575268204c40de894f161e291c5a580b90c5e2c7c5a091650fba22fc5a441bd81d217ac49e89c30d861cac2e884650a9a17ac2ba86c31ba2131458f8a0b037a1df45434a0b8bd61b0c232854d0aea04c49a085e10e5630843178a0b167a4e0c367871916ca1a848dc8335117a08c495a41bd8bd61b0c232854d0aea2c7c09885e1032a13143be93410d862dd45bd88bd1186206c3f0835d083206f25bdccaf0c5e2d265a486a096eb1b0c118865e96931b3c5054a718c6e08ec32c493d93861b0c07485eb0a9a027c2628a7109b21354232857502624d043bd8b49127a2c7c3bc93831826282c5ae862f0d9e3a6a49ec6c312792d26232854d0bd615d42f086c3270a24c405c8b1f26c102e636183e3225602e259ed1ad0ee52c7e3138ffd1f3129c648389c381d229c44e18b1f167a2d242f58b7b16ea2aea5bdc5eb0b6a1df456d8b758d8a131450586cf12112d260748dd1138616d49c780e9167a18b453889c3163e13145a48beb157602941198ad9088616dc5ed4b4981d216d459e862d14e2270c58f84c50efa2b6c6388233014a2b6422185b718ad2d161d08aa4967b03a44e185b5148128fe1d78a3e938703a42da8a71166e1dec545877925664e0c5598c1313862d7259bc0e9163f16d49b04a9f887e04c42ba4a718d8e24f607485eb0e56174223bc74b0a7909362f5854d038f017c02d857481d329c436281c701d2093454f91e517ee11dc49e4a9f838e03a490e4a978d864d22538c1c701d209342748a712632324a538c0e9038e08f63bd8bf681d329c411e824d0d8a46cc074809f152e1bb463b4a978d8a46cc54f4a71a3ca08f2532c6c30df108f612684e9263208f247cc71d0d0d08f60e3824d047a23e45fc8a3b038e4e0c5ab83352566) (q (ReplayFast.packedGroup 6 0x2a647d151d989de08bc1f28ca9190232543168543260e1cb459d8ad1235f0e74878c401030a2a7a568cb85274e2b421ecc3e507b20f747e3920b0c1e3742757c1cd07ca17d48784e89888a3a0e3478a8e9ba317d44b9876e95474db44db4a3b8a8a151c63f495b803225fa117c1cd07ca41642fa81a50c160f644e18e891546100c013895b1f8e4e2c07641cd845e073451d92f3151632b2596d2bb1f0528ee3bc8a3b045f4bcc117936494f34edc1aa422f94f21dec8ec8dd1045e18b47578e8306861c5c19992f322562acc962823326920d54596881d114a4a7c2cf91ae94f33abc9798dd11d060cf45a08a79045d37466e8822e9d5f3abc9799364a72f08cc9cb92209d5f1de411785a31d5d4e1622192e49d5f08bc3168e8306861c5c19992f30efa30145b292c525ca37449de8b229ba33a0c39185f907ca37440d285e50c2605342fc857503c213f475751d99d060cf49ea4e83a5e64d9411793b923b24e14979862d27b61dec55982330b462cb63bd8c071d062ff42a38b2ca7b708bc9dc91d9270a4bcc53cc5a3194618b464d8e830a8e29e2299c63b0a654f6636284590a053dde39a8f76a3b308bc97991d926c14f5e2298574a70b1de49c253cf90e21fb29c2c22f0b464e122c8c5fd0b214e169e785c51d064bcc9c293cf26ca4f54117872b25e618b43be92c5180a2d94972833527794f569799360a7a710043a38a9ea7a3303c1d08b84a79f08bc9798b23277306941f283d90e5615346e8876b247d4e1611791d987ca05641d98366a2cb08e4122803689171d2c135863b09161a1a074c6c501d2140c8b1c5fd098a172a8afc74d075e3fca7e6c6c50a193ab622383cb11e5354695d9194845f08bc0e68a8b045e28ee0e692f31481217e80491ee845f217c8af8d5122be3ab451d885f045e473497983e526ca1dec9b0862d180e08cc2a28b2d073a16249c14b2d96ba44ac39a8b2c9aa31dec5594b8ba0b614e251dd15f25e6476242fc22f239a457c3a292f31912328c8b2885f25e632c43168a1107ca35445a087710ee61b3c37685fd1f9a06542e6888b111a206c45f8a3b17161a8a6a8c72d1aa206543b892c50d9e4e149a4485fa2be4bcc658862d191208bc8e6916515b610045c6885f168208cc51d8335103a205c3c688a50e7223cc65792d518e1217e8af92f3196218b4644822f239a328c56d83e50e5a4b149a484c7088e458c0ca919111162234451885ea2c70cf48b28cb107ba3eec149836b0d4e04c445e887722c5457e3bc915ea5ab1b149e3515fa5e64f34979822f239a457c96a8b230efa15145878c2304664ee456793cea7734f449dc8beaa7a31b149e38c210d1e4f3e2d68bdaa5ab1de496a53cd8efa2aea96ac33d0e5a473497983e526ca1df459192c525a94c1e9628c6c900b0bbc4025037820640da7bbc33507461e3493f864711be0d54324875497030cd41d19306845f4bcc756822f26ca47649b0862d1eee44ac9e6877b17022acc5fe8b5d0466150c59653cd9936150c53c4f7787ca2e3c0d28e8294f32e349d38a3a845f3ab4979915f1a864d943bc877d26c218b46028543045e303c7418b65066a4e6c7bb888b098e417c972819514f108be2a183e5034a08bc5c78beb16ca111c19a93cb8e7649fa53cd2c50e2e1b142fd83e507ba0f6453c92c924154f1e37286f8a73f0cc437f515fa5e6457a741c4010e8e3a0c9c1422fa58a1c5c0d285ef27160f9482c8fbb07ba270c23e822d14f208ba756d2f307ca1cb419e8ead278e4d94962934923b24e7c3bd879119454f261d98f36a73f4e7c60a5393914221d472a93930ac94f1e756833d0e5a4bcc1f2915f0ef21df49628c0f18464b563c88beaa58b1b1496a4ead87ca069419e8fbb1f56270c01383dd08fa35442f7872d0eca1b1496286130eda482c756833105154f162629194a787497c2b453c1a6aa4882750cea1102d4efe39d833511ad4ef62638f768aff151c2bf53bb84664ee622388f32756229a9dbd27324414ebe2238233150a207c9d5c87b00c546969a6922089f3469427c4f778e76151c7bb47938f26227a93dd27b0ad14e162639384a753036444b8600953f0d0c54f8d7aa74f1cec9d1c33521a54e7e603879117c5073e05b81cea7370cd439d88c4a72b06540ee4fd190aa229a7bbcfd11eed4e4e098823106d543c636290f0a62f18b4351523fa47e270a164c233262e0b249c7c80d11511c3638688d2a71b08cc946538b8c2613542f153878a524b342765385a3224dee95d86a085cb01cc17253778ad24d3495453738d1e47ba92ec5f9034a49729b7c4c709f1319e1198c66a6d70ed47ee4791898e111c0318fd710f2065445f879107b915764e183dd006215729aacfd5113d4816380828109853ff621a849e8abb00d42ae92408693111c54741cd87ca4bcc1a4833d24f248140e68ffca6934b949a0c77b17c53f2e19a85451f954cde19a93198e6e4b8e2a1927ea58b17bc0d2895b0bc548163619204a57b1b3c2fe8a30a47315549ba4b3d967a3dda838c52709d13a867ea85cc995748cc02c81e0990f17f435086cf146132161db875696f31c743ab4b75831e41c21a4c3490bde321a527c52709cd28362208fbe86930d249b045918d9e1dba1a4c34906af2c8c3bc834b8ef6301a1a4cc6f149e0d5c2c8834b0efa32ac1f2915f25ca) (ReplayFast.packedGroup 6 0x1bac87b54178ef62e5aa0ac4d50bbd504e18490a0a823182c313540f8ef62d8aa06c05900ba0762285c099013e142aa02c09b013e1792577caef280a2c12a05c16d0731502613b8398a80f0ca437486fea80b0e8c5ad4aef874e0e9457754038dc61bfaa00c74b04d631da9ffc10501814ff631a84570cad4fee0c681e2a7f30a6487e4ae7874a2b9a8dbd12b236d2a8e32f86590c6a11ba496caa3125a0e9c89c4eaf9d5e2baa117c77b045d4fde1c982730cb21c8438c8396a7eb26b43488982a7e7063c0c6828c8cf719ec39253f18316062414753ef8e961a1a9f6c54d0aa23fea9f5d1590d061b7437482b8a2370fac36185fb22354fa631b8eca9fe300dc0d08ff0a7cf05bc09753e5827a42da193c2e905d60c9c15c423f849e08fa9f1c6e30d654f8614c82c4a7bf4adc35153dd87ca41629ddcaff08822bf2991c6dd0d653c463a493229dab026c04e83dc9da3388c76a82bf1da13b2e36186589c3f387c7888e2d05863b2a832c09f27753a0e7419064952f2a5c27353db85320efa9eac05f0cad3d860238f60a797087c15b53bd867a0d9a9ddc42d006d4ee62758635085a19729dbc11502c94ebe296859aa55b10e4272423f87d208fa79ec52b093135662bc8d589e770cec9564dbf9b7e3cec2538f3ca09317bc2ad81a320924eb652785e4a09317bc82485e109ce068c7d44ab794762adc64053ab82121c0211fc23f260e050c1b353a791721a8a9d1d15d03252d36094872495f72bec14c8b4ca6b312a425a8dc2a66b1d34991532d828600da983c33f068200da940c34525014a7e2a99048a5030d1c01b527780d24cd292cc74d0aae0d1c39251d98e9a3fca8dcc0bb24ed46d60b88392a35f052c1b651a58e460e528b4c12102461c9287cc20b01d943c62fd9168a09317bc2ef4e6984364122637c3eb0c661b0415586b318de06942f78e690eda0f6a637cc6f0c661b0415586b30d6e14a4272842d0486197282cc5f50ec93dde2ac84e689a73e748bf84d31f493abe8dc874f07462baa741c7490d052c369968354817341c405c4ad18c5a4a7a3c8c2930f2124b649690f9074a24c254ec1a50bc91e4626286a68c8f2b841198b4a81d307342da80e88c1310ac24d439d8c5a1a82117c01913a103a607481cd045e1c8c19e8343073a1dec5fb86090c8d0e761178343067a1c5c19980e90c5a0e743bd92c50f222b4458685451eee2a749dd8b54961b2ac45ad8be104664eb2568cb0515ca2bfc2a2873525011e460e687230c110e76316822f067a1c8c07481cd0ef626443048e82847b08342fe92a4845f03a411793c9073a08f43c8877b0c8f2c346068ab916c608cc8b983350a8a1cd41aa881f0c8e4eaa3c8d3c90ef60e741178791152a2ac454e85451eed1e461ce822f039a0f9482c8ad10a8a1e448788f7712aa3abc5aa4f778c5a3dda878caff12623aba568cb0516b62b441d18f0b866a4e3211ec0e91e1608f21cec3e507393c2e07483e520b208bc9e4862d0ef63a0a757d2c50d8a1c449c593a29d0707341f28b0117de2ab44c682331d5e2fb4399854717022d5c1cec39d0e8e43c257bc7451ba12b464cb868d18162b2e95986e51ff2183c37f84031595249e8b2836487b315142a18bfa81d303a41ec89269407111c8ec49278e2e4b141a1833d0e3a0ccc39181cd0c12280c57b8ad10b52249a568cae318f632a45cb93af1845249e3168ad10a8a3a0c56a8ac9124e2a92741c5450c5a08cc744844716ee2fac9b68c6a95ef2c945a68af71676111c316854524fe1cec39c8b3902662d2a501c1cd13d627bc5978a030c1a3742568cc950a862b42501cc7f15a6324c5bf8bf9190227762a393a6924f111c9e546098c16288a074c1cd07ca41640748e830c12289c75746099e1603a44ee8e83039a16940e6860907ca416430690210e8a280c2a28791124d280e2fa8a0312e53c2e0748e83039a0f9482c89eb1d5f17d43068973204118263048f0a93bb27740744e89a34a018a741c5a7039927760e683e520b218343a285a52706169c4ee8dd115472a8c4a749dd8e5a4b124e4cfa30c4d15762a18e8881d30f94074873d0e8e15744e48a3b13ba496463f8ad319262fe49d38b7e93bb1cf42ae89c907ca27749e48eae93bb1cf474149c98e8e1cf41178c0f1952320456b8c95170a18b42a1936d139126fe2fe91b48abb1c4496240e987ca03a41ec89dd147615744df91af24b349645718c2318f62e5c223935914954966316879117d62b24635936d16ed26fe1f28c7f15a6324c5fc862d26da46bc5bf455d81d20f644ee8a3b045e07341f290591d063abc396855d032a49641f28791088e289c2b18dd1137e21ca92cc9e11ba217f42e6888b10ee16f403191d9888a30c2757cb250f224d7a741d3c9165d27761178ca919022b5c64a8c6d0c5a150c223856310f22294328823313934f2459d49bf9faa4962493d2b31ba227744df89c91d050f662df81cc81d308bc1f29059039a3abc8ec8a3b258a1cb43ac83d901d24c1c0e6938b2746289c493896113f64e9e316936ca747374430780ed01664ae29c5c4030dda1dc29b6c73b2746292a074c1cd07ca41648ec8a3b258a1cb43ac83d90bea2fe46118c050c5a4c1c5b2873b066a4e6c93f888b087e03a2983c3e5235d0f66597894f07b206546e885fd0b9a222c43b8063087e))))) (q (q (q (ReplayFast.packedGroup 6 0x33ae69c8d0319d6333c08a816701fa3eb43cd909122e24bfea708d34a16312ac69a484193e6253c1a983a3074e2104140827b2162340a420c94f07464bfc69c8ccf01fa3f143ca87bf1082060467552ff929e0e9c1d189f306a642c41398cbd19fe03f47e287950f7e21040c08ce2a1630e7c38b90b123b22d4a858c7290e221c5c3498ff316bd34a61d08b70929f253c3a989f30b5a34e44f98181031a33ac667811501fa3f143ca87bf02ce4edc1b793af1a51253e393872d13e6325c4a787590df2504c08787110e2a06042d4859b0a5a42c24f9c7270e5a4bfc59c8181031a27cc69c8ceb199e045401e80fd00ee1e543df8167074a2c0a4f9c72d0e4e2ce43948b330d262c542de877913e54bfe39392ff29a20834a7652ff874e043c1cf87110e4e3424a698307287e265407692ff2281534e388871703020e5a684c3a319cf0e9c5ac4ce599ca34241ba8ce6a75f043c38887270e5a1c54a698307125a03b430a93af0edd33961b9837119c953b6a738c9aa9d7177430b4841822a059a20ec841083953a610b825ca9cf1df460254e58e160d52a71d0090c95538669894df80be532a03ed08300f9537609b8b24a9b71ca4393872d168e04dc54653b783e64edaa6cc7290e4e1cb49d28b46a9af03f48b854d18e4e1cb4a684eaf89e6440a575ceaf15d62dfc1d08bf8a9ab04dc5374941874e2502a69c7170eba038c76a8406a9a32ce4393872b18fe04dc54054cf8c2a4502a66c137150d532e394872b20d94bfe3ac8fa29d931df46574c998efa2d9241fc817107e2a1497f841c992f04c43ad875d0e4e1cac3968ea91d9227ba53ec77d193527ce3948c9713e6267453e868d16623262858c32921f2084a63ec75b0eba42c2598c75916fa1be437390f894fb1cac3968a7d166204dc63e54c98e561cb45f694c7960604dc52e54c5866e530e14c83c4a9831aeca5fc6df0df13d0e77a8e7d06f63d0aa5ec0b105d552ee39583eb22a552e62c38fa6887310e42ec84eca96f49041594ed78d9e3b5aa5ac6ef0d0143ce01090f2a967015406254b184861b2c32c54138a5e504aa57c08d051552b63a186ef0d0511de9408476a95711d42d88470a95300ec7ff54a780ca019c0358d68840b187410254a580ca03ec17780d8a9471d7c3b081dea6e315341a181a726e14ffe39585eb0ec9013e02793fe8f27151431684470c96131c3c94fcf9f7e150c7e754a18a8e499a8d7c639235d527e364865e8247047c09185e0a34b17e42ba5135875644d27b9c6dd22ed3d067a086691dd13db639687249ed70bf412f4f098e364692783c66928fd3a5e2908e969dff03c403c4e8f861e0ae2727c4430c95385e70b8f071ed619b47b94e179c2e3bfc3328f089c2f19a43338f6c9c1b38340dc81b51c2d383670681bb1d1d25b67278dfc925f25b409b892e9c9f39640db8e4ea93b286c495823312a5526e01f8078a93300bc238549782320592a4ac1190339524e92082b0a923149c2ee92daa91f149c96d548da4823f0aa45c12902e952260d49485803e52121e0c3390781521e04a80931c110c7610c82bd063952160198470869b00d4019834d0a0141760f3905d02c5520e17783229df33be4776837b1e813be61ba83731df152062928433093d51fe8c7848328fb0044a3dc0172009196ea3085e50bc2196ca3cc42d149d510e35e94429f13148c36d401b9f12006aa3bc68d0ce151d626e9184a8e717a430585e095d351cc5aa83a715d151ce1d283a315fd51c609b9040a8c7518c564546f8dca1a0285dc05f217609428eac5110a752de61da824716f20d943b091d4a8cb0ecca325407a80e101aa36d307006e04fc1b3546b87c20daaa34c2470c620d94a33c7610cb15196361824714e23e4432c83690862017409f8036a3f305648fc54638ef62aaaa30c71f0bc2179421d8a4ea8bf149c272545d8c721a0a8ead1d50ead50ae31688a5117e50ac326519b8672466c1f887d710560f02a2dc05f20c94a7e308929e9fb73f6c2e64ed185260b0476854598cda199c7a55457972a30841d08b4aa8ab10a428c806b012e07b43db87af10b640cc3d184cb053e065c0565453820614ea7ffc0651ffd5146278804ca89f3de433f876ea89b027418580eca89714642148480a893045c0f2819ca88f0ad4158822d0d61511609283c8a1df07d487754438c661acaa20c6df0d651dfe2f5877ea87f27ec1d38992a4b70fbc92d543d81f601e28cec79b00f1288e38e871b034a288c1f2919ca8771ab4273543992120732823c0f903fe411c03c543788be4c42a1ac07100de50ce3908719073150c619b878ca85f0ccc3c6499da5e62672a16c579119d50ae98b823105260b8a83bd0770cb94a6e22f929aa6470c3c92092eaa123144c848509385ea424a1ffc1ef07fd46be35d9322a1e302ec8784d4387d246ba54ec5ef153926766a1899ca7b317dc9ec53bd8d86476a90bc6cd242d3f0607a8fc0a6430f849de425780d2095a76cc0971db1409603390248a0f019c99045058a0e1d7c2824e3385e6415c40a8e32a2e312c40208078919f42442558fad119e0054002917080a301447f25429a7ba0732a13c32d04820a42a08c5e92821509631d8496a8470f9c1208364a8431b0c9e3541f8cae29c4231541d826e4152a0dc3e70ec9506602e846ea82f2d8c2df9416a1ef) (ReplayFast.packedGroup 6 0x168453e8a2b1376258c071809d005a026c51282710c5e35944be8cff07be0f6c4a987230e421d843b194050cb2281c1188a85102e42bc2a3877d24ae27fa6b2ccf907e219a46cb4cf9813a026c6d68cf91aed33ce97980e3005a33cc1388277251533ce4b18cf3144a33de31887430d0d33ce4dd809d013633cc144839f19ee0fc44be83df07b61c84a334cf39376027404d824712a60e8467b83f112fa439c1ed4ceb813202748c545a18b4233cc6754cf7813202747a0828319ed356e1f182e69a0b038c2034ceba5e6286c071809d013633ac5128ff90e861b9434086850e4209ec37d876121bd33de1708e1f125523e6342809d01360f7c6b688f899e716841d88cf31a0a2892679ca1b19d71a3c04689d4990b49c492649f5813e027479486691dc9224e04e809b080228d22d0c5a119ee224c1d88cf2938f0dbc04f809d1b5e36ac6da8519071a1db46b28db3023207b42bc85c70c0e4cfc8774893876228922d0ccf7190a038c0168271013e02742d088931b3a369c6d28665223e287a2d0c5a1112719a467545a199d6038c0168271013635c44498d630b42045c0bd8d5a8b4300ac071802d04e2224c6b181750aee25741dc809b1ae2027c6ce85a10eda36842e381f11b89168601580e3005a09c44498d6302ea15dc4ae8cff003a34041288d870b421704a4e489381c600b4138809f1b3a146404c8d45013635c404e8d9100d60394047811903da224c6d0876d1b2e0be41dd89c70aee27d430b85c5033e1f4406c80f71b3d27d63118d9f1afa03dc0db9014938f026c6b881ed0232027c6ce85a109423624a2545a1805e00744e3868f094a286c4fa8d990b4211ca4e3c9d50b5e271a6e2c09f1b3a10a428c809b1ae200bc00e819f0f9e1f5481a885b1b89224e04d8d7103da027c6ce84290a3200bc00e85790b8e181c44a8893206a21646e2c4810996128425284ef08e236626e0c09f013a44126d3cd910d3e36926c7c1b7040136264278fad02c933de67b8ff89a03027404d83e307b533de0718cf71fba34044a98cff1a0a101a6aac9d519e24932680ccf71fba34044b18d058dca0f1a680cd0119ee3f741d089ba9a0333d467b8fdd1456027c04e8da91b8a1b9434f8dca99ff027404d83e1239d33de1db8cf691b323648568f6699ef33d451586e501320274342827504f20b844958cf719fe1a7c6a38d890586369a67fcd551b820b0c6c74cf7813e026404e8d4f1da236ba67ac7430c7252d2642ccf5190a1d0c3728cf699f30eec6e64cf7813a36b404f8dd91bc21a0434f86391455321639f8c8499eb33ac9798cf394361a3c4ea924f19e300bc00e92712956130a676c5530bcd33ae9798a2488d31b242344ce58ec24dfa671c7630ec2116c286865f20723d5a65dd1df0a11325e36486569663151c263939b117a1a82587c0330ab206a48c24a7d813a027c88349c985d2042405f484187ce090417143538c22433209cc1310e4e1cac396839f10822c3c09c83a7129e0d4c4e4938f15d527263958bec86a7253c5878139074e0e8c42081310eb61d74393813706a62cc4a1f94c903c604244e4877917f927263ad875913910d4e2d4839f02624e3c0fdc77916b904e64a781fb0e4e1cac5fc81fb161e21043938137027230141cf81310502064c139875b0e521c4c38887170eba1c9c395872d0b523fcc2d6858d0b121a1c1a981e305b2015c75f803508e629f467990b118ad29f6a6c872717b611147e28dd51ba50d4e39394db150e29bc548868f19e504e65878353026e04e40fd8841073e04c43ad875d192e0774a688ceb14f9325e1cf8727192e4e3c6024c978e4e29f45c191ff192d29f667f8ced0b5229f464b81830b1232f468081eb20c5325e1cf819319c609ec1ba8cf494fb1c9c30f8b8c83f72104098839f161e339465d8cf119d629f41a98ced081633e41838cff02021d743ad81e3021204e464b8727271e27f44fd8c7d0a1e33dc25085bd011a326c0c98cbd03f618741c68fff1a0233d47d082ff1a0933de393875b0e56170c307862694fb32ec3ae884102621d6c1cf8ce519d6078c0848c970e4e1cac3ac8a7d275e27ec4e485c299e30e7c393872b271e31fa675c131271e534253ec72714f932ee6728b0f06a621043938cf119ee32ec53ec5ad0b7a29f265dc39f02621c9c9d78c47276e32ec25a8ceaa76f1c4438b818328114ebe38887171fe605c413b819299ef33dc20a8cec99cb2c3c1d08727170616a43be8b8c961f1c9c3968ce5167216a45a0877d0e4e1cb46728b0ea71f1c4438b8ff302e2347613d819299cb33944a74cf199e2105468e4ce58ef6339297fc447255133964208ce50eb6189c97f50b1999e42c469c52ff8e4e1cb49b04ce590820e7c09892ff19ca16240c94ce5873e1c5c396938f232e2b9413d818319c94e3e086806d0e5a0c1c49a861501d94bfe3968b029f8b12847e24cc385964e3c3284cbb997610546614fc5896612d42568d2f29be34ca675c4ab09624bfa598c75b0eba3aa448048419082253a4f9c09b01d9253e3ac8700908327cc2d689f3129e0d4c420818106de4ebc672827319c60dcc67c48419082253c1a9839f0e221c5c3938181031a33ac7e28273073225845984fc5997a33fc67180fd1f8a045480681669663325c39487270e562dc45c98b7f0d1e04dc5ca8b3114a5)) (q (ReplayFast.packedGroup 6 0x26ec67f8953013a46bc51593c72042224c36189ff12c6277450d441da4e2279404e91af145625f414c8e15140e131c95993c7204217f436189ff2942354450d43f38dca0a521dac29506371b1c9e342e18d9a3e3a14ac0a301ca00bc24f801d005a00ac2d292e081470c6c05183b11375028e18d83b1249a0a5467f80a305c20c6c1d8897d07560ceca11892b144a01d41da8a7d048e28ac148914f05320c5c48783f324e202944f243b585c22894051807514361a3c67889d486370b8414a8cff063625f44ba8b7912e21a3c2e0896a86370a5418d936b13750c6e14a831b26d60ecc071829505c200b413880a300ea0a3412384c88637038c14a8cff080e0b840168271014601d4512895f076a0fc4146831b0482248c14c8a1f250a1d5a170c29505c20fd61da92828637026404e841c85c3198414a8cff014601d404c809d12fa0c6c4b186e50d0a0fd4170892b1a0a26ec1f8857b14560a6420ec41d1c5915ee04f809d25b9107601d80f1013e027478f917d1e390b8604c809d0482508c13c82e087eb1c743908680863733fc4be83ab067609aca11868527de0a3c146892b0d9e18a431c8317046228ac9f08299274e201a14ad2f313760a5405192f300ea0c6c1968ceb14360fd420e8a2487eb09ac1d7828e86370a540518075003a00b418d874b04d64bc412883af05190c6e05192f312560a5404e8a250af6191453e831b14560c5c449897d05320fcc1fa84ad096a3caa2bdc0a325e601d4264ca1b083b1a3c6aa43f580761a6c77f88b70f3d0fce3178099013a0b1c71788070cca4e9a18dc0a325e6289453e8a2b0c5e1b0c14a895300ea224c4be82990df61b3c35188bd1186206c41a90fd07ea0fcc18d840920a208c41bfc3af05210c6e04f8099011e027478a8f131c5612b418d429581464bcc4a9896313760e8407184c9062e0cb4495829512fa101c1f8837f083a258c1d0832d12560fc41bf85a1140e06642bd82991d1a28aa2bdc3f1074201d404c809d1e2e3dec71682790efa20ac01d857b107d168670a924c883b0fc44a983a1013200ac00e81b3032e281c93289ef02ba04dc923841d20810dfe04c809d0136382c74f82c120790a5605192f309920cb4495895312c626ec1d0809f013202741bf83e5121e447c515924d24e238544f28a07014a131c71b8e311c7e09e413f8295052e38a4711803f22951326873925506ff028c979809d013e447c51589bb013224ac926925124e2385448789e5140e02942638e3f095a16f44ea431b8a3203c4a54429d8a8e42ba14dc4ad1cd90a2672d93e08147168450e829b0146168453e8099013a026c1d888f7145628944dd86c3065a24ac1bf8659053a1c8438c83dd12fa0a6418d84c904f60a141cc817d02f20a22264c099011e027404d88051ae6351c6d686650a3236c44e384a901ee13cc1fa83f30f590dfe2d080a307620a6c196892b144a29f4515809d04e60a044028299112625f214ec7630b42028c1d889bb05360cb44958a7d14561b0c51287290cb21c7ca028a07190a2794263831b053225f467f942905390c6e04f809d1b5e09ec4fa429d91260fb2144c96f03b2243a051c5a101460a24945827319ed0a2605185a114fa038c04c809d005a09c4144829d06fe34146be8b79063609fc2648803100a23e416089111226359448c48f99b1619a46c348059b5a19a46c844c99a0a02744ba895f135a287c491829907e236aa1bfd2f30b420a7405186c319fe0c6c13f86590e3e1c8476a8763280a1ca453e94290512027c04c8a2b125626ec4878a070efa284493889e5014a131c6a7431b8b42028c14480e3005a09c47ee8963144a254c4dd83a11b2a19a46e1429d865a028a144c09d01360a2478094b1050a1c8438c8fb305390a26071802d04e229f404e8281050a0a245bc8cff12c628ac495897d144a2574682829913760fc47a08e7b06ea3b8a144c6c30cb21c7c390871905120a763ab80e3080e00b413889631376254c4be8a2507420fc47a042898d8629f4394809f013250a476a87631fba50144b18a2b1376254c495890f140e0e843be8a1124e2279405284c71c6d028e2d080a305360a74682831b19fe0fbc97980e3005a09c404c809d12c626ec4a9892b144a1ce419a83a1051208c41418a85102e208c1bf86691d2238d2144c19105110f6e707896c8637026404e86cb1ab50a762d080a30536341414e8cff0772038c016827107de29f4675828b051e08c41cf92f312c6254c4958a250e720cd454284c9102e0c6c41183db02be0e021edc09909920f6c401cd4d0cd23512264cdbd0cd2364a1edd4a7013e023c04e809b07b619a46c88d9d1ae2358c15f82ef0a3207b481743dba94e027c04e809b1bb236b46bb8d9b1ad20bdc10d82bf03da0464492829f100a200c26487d1033d0a76071802d053609c405183ef0b42026404e8cff1376256449a89ad1fba0cd439c839f19d60a2c48c823106aa205c411837f0cd236b46a682bf1b790a6e2d086310e8651ba051c5a114fa027c04c808f013a026c67992f311ee258c51589bb1afa0f6c4ae897d19f20fc46ba8dab1a96373c6dc8d6705360a6414e80f50a3210a40f6811928aa036480984c70fa2028c0ce43db9376258c53e8099013a026c67f83db1a0223e44a9876112560e8498f82751b52352415f8db69afb) (q (ReplayFast.packedGroup 6 0x1db4703429f85de0af483f829e82fb15dc2bc8da882e707d40f58de91bda05f46d78d3e82cf0c4466980310256059c39293350e9209c20b3c113006600c42bb831100e219d4138836f02ce3eb43cd8d650eda05ca6b2c09b0a5a126407684a1011603bc6b24e3790921efc71a836f071a05a46f44e359f023de46fe86611a9e1212718c5151f2938b628b8e009c571a7415c4e29850637da489c06d1225388e1b7838d203a37a270fd4450bba45d41f281b087f3024c06780031bd60fe482383b9036606a2707c0ef20e5382e03a810f073e064c6e581711c0203bc0708e09230637f484284ab1bad3826700810f1bda03bc0708dfb243e45c425887950f3e210c43884ff0a72171430c861d0c2e380a6f0c1e905e622726ecc4ad0906375e84190728baf0e346fc83851bee0c4c1c583911b9605b4037836f19a6027c29480ed01de06046f68dd70bae37ca6ebc40b03d2025417c80d9202220e40d990c707f237ac1dc81a88baf0c4c11286ad270e4bac15985d71d1d373e04a82f90f6137368008df29b97060c69f80cb01ae143c0b8836f1c02144c28885171bfa37fc7039183290237ec330867d22e237c4805825e8fff14043ff4dc580e2334c83780771bde00e410e8041006e14046fd4dc38eda37e26dcc7b11b6f079c6d94db5895238126d9c1831bd136c63348e049b5f367c6fa8103007e01e43ca88491ab6381c29785291c0637fca2585791b5b06046f44dab807e45f26d4c1751bd1369e07e80789b4b0bcc6fc4da1820614fa6cfc4ab1b3b063469f45d78bae242218fc2bd063d366e29384388da70f3c16887e50d3a1bc43698e069b3314943424d93812a4cc26c8cdf31b1747dc6f54d8985fe19b429086cf04a611e434283c3050637dc0c681831bda37a407f81e706ea23c200bc0170469361e08182ff09563a5a6bec18d1bd935de0518e049aeb17747db4d73818e199c81187fb107a35cc34f86e91bfd204e33382f100d208540078017000e086c6f9830d05660ae415d83d3063e37ac4099035208a480403c8dfd1a7e35d4701852303e2287a6bac0730a56482c700810b0a2e40dc0f28dec9ae7199c17886d28dab199c1788a1f012a024c0078df31bd63ed412d83d3061a0aec3fd82b5107a1a7436a4a1f85e201a48029057262a40bc10a821b113237bc15d8df30daa0b448fa8fc30d3a0f3c4e1486f8cce358c50f46e98cce03541788e01101e37f40398525086621bc6b98df90dd2482c6f990230ff621c441e94530daa13bc34e84e69ae707dc0f78e030bba37aa437c4330a4a3e4c27684ef0d3a14ec884889910dd1ba6700880f1bfa1494039831705e2094c3748deb03ca07b46f68de9021605fc14746e98cce03542ee8e0303ea07ac6f48ded024a1ba49168df3204635c63fd883d0db11ba606f80a321f101fe700866105e2358c0518075062e334c03d85130a2e14546fe8e071c0601cc3748ded02223e846fc93451bd2165c03f8fa69ac7000c00791488dd3198429580730cfa37c470282f101461ba40768e01021634fc25a8d691bfe358ca5c4d69812e144403d4d639c0a38040858d3f096a19f46f8866119a61db46fc807f1bd238641bd8dfb1ed6402c8bc407f891e19846b1836f1ed6406c03f4d65a0e634fa6b1c1750b26049c8ab48b39c0a203e407909305ea199428988b3118e1b62459c665095222cc3bd8698901f199417a8513101e215c36c4d5b9bea0bd42898103095638146ad88510f3a425c9004d5b8cca42326aacd4f1aa3060c69f4d4f895a38126a6c5131c01352e11a8dfc9a9346ac8294d4787d602c40f14d45a1ee1bf254fc74708020f843b886df153d2106363832d108129065458a409a6f4f3456d4d138b161614392458f8b1e16547fb4d0d859e0a42680c62b28ed33e62cc872499ef151c14a4cf38c560a52678c5fb0a0533ae90f8e64990b321473584f51c01321627b84f11bfd2e1e07e90d715412e06078906096f301540ae4af180ba0572550c4f123a9287e17f807a94230fcc17449f783da3eb43e887e902ca44ec0ce49f593ea199c3348d3693eb344c3328d0c93bb2f544e3c77b18b925de82d853a92eb0164a654971a16212a425a8cc892df10b4239496d85f648324b5c73f0dba517200ad0290a0e0054240495f95e22a841198b8692b315144fb85ca929b09e437d4943825606a2491c4ab0946375a489c10d01d9200e3bd94211359028e05185bd10051326317926c883b1b3c53240a3883a1b0c9e380a30ef61322488d2710d3513269fa80a2883b107426480a30d26260c480c5bd0d3523ee39a8b8091ef056447b441d883a028a47cc26b051d23de1f485f91d51230e38f871b28dd22de05281370385168636485a0907f246448089b3133626244b488118532027c04c809d013602947188e09098e065c4bb45bb928623ec49d894d098e16ea402c77b1d1a26ca401c69b014516ee04f8099013620442dd8e930376384234dc77b24a516ee04f80990136204472845a18bee1194285457b8132027488943f3803a00b41f944c98ef6028a20ec77b134d0fce1968250852b131c9bd85ca8147028c14a924e876b1b1437c40a381ca00bc05185c10b5e125a14ac0a301ca00bc14a85a70b76125a14ac295076a24ac1f9841d0992281c2f494050e46455476a44c9852a0ed449583f3083a) (ReplayFast.packedGroup 6 0x48a46f7827b1a7e2db601f906902c5059e6f480330cfa39942ab8167025d28d61a380d1019e00cc669830105f2381c6f9867d0d56236699a8e64904f1004166c4c501a2033c1768033003e0094015803119a609c4786863922ee19fc7038f050d721afc3608e0505ea0ac46fa8f6504e609ec3928e011bde34fc7be84b5007e2e1c23a8dfa81a3033c1768113004a00ac0688e0706020bec17a8df91be637d48ac847d07a60ee41668deb1bde0cac13d8e0501da34fc01f8e01096a1b446d38dfd0f2a14ac29287cb1c063d9c6ff467b91b205aa068c0cf05da044c01880d10a5a14bc2948e011bfa380c6ff867b04e20dbc6da88271bd215e487788d99f5e512a413c031019e0bb433d827119a604940948391071a37e499188268cf71bd4068c2ed004a00ac01880ed01a20ae46f982ef16d9034601582ed004a03b40678033003e00c46698f6501a219d41388331080236946fa46758cea19ea068c0330056009400f8f650772033c1768113006204a42ad812d1bd213b46f58dff01a2198433e8dfd0faa23643c247d5a5d211f41ef40d184e210049758a34819f0bb4012802b006237c417882f71bea37cc06780d111ea0aca068cdf105fa37e417f8e0701a21e163b68e0281a337c417b8df305fe381c3568dff0d3a0bf46fc80d107a637ac1dc82f11bea00ac06780251eba37b470080d701a6044c30e85c71ece1f5442d889b09a2133c3008429243e180e2bb91831bf903466f882f11bea00ac17680cf122634fc17e8df9004a3d746f68e0105ee37cc17f8e0701ae0324019803119a60ae43558407068e4cd43b68e830dde380c0948e651bd250b46fe40cf9be20bfc70385291bfe14b46fe84290a5e380c70082f71be60bc46fa82fd1bf2035c06980d1019e0bb408980310de20acc15c82cd07720f4c6f78deb042e171c7b387cf0faa1e1444d803f0c0634fc30e8d7c9d071da435587249cdb14a435492369c6307ac71847498cce0bfc12d87fb107a39b22c9c63d0d9e00d40188cd31f8a37a40ba8593092a1d242478ff71d053f163308fc504ca37c27e2cfc51b3a085401682ff1fe6025404b8df31bfe0c0c10f85251bde244c69f825b20361e548374ff385fe145c6ce821520093f16016802703ea079c0f98e031bda37e42958f5c85ab381405182d52165209e17c8df282bf057c0c942d58a5a1b446fe41c18f36209c3ca883703e6102c16a81c107513ed678f80789f2b145c18087b09f1f14b41848d7712252116178818d1bda03fc29681e700d212fc3fb86610932477c8fe841f085637fc7018dfb246a487c422804d1c091fde17880ff03ce085c12d87f30fee401c42388971f1e380c28a92d10c3a364c04b8df31bfe1ab47d38fb70aee17143004f8f8a5a161ca5c8e19092e37fc6fd841f28a238127a0c27b0d0936de70286d11bdd1ece04a87b28a0f141c24049bd9c0a44042198dff012e10ac6fd802f0a5606346f6806d1c0214146428d9d0a2212bc8fe8db7032219846fb89bd021a426c48990a31be20bb46c98df2937b26f47008d9d00da37d47198df90dfe021c7d04f2b85da0bd44898df49e3f12d47024f1d90e2238a78bc8710a71367607e81011b393c56251911090df0bfc4374f13a4820ae2772c2b909da0ee488a4e9f896a3a7a771c0ff01f636766ce8dec9da30bd436c4e9f8a2a3ffa749c57909093a461b98e7b84f237da6b9c073014603b49058311060e37cc6f88df5012a086c3da80fb25de35cc25a8e009cdb0bfc28786d89cd703f47ff4e658a5a127a728cfa11c0520a6702827b075e064c08788291c7f09cc6f748299a7e0c1405180710da203b23fcc10f22311b46289803f096a369c3cf88710f3a22d43ca8857109203f43fc8e070cca480429d8697210a108427d885d11721b4436c82fb23291fe6289803f096a369c3cf887101fa14bc8528e028faf09ec4598df487f7199470241ff80d606346f681e70a2604047288df106e6102c7328e6b0f8e40ac3fc88290fce373c1d481ff0382024c06c82f31c7d07060e087d71056468c1fd4e6b831a37b40f3806b02d2058c2bc800d240e380c06c809b05e60c046fa8e07021a42e2732c18d1bda04040f387e90c3e081a728c373042e0bf412c87f70fea3eb43d8800d02c538fe13d8df49b5f09f46fb4da9894212cc24c842b1bf51ed605186690cce37f48658e0687370c2c6f98095060a37d41898e0700ce0bb408185170f6909861dd819e8027381c28b81030cc20bb40758577091e0e6c6f4806703e6004c6f8830b1be6423491e401383e6019c1bd84930f62410c3fa801304c1124e006800f26010e6e249839a9acb161c7014b4d83ce07a42c7cde9071a37e218fc2ef063d08a61c68175024e2d32113c10d1a7e00fc0878ded1c0203bc06f81e71aca37c411385110a26163c6ff8dfd04e252041b7857700ee40340b4422781de043469f8e01021e37b46b28df103ce00fc04a80e101be334c1148dfd044e09c41b7807711da1e5417c87bf1bf205a41c3838f0aee3ff2114c10f1bda043469f81e7012a019470080ef0956233c2bc949b1c061e54822889d1b9e0bec15e8df8844f03bc0868d3f1c02043c6f68d651be2089c114803501c2334c689849e8b1f334c28885130a2a37fc6fe8e030b1e52026b2c09503ce0bdc47686890a2a145c6fc8e03057b)))) (q (q (ReplayFast.packedGroup 6 0xac012801701da03bc0e18df9019e37c403481251bd604a409380c90066334c1be849f092e19843a184a10e4a18e47028ed90db207944638ded0fea1fe412d88131be90df61148e070a3a00ac012801701da03bc0678df100d204946f58093024e03242bb8fb91c0607c42e380d9112e181a130cd5528fd08a60158025002e03b407781c31bf2033c6f88069024a37ac0498129024e032408980330062334c3b4876d0e4a380c0f882291bfe146c2e380d920ae1edc3e88897200e216c7b38607077215dc13082b91be643a480042618d3a18e42688e65085237f2114c6a91e55005e0678df111b2005c6f9850f038637e40928deb045237f429585250a5a380c6ff8e0703e21a7c84342299c02033c6f888d9002e37cc2878069024a37ac04980c90452381c29785291c0637fc0f885c701b2225c84e42298436143c0928deb019208d433687fb1b26214c0f8837d1c0610a42938dfe802f143c0678df1024a37ac064801703e207947018ded0a5e14ac0c68e071bfa380469f866d1b3e1e0200bc50f019e37c403481251bd6024c06480d920ae1ec43db87d1200e40d442d82291c0e09842928dfd1c0219b400b837d91963542130c1251bd6024c064850f019e37c403480d90fa21edc42d82291c0e1ec481a8113006237fc13082b907723d9c701852b1bfa19b42148d55090509866ff8e070a1e024c06480690f6e216c82b88990d3a3c1413085c71c0614ac89f8dfc84c3143c019801f09a2133c214842309de37f46fd84bb08e108a62878113006214b429785291bfa380c6ff85c71ece10a411441c3819e37c403481251bd6024c09380c9022600c41f781ef0f0e23646d287d10386143c296852f0a521edc6fe8e031bfe216c2e38f6708520eec6a784d0838736943e8878711b204946f583ef019e37c409481270062334c0e1866122ae37f41bb82611be50dde0f780c9022600cc10d83bb1b26408c0cf85190fe617146ff903309da1a7415142618dde0fea0e1cda50fa21e1c46c81251bd607bc1f780cf1be204a40938113006600c47368599038637fc74183fb1f4a37cc2e28260838700cc3c3859911b204946f580c903de033c6f88069024e04a47368da510721f441f781130062334c35583fb1be61d9c1dd901507fe1c940cf83fd06fa0ddc31485c9118a1f6c20981c28d5701a4669869d0ece1c943558e688b331e1c46c81251bd6024c06481ef019e37c40348033024e04a473687b710b636943e883ef022600c46698e031f1237fc2e38f67077637cc1fd86ab0d3a1c9426884291bfa16647324f899bd63a0c795c4ed09ce17b42f04e8380d21a743568e699cd237ca736ccd31d06380c28f851b1bfa37fc67cce651cda33e2741cdb51c5735346fe4db58b2e39926d2c78711b204946f581ef019e37c403480930252049c0648cd301b236947018e010a2614446fe8dff0b2e455ca404da58a2a38023c3c8d90f0d353e34e83fb1be5209e0c08dec8f0f381c0928deb03de033c6f88069012603244138d4f0f6240d43c385770b1a37f4336947b090d1e1e0928deb012603240f780cf1be201a46a790571132369470187871b57199c702478781923e2434e87869b4b033c6f881251bd6024c0f78d4f006644cc6becdfd0cda06142268df69a9f049c09285230a4214747018dfd1bfe3ee4a4048278e86209a3c3c1251bd607bc1f780cf1be2049c06480310f0d209e3308e07024a37ac0f783ef019e37c40948127019200c466987250c721e1e1fd8df30cef38b46c943fb85724ba415941678a421f5c69f84ab07f61e1a067c16d0252049c0188cd304e2033c6fe80d18cee19fc39240cf99a604a4093803104e219d470381251bd6032423c80cf02ce34fc46c80d103e2380c2938dff1c02209c6ad48d99b3a3802114c4d1077238aa068ccd30cea059c69f8e070a42198404980d082cf381c290806b08f2024c0c68f4104fa37b46fa8df703ca105407f9057102a40fa067ccd30252049c01882710cea381c0678d3f0fae3802067c02b004a03b40778cd30252049c01882710cea381c2908661024a37ac04980c9019e03466a78786819f00ac01280ed03ca37b474390a11ab5032617680d10452381c01880cf01921b74138415f84f2057a064c34706de08a470381671bfa034434e80cf01ae034c06481130066007c012802b0062334c46c8df505de0bcc6f98df90d561ab41c6838f0e4a37fc6f48f7d025a10a46f58d7d1a7e09dc6ae8e230f82023442c8473099a487c7004d7d82c63eb43cd8a359a9e41ca46cc27304f637bc69f82d51c0108a60b38dfd019e035c06482f51bea08a46ff842904f634fc70286651bb1209e6fe827104e619847a08def1a7e36ac702422982ce034406782ed006208a467a82708453034417d8df30d5e0bd46fa83011bf2033c0648cd306de0d1c1c6838f0e4a37a40968deb04e609ec6f78d3f007e40b20b3c0d1019e334c0b38dff059a381c18082291bf10b3601980311e1a19f4354834711b108a601582ed004a059c6ff852501da03440678033003e00c466982fb05ea3cac6f98df50d5e3d7416682710cfe09e419582b1264a08a40c942cd82ce37fc29280d105f637cc35780cf19a60d1c1c7933504d63ff20b3c0cf01a6032408982cd06de0d1c51a8df9071a209c6f481671c0e0bec17a8df31bea) (q (ReplayFast.packedGroup 6 0xc5469f81650cc2032c1b780171bd200cc1bd807b1bf2031c0fa81ed1c0637ac29591f71be6408c80d879520e6128487a407b806600ac012801f002e37a4065837b1bf203240b2866105460c5469f831d06de09846fa84071eca38046ce80671b2637cc8fb8deb025e024c2ab900500f6415c10b84a1113237bc369849684c305941bb86730cf214b40648ee30546198418a8d3f1b2637cc00b8de901960dec6fc831d06de00cc00f8025005600c4669840723ee4c946f58497012609821bbc0c91dc60a8c0b286611b2637cc00b8de901960dec6fc836f1c0e287c0498d8a863b0c1c1868df51be63b8c6c943158196005c6f4831d002e37a40c68ded03ce0a8c0b280cb06de019c06483151c0236741bb8df10cfa09dc13d8def1bea26f43d9944f1be50dde0b282a3002e37a40c68ded03ce38046ce86610196334c1ba8df7050a0a0c6fa8def1c0a4c5436a80931c0e37ac33c86730f1d0c5600b8de9031a37b40f382a302ca0094015848d0116380470280ed1b3a0c5418383111c0e37d436a8df0863b37e41bd83731b5e37c2166ce010a2a380a151c50f0196005c6f48e010a22145c28a8dff1c0e380c1518df102d70dec6e141659c0200cc0b5849f02ca35920e1c0411b3a2e1c29d8dff09de4b2a0b2cd9d006605ac24c80171bd207d428a8165097e34fa0b2c03302d61264250849f0aee005c6f480c9022605948148fad000646720b7c0c91ef237cc04a8ffe82d7005c6f480c90226143c29585251c0637fc70081f5012e36748148e011b3a005c6f480670a1e14ac70181f5019214946ff8097113a1e540198577093612ec25f8dfb22e234fa065c0cb0a56380c00b8de90a1e07d47008d9d022603242928dff012e4092065ce010066032c24b8d651b3a00cc06584990cc2125c2ab8577002e37a4064811319a607d428a90430126124c6f58df102560342065c1c31f5a1e6c25f8d3f019637c40b58df5097605bc6fd42a3802e00c466985170a2a381c7018f0d059a0d1c6ba8439025d05ae01590b2819712fc69f81c31f5a1e6c3e390070942032418e82a31bea032c0b542a3894203241518078863b50f4151c00704b1070e00b8de9054637e418e80d503ea07b47018deb025604b40e18df10b0e0dda067c0cf1c0d0dde064803319a6127c330915704be35c470341c38622070a18ec0171bd2044c0b142a3802e37a408981f302c508a66b188f082d7005c6f480670192044c0198229060a0c1c1818df11bf237cc0f9809502d623643d84229802e37a40648113004a00ac076891301de043c7008d3f1bda079c0b190251f5a000c3cd8fb4838700ac01280ed002e37a40198cd303ea079c0f68e031bda37ac8bd812b01a2161c24f417f802e3a446f4416ba0561fd40b590e1141105be8bc8e0482530dec12c40178192044c0198cd3024a049c0948deb0126005c0e1816f1c0e0c2418a830f062637d46fc8df31be23b8c1dd8069045205fc6fe8db51c0633e46ff8f670a36405a0bfc01702de381c1898df102fe0c3c6f9821b019236c412d417f802e05bc70383131be201a40928deb062a37e41878df30776086c1848df51dc6070c07580930192044c01987f30fea40cc3e687b10546067c28c869d02fd08a600b816f1c0e0c4c6f8830f1be6086c1848df51dc60c546fc80eb024a37ac09481270192334c33091571bfa0ddc3e9825a82df005c0b78df506060c146f98df104521fcc18e866120450c7611487f3002e05bc6fa83051be20c0c6f9821b1a96005c0b78df5024a0c1c09386cf01d600cc24f8fb90eed08a60928deb002e05bc6fa83071bf20c0c6f983bb060a37c410d81c301d60324089803320661f34151819f0d3a1a7c0bfc5c509da37fa0b7c17f1bfa05bc6f8801701d600cc134858d093d05fe0b78df1045234fc03281251bd6005c1888df91dc6070c04980c90a42415c40a831d081e10246f6817f1bed0c76771903e845304946f5801702de37c41888df9061637cc1dd8df9031a37b42078ee3063a09dc6f7416f9dc6070c00b81251bd6024c06482291c06148c0b78d3f1b563b8c98a8d931bde37cc1868df9089a38a21fdcee30cda4c546c48dee82df070c03481251bd6024c0649057200e05bc6fe823506fb001c80f416f838601a40928deb012603243d89045002e03ac019816f20e6128424b42299c5a01a477181c3024a37ac04980c920ae20541148df906fa34fc0c688dd1bd90df60e181251bd6024c064801701d600cc6be8597093e125c3308261894201ea114cee30daa38120e1c1251bd6079441340cf9ae6381200bc1251bd600cc012802b019e37c400b80ed01de08a4703837d1bfe09846fe83ff1bda1fe46fa81c303e2380c2cb849709421ba470241c38056009400b80ed07fe37b474382291c0e1fe46fa851701de070c6fc80cf1be204946f5809307f6287a1ffc2291c0e38b40928deb03ca0fec1be8dff0452381c0158025002e03b407780cf1be201a404980c9022600cc01880d920ae1f4444c8d930db637cc34e8ee487f709846fe837d1bfe19842c6948084c308a4703802b004a005c07680ef019e37c40928deb019219b4290826086fb08a4703802b004a005c07680ef019e37c40928deb019214741be8dfd0cda09861fd8ded03ca09821fdc0ef031a3a1c6cf8e971a7d0df61148e070a3a) (ReplayFast.packedGroup 6 0x1460c68ded03ce0bc40348e051dc6014425f82d520ae205419188dd082a37e46fb86d50506381c4228dee85ab144428a8dff2972380a028c0971bfe1494219818d1bda3814051806d0012334c25f94b91f4e477c7d885850cc201446f787f725610a8e25f89bc84c314a41848912846b37b40f581e51c0637ac2938e1f29d5089e28984a3219d07060f58dec82e70c5c703852f1c0601ac6ce850f043a08946f78df305de05cc3d9416f8a5a1bfa0b3c4b502cd05a60fa81f70b1d059e032809705ea143c9898fff243e00e42158fa882cb04b47018d9d19a609cc6f7803f02ca14946ff8e05096a01e45c387951bf61efc21584bb093615dc2c685850b1637a47fb81f504e20dbc0b441659aee032a096ce191e3e161c6fd948100822e1c6ff40cba13603261398def007e043c6f68e0101de00240648f791be601dc70282270f3e12d46f4887111c6457470140c99c0a38040878ded04f237dc5a6836f04e637bc03280ef001212d48398795208a20dc0648de9071a37e420583f91f2a0b5470340c981de380425a82731bde41cc3ca87bf021e37b413c8df706de00fc113901d1be637ac0e082251bf20cac8fa407f85e23b8c3308d691bfe01fc702407b8c661972012c071289a37cc3ca8857014603b41898e070a3a25b200bc6891be1002603d8dfd1a9a236403d8dfd002e37a40048df102ca380c064802503ce07cc6f68df9031a1db469f8e071c02367c74b4025801237c4012836f025a37e403d8dfd02ca380c0b380091be2032c6f580c91b2647dc6f941678cda0af2012c07b1bfa00240128df0825b01ec6fe80171bd200246f8837b004b00940968e0702ce36c4064800911e237c2096c0091be201ec6fe80c90cda23c403d8dfd001237c433686cf02ca380c0658deb0066025404b83c31be637fc29385dd09da1abc9a54025801237c40b28e03019637ac03d8dfd006603ac0128095012e37cc6ff830f0bba13b470386af0cda4d2c1e14025801237c400b8de900ce03243d887f5004a381c1878dcc804b01ec6fe80c90cda097a004c1651c0600241858df30626381c04a80c9060a37d477180171bd2019c1888df903e61edc42d812d113a1f8c0758113004a37b4207902903e615dc30b8619040d04b60658deb00f637f42e285dd11b637fa012c009061637cc04a80c9060a37d477180171bd2019c1888df903e61edc42d83131c0e03ac0b28e03019637ac03d8dfd004a15dc311817f0c2e37fc2e288da804b00241828df51dc6005c6f483111bf207cc1858df3012a08d2004c1651c06032c6f5812d0256005c6f480c9022600c466988d900120094703867502ce09c41b7904303e6370a012c0091c02236403d8dfd002e37a40b78d3f119e37b40b78d3f00f637f4012802b1ab609cc6db90a08013380446c80cb1bd604b409580171bd20324089803119a6002469f818d1bda079c0b78e070cea059c138836f204905be03d87d71bf9002603d8dfd002e37a42bb8e0102ca380c46c80cb1bd60324089803102de00240f381f31bda37e4311817f1bfe1db47038e0100f637f400b803104c209c44148d5a84c301ec6fe842911b219846ec8e0482ff149ca75416f80f637f425581651c06032c6f58033012e000c6ff80790a4e1774272879f0c2e13bc43886190a71002603390250f6e42d41b78853001209c433088ca82cb032c6f585fd02de05fc1b7803102ca37c4188827119a604b40958675256108d60648113205105fe0b28df102de0c4400b8de903ea01ec6fe8579019637ac096812b0192044c0188cd321de1f2442988d92086025404b80111be637fc24383d30cc2456413886af071e1c920b7c8d91bf205fc03d8dfd0226005c6f4816f21de1f24429902b02ca37c40fa8579019637ac0958067019200c48218dcf002237cc243830b0cc209c43a3839682ff05bc03d8dfd0226005c6f490ef0f92214c0b28df103ea15e40648279046a37d42408ee30022410a0b7c1651be2005c6f481f500f637f42bc80c906de05fc1b98df51bee3b8c13e8275046a34fc6f7803f00f21e7c0b78fff10a6198479a423584fa38142568d3e82cb23640b24167819637ac0198031012a025c6f981671bfd05ae3568e8e82cb005c6f481f500f637f42bc80c91b6205920b3c5290d5a0ae40d384ec82cb463ca3e84868197059470380cb1be2005c6f481ed012601ec6fe80c90226236470085131ab240940b58e0282cb236403d8dfd0a42032c6f880171bd207b404980670192415c80381651bea0fec11a837d1a7d059600b8de9019637c40b283751bee01ec6fe852103da0324049806720ae401c336827f25ce37ba0b2c07b1bfa148400b8de903da032404980cb1be219b447840cb91b2032c7038093002e37a40f680c900f637f40b38e008197024c00b8de903da032403380cb02ca03647d6811300620c4c138836f02c5059603d8e2a8197380406588d90cc2005c6f481ed012601ec6fe80670192144c0b387b71c0e214c70284a91d261e12065ce051bf201ec6fe8d4d002e23643308de903da024c03380c9022603647d68163002e37a40f6809300f637f406483731bee09f483c8d3e80f7005c6f480670546334c0b2807b1be2032c6f581ed0192024c33e8e0704d219fc330802500561dbc36c852b107a03b407787b6819704ac09680d080f7))) (q (ReplayFast.packedGroup 6 0x37b46fd8df71c02044425891711c121e548228dff106e406ca4082350cc200946fc840b1ed60fe46f88f950bae381a012c00900a234fc0ba8dcb002603848c18181022238246ff8e052902198411a8dfb01de38048b88795203612c41b7838d071237c480094e910de37cc6f78e0724520b4435683d30fc9004e0718dfd002600942958e0303d607d46d68dec804b038c6fe80511a7e004c0128de903e637e403f81ed1bd6026c03981f51c063e84067402582e638040718dfd019600946f882f100a234fc004817506de09743ca901b04b2097c0038661290243946ff81651bf509760b98e0101c637f40288d3f01963b8ca6b90731bf612840bec42b092d05ce00980e31bfa05cc6f481f51ac905ce07181678b1a37f2009ce0100fe038c6fe80cb004a37c417880511a7e3b8c0098dfb008212c47ff8d63012e19846ff91df0b5a5202009c17d1be60274700807f01c637f403980cb004a37c417880511a7e3b8c032842b02ce1ec404b8dff0a4a482c0768df9061e381c0b986610026358c2508fa682e700946f88dab0785059e0be8df3013a38040718dfd00e6032c0b981670932482c07684971bf20c3c009416782e6038c6fe85251bfe025c12e849b0cc2059a12ec0cb004a37c41788ee300a234fc032807f01c637f42928dff012e1edc41e852d1c0e40bc15d80eb02fa37cc66986d70d3a16142c594b682fb380403f80e31bfa032c0128df105e2014469f8ee300ca02546c9923d0f62198444c904529ae37ec215817323be4b7c6ff920d1c0d05ce0288d3f1c024114a6b8dfb01c612ec6fe416f83ce37b20b3c07f019600946f882f100a234fc771806502cd01fe16680e31bfa38642c38dfb1c02014469f80d501c637f406580251be214442588dff00fe52020b4c25d1c09038e0718e0082cf0df480240e3819600946f882f100a234fc77184ab0a2636c43c0402581960c5c0288d3f02ce0c4c7038e01004a356c6fe402581c6059c0658e01061637cc77180511a7e381425a816904d237bc8ef802481c7059c1898e070196380428b830b1be602541888df905da038c0388ee300a234fc00484a102d237bc10e88b31bfa38140b78e03025a1984247826f02ea37a40f9839a82df014469f8065001207dc74f889d0072219c0be4169807e01e43ce8815063d009610e80cb00a234fc0b3830b1be60c4c70380eb01c601c40048dff0d3e00948bc8dfb00be00dc21584311bfa1ae4256866504d2317a0b3ce0100e2032c771831700a234fc0328e05014612d4076850f02ce05bc6fe880f1c0e05cc297852904e2380c6ff836f02d2025c1328de9070a0e346fb8e331bf109962bc867b28960014429879f03fd059e0288d3f1c0a032c771800904ee37f433e852b0a4a12547038e031bfe09ac132817504da059a13bc66100a234fc25a80cb1dc6203c70385291bfe375c842426d83ea37a2130c04102c9032e0658df483ff12ac6d340cb819638120b2c4b1170d032e0288d3f0146059433080cb02ca028c33386691c0e37f418482e482cb05940288d3f00e637f425681ff139a086e2de899c83ff05940ff807300e21a143b692b283ff014469f80711be201bc46c8de9120637e20b2c1ff1c0e028c0288d3f02ca09846f886850436428c0768df311b20c1c04a90231bf21fd480d879520e6014469f84b31bf63864716908b1c0509860b281ff1c0e028c84d82611bfa09dc71f42618a1e00242958525092212347008e031bfe098401c8fa904da164a130c09700a234fc1828e01096a36740328cd31b4e2e1c3ce879f208a37ec45a88710d2e238c29d86451bda13bc236856d01a206046f481f51ffe3e5417d8df91be60e1c1e7840682cb028c0288d3f04c2032e6f880cb060a09cc6f782771bfa0594700427780a234fc3688e0084c307fc70380511a7e0bfc10d90a31be62364811901b0f2a09846fe852104b909860288d3f1b52014469f8079008237ec21584bb0931086e17f80511a7e143c46c825d1bfa14ac2928e011c0637fc25a8d690e9207c40fb821b1bd637e46f983d32452085c6f7425d895a1e020ffc0a300a234fc1848e0101da3674287852d0a5214bc6fe8dff1c06421404b8851206a401c8be803f1bde09cc6f8908b204637e46f986f124520b441e983cf0fc905f601b842b086637ec6ff84af154101a617a87b080a323640288df5050237bc13d8df1042e043470280a3031a37b4036800903fe244c287806901a60bfc17e8e011c0e37e47c782610a5e1ed46fe8dff1c0612a4214861d0906213c4288897200e09741b7817d0c0901a670280a300a237d40ff89130a1e09ec6f8818d1bda01a47038f8f0a5e38046fe8e03095219a40f5947e80d3381405180511bea07fc489850f04f637c403482811bde06346f6866725ce1fd46dc8e051be2199c3678097078636646ff41ff80a237d413d8df11c0a06346f682ed06120c1c1818e071bf237cc33381e90ced01467008ee31c0a028c0c68ded00da01446f8827d04ee37dc6f78415030637a40f382a31bfa203c0ff82831c0e37e430e80871ca10a8e771818d1bda0a8c10387e70fd640ac40a948311ba0c9481f8df31bf20aec70382251f0247d47118dea854706346f6861d0546380a141c4a90a26081c9e78da080a336cc1788ee31c0a06346f681e700a237f428984a91e0d) (q (ReplayFast.packedGroup 6 0x506a03fc6cb0cb901de1d9942680d30fa48cc40519aba196a01fc6c105561ada01cc0371efa114c8d2402587ca1cac8a940178d9a46e2009c51503ee2272007c0ff00d100360809130801301648324005800a37c40128de900a2003c0af8051001e0032002c00f000a004c06f800905fe0bf417b8e071bf237cc00b8deb07a648b47fd85ef1a8e1b7c15a4017804a37a400b8df7002638040288d3f01de442c7d6879b1e3e41ca00bc00505fa37e417f8e07002638040288d3f001e37b407780171bde41bc3cf88711c0a12d43b688e31c05005e00282f104fe37d2007c0050026043c6fa82f31bf20bbc6f982f51c0e0bc46f880d701a600946f480511a7e003c6fe80170f2a38dc2bc8784802f004c74380511a7e043c6fa800f1bfa12ac707400f800a0bcc6fc82ef1be60bd470382f11be2035c069801301de038406d80511a7e0024669867d1f020e1c1c78ffd0aee371471b8794801b04440094005800a03540128de9002603bc0288d3f1c5a38047038515001a380c6f8876d0d1237e2006cd4d1bfa014469f85150a2e380c703867d0259001e19e946a800b00946f4800502de00140128de903ea380c00780071be2003400b8039070e00fc6fe80131d0e014469f8d5b057900fe0098e87004a37a40fa8e0303da37ac0288d3f19a604b48bd80d08073004c7438005019e1e7445a87950ffa00946f481ed1bd6003c0038df1001a005c6fa80df00a234fc8fb8df3007237bc13a82cf1bee198470284b50ea61a6201cc219053d001600780071be2003400b8df5004a37a400980ef00a234fc032901f00720014020803f204a37ec6f7836f01c500360128de9002603bc06f80511a7e025404980cd000600346f98deb00ee0f4c3ca87bf21d2058a003c0511a7e001c6f78217002603bc06f800f01ba1e5480d825906de1ff403f8df5053e37cc12d80251bd203248fb825703da37aa06ec0071bde014469f803f002603bc03b400780fe37d400780251bd2004c0288d3f0192001c0fa81e71c0637b474380cf0f2a1e7c80d887101ba37f46c382bc81bb004c0128de903ce37b474381f51c0607b46f580e101ba036c0288d3f0012334c8bd812902ca070c6fd416580be10ac01b82150446096c2ca866121c904a600980251bd2079c6f68e8703ea380c0288d3f096238646fd40cf802600946f481e71bda3a1c0fa8e0301de014469f917120e637ec6cf8e191bf9001e03f8df5004a37a400980ef01c2014469f8065113a1ec480f92770f2a1fd4003857720e6096c250847f0cc212746fe40c9804a37a400980ef00a234fc04a8093019a37cc6f58e1b201d01fe00780251bd2004c07780511a7e043c6f681e7201e0dbc00b80950126364200bc0251bd2004c0878ded03ce380407780e100a234fc032889d203e1e54002804120e640a46fd84ab0c05003e0128de9002603bc0288d3f1bf207cc00b80251bd2014469f8013001e37d40878ded1bf203bc1398def007e23b403b800d0f2a1efc7ac8e7a801f004c07780511a7e00946f48df903e6005c03f80251bd237e40f980511a7e019400980ef001e22743ca80c91bf6033c01c803f1bde038e10e801301be037406d80511a7e00241388661006e41942158dff1bfa23bc70240cf804a37a46fc81f300a234fc032801301de003c80f40c980a234fc02080ce801f37e40128de90006003400780c91bde033c3ca87bf203604a46f882751eb237da067c01301de014403b8d3e8193004c6fc80c91bda3a1c0288d3f000603bc70284b5210201e2064c0511a7e024c6f58003004a37a40f9801301de0024207916120de06cc3ca81a9106e0ee41fe407f804a37a46fc81f3002603bc06e80511a7e00241b780c91be201fc04a8097001a37cc6ff8225019e37eca2d8b6d1bdd033e03f800d00060dbc0128de903e6004c07780511a7e3804258924500f101fe0128de903e6014469f836f00fe1f0c6fa40cb843a1ffa03fc07f002503260128de91bf207cc00980ef00a21a2469f407f80a234fc13580c8804b009403f8df0804b00940b380cb10923804012857700a234fc25585131b62121203fc07f00a234fc1398def007e004c0288d3f00fe03243308e01004a15dc835816681971e540098e01004a03bc0288d3f0b1a37f4255907280ff00940b380cf0f2a37d403f8df105e200942bb8db10b12032c70140cf80a234fc00980ef146901fe0128167002603bc0288d3f00fe1e5451a407f830a212401281711bea15dc0288d3f00fe380c28f80cf05ea0bbc7038e351be5033e028801301be032c3308d0c8197147c424801301de014469f8065090a121c25580111d0e070444e407f80124572012c01301de036c0288d3f001205d403f8df5004a37c41c6838507220e2c6fc8df705e610243cc8dc4804b00946fe8db100fe37d417880511a7e00946fe800902ea372c00980ef02d101fe0128dfd001205d46e5836f002603bc0288d3f1c0212ac03f8df9071a37c48398795203636c46b5407f804a37f400481751b960dbc03f8df11b62004c07780511a7e0bf40878ded03d23804255822880ff004c0878ded03d200946fe80511a7e3804255800902ea0dbc0778065070a03246fb86610816382c6ff8e0f0bae1e548228e07106e0fe47ca4025801205d46e5836f002603bc07080511a7e01940c09183030a) (ReplayFast.packedGroup 6 0x1db44d7859b0c5e264c4ce847f0cde429c4568547105a265c829819528e5351e6a387431351351e4ce8d470b52264a6a3c74712fe11fc4db869100e601c44aa8f0312b626dc4bf847f0d2201cc03783751d0934fe22292e2936f26dc39e8d010eae26da680c39f0436256a67cc3e10439338e39283d52925334e39d8c46919b14a43b747538ea6379c4668f6e861f1ac435b830f29251fbe18687868ea71fbc3a98dde98e71b246ee456f8e5645a42b785d698cb0cdc40c905111a608c43148eca9893100410c4bfb89e623225c3cb87037206dc72e4b87800a06d470e4b6d8eb21be25a6c4850b852cfe71d81bb1d712cf640693e08f6707640e68ffa8a0f11cc23786c9263d00561e181370f65004600a80110a0d2c4604880971c212c3e2ec85272559105620a905c961b145c7684aef87c60f5a547c4c7151128d628884f30a72416c0554a1f8d8e1c02504cf7d0ae927362a38bee8ab71c942acc55b0ab200da4dec5170a7d25ce4ec8af10cb90f7e04382110221050e0a183de92db3b6c801839492b314a4a1d412f8ab604ba4a1c09d1c850f461e88942924730b4632844518e5240e7f5875491e31a3454748ef8e564372476c9e90d49236e7b48f270d3e3d8a46cc3751d01233e09e81d891971dc4a09877280fb129c03e48c787ce09041b648b5812a0bbc3d8407da222010403e48b38be6226638085090212095244bc7230a9e15448b2806890df111c1e5817290b71c74390868284ab142412a850290a704dc2a1844724f521462a3819706f5213e422862b20112116347862b1c9d20f63a3860b0ee520e62a385ff211120de23f87370ec2227c414c8ab27660ffa413c347216d204e0cb87c6901f2c1451e819715f11fee39c927e82bf1d8c3b0815e8fef1df462447858e8a10ac3c284988feb1dec60947f38ef62e8a3f2c45b0d5d1f6e00e94988faf168c9b347d5865a28723e9c033004605721e0c1970a8a3f6c1e047c9905a0f123e3c3f107811e9e30887450f4e0a7a3e2c44501a11e9e2a987630eba18441a989f10f4e177c294916b08764b0435481a9238600c4854867319c6190a3e1d48502a10bf65748b2517d60e845bb42f985fa0be477047bb9ef209c418994428f6b4b042ef43858ad6497c1c247b3a4be0d6a3d3c55313e2250c9ba4799a54216248b591e28f1f1b7c1a947878e3a1c5c3918f128f0b185490d4781824e05d23bbc7210e3a1c8c92093ea82a306a42f240d58bfe14d406a41418282054401b447782da11da079c1e501e50e3e31c838e8ea712a4491474989b22c3a3a0c7311a011ba604a94a481f703ec83946e38a2e514a33bc0310ced03a632280e88dc314646b745998e26166236dc5131e29033636680cc8db317dc9eb46d78d8a453236ac63929591b4e01d8efe8da306d4a2446cb8d765102352c5eb0d491ae60e2826c8d5f1af489046ab8e8a533a34cc6bb1ee51a5e04894868d1317d44b9467f87ca3fc233dc6c7064d19de00f90488ceb4d5c9d2465b8e5a3cea303c3a3235918167d385088c072bbc9e88b3a8baf016c7f240f381e6363a2e8c1ed292d172638d8d568b331c6439082648b2f055c0a285328b2b116c28144098c561a342044593859a3fe22c7cfd11ee9162e2f794388a4b1b1ca5d448189022cfa291c613228110262048fbe8a3f06542f244f98666234a275c343080213461ca839726761f5224ac747171e0d0c2009342892715147ef85cd02624e52243cfa72185121610692a489071b342e844818b7e4d7a226c40b0d8a084487b876f0eea1bf43888747060e101c20585f30d8a24244f4914d0a12016408392d688731a343158431888e10249be44138e56479a205c5f30c4d1026724887887ff18ac347866e87fb02d426943fb88fe3d7a1fcc37d1ef20f5a1e1c1370ad50eee236847300b23e721cdc64d24e60e121c8c375259e1f143dd438f8dde45dc35c86c11db50e1e22d9310870b0cdc1ad43838e823fe43728fdd07061a0a1bec31104e10dee2638b2d0d4101ee35e807a86ef0ce4469434b8c2217b4953432b8a2614ea191c23311422064a72864c863f17e40f181d907ca4fb218ec64122090c5628988ce8617079c10042fb8c561cdc38742f7866e2c32178c7430c1e1bd43b742e588b6527a16ac68d26090b4639b887f11564c9a167c435092d0b361888406857b00c401a8edf08d211ca15bcb171622111c58942b580b24432151c50d0bda13b4282429fa1a21dca141c51b242507fe0ff8513261509f602d805703c109de06d821284eb1a8c72583be84df2484125807e84db047c0d5426980aa02fa132c4350935097e2ff8547167a3fa212ed1b722562d0212dcbdb16e20e8458e42598d7e4c6a12bc03505620adc18782dc846b137488f4229808e03cc0db87a7033908961d98d42844710ec275412d8ef204b43aa421d8d8a3e1210cc6df0ee1085e2a5854f2801070ea0f8a711242118c8ed41c18dc61b820c2c3e7260e0daa0b9c4470c9505be233813482d30cec1d6814f06d104b61a5812d0e6640843bd8bfa82cf0cec1d691d882cb0f9c8e4412d8dca04b20b1c3e7048244d20afc50d0a1210b42764143a6720f5a096c73102531dec60540e3826e256206ec7292611035626384f92941032e03880ca81a304dc97b856a819f0f9c1a08143239103362f680c98e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc7ef82c7022a10524e5c0192286189c3b786ed231127060cb85450d8a1dec5628c63053227042fe84d30b9a028444688871016106c16349c1803249c42f986c50c4e084487b86f8937f006493886c50dbe1bf44f086df1076265e3b78747225d264e17885f3106a0324441897f931a15144bf8965032e04dc7ef887310fa3f543f085cd137e3fba4b2c96514dd25fe58e88b18ef62bf2441c6c50176005c19692d3249245fa41ac99717711c3e3878e548ff70ce431682991d160f14367882f2042231439d8bce8f8f0ce41df8275105e1b3c462902119a5074e02c81d28dab1b3405d82e88d2b09ac36a43bd8b0e1a12178c3bd05e2309c5d48c2518562f2c2a287fb185e18b43e383b10d291c3e59e88a88d2b2f2c5d4873d0e4e2d9c34a8c2d0dca164c42d86850a56161c167469587e20ce4393870f0e721a5434f90ec8f8f18b42a287271462454495986cf07de30b438783b116cd1c3e19c87390e1e09d43be8835053230a43e38abd05b6065c53547fb9796270439e87270dbe1aec10c8a310b92169c384877d18511c2600c914326a1169e186944712fe5232178c3bd05e230d461c94c1187a2eac384854718662f342d3837a8e13131c3848c3b278e4acc36385fd157e172c95d92608e1318b4263869507622da234ac3390e7223148a288bd190d0dee3be8c3685e30ef4236837b088e530434a82f117a2313c3848c4d278e1b1c56087fb1f7e310409987f68ff70a64439882b1ef61fea384d4c10d2a0bc4384854318822f442d387f68e13111c38487fb87622daa178c019088e264c4e78bd90ff6317c372877d18aa0bc452686fe909304240ef47fb8a8a1c241d88b6e8e1318ac19c87fa8d2b2ebc4c98bb686f71d3c6258bb317aa15141bd8661278e4acc7fc838f0d8e17f48388c5b1586400c26382990efa172c7988f2518a6222c44686950266220c45f88b1188a3cbc3538849044e1c221bdc01917662f54625854513961cf462c94c118b6131c317837b146217f42e5877d111a314c45f91430d4e0a6456186c726a10dee00c89cb0d9e0a541bd85fd032e29b43be868918a5172688f85c90d950ef61de8bcb0ef630c24dbd01905cd26be19c873511891a6631c86991f261a021dec3bd131b31443bd8bd0877b26344ee94c1134615141de92b30bfa26bc5ec84c70b9622349e388bf0d8e498455449afa56617f42a289af098e1dec2e5888d278e22fc363926115890ef62a28447077a2f6c5ec88f117ad0ef64db80a30ef6318c63089d10efa315c8108c470e6e0ef24f0c60f14990ef631684c70a8a111c547937d24fe21e41de935a93a3006431685450d9e1bac376829506f617f40cb877d14de4afc62b49b78a8a111c4d784c70c5a1e4c95489a90bfa227c45286cf0ede3f5445c872f243a1a9c1de88d0935f1dec63149a9898e47724d1cc3f133b1dec5e6498d97662eac5d78bb9088e15144ce8bb7098e26345da92b30bfa3f624c6c44708121a345d68745131926765d585450dbe018c4398fd50ef22ec48108bad08122ed495991630d31265e3bd8b989327131c223854500c621e443988bf1faa0e7495e85ca931b131c22387930b2247721c7ccf50daa3e4c1c7497f8e364ab4587912492f31cdc31590ea856f2c745898b19056e2c5c2048b1492cb1dec52b431d803251d40d3909f09ba1aec1e9831d0d6a3e840578904927b0aac49e803e92c30ecc7d5495b87ca4be24aacc3f1406317249bc5e90c161c7c38c85df0d52242a498c401147d190600c8640925b535461f4927827e236248ac2112821242e305876e91b3006449348cf888e2f32327c0190472459431f855a8b9318fca2f45958342233a2b3c6c51f310ede1e981ac85f700640aa932c845f2b9c58e421b8842112a104c19516e9056636288ee80d3056403487232349080e89181cc81cf1b242ca40c78412031c1014073894e3b02036c0a50595009e2f591ca8033009c1cf8019043601b41db89d080e30fac05d86cd05d5009e10d802680df07ac100402982b20fa48d2872306cd009e01392f3045e009c3bd802725e601bc01480e712c22744038840712f20fc448a88d9095a193a038c07300e23eac9908fe10462091c09889eb142e11142b58879114a48849b98a271aa62882037c0290e8e4bd2036c77b004d00a6979892d004e4bcc6f2807100de1d1c1cc8333286a009c979893100da00a41d3899d0b9216d44fd89eb0a86242ca00828d144208c41ad881f104221ec17d8567141a285c21f8c9713c1242e037806d026204dc0c9820d121524c64e883a7126d2456039807100de3be473f48d980e201bc0368d9706ea359a2e4c06f00e21724039860d2389032636380c886e70dcc1b88e78804f086c013464f80e201bc7a1839391b23bea013c39312aa26dc4bf92fd13521d3c89c893112b6193c4b2833901ce101c6a3807100de009c3b882190d9e26bc15c862f1082245414c827506e60dc4739464f8d2234047d593211fc208c41238131131a268c222862b0796193a1c9d2fd1352351c4bf8d0100e201bc036839907261724a1a83330e2e0d0c6a5876f132626bc36593292919264e31789930c1a26724c9c5fd13262674844860b0a8e265a6a5c07100de34046a38399068625941c992f512620fbc19985c9136e4bf44d4873112fe1a4403986cf0dbe) (ReplayFast.packedGroup 6 0x484242dd15f0dca216a50fc32d143d2dd6373848d0d092dbe13580a30dca4acc7fc84050d0a14ac9cf80ec8073053401c424d8a9a0932599c211151d2b0e5619054828f051c01b4347868e502a097c1a3025d0936395824d21b52c865f283a71641290e59983a717fd1bd652183a714c50f1e24686f5078d2dae051808d02d22da40b6803696872d0c1d38c1896d3098c11c828c82d309140b44b678a8a4f0c82a4b3d868217d4106917505b608740278b2da746189a58cc6c51f1910562fd84148d171a2c8bb4b1786722bde14c8af68b4f1b7c35d85a7043125fe1f8897e81c74bcc0714b158c5a20bc41888a3101622fc3288de309ea1a9a573c8bf15cd147e262851e962722e49304acb8a8e2b2a57bc4c70a8e065c9b485ce8407149439585f904050ff630783fc81c70eb42da80e295cf4f143524acb965a4982562c7450c221dca101c3e50405169e2d385c89587065c7504ac1913e22e498b4abf8532465223dcbb917b60fc45b8425b88f61dd2117c22f04b508de11b8e8f05cd185630a80ec957b0bbc77041e19ff607824d1c4dd24b91b5611982f6845f08bc5a983a315f908be1d3822e807326ac01c456f97aa0e9c58b437b87d61b5210bc71f042d038e0718bcd06f616fc2b740c38212030a2b7c9a301c74bcc07183ac803300642b74a09803228224a1c019128527ce00c89f28ab700642ad4559803215622ebc0190bad225e00c88969197006446541418032050223bc01908ed165e00c8596889b00642264a4d803229320c2c019030909be00c826e857b006415e4533803214ca0e0c0190381002600c80088fff00643ff4aa98032516a547c019213100e600c803894eb00646a2492180322482156c019055929b600c946494d70064a364a3f803243da0e1c019038519fe00c867e9463006487c4a278032419211fc019047d288e00c8aca944300646e84a1780324c1a4fdc019250127ae00c916493c300647b24469803211a229ec0190a79118e00c846293bb006485149db803242824e8c0192415273e00c89da939700647ae48f5803223d24e3c019231126be00c91ba8d130064344496180323e82441c0191f4503b600c80ec806f006401b469980323df208ac6df0556272a071c5bf022a038c5ea8bdb1106295c34c892d15fa04dc4b08bcf23da21f4410921916a61d1c9c191430c162f441fe835b1551258600c892d0d8a1d14355860d20424e2c20586df231227a47ce492d8e5a33e234ccbcb088e16a45e78439081221cc5eb8fd50e861b94959890b0bfa2f44a50869917b1220e4c18bdb11062f2c22385a9179e10244cb8bd70eb24f1a071c115138e26bc4b0877b14de2c7449685a9188e150c4e786c513a217f4305860f18a20ff4562823301c610fc2ea94bf18c5038e36b84c501c52746959938318c2474c5b849cf822a30c44aa85430ad221cc43e8fd51042488c5b8874708024e0c10c85fd0c16318ca508c5092c326bc4e381150e5a0f842d4821d0ef629bc4aa8c470a8625842b4813107664c824b0c3e10e5a0874618887910c225842f48c5110a62b1405284fb098e530463149cb8b921dba4b0c8a507c21cb48918c6312c248824dfc6bb278d25861188960935f271c08a83e524a2220c236877b12aa006410683e524a2265c3888cef2716450c20c841b1a3e346c0c58c7c932f17d41f282db224603a24c6c4012259220e00c898d07ca087444187110e2603a49c5914304321b2c07683d31f8d263600c860b1446374249bc63f247124561a18401232d214e19e83b3284504569798114906b182ca398f770bc50ade7f18a4a822b045415b83ad00321b143058e150816084487b8775132e1bf23e3c6c50dbe137411a8259288e1c64186c30d04310ade15b89a28f33030c08486fc8d173e9c3454439935e2f2a15bc3ad126e20d408a860b0bd24acc3cc82b701921f1c4ee42b7822a24dc30585e925661e6441a89dd056e0cdc429877b08722f2a429cc31188e318453787370c56214a3ccc7450f311f1e00c860b256620ec70a87c70e8e148c48586ed122a03b249bc3ad126e20d408a860b1c2a4acc4ee898d05b626fc3e389c180321d1c6e849bf803238543058af6931b006470a860b0e2237423e3c98d0f8e2f2c5ed8439979e10e45eb47c78ef6311c5b88c630a860fc43e349afa6fa2f3a4c9d02722592636554877b158924de08a83ad10771b7c305890b126e20ec38d87470d9647dca39497f853209d24b2d03b0bc51f1e31682990f8d221e5229296906b4bcc41a43fd803249c436288f50dfa1b7c1fe90f6822b4bcc08a47f78fee2f4243bc9af105e0f122bfc71d0e420cfc10c8fc30d950d6e11981371fbe21e443e88a510420d6c1ae870b14e904564d18115075901c61708711065a01c4948821f0afe1fee15c8e8f061a1dc22bfc32d0d8a492220ac3eb017643c40f084c517210eb61788bdb0efa315a178c77b0ef22f4a08ac83505e2264c4df811513ba10541d6898c882b17cc4bf43ad8d8a10543bd8afd17b20eb45544415963a2b1463183ad84660a64744843f1f3233c405084c51bc646f48ca4115937e27744c685450e5a08743628f8d0be618644b2819713822f6c5ec8aa905321fec5a987470676450c0af80a1075a25b44e585fd0c1a173444381ad179e222c4468e9d1d461ccc43b880b0202)) (q (ReplayFast.packedGroup 6 0xeac5b443fd8c160ff2081c10313791e163c286088eef1c5c3bb42bd805a0af2102c10104090c5607c831493bb1c744ee493d87c624f233bc0330ced1fbe31a8c2a8f03024c58846d9879e1fba1c4c3890f01153e2a786d88f2304644fb41ff895607fa15ec021057903fe07f8de0801b07ac006420583d60812156c44928ad09be780826e847f3e6c1564155847e05521bdc37b0f2243c25ebc01b0902505c39a8bb7866a3fb43aa4bb39e8e3d2c2518f50971318b42a1942f2725104e36384128a6714cc1f38d4496eb1b3405a8d3a94db2ecc27391e1176d27763918d5528e52406280805d08e914ce4ee833b0e960eac13591d902d20d1c37292b30d062eac480853293bb0ecc14b8cff067a1a849e4863b004600cc01a89dc912f1c8c2a8854f13d60da2024c5f70aea1b6402442fb912e1b6417d404994da10fc02483688dcf3d5c3738a4c816f02dc0304b6382f20a1a57ac7230db229b619f814702de285a4eec3e1067a3eac7dd8cff0e5a1d0c2ad81aa939b27345f646078766285c30349cf93ba0f5a4afc43f0829249e1498fb291f72ffc8f68bf291b30ce4a61460794d600c446c41c3848e181c1d9836906ca04fc0e142d985b247ca411c03309cd1a861d983e1124e4c82342c45f22dd1986a578f7905c5006e50f801a854b0a94076459384da48fa26fcd0d051d116e35086a3098e0a645d0401b80361b0c96480a316fa316a151c6c305ca116c1c38f57207218d415144d98c220a7a00dc5930b7a006a244c4df091214c222ec6c50a0a0a8c26184d91f6d006e00d877b0ef22a2c3468c12810b008c732845d010a130a303c721067e0d0423193108a971514933448fa2e61202224c44907460e94585444996c20e9c57a440398260e945c4438187a247841b342fb82aa091411c82fa8037006c2de85928037006c5b781cd052d05561f4914f06da055450b42fb87d20bec50b83668037006c2c98b6f278e1d841c084031ff21b949cf93c70ec21d0c19e938b139e1bfc13c8b7488072dbc14b43819ff21b949cf8743052e0cf49c58fab2642273c7dd852304d90a5ea038ff88237016c01b401ba8421a1400d8b6f0146123a00dc40325aa19842c98b6f0e9e028c4af873507460cd49e38ff90ebe0fbc536854b0ef61de4545936517c62acc1198c670c5a029447d8a790fba205c21284491012208c6f182cb0c0e0e0414b82ef0236006a4afcb6f014629b40fdc77b03f5152e95988c30a961534246c48d0c2d100e2018b6f0e9e028c53693668807100c342cb6f014629b49b1440396de028c201848f94da4e42201d2d50b262dbc051895f074651c440b88230e864f1c3728ff925661d7c9cf83ef0c0e094c5368b750d061a1452680ed0e3e18f42479379295e100c1288617003e05424afd2d516de028c536895f026e1dec5b18b5f1d5a2d524afc77912bd29b67fc8a23280d267636285050a1a17b47db8eaa9247140423a45938b26248c6b182471d961c64677492381c6164c0518c2f0feb091c765872114d9164e2c982f10fea164e2da85928f6b17a43da48b18882248a2c9cbe71162358c5f3899d16de038c2c98d590e6a0cd45eb877b17b218bc2d48bcf0a8649fc6ad88fa8f6b1c643da4d598ef62d4a5f3cbe70d22164c3bd8b0a97cf358c6b286911ab20cd41d187350d22164c617877b1ad22f9c22085a91802150c7df927f10fa18a441093891d9535a60518d67876a3d5c3758a4c985f1a4c2c98c2e9acb1a442c98b6f0ef62d826b1c7f505e1356e118843f22dd1fd62c986910fe935662c9877b17e9164ea1085929aaf0ecc7f04d558c160f443b94d53848e089214dc29b1baa374c2578dda9aa34d646e384ad1e91353e55a8c1b05322e92188c7430dca3fe4959813317560c4451184069a9b1de46084d4b9ff6182c14f4d47a83a04dc93145939a8e038c349874316de1d3c05186e525662eac2c98a2314812cf639693c907d2052c59e4d4781c61a4c3a7813314813516396824110a60ecc420877706c9346e1d18d1a95e74d5c5798d1b874a2c22680c5330d051ed638f860b0f6a242a06ec3eb01b933e639987310ef6300267ac77b0ef22aca677c0a3189f450c6274c979cca44cc3b74b6f992e2dba669c74f0b85325e36186f90dd631340518c87990603b2378c6f109c931f602b805b03c5318651881e298bf18c4978842b18ed316e0768c598662287262acc4525820d4a629c6ab189d11a63648468989f293450e4c4d880a1bb496c446588ca325a625c60d0c4d3116308916c83871d840e14c418c524d1a124c247226908ee124823b006d30f60c3862686ff02341bf4c3b98062c0c5cf94c5155d30e62b68724986f293c4f44c2b88aa4c42234c0a30cbe1154234421381c2084a5b7cc2b0b7a2dba61acc1917e62ffc60d8be51812150c619c62f052923a61da86c511d222ca5b7cb6f01c61a4c6174bd78ef62f5a617c77b18321a445ea4c2b98562a2a474c6cf11d130b6526870098571a345b787f58ef21fd2614cfc924b1309e9a68650984b028c3638bd191ea1c025dbc77f0a4e2eca5dac02729121dfa5d9c54d0bd62ec60a8811f0bc92ebe395854d0e492eb621f8fbe8303063c0c0839882b71014076414782b6051a5d5c6850d0614aca1242b58a060ad42844ba98d8a3d5c08484d297331d7c37d4b9180be) (q (ReplayFast.packedGroup 6 0x14cc44088ad01c62fd423f83ff0e821b3c12983750b02160c2a083fd0bfa51cc2f485df23fe3e9c73b41bf80d201dc02480510e6a006c1bd8bff14c62fcc3aa88e10fb220b443a8889117647b40988883156a0f141f0833d125a001c5f28fbb014a06540df921d03f2504460448838e5a0f9c3638d65043a30245f293c7098e487460c8195032e18bc5d286a7067a249a1bdc04900ee01a41bd87350036220c00d929711a718b445088bb0c96395421f8231076616f47d580cf1a764f1436b4883a52e2284519845d8b7a038a1bdc6c707ce1cb439a801b1f0a4a5c00d85bd019f21d4450837b019d0ff61ec89cc80ef012400d874f00d201dc1d18d1b15d62c0c58d85bd15f901de034805107fa2c245318bf300ee04dc40f887b11f50ff600d804900d21cd41fe80e30eaa23844508819253a2644067837717cd0ff62de804886ef0ff422640779612298ca388bf280d316d4024c06900ee012403f801b0e9e1de454580e326ce0dc658d8bfc809301a4024807f8d361fd2024c377073e01a47f0815300ee1cd400d80e30ef22a2c34d8bfd174618b429988c70672304c559847f0532012444088ad0ce20dd41b885810b060efc2a385fd10622b9c603404982a6228403f8ad10a8201245f1437780ee006c6b7801b0e6a01dc3aa88e111421d3c1bb8a8b01c628cc9b34403979e2ffc5198bec86ef006c39a80770eaa2384450806902a61de454580e300fe4aa45688541087e04d45f140858766231a03bc06900a20ddc441801b0e9e1de45458bfd0a66023403b84030b6e4d9c2a18409069210fc5f186c51eae0ed49648331010a02f422e4077811a01da1bbc06906ee220e34d81c286ef01a439a801b0e9e1de45458bfd0c5a16dc9b387550a86238446f837717120f845d1407f8c5a1cd41bb8d57174501a63a7856100fe01a2386d367272251c49b040699ae2006c39a875511c21d3c034874f26c2006c39a88830bee1d5447088a1151618b4954843f0e19220e3aa88e111421de454580e315a22f8a03fc74f00fe15861d1936080ff014400d807f0b6e1cd43aa88e10d861d3c9b088190e6a1d3c19a936708c60596a388a5c82ab006c39a875511c220643a7939128e24d9a03fc73500361d3c2db875511c201a603493610e6a0cd46a688a10e9e18b495488d30ac24d9a034c8751abe0552028c06900a20e7c59e8051074601a4106801b160624d42de8afd00fe059468d885f8d92102c30587c99752220a0b2c74f163616d4575407f87462c0c39a85bd15fa1d3c574807f1a3616d40b2841d941a21e445794211ad6112203fcad1114e21ec2da8d5a80a301fc6a9801b00d201fc20e85b5041a16f4028443984764c7a028c7290bea1b0c93c93dd07d60144938840b0c160d5621c84d280a3343400d87350eaa2384361882d103210bc2318b0318762e7c1aa819518ca08c402883d888c721d42a18fbf1882234a20ec7350b7a16d4a108bed179a2fd43aa862f11ca0bee457841c80ff1cd400d807f05f6118c3aa88e1114221d458c837a88c716f403442fb80fe006c034820d05f616f439a875511c2228443a837b23e235a42a188df10fe1b1420585fd01c628cc7f493c7183110e6059888286f7157c5ea92ab08710bee39a801b0262052c2de875511c2228440c904116124aac57e407f80d217d41068735003601fc1bd83e903ba06542de82fb0b6a2fcc0748755173a34ec47083390f910dee00d80690e6a01fc2de82fb0eaa238440c85b517cd0bee10691f10b6a06f4067c37b17e501fe39a8131029a052c5db8b0080d31cd4034807f0ef2033a0b2cd5315d5033e1cf801b0e9e2fc45fe825d0a86052c1f4836706da14cc6a983330462304c608862f10bd01fe034873500361d5447082fb00fe1de45f88bfd0a86033c0e68ba306ee18bca108c12819f2ff439a875511c221d45e98a0d22362f8a03fc2fb00d21de45f88bfd0a86006c39a875511c221d446f8fbf23da10fc09894212622304c31490af06ee2c1c5d181cd1e02092c06781650e420cfc231807e85f701a43bc82fa97ab2fcc5ff8bd5141a2f921bdcbdd15a22f3217dc01b0e6a1d5447088bb11422fc45fe8c11110e150c31692a91caa2f8c1bb843f04622e8c1bd80e882ab2c048f68b0280d317e40a6801b0e9e01a41cf8779134209741f4802902aa0d9c7f088c705f632ac21f8c1106662e8c559819525520a648d3889e80d316dc0348d71803635be3bc8bfd17a61cd43aa88e5115e50846098d6b8c5e1072617c54d275a1dfa034c01b0e6a1d5447088bb103222842db877917a6304431692a91caa2b4421f823117c601a41bd8c2e9ad32c0c5578f0b17fd343619a8d0c8e0f0d54383875482ab00a447b845702a9353e7d289e8878b298c5d28d4f06720efc1e283ef032a065c60494730c1625126b2c5e90191005e78c8a27002d358e36380df065e1e1c171470d90320cd43864d5b96062bfc9be8b009ab31b0c93888b391663d5c1da8b7d066214a407641ff884207fa6aacfc926e935165ee84c717dd34ee5ce82991559343619c8af899df29347ab4c2f960e319c5594c2b865a1b1c9d9942a8b271d14396833d0b252f9e5f98aad18ce2c025b4c74f26cd0b9612382e4860b0c1413848d58ce20dd446a4b118d863e4220ec47f083a19ba4fbc47f1e591a8619e86a0937b) (ReplayFast.packedGroup 6 0xf061e08c8e8d531cb430883530ab233b427186a9142e4dd223ece9b08fa0a3a41ac4db224d166e0bd859a8e1b3b142558ec2800b0f6c6a084a71c1a001438681b71c991f668ef92df1e091d4e25884ab1e711cd66428ceb1cc51c3672b84a71cb11c2e01984728d172484765448f8d8618dc32e4147891e027c21681468cfb1aec36e868a8cf719ec6ca4147942e051a333ce6b1ffe03c471c46658cca199c3348f4c8ccb3bb43328ef68cf73bb42558ef08b2b017423945938cfa48aa2bdc17b073115863968cff067a156a2aad2951ca913e66dd84a31b79136607c820685370a6c3a9448f80ba017c1b644559aa237247a884ab1e95051e0a38366879711141e592aa883b0a6456943c1951a2f145c983c11949100e04c809f0a090f167a68ef70cd23d521bdc60d13810d262a2834886ef1d1c2f483750c16242c4b2852909ce20d401981a886eb100441e436b8e8e242a1b2c54d185e10b42f2424b8e621ccc600422f8e8e09ac0fdd2b30dca2eaa067cbe3088e2fc2024c049019e503a0c2d1cd08c5033e0c285a9019d02fe6b180bf0cf5033e0c2836b06ca033c1b5818503f608bc3ea8d58845f06141b581fb041a49c442f41fb86ca0dac0c2804900361d3c11781fb0ef62b945ab8ea714921d5409b88e110ea0dd2117c74f049607ee0fd8aeb05fa1ccc2de841d045d092e394877b15ca2d5c7538b590d8650849ee87550a862d845a7824b11bd0dd65ab91ed16b10c4e189877086d70614024801b06ca1dec5af8b570b520dd45ac43658b6a0612125c62f286107ee6738aec830b07ec024c77b009226cc0c287f5049506163bd83650092299c0248481091e06142da8bf7026e2f5a1b2c049030a092c1b2877b041a26cc42f43658ef60614024848f0e6a006c5f485a9180616d45fb875511c216f443a8a0d17b1092e3bd80490e9e306c12593650b52300c2da8bf70a6616f460f8bd905d31114204424b8092092c55c87350036123c2408323252d092e17483e70e5a092c3668f8503090ba6024824b0ef626cc3bc8377182909be2fb872b0905092e3bd87d5030a16a40c2804917d2306c601824b0b6a2fdc22384090a66307a125c0490e6a006c24785b5110e2fda0c2d19300931dec02440859fbe018c098895e80ff027404c82e880930214024837b0b5201fa042c0490b52092c0c28049010a0dec2d1872d04de35341b587a706c90dae362836a86cb1d3c316877927224d9c5598ba3180e0ce414c836486d72da43bc939115162acc5d1862d06720a643b285ed180e0d962a2819710ed09be1bd824b030a012404286c507c21cb43b285ed07c233fc1d986a1264215542c9424b86f62c640424185810a0dec67283c51e02092c0c2814f027e09bc22a8a1703160d920c2c24b0d9a0dac0c28721238106161258f0106d606143909216878b01242d48049010a0dec1e2839f10a6508c420833f037d0f162d18ce50e6a006c3a7877926ce2a2c0668c070a8a1d54470862d09f24e4a1bdc0850092006c1e284030b4613646ac874f06f61cd43a7875511c2206438644d98092021420185a30e520f14362874f0b5250a423185610e6a006c3a7875511c21de49b39361180e2e8c2a28c6488c71d1426c4403878a012400d85a908050f163ea80490b5215ec024808508c61cd43a78595078a1de49c8936726c22a2c6038137066a4104316854521a516562bd801b009202142318ce50d8a1d3c1e2939126ce4d845458353026e410419686cf285620722bdc5a30091118e67282fb002f02ec2fd8ce50d8a1d1403886ab27160cb40b98a31252231f42ca821f002d0bee363809d01320bea042c0490b52021217dca1105cd055622188ce810b1dec042807f05f601243a7877926c209742d1815485f702146a980490b46021439a801b0e9e1de49b0936704ba5084355875518262a5c46f862f215e4a7c17d444997ba018c5f042fb8a8a301a0b9c57b11ea52f4076408580920bec0428a8b0e6a006c3a7862d0ef22acc5f185a326ce05cc43788870692227c098839f0a8a22e49908c07174649ac1a9408585f6006c3a7877915162f8c316844926ce21bc09880848893054c04242fb80360bec201c74f0ef22a2c9b08ab304ba3c2a1e2c74f06f71de412e42fb99ca1cd400d874f0ef22a2c12e875518562392024c77b009107e61d991c6837f1c7474786d90ee101de3b1876120ed01a652686fc80a32774392404980ee01240288069019f091c3fa85bd22de0074017927108dd0146024807700a21cd400d874f019e0e8c58189350faa16f4a1081bf045e1124574862f0b6a2bac50682fb10f1033e03b804900a2006c3ea80690e6a16f43aa88e111ca20644579421019e22ec43a86c303f20dec2318a0d0e160cd44748afe86f735ac5fa41f9979a2bf419a8462819f033c5f641bf8d8622ca0b2c5291499033e0b28b0280ef07e403b81bf0a663064317806917e62ffc1cf804900a21cd400d85bd01c611fc1bd80cf110222b446a40cf803620b4067892d07890dee39683e70d8e231c4298241065a508c10e814f05d6358c05f41f9837e0e7c03480770092006c50f81f906f62abc2de80e30806111456788a70a820ff443d85e90c1615ac2ef8131098a4c849518299173d0dee00d8375963611720fcc735009201dc03481bf143e006c5f688d30b7a)))) (q (q (ReplayFast.packedGroup 6 0x10f419c8ac70ad221e443988a51056249c422826487bf091c3618aa2854f0a9c1b3c407043109965e38a91194e204c5ca41f9978a0fc45c9406187660324a608061067646fc0fc82650f864dac1bb8aa484cb0ecc0308fe70ec61d848df8239067607e40b4874729821cb41b3826525923ff44918eaa84cb5304030833b0e8e05a41d991bf04723f9c3b183670462231c06281f912da2d54064872d04ca44349b580e3102222044668a3306db1d1c8a18a4d07be03b21b3c1f90766231c06485b91022225a030d36b298201841d9836d0f8603241b3808d0b7a2974552c231142329044d9ca9f06fb0df4453936710f63efca76436787665304030836d0f860d9c2e148d3936632d21b3c3b300c238544ee83670ec2504437c8211147d233665a8bc515be3274659829908fe3c8a3e1c5b70a9a17ac3e1802686db091c0fc836d0e461c7439083410ec21d8c32e8151085a139ca3c88cc80c353041d988c701924dac54b88d3087a0184508808d14ba08c45884a11887a244419c80e314062a94543406181920ecc46394c126d62a5c469843d12220ce440885bd08da038c0308231115a227c453882b117221ec4938979141a328456a933d177d10f663a8cb5178a2a345c98ca515be2c5c64e40618b7a0ecc46383690e461c74390833f0682450c18984e9093a10f401b808300c2030c14348d3819253041d988c726d6244454b85b50b6e234c0718a1104624e14543837d0d1e227c5e38cb7194e31e45898ae0942303241d988c7102224441b4836d06661d8c508843f150e1a3c5e38cb71522327c6538c7915ee2b82543d2e516464d943be84c7276a2b6c0528a8691a731d45e28a8d172632b46528adf014a234a379c6b70d621bcc9134b61a59203b2408ca2b121e25f449589e51022281a05fc24107ce508c19f80be96a32d3c5b089cc8aaf155c6aa4aa58efa28ee3478cae92f32d445c98aa5170a49845cb433996fe320463f8c91191e2ef45c48a3b067225e25c4cb7f19262b4c99e8bbc8f0f0cb4363884103b62df43c34b1194662a7e972844726cd28ce59193671d124d921bec651244218ac65b431384e20df41894823904606a24e6c7190d95244655d8a6916ca2fac6028ba7181e2c5c61148f187e228ca35acec918411ace7c590030ee1070e35986b50c7e1392064c1c302c6012406486df065a2e62378c6130bbd1b0636088cf0d6e1acc01186f086e3101c3b841c386e2070c48887f48b371aac64341c386e22c444788747139a0dc412383ab237e09243b1833b229e3eac396805d0a02054c23781c31d96026ca30859a939b27341b848f186e2091c299cd5d00910e663b3945f0d610dc61b889bf0a650dc61d98b5f153e0dc42d183710b520e623ffc6c511310e663968b5f067653041b8816702d21d343558c290b5a4434071869b04ce098c0b4833b0e5a00dc0768435176d0dc61b885b506e20e640a994c116be0ecc8df82390bee05a419d87470d36225a1b8c39929822d7c19d872d02d20dc42de92710be61b143a38c4d0eca450c886918701da4b34108941109d90dc6a608b5f16de1ffc3a787790ef64d9c9b28a4106e2038a3ffcb5f011a26f41cc86c529820cec396874725923ff4755843f089e190c39285410e9e1de43bd936726ca29044788c1287332d7c1d9839923f25304396833b02a646fc3a382390ffe3f9c3b18169112e166e3bd883e873353045af8bb507320ecc5e985a902ce09cc0718b6f17aa04c45c44437886e166a5ead0e71fcd2f4e2d68bb596be3bf45af874729820cec3968bb504ca038c2368c4d0e8e2e7c1bb91430ef620fc0768bb7810e0a6a5dac5bd173f1d3c3bc877b26ce29045fe80cf0812304a4b2c52912c90e665af83b3237e04c4a6083990b522dbc2d680e317131d3c1e5d36526ce0f2c520439987662d7c19d91bf0e8e2e241cc817905192e265af83b3237e0cec8a794c10e5a44d43b08c830e8e31343a78263173e170c1bb9143171203b25cfd1350ec216f41bf92c90d3629325c4c02f0c863e7a5b4c33103812d8e04f80db04a92d8635d8b7d244d2cf674686ab16792d7ea60804896b3517c12d4b558e8e1014133839494932d8c1cc4897912e28247b68fc914911ffe9328baf004e3f243ff483587d2052c6a1820d116620d22d3c6df0e8a1e3c2d34b4f8dbe169e2d3876e967b29340ed4afd8c7e1d0c37784350d012ba636e863925692b9e13689c280e735fc75e84b100e52b9652686fe95a303ac13847c392be1f0a4b7cf9912de095255cd22b0df1095e39683690e461c74390833f0682095c6e0830f006e135c0418a4d050e3de49f1827092bb257413b8192956b0a043804a97848e3b2c390836894bb0da419f830494931cb43ff836891ab3d5c7e683310f1640e405e8021060922c644088d50d2222c2519ce3d1e41284644b8574939b091c6ae49c996ee1dec5aa49b3978a0a6456f495f969251e45da4927924e2eea496c4351f523ff241ad17505b203040278834924f2fac5bb8ac9267a31ea47dc62b0cde47ac326441d992610745de483581be137a12bc257106923a602793fa91ab1a443498c8a91a7065c8cd48cf93920b8a440c8811106323a459c24524610c161488305051922b64409373244232da441c441088a31d2440c443088a31a243bc92b053225f242fc6bf1f31) (q (ReplayFast.packedGroup 6 0x5c42e1433b831223a219cc2911546014c32f43298bf249e2186c1370e0a4ccc3aa42e5826e4f0ca3842d98dbe510a166d27d27410aa62fe8fe8854f1d8c17542a3919e09a406f82b8853f357400d429798d20294569427d8536130c07142659242156a12dc69b249d095e2f6910e848f00b40178642848b18fc36f8b59223d053e63a8ca5098e32d209fc13f029e00da11ccac11ca907e6363876b0eda1c2208ac2ab139a04520b9c789053505a65f58c23098e303a0b3c27d2465015e02b82d882c71b1c0b941598e864ac495a848d0d01054e05284c715b1051e3bd8b5c819303245c187371729032639c873b193d02fe36192c905450186644844718e1001e003874300c20cf41f08cff0e5a0ecc42986a1279222cc99080350c762bf42b08ae680c3001c03080bf04d6059a05fc297000d018600383f500c2001c0648743017e058c19d826b16e651a40b48347045e1b94245808d16d61a5447c828d1a020c5c118892b12fa286c3878a2a817f001c3a1806125663fe437282cd080e0c1c7fa8baa80c3001c1d58296805336fc3a984f8800f4dac0308853005201841f0872d0d8a1d942f692c5067a33fca60800715ce00d435040078d8a4c8450a800680c300a458c802907661b14030942310820cb438e833f24921fea034c6c50dbe3a340344061828e0ecc030833b0e8e00a4362872d017e17b43a485230eca0d8c09f814f16c6293401b8263149102fe1d980610e8e051c01481d3067602fc7ab82730af502fe3a3833b0e5a44d43b180be828f0ecc030833b0e8e00a43968fe7237e2a5c3b18239048a051c36287c70e92190c5b1855a828f01841d98fe70ec61d1c19d80290e5a074c05fc3b5270e1ffa030c0290d8a032439681470e8a264c0308153017e056412b813f03f2032412387f508d202646828963125625f447889ba84af1d1401486c5044b1b7c1b383290df905661d98a9702a6051c4c980c9035a05640fcc5ad14824d9c07186b50d1e06165918b2726c905663a2806100521b1439682571d1a15fc49b86cb13d61c7c9f341538b46051e1d98029030a054c0a387c70bda0564098822505ca0ed446a87ff26ce1b3c21f84c5148215ac9b28879117e0e720acc029030a0ecc1128f57076a023419483310dd625740764147830a03240a9802903f204c40a7822505ca3d5c1da8147163e1b7c375899d02be056421f844f158e4d9430380a326ed08960c281530b8507e60a98185076600a4a6085c31eae0ed404686eb12ba297411c8245207226740af844f14d5056619c8bf882a700a4362815324ca1be43758c2c82a707e4014815902a60264072815e82a700a41d9815303f21b140ac8af506d21be4375815f20721c020fcc02903a71b14a5f418580521b141d9872d0be616f4938821d0b6a1fd40c2860b13ba504461e836904220914864896e830b49c43fa85b50e5a08742f986c5030a30f41af860f149a1bf436f8767270e0ad20c2c5f32982061436b85670f16074c0198023146e2cb20e9cfa509da03ac375825a830b49c43fa85b50e5a08742f986c5030a00cc2168f9d0f16074c596418588e60eec1228fa509da0aa41b4414b86621bf20a3cca5193a051c2ff8cac828f30740fc83c0817f17b43d3876480c31acc186836680530184014833d279100a61d9829f26d6018477e837d01920a9c03082250462091c0148147030a0f7c52088ad017e227c41588b9124e4d943be897917864cf456d41478b4600a6112824704620df406482a7005216dc5084029844a091c118837d01920a9c132822500c20ecc79b8341029608e41f4802911ee17e4655814711d247fc7fd86a50326184c1058a4d147e1bfa112c22500c10df60308efd00c20ecc41a42a780c20fa41d9872d0d764be414f857f16a2453a14fc787284501861d980611f56091467f8239053e15641239321067a1cb415393750e8a18441be84370c850df63a2824504720cf467f872d0c9e069c35442a7a6d60a9c14f83b300c20cf4a118fab04724c841f08cff29824f4c7dd83f9034e27ac1be85c327e2293430986eb09110df61f89320854f0ecc7f08060853f0a7c3af806107663eac11c833d28464c841f094bf15cd0a7e1d9872d00c20cf47d5823928464c841f0912315cd09960df837d1481092623f88fa848331fc648847f187d06fe440895480c30184124816308c60ecc1249423067e09040df884084830ecc12494230e420f9c120816300c21d1415386c0849301843a283b30e5a1aac2d382490c22154c3d38773070233b491b843b0cb60a7a124c26504920184064872d0b4e4dac4088c5307960f7e2d680e28797290444080bf150e1a3c65b8c91194e31e49498cae84cb16a403042498b46018205fd2e516464d946108c170a6a131c87d4061a6d65304030814f076602fc0308153298204fc0a781310e5a09941e5808d07be0cec3a389bd125a092448084c28493032412382490fea3b2c3b1809b28c220421efc0610262053c0a994c1019209941e5808d07be290421e808d00c2053c1d98291051a0c14198802d006a181c3b092c9213510f611889b287bf0ecc12393e906090f2e06483df01c629041e5868f0d69099603094b32982054c0a783b3019216f41ef826506762d541bb881106d909962de80e3026209941f8c60b0bd230f2132c8811222) (ReplayFast.packedGroup 6 0x9643b3830e83bb15341b441a1834204f40ee43698c26505216ec6bf09ae33c209ac5fb03ba4fb409a42af85ba48241578036839f05240e7423f847e19fa18ec1d3009108fe157823e807f137401f893d0e3e0c721a4d4c100350c9e4df801a82b711e447d405180ee01440ad877b17c9056e003805100ee2a2c3bd834900a201dc5318bff16122d7c193839f02b6306c3a383771812151c1b484eb17490da64d381971f0631342da889106da2fcc3f080a12361056e03b8051134e056a193cb6f00ee014453185b5064d0d2603b80510e9e16a45204327861a2fca151c6df2041094e151832680a3014412983e085ff26241d3893a84a716d42de85a900a22d7c5b780770ef6038c4c48bdd17be056c58d8be880a3001c3bd834900a20e7c5af8b6f00ee1d3c3a8936127220da41299287065a030c21d8cf484a71de45fe8b5f0e8e4e445b7836f00ee038c117844318264c34315847f113e229c45588550e8219bc25c84b704a60bfc36780750a6e0a1c3b79137065a030c8fd8cf5014a38821b4cc4d0d361de45b786ab01da29340439287050e038c135844318264c34453887b0786168c5f843658a8e301a1a4c5b50ef601441cf8b5f0b520d24135843d045d0d265af80770e8e450c2de80e308da0d9424e834913222fd45f6815b08fe0ddc2748bf71a8a3d6a1a4c00716de0d2460089ad1636307c0adc15b01be06f435d86df0f320db21a4c4470c561024a63886e82b71d1c0e0876f25b2183c0ad405180a20f842da805116be2dbc3bd8a5917ba001c1868afe837b1d1c36f8e8d086d01460038b5f16de01dc3a78051068610040de872b0ef61de49c192d90a5e0d242da93611ff20da430b89070aae06ac6b643698e5617ac308890915660c8c227434996be092e2008747043106f60288b5f08021d1c5b780770e9e1dec3bc938325b217f43678ff9043206f49b39365173e1e4c3088c06837b2dbc4c6837507fa092c4438bf517ee33cc5f740518ef60d245af805106d22dbc3bc83c10b6a2e8c19b938d19ea1b1c9e3832d18261cc41bf81bd25510dfe5af807708860dfc07143c18e9e16d49b243498ef601441b48b5f16de1d3c22d833708d24e341e083770692123495488a910425074244448d888e122650f8aac8693296c1a48a5e87831de43a79391019e4d9c1e092a888d34d945fb8a6706ee111c09b8b671819116e52a830d17390f06939941c80a31dec1b484810c5a2d7c3a78935147a2be43a383c11602116c54a93610b3a01448a188f50d8e2c0c58293b310a1116e57c874f26c216740288b03160a203c56543c189022dbc97f8779113e2c1c7ea837707810da63bd836880a31cac2a687b500a10da622d8b5f07da0da43a384638e561aec9ff8b4e86d30da45ce8b01155a0cdc11982d5137e2fd21b4c69d16be2dbc2238779100a0da4231848908d21aec36f879889132dbc09b8d47265e2abc2d48cf488d331341b68b0688c728f436a8a2c86d32be4553836914a9091612286ca88b70cb40ed43a59a122c0c1d28aec889f23841ef444d814a131c722444984d610f6046828c887708cc0528e2486cb19141b244378d8e1c22202d27108990fe67548c6087eb001c86d43e9820238c21f3c233162908a60f2822886fb18bc67b4369826e4cba1b2c44301c50ca627089e883930a6c0c88bb281bb026c04f85e280f70d0c200807b175e134203dc3e527a501de94580dd00f6053429983290b6a01dc235869b1d961c8438f86c303921a2a1afc5ef06bd03761be80dc86734d7459540dd81ba0f9c19c8cd281bb14cc06e8c4d0d864b241b44267880a099c8da429f9f0e250a0e4c747075e05b485b83471906072468e8a7481bb0fa403d85f501ba14cc3a3829f0e521b0c9ee8ecb22de16941b286850c5210fc37c86cf07e20f7c470887511761dec402844908b624621f8c747189d0fa603d85330e8e0d9439486c327ba001c1f3859d053e0f7c4708c4f035a1dec4ca899b12d224d42a38c6487cf45bc03d820d0e521b0c9ee85330e8e0d947de8ffb281a2a8a1efccf90ea90d9670a860b14410ace07b8a34835b1ccc39889f880f70f7c1f082b300f614cc1ef874f07ce1a141f4869b0d860fc4247865d0c6a16641b293b9035a4e443bd877926ca0eb45fe8c13180e2e8c23f8fd287e30acc003853307be0f9c1f487d507da15c493c43e98e8e1ca41a1889308024e0c96c852f0c2e15349b88baf1ac2099431a846b06c901ee299874705661ca453e807b0c6611ac22b89fb18710a8e02a82a287cf168c15943e18ef24d021efc5b50565069e2f581a686cb050401341a7834e0d921e5c481074e300a1e0caff101e487458243bb8a8650c21d9c54728610eae1d7849485671f541594381989a166a159c2b306fb14cc36192c9189a16f41b4c69b18b50d7e30892a685671d3c159835f0b860ce61cf86ab06710d7e14f800705661d3c9b09391061a4d9a159d3e91aba14cc62682b30d861d1c1bb9143277216a424e835f073e0ce63618aa306720d9e00e8a4c86c71ccc398824b074e2cd21afcd5d000e14cc1b7829f0ef6092c1fe875511c2239446f8875111222bc43f835f17da2f345f78bf717ba2fd423f8d451f0618bc2c08671217e3ca21afc5630aca4eec09b8a57088229621a0c609169214c20f0c5f9003e055c0f041718326))) (q (ReplayFast.packedGroup 6 0x1ad434792a9113e20ac0a88c1715b62f0c20693f882a34d9422286b50d1e4aa4453887b0efa0f0c0c2835f14d104d6135885a819700e41d885c2816f11fc39b8fbf1f9e21e42fe88af02b61dba041c03907624d9a03dc543055101ce613937c807316d450f80390c8a0e7c03987470bee1cac00386c5221e4f1c1f68343080208646bd839700f6098c321817b0a9d01ce01c8015073e16dc2d186450b72038c05b87470e5601cc09780830c8a032c0714073800e19142dc80730e8e093409a87470a460d0c2008397149a05e414841358c8a038c972844326c215342f581310e560fb42318bb114da4d949668333272e34da039c64501c616e400380b70b46020c395864501c601cc097874701974b9459180cb26c904be3a38c49169d032e22192a91352227c45386cf1faa218c3b7936f0bfa14d4a508c9a80e71d1c395802721e6032c1a184010a0201cc5d740cb804e52142a685eb07da118c4af81508073149400a80cb0071020e3478082819716dc2dc864501c61a3c05b808398421df404140b78b4608ba041ca3b18ad00e600a85b91a6e05c401c80e90802073a01cc39f0c8a05340b88747002a00e4041872316aa001c12685b90b6e168c09780cb016e098c0c0831f026a02cc3b0816d947e1be2065c015000e1544391854104621cac1cf843f0196194c784889f07de20ac0b68bc316824fe48f4416d8ca6227c0039361045e4d943be862d180a30845d38737286104be913871f029a1afc379920909ae070451880b3063d020e395816f07e900e60a6854f010600e41f280e9080208fa01cc14d01061d1c2fc80391416282413192ed0d660b7403440398b7219140978747087e15b40a6854f010627ec2d1872b000e1c94314864b113e22a47ea882b101a05b401c864104c650cc0c081830f660a1c0508317058e0b2c1198afa82db05b49f28397032a0fbc0d181dd20be2ce48298bbe83bb2f0c8298b4083472f048298b3a825f05342a7808313f62d543a385f90e56009c2a681dd03462ebc097853d01da190c043826306620a1a05bc5f91d7e1a640f087610a19020e0a6808308ce02da097c16d025d05c600a85b91a6e00542dc81710e8e168c395800704062d3c59192e526c24d9411984c71caa155444f86cf1faa22e43b792610bfa52845df41718e8e05342d1872b000e19141cf824d0b6e009c2a690f30e8e3134117852301da28c4526808703260a1c1c5838d0a021c94039c2190c85005650f8015000e2dbc03985b50c8a0074016825102e249c402841718276026404d8645041a0764098817105fe21bc316880482e349443b085f50b7a0c3a0b3c983074e24e209dc93f074e2642063c947074e2682039c69b002900a636280b309a5005600380290b521de43bd839f143e00a42d1874f26ce4d8467a8233122a2e8c19b80c714c20d6c00a8c0700e6033a063c74f04ce1aac07680870ef21dec48a8ba326ce19142d68a3101c605c42228131070901ce3a6834b0bda27c41358931068e06a2014c0070ef6031c3a7864500524d845818b01027616f458582e901c500a6322807308ba059c039813b0ef600a45b784450e8e31348a1836d00d2271ca0883d9159e0f2c2048c1e82cf01cc09d80290ef61d440638a1f16de191419c8aad17da18ac3a385bd04661b148a1864d01c6293444f847f1051056e36783fe827716f411740738ef21dec3a880c70052287c5b7874f26ce33d45fe82330d8a4f1c0398c13075a10241da843f0d9e056c75540c78b6e1914071822f0b6a01ce3bc877b0ea2287c5b7874f26c233d46098bfd04661d1c315847f23de23ec44f86cf105621fc45592d90ede19c41f784010bfa2e8c2c1931d20a643141df40298276059c2de877b143e04ec0b38b6f0c8a11b40718365045e1d1c626914301da1274108836d005206cc9d88050805331343a3914301da03bc30c836f06da293404380a1005201cc06387e70fd6209440a83a9064a520c1644167800e287c5b78645073e059c04682af21761dec3bc8b9f019e24c41e386e5137e122c47c922909ce236c8c942af82ce19141cf8449173d059e322822f173d04ee2da80070b6e287c3a78645073e04ec1178363055e059c3a380e30ef61de41f09361049a304c5fe8845092a301c315889f07662e8a0b3c14d0bf2059c0ca85f90e561d3c3bd877907c24d8467a91230406464c5d1829907ce5312157c22f143e01442fc872b0e9e19143bd877907c24d8467a80e32246080c6098bfd182a2e8c3a3823308861acc23f82991d9e1e14766413b943e19141ba813b00a20fb43a38401270609347cb92d882772dbc1b18761143e157c3a7864503660f943bd877907c24d8467a80e31746304c5fe82af066e31341198443108a18ac23f8317109e0e6c661889f115223ec3878549008622ac40686cf027619c416292d921c61ee21bac761278d08de4a08994802f0cb43668ce5002e0d2c0ed8a75075602d45ba82370df90d96222844317b90c3e00e802f08e6142a157c77907c2304c5fe8ba30c56211441b8337113e4ffc1b2878c84b31ab437c41cf87ca1afc51c830f047d068610685b50b7a49c435f85fb07ca4f740d081cf04b21c4c15780b303810c3e35f845309b633c212cc6bf0bf63e74286917509b616520d1c72b0d7e15344d184dd135651d484f81a30c82) (q (ReplayFast.packedGroup 6 0xccc17982f505de3ba477b8ee122ae0f3c19343339de2145404880ef21824ea427784f30b8a0cae7c98eee864f0bbc77086ef0eed0b667788eed09523bd2165c4b31de90ab60d981b71d32047c1e442899e66397a112cce10ec90706144905082df2934873415193a2250c3b8406d8a8a04dc6464039943e00e40038b4b0d6a01b42da815080db1ad41958c210d6a001c5a58ae100722a44156816f06ba207440f880b10f6070420d806d059631e405085a90ace2eb464f41c180722a44156835d103e1f7c45b8c790d8a17cc53b416f8d6a001c5a582ad144a08c43238cb307e245bc5ca843f0b5500e635a816f178e0f942fa9279196600e438b8996807305bc5e383e50bea49e46598a1f144a08941eb81c10b7a00e2112c33316da265a01cc007169605bc5e383e50bea49e46598a1f15c208cc2da80390f7a11b467d899682df287c0038b4b055a0b64659864720a2205c4158ae1044a530465b829902de0c9a112c00716960ab416c8cb30c8e414440b882b15c20ee46108b951ef64cf41498cb70d961aec38c822485b31b0c35a8ae1000e2d2c1dc82ad184228941f88b9516fa29c415882d9196e0a6499e882f1062206c45f905104623b2c31487190d461b3c1b843338eda1a22195c5b519210ab600a800705590c9e57082991696191c98b92b720a10c960038b1c863f0054575402b803a00ac48789e512a627bc0ae81370e690bfe00a8af285d300541d28b3917060e8460242dd8bba517a168c1b90086045c049806b0a420bd406c87af0fa21e8c0ce80a90b8a13bc27242cd9a26059a03dc54700f50b2604a911684c7098c16484ad0952360a164cec1096a3602163cf4306e60e4a162cf4f09e638ea157c015055e0e9c69442af802a2d4c1d18bda85234d3c82a426b979e1dec3be8c470b7e310a133c29927be4152131c70d1b09059604f86c3143a059437c4259a4521bea10bc1010a7d078603580970a321ec2065c327137e01243a589bf009209ac10b80cb0dca1a0a065c9bf0092032c34d85b10b3a08ba065c63b0c521c7c4df8049002a17e432285970aea10fc9e387610d8e192c07488a511ca1d543bc877b0e660964065805903c23154117425988e252ac2cf8bfc842f26fc02485f90d8a085c38f82590a16165c8d24259937e012410b871f135618ec135872b075e50cc9258476842f085c22c84530b46500210bc72b04d6282c391854d042e4f649c390aa8383087c14885f504ce0f9493c826318fa083c758809d0d76448c12c81c123510a46a60829085534b7c37c4295802a0ab2148c1cd2795096635d825884cf087c158922928064f2a131c21f000e0942126cfa70c12140a120c0df080d08de07a88b48407128c1954181808201e4a6b80f91d69059e21a8c968277007c38540e58356270a063cd41030212ac1ed407390e2368200ac007002a16a42d780730d36493c039401580e6005406385bf040650840398015018e16fc10187d524e229f405180e5005e007424f85bd048211bc449824902ce08dc09d82ff100611041fd424981ca00bc24f80a3013a28944ff89d5047e27da120c5b5018f01cc1d8924f0ef2031a11fc8771455080e4a489a7074e286a039c00700e5073e53d8241083a0a5c71741a397b62fe45f58a69180a2aec0b481dc834330fc0028a7a83032e1c74a8b871c26394a039ca1f00e501ee2ff829480e7073c0d085bd03420fc40d181a1002a290c2b780731642080c2da8181141a21cc3bd822f138221fc03d8c188407068c0d08051276202ce626836c80e700540d18a43034201cc5a1847f0d8a2dbc3a38c4d228616d41b68069149a03b40c084050dfa02cc2fe86cf0dea0b443bd887325322c220eeca0d08820b320e7c5a90341068e0d183f10341068e0d085a90342068c0e783b10b7a005464e81dd191e317439b847f0e8e31348a189c106da03b42fe80b3037e3f3a0d1c1a10b7a00540d083b1168e32745468c5d039e323c0d181dd845e32ca0d1c1370a861594439887f10560ec439b847f1fd217f43a3914327024e0c0d183ef178a234c87e41cf8b6a068662681a10d8631645b04185830a18dc23241a38e8e1b7c3b785fd00d2220c7e741a18762005452041858fde0504639418197e60e9c5944179944e14220b8c82b02df1b3c6bc90fc82b72a4c09b8c9282a3324409b8a90826b065c82940cb82ae11848d240b784661a3c1244083888a02da00bc4430b1e211200ac017002a0e7c06585bf010616a493889e5144a028c072802f0c8a127c4ff85bd13aa1f6c23f84431ebd020e32285a9010608ba065c3b1002a493c00b4083800e023447c83f3089100e632281a101d1005e00b85bd002e00e4322839f0e8e038c6269143149a03b404385a911f212747ab846d053501ce37383b4802f005c2d68a1f073e00e400b80cb0106359c1d88007002a2a7c9b086b525ca18ac0398c9b15b6150c39b82330ca2227c45388a90f1a21ec410835123a101ce3be8abb180a08cc03940cb811a23e41e38a4c80c745541eb4017876200e400380150c8a0e7c0658083026a313407189150d561114526815b0d8e339400b846d26c21ad49728845113e229c415887b00c6305c5e18419082e103419b83bf1d6e0a4c4e382e680c711143be815100c61e3c607415b8c8a038c222839f122a00540ed936126ca) (ReplayFast.packedGroup 6 0x397a105c0db01c2037c4ed8ee7138e389c0858d9500061c7439182d91de203bc68384f704163a6479f8b8103720aec1618e5f1d8e048402d85d707ea107c322930e8417037c07089c71c4e3bc427b80db13b63b9c0858d95002207fc46487a11086188c7c3817f01b3171406c41ff80061c8438e872301be341c15d82bf0415036627f8eee802307fc00885871dd900460088eeb020a389c0238ef109ee15dc36d884b10b21e8c06c41ff8aee00447758ef11b2a161c776804103fd004677880110a263864776420b99c63b82101cd9502c30b6483a40118aee000c77881610b0e16247768e750022365409190911d663eb42e88e9904160f42008ceed05b203bc086810b1dce3acc0f3801105ea07ce3b68ef682bb06cc003815c8363365401d809105b203bc7ff41619dd2036c07080df03623acc4ed8ee705e60584713810b1b2a00ec04882d901de162473a81f31ffd06c6774857705b203bc0f481b11b2a043477382f30b0e162477680111ce906c60918ef082c33bc408281071b2a3acc091c58702c23bb2081c2ad1cbd03660828e2702163acc7998e5f01de02a410f81b3036e1714035c26d1d31000e0018ef101de048c776806b0a2606c4713810301b23bac27b82611dd23bd4101886b206a089c3b6866484c3042c759810d1dce024416c8ef101de0bcc0f487ac81b3040c0858eb3021a3b9c0d88e2701223bc40918eed0a2601ac00180ef01c2014c260826109de13cc777842d291e0b7423785c51d3215cc0f28e5f0da20b443e88ef701b20a2455e42618206043477381b11c4e3bc40918eed0a260b6407782611d8e25dc7e042618206130408682d901c6195438042298312397a081c1b11c4e048c7768d9504523bc428982d9020508a627780030362389c77884f31dde13dc775947901b6038406f81231dda07d475989db03b507d67138d951de2144c16c80ef02361f9c43581f51dd608a429c80f309de13cc11bce9929223bba114c61f1de1087e0778f3301521b8419341f58a2613dc29d41b185b204140838d951d6641d477880030246041c75981091dce1e543ce8857102a3bd446e8ee90eda3bdc3328b0c82c315dc2c483151ce90496207898101fd048e091807380e6389a091c0031c323bac2c382d91de203bc27b81251dce043c0868eb31b2a048c0b58ef702c252045508eee82d7145c29d41619dd63bc427b80a11dea000c16c80ef1a0e455c33c816b1dde141428885390c323e1c7ee86ef0eda17142ed801b072a3a64635948b16ee08a40b08e7482d717645878d9b10be3e1a092c0031c323bac77884f70142341c0708587062e05ac25f8d9502220494311861704c2145c7778ef7290217648ab416ba3f60b3c33c86fe824b0b64778810381de483c36940038006019e7788ef30c3a3acc085810f051d000e77980031dda01cc71380671d66042c07d808b1ddd03ee0858d950076040c778851505b2440c0878ee702163654778851505b2038427784f705123bac770842d09ce1a7407d832b100103ee15f82ef00d60a8490182151d8e2aa4195823703e207d474c81251ce9019e048806b1de20b641f481031de2145416c83331b2a043477382f305de3ba4770806710d621a481a88590f4603ec777842909e6512c14184cb0af23a642e28e7507a606c207dcef101de037c35682891f823b1c10f91a102d60aec1e980fb01590a2627784f712b210b477541039dee040c773810d1b2a043c75982d91de2238c091c86b02370b641954103812201ac77882d905ea040c1f4886b1d664114085828880e70424082828e80073bc47798515000601cc77784330236389c08281091b2a3b9c17a82ef00ce3bdc770886b12b2411427e82b282373bcc778851502361eac438806682373bcc00180731dde10cc06d83331b2a04340858ee71d660bd41778ef71dc2256435684ef1f6e3f0479985ed1d8e397c091821f02350cce778851505b2019c435832ba08a1b4a07dc1b71d3101ce778851505b201cc4358869208a21643d180fb1dce04240868e2705131b4c6ca40fb85b23bc468382f305ea0bbc7748ef71dc203ec71384f31f823b1c10f83331dd6017c3698d9502160cac1448eb2866713fc7b085c50b8e06cc1db8e988657038406d842b097a00dc24c8fb10ce645a207dc2d9020a03ec6ca42b3a9ae3baa039c2d91de203bc29c84f31c4e04246d08ee680073bc477985150016389c082810700ce36547598ef105b203bc032886b10ce4114006800300f1019e16c8ef101de14fa005cef11de6145416c80ef01c202440058e7500ce07d444e87b710ce226c29c84ef09ee13cc7758eef1f26171430085772305002e7788ef30a2a0b6407780e101be036c0058eb302161fe46ca8ee7007601e4039879e8117365401d8ef10a2a0b64757400b81223bc4779851505b2037c19585770666210c00680650002002c6ca810d1dce022c77784f30566133415d82c3057e1a7476391a11dc1022e0328d9501163e9a199c2d91de203bc07088670a7213dc8c18eea86573bcc0f580911de2145416c80ef066622749d488670b8a14e427784f306550cce16c80651b2a022c2c689c4864f397c1568eee85b3128477880e11a0e0b6477a84b5095e3654775810d020a042c21591831c323b9c7138eb3093215dc2c685851de618740f58e7500ce))))) (q (q (q (ReplayFast.packedGroup 6 0xee415c928e807b001c57840138026028c77a4013827a002402e906d085600dc490800900ba41b40d980111d32341c70c818902f6061c7798d951cea3acc07c87910026088468986090b861cfc62f40138f3603e48378ec68023002402e906d0136047c490842b08de1b2400885fb039610e465d401180ba41b4215846f0d92001c4b940098b6e004427785a30011004677885731dd600442af85a30312365402094d70f2e211c10d844b1dda108c7d38eee802312c4005c1891b2900262b98eeb1de2157c0058eed03123e9c6ca8eef09620104a6b84f108460022005c5731dd63bc42af8001094610840a6818904d23654713804129ae13dc004d3030f2d000e07b89770151000603980091de6000c7598ef10c3a145416c80ef0122004429c886910ce21b43d187e9001608140548001008a00ec0068ec71b2a0a0477383190159002e0098e5f00063acc00581b3036e01aa008cef109ee004477540139de2002477980031d66187428a82d901de010c0dd80471dd600445c580a88023002c77880e109de13cc96d8eee80070024779800301c2037c4e3810f1c4e3b9c0088e5f00261f3c01e82bb057e07fc7708e9903e208ac15881b9022e066a01ec0130f4a037c07089c71c4e042c6ca803b00163bc4077915b17f602ac7758eef09de4b6a009c0df01c2271c713810b02363652008c00b00123bcc35c8e9903e2000c008822101be03844e38e270122042c6ca803b021e3b9c77880091de6145416c86d30cce1e5c17982f505de1e8c7748ef71dc21b641e782b10d5a0aec5fd8eee8023037c07089c71c4e02440858d950076043c7738ef100123bcc28a82d901de3b1c369866705861e5c17a82ef0f463bdc7708bfb01560a24777400b8b8a002c0088e990026389c0db81b91d66397c085810f007a016c143403d8006171400580111d32004c71381b91cbe0484004877f02b9004e00480030e46171400885e10bda1d8c3af877f0bce3a6400581b301b6041c75981b51cbe048402a94b316f20d8419e8a17067e138c1294011801606cc77880091de61454001812b07a206a477483d503ee3b840088e27020a04240838d951dce3acc374861d081e1fa426c40118006002c0d983d11dd204ac0d483d51dc2002477981f71de2145407780111dce04346ca80650236373a008c003001606cc09581a907aa3b8404a83d11dd20be40048ef303ee3bc407780111b2a042c759861d0026103c10340119de20024779851505b200ec735400b80160024033400b807a3acc08580111c4e0024779808901a6002c0458eed01f63bba044c0ef1de20b640048ef30a2a0044713803d1d66042c6ca810f1dce029c0238eeb000618042bb80891cea0e2477482f30361029e19588948113002477980e10aee15e48c18eec808f13dc5c58f60807b002477981eb1de218740778201002700247798ef105b23c743f640119de20024779851500060b6407781050212041c6ca8ee71d66019430e8011007a3ba420782f3040a1f8c09280130b7a267a01ec1eb071215dc300889b0fda0802008cef100123bcc0838eb30c3a04140778e7506161f9c82282028013000c16c8ef101de00440538eb30206002477580891b2a060402087950f2e1e6c3e587a30fd2011c74c803d1ec2411c1008e270c3204247c38ee70b8a103c0ce8ee9023203fa01ec03d00e5011e0048eeb05b2029c0448d9503021e54421804700063bc409581ab0792036201ec0091dd60b6405380891b2a06043ca8843008e3acc0018ef1036e00f474c8eef025606ac093c5c509fd02260538eb3020a389c04481bb045102260048eeb1de2041471384f7021a3b9c16c8f610f5621c43718ef70eda043402380a705b20224093404780123bac0538eb305b23bc40d981611d3207a408681051dce389ca51804709ee3d8454c87ab10e21b8c77b876d1dd2103c17989851796213428984bf1dd907a60b08e990366002477580030022029c759810305b23bc40778d950302010479f87950f36411c71387cb0fd204241008ee70c32103c7c38ee90b8a0e240ce81191ce905860d980091dd63bc40b08d951e7e01ca0b0c1b300123bac0538eb305b23bc4077810d020a3b9c71384f71ec207fc3d487ab102a21c43718ef70eda3ba42078320801300240438d94824f3b9c75990951dd1040e0f481e71dd203fe1c48e74807b06ec0814009814e3acc01e8e7503ce01d403280031de203bc70c8eed0a2607d40848ee702c2411445a8ee1045603fc04b80931dde3a64095800881ff01d40538eb31c323bb40fa81091dce019401e8e7503ce3bc42898161208a03fc774800f03e503fe03a80a71d66386477681f502123b9c778851300ca03fc3ca8202807b01d403280a71d66004400182d91de203bc1c4812702ea3ba41a2817b1cbe00f470c80791dda1e5428981f5021200247738eef012e03fa053c20b1dd6036c07080df13b63b9c4e38e2702163654001871d0e460b647788d070da61e543fe821f09de13cc777842d05ba293c74c869d044e029c0dc8e5f0242017401b85d704563b1c9018ee0844f000c06f80db05760b0c15f8ec71dc2088402f89e10561087e16c86d30f2e1e8c01d80030e3a1c8c07780df01b6341c5c08fc101520aec15f81ff1d8e06cc7708e990442017c1fa82b10372278422b833d0fa6) (ReplayFast.packedGroup 6 0x28c02c8049035a00541ef88e11032001c2dd8049002a028c04e834f00aa240c1ae8fb3125e23f202cc09913aa001448740558132015200fd3bd003e007431a85b50b7a011c02d802b0d861ca4a0c805900ba4f740ec89c11a950176318805f00b2007431b806700ba02cc182405d80b6017c03b80590c6a16f42da9419087e007c31885a90b3218dc39086290d8616fc03380470056010c1cf86270df21d8c367806b075e01743ea904f01ca01940e781af01a2031c5dc406fa7aa1962035c023003a0084127813f24de1962022c47b0089019e2de805b0d861ca4033865922de1c8438c80530b6a451a033c6c3156901962408b1d16762c9454d8b2f1672131c0ee405d95262a045238a8314e62cc452940478b7a0174306804680bb1b0c37c852f0e02016c2d98fdd04fe0d9c55140478d861c0419683310df214bc31080070bfa016c01580430e5250843b2876d008e293413f80570136017412483ed009207640bd93f680bb1b0c38086f90a5e2934196805b008641c439493dd11260124026405b80565044205927100861b0c3e4402b80561b0c380810f02d900ae36187010c4a188c2df802b0086026404f927101ba49e416b827f00b60054024820d0099016e051809f0132026c7a98f511e9e3a9416285c713ad015602680490ef64e0c41f404d814624ac4878a2b13ca1134503402b8b7e001c108802b0bfa18343058a65008f4a2c02186cf147e49c403b803914562794503837d13fd00ae1068043080a01dc02387730ede4504599801d005e026404f85bd0b6a11bc01540478e323b2a022ca6f17722c748258c50808728740b28a7d16d23c12020c6bb04b2510a01fc041046a010c01f86c5008201142f68898808b06940239428808717b43628041008627a42ee8045008f1d7438b83dc808b17b436284d5013e05bc3b240438e5a4bea020c04109aa027467740418d8a24142f6803f0d8a01044ad82550d8a01042f687650212439a020c6c5120a1c5454e803f0bda1b149d58254807f1b141f1803f065a010417582e3016a250c37e404180821b142f683e30eca49e4066803f00860b4c4824043865a1c5c1f182fb0d8a0b9c57780b512c21bf2020c4d5013e23d47ab403f8bda037401f85ed07c61b149ce85de807f00fc06689e8807b1b3c11c403b88020d0c0a14031950211fc53740138a8a0212008c03500460942007d2f326cd003686c86d2801751641e240098b6e11d2000c00b0012341c0088001001e0034775805d0ae610ac01e906d283204842f986c90c0a32ec3188f10801b3bc400780110312365400685150a223bcca5c8eee80033bc40048001001609a42f98b370022004c2d8859d0ae6121a009c0090002002c13485f3166e00440c48d9500263bac861800d0a2a3bcc2de94b88027004c000800b04d213bc02a8011085612ec01e84730062044c08e811f1cea3a64283804280270024000800b04d217cc59b8d072061004600481891b2a1864776800f1de219ec28980fd001a3bac2b9801109de14e4033886a8023003477580fd0016002430c800123025064713842d0da63bbc3cf84f31e2d003e2de8008801b002c00486190026535c83d88ea8017002c775800d1c4e074475981cb1d32079400481b30c3206246ca80f90021002e005800d1c4e074475981cb1d320794004861903663bc408082010fce41140ea80011a0e003ca4d8ec705be4162007c075001a389c0e8803b0011003600481b30c32010477581891b2a003c7598ef1007603c4369800d0f363bcc3f4806e80774a9470c867a801f06240208eeb036600240e28e99001e05dc73a400f9b2a18647788ef503da00ec07884b5001e1b4c27784f30f2a1e7c77787cb10e252542e292db0a1e14fa020c1890366365479f8ef08023080400887e6801f1b4c0789128801b040401d86d30f2e1e6c3d187e90152485407984ef046d00267788009094216b40c3818902f63acc6ca8e75001e3bb425d8eeb1dea535c3ca8843008a3bcc020800d1d310116a6b879f10e21e6c3f481010c3a145418588eb0366004a020c52b02fe3bbc0938616801b535c3cb88470f2a1efc05180411dda079c03281010002341c04981190ba2407439d8045001a227477985170a223bdc777896120ce10cc7748379008e1e0c10a803700b6052476380130099011e2128427211d0116a6b879f10e2000417680d7042e1874779852b01d9003e0c38eb302f639d40f381891b2a01947788101001216b42508513062a15e4779804500ba3bd405180471d32024c03387e70f62003c773806b1c4e187c079400f8002003c1798ef712c23ba2035c189008a000468381d70519019e83e8d94808f3bd46ca8065001212840bf8eef20fa028c289800110d6078417680ed0a5e3bdc0b582c905ea13bc2798ee11dce48bc7134045831211e426180088027000427784f704d2389a004cfdd00110046822904d1de9002600481891b2a061c75985c300223bac165804101f201e43cf88711de2048c4718ef2802300240088fdd0b8500460088eed0aee06246ca818702f63acc73a83151de1004602e80091a0e41b4215846f09de004474c8013007a00c40898121023a39d402186311e2245a439f85c2808707b421591df0936126479e90d50fb23bbc2bb80eb0a1e3bcc2e885c70f821f3442c819f099e)) (q (ReplayFast.packedGroup 6 0xe3c60540bf812a001c05f80e701fd03ee3bc8c0681cf039c3bd8ba081cf1b143a7800701160cdc3bd8c09278e302c16a823323ca2ac205fc6c9017e17ec081838701ce4b240e99352812b025407d81d301fa012205fc1030fca02fa081c00105e103ee07d8095812a2d7c20086c3000203749c092c90c2d02565af809502031dec6044095800e025407fc77b160902565b7874f000e022c3bd8095156103ee07d80fd9126100436392d90dd62f4207dc1150091025e3be8054812b0c8c470812c8127323c6528b4701233f2c5c9408f80661d1c9c18c4d22862ea4076407b98623144631807b18ad00f6047877b01fe023c0498097007a23fc080861900022694003893301fa255c18e89870122245c292898f151203ea048c091012a378c72d8c6681fb040c003893301fe040400089a50126025412581bd12ce03f448b4103800e24cc0808001134a186401e88ff0126025c4d88103233e245c4608525111e263c8c880fa81ff041407f4101820e023a01ec093012a001c4998105022604049578967007a092c4d8403d807a245c0038933011e040c087403d807a001c4998095020a024c08092af12ce00fc4cc8a0104de263a080c007126600f4080899f0002269411991e5122d044e5af808e821f269400081078ef2267a082c08f002a0e8c4ab403d81fe023c0d98101133e00044d28b5f16de005402882310126025495789670802092c3a38771007a26c2080c779011d03fe0038932811f4bcc04740bb971e174c9c1408f9372043c08c808f121a024c048810711221f842da89ed236203fa047c093012e4bcc08985f5011e201c7ea882b117202ec0808a0512f646441f289ed0e5600048918a19233e28a2047d2f3011e24a40898091012a000450c8de301fd023e04780bb8066044a047d2f3011e278c08d8113012e02445028117111a218445f80bb145231bc50c84fb0886111c6d189d281774bcc089919f0209023e08d92f319ca044c04880950176446c50c808f140a045c44688bf233e28a41558cd505b5023e05d808f034a3f1c3c0869709aa0a9208dd2f312f64bcc08981011066223c08b81198066281208bc11325e6041e04980972322041a089d2f31372043e3be8a0e8217218c41941078b9e27b42a3859d13f904160008a188207024404a8d8c8203399c07fc00712a103f611992ae81f72664019899e81ef08cc07b40f996be1de40038067046600545b780f786462384079cb6f002a1d54383870324e903c636286fc81df29cc5f581fd18e102a617f80a9168d03ae02f877081c3019c828805481bb037462940df9e361a6c11f40dd8762096a06dc49b093a00d456840d99396232a06bc74707c610045bd9383053e1dc2069ca3f01da1dc418386fc81a3051c5c640cd8cee0fb2064c6ab189a03b2063c23100ed01b636e806c808b011461b40178d1e005a05ac527065102b600a82fc81570f8497240a9802a19d2053c5a1030902962f683688117005430140898e520992042c719073101f625088b080f30fac0b14073826e15140cb8ac324b63522020c0411ab901be593800e80db1cfc4b586bb129a1d5a035d3b101860a2a033d36325e62d02032c01504b9017e20083431cde459c5c7405d8d8e4b24612404b846618b419b829920a24abc53c881d102e012c40588bf1056378c9f086a30d4e43f407a81b909ea0c0428e81ef0fe1016e14c801520aa099c0b8881680b349a476b93da80ab1fcc9798bc2806700cca084047999e34d42538d30806700cc41e836b0c164e0c70a85e9041a259459940338066011c0198e150dd62cca023c0071076182c2f4890b0e36177ca3989e9080e03ac4f48405041a208a019c0071076385430585e90ee61dd4023871b0dd61bb42ef9473135e27a40d480331eae139a023c10f0c1617a43b987750e360c242ef85291c2a182c4f98a8f128a51ca022c03f1a9d010e944934d108900ae2f9848280171cec0364005852e0294a6e4001800200aca084001800a1b0c38c8a2f000a1d1c36180050e32196402d8001008616a42da85bd0cae3ef4037846f009216fc121800700ce3b7c215823123ae1c74023802b0c4e4a943b181a301ca002c0188419081a3aea005c4550089000600380430b5216d402d85bd0d86001438c86571f7a01bc237804908563b7c8eb85bf00ce00ac0ba819328422df43b482710072385c018800b000100c602481690c060bf42638481003f0e845cb4005800a007c3618a2e803f1ca402385a900b616f436185b5085e0014033802b0cae3ef4003865900de11bc00f89d903261dcc1c48724803f00bc02386c30e524f744e0834c800b011c24285b500b61b0c2de801f1546019c0158031000a4cec50a81928063062c0bd805b0e521c842da85bd003e451c31885a90b32010c1118067008e00c400d8049002a37247a78f531e963d1c73e851b0af201f2018c1310b6a016c36185bd154608c42d485bf00ce2adc018829b055e4cac61f40318b7e16f41928067053500162da805b0d8616f400f8aa304621ca439091470c6216a42cc8043044618dc31a8629085e16fc03380470056015401b8827009200e40648059064a05cc00281a115262a0c5398031098e11047ad405980b230fc6288a6f17b601b45b8405982e600140d08a7314a62a04220933680ab18c42cc82230e42) (q (ReplayFast.packedGroup 6 0x2c1453f845c80c31afc36f80f10662034a009c01516bd002ea60873d0e8a1d0c3a3800f002600cc0248ab700c2021401c80dd0e5e0294071800b088a1a3ca718335282e2c6c5c1400b972632746528c1d066a002c546823d211102962de800e810b012401c800716722d1c240855d0b7a2c72030c001001d004e0078001143e1cf43a180570072003c0198c810e8e2dfc3a28c7f000e2cbc647862b053a227c569823326e616f461f400f801e1d1c5af400f80261c6c00785ed280a0294677400f8e7a1d1c0078b8d0e7a1d1c64c400f8e7a1d140428c9b001e1d0c01c871900c232b498894c1087e32c431780cc80c31cf404287451936003c05383350e8600e4315806126310216042873d26cd021604280a70e7a1d0c01c871901764c44a608ecb087e08c47df887d10422a14066862f184502ee04280bb0e7a1d0c01c862b153e03362a180a7066a1cbc93f40bb8e7a279a042c73d0e8a539a009c0a70e7a1d0c01c87470e8a1cbc38c8ab70026021463f8b83066a02ec93f862f2982328205dcc6b087e111c9888c9c810b004c39e8745156e1d1c38c808516fe2e345c28b770bfe02ec2b188731faa152ca608b96817710fc223931117250216009873d0e8600e405d8085019a025400b8c6c819b1cf43a18039010a18ac05d80a7066a004c3a28ab70e5e17fc8a2873d29821df40b440858e7a02140838c8e810b021404a84a10199021639e8a410e7a029c19a8745156e0214361873d0e321d0c01c872f0cae10fc93f862f26c9021639e80a7017617fc19a80130e8a2adc3a180390e8e1cbc35e80cd0d5e29c421f84510f7649fc7e780850cd6198c78740bb814e004c39e8745156e1d0c01c872f0e32003c63880bb0c5e530465840bb866a49fc21f8447262232b2009c73d0e8a2adc05387430072001c3a3872f03a602ec06e80df01b2003c5c68cad1946004c56d936d182d037e55b8c7f1706325464e8335215e235c93f881710e6223c21f8565026204dc540841505d2319c56a40d98e7a1d0c01c81d3017603743a380d919310376315862f19690366053833501761cf43a28ab70e8600e49df887b01b220e4640928919490366053873d0e8a2adc9df888510f602ec397809501c617fc2be84791d5610fc3be8563009502ee39e87450e321b2405d40cd8e7a1d142e140bba366170a009cb8d27364efc445887b0aca004ca6640a7800e1cf49b0409b83be4b0c0f140899ce21dca03dc737077501de47a86fc80db1494001405b8176000406e40578ef6012a026c7d529820064024404b801e287c000804b0b7e2fe2025c00717e6012c5fa868d0e9e2ab4580831f0646284c47080f28097001c0268bf9009600045f98b01063e26fc024801b01e623841918488809b16fc025c007160250845f9804b009a2fe407c831b155901367fc8401173a0054a108bf3131601b49e3838317ee1b1c3148aad007a016a025d42117e62c045ab8b5f066a2fe4941806d278e0e7c5fb86c50d8e2f7455682330b82055453c403180024d92013d2c901a500661d88c4d0002037400a800329821b0c2e192c9011a0ebc5388c59003211f407680a301bd009667a8d368033316436192c9189a224c07640038b46287408786c327fa000c94d845f0d0a325c90240038d86043c0128003004e499400c4027804a000c36180a70002043c96493fd092e00c4a6084e70b720eb400c804d00ee012400a804a80334ff40a08637003100963618001021e1be437293fd0b725304012802702ae051408b892100333b2c00c86568063015c08492430cbd009e00094c1014e16e436192c927fa139c06c809b1499000e00380012982029c2dc86c327fa043c96484e701b2026c00185eb0a9a4ffc2f28027019a0fb41e6846b1ac20222001c6c3014e000496486f90dca16e4a6093fd09ce125c06c81130186000c01c800701361b3c03d8119002a00c208cc6c325922df44898454800701dc00d80490502005422a8f4b1ea2398471d92251e9e144c59f84f30005026e04c92650d36026a06cc6c30002043c96486f90dca16e4a6080d904ee009408bc69b0491044e142811304fe09e49f941138d864ff42dc942105520004089829b0759044ea6080a70b721b0c964827f00ee0cc49218e47149a499404dc09b03b20132087c74329821c64a1b86c308ca4ff432c82a9021e1be43a1873d0e8e012401c87450002001c367807b022600c603282e90062097c04541138002012401c86cf009601ee1358c630c5e01ea087c7190d864ff432c865708ca5304003926527fe08ec066c1a7019903ce5b780150ef61de40898007189a019c08780dd0d56304407c8ab30b46003c079830d046201e49c8410f8ef2044c5b780150ef6043c5fe41138ef62dbc00a80010b52001c3aa83df0e663fe4959899517fe2c0c0fc8aaf046603ca087c7330ea9041e000936680972874140827f08a900f601e804a820b31ec56482991775040e31c867c81af183c0a840bb80020f8c93c80bb01ad03fe30d936e81fb131489e40bfa50609e437292b3077a02fa05bc737016d03ee1199275150902fe39e81fa812b025405f80e30b8216f459140bf80021fdc00085c11645025604a80bf01cd010636f804081cf039c3bd8c09000203ea073c74f000e022c1a4877b160a2e8419b8a1f15624e341198c0d05aa) (ReplayFast.packedGroup 6 0x170c0c4818d0306189c66f8ce912c20e446934049809e008c023800d0e261c44343832d00923324699828100fe0272024c00d0046011c02b84a9009233341428d22809f008c00d8047001a015c04d859304f601c466440238046011c13d8cce8047006c023800d0136008c9158ccf1a6a0a146928049801a015c04d87270e5a01f41744023808e333c1428d25000b0054002800d01361c4419681030092029a00dc075008e003402b872b003609cc13d8279009e333c6628023002a0af4182401b80ea003404d8759157201d4002800d00ae1ca4393801b13ea0cb401c869315b9006e00d828500ea1c9c3968d351a7a3444692866d0529006e02387130eb2014c00d86b1199e011c04d800d1f4e332402b80718952333200dc0470036333a029c075008e003404d875b0e4e1d6401c8053049a01c203ac7130e221a0c027886480a7011c00687290e4e1cac029404f8eb21c4c04d800d1f4e1ac4023875b0e521c9c395827b04e633446678cbd0036013c302805388da06fc663404f8036011c04d800d1f4e332c394872712ea4b1c6638cc10c921a7c65a4047801a026c0238759278e2ae2023c075001a015c858800d00ae12d42568d32800b003402b809b0e521c4c388872b0e5a0aec0028011050229441398c770936011c011c0231c823322011c4a5095a331a002c0050576003404d875b0eb2014c058802304f60a140278d23010a343c69c87130e221c9c3968d330d0e19a414a40238162001402982bb001a015c0118ccd1a6612b469c40b1800a014c15d800d00ae01fc4b880238212003404d875b0eb23e9c4ba85030182030c01190ff001a026c393872b169901fe006809b0eb61d64027807f010b3e9c4ba850280ff0a1413d800d00ae1ca438987110e4e1cb4343807f1a6a348414a868f015101fe142800d00ae1d6c3ae87270eb21cb42548d250312089409c807d88fe0a52029c00d00ae026c3ad87290e561d6466d807d19ae11b4302850919b210b4255847300a632e203ec00d00ae12bc66e400581420aec006805701361d6c394872b0eb202c4059809d0c0a11b40028051010a331a028c4b3095e3332002c7290e5600343ad809b0eb2028415d807f016202cc04e860508da3e9c18180570e261c443ae872704f6001403e81bf18ee01440c4849107f1001615d875b0eba1c9c395872d1a5e34b4279833b03120144539800519bd027602b875b0e521cac3ac8d33095e12d4695809d199102ce05880a1001a015c04d875b0e521d74393872b0eb234e469a860508da34c425881bf199e0cec02840b1801a015c23c80b100ea12b485840b1814202c400680570eb61ca439587591a72333c251809d1a6102c6050800d00ae1d6c394872b0eb212942548d2f199a0276236813b057a02ea03fc0a1001a015c04d875b0e521cac3ac807f08da04ec302809d016612b415e80b10177014c0bc40b199820b0465e407f8142003402b809b0eb61d6403f80b10c0a027425280b28163003404d87290e261c9c3958759037e02c404e8fa70d6e006c059cd0305823462058c00d00ae129c15d875b0e521d74393872b037e014405882c1067632f2058c75b0eba0cec660409d99fa0b0468b4077801a1ca4395872d005a027400e802f013211cc196825100ee02c403f8cd68163003439587290eb21d6c1878727002606fa03fccfb0582345203bc32d0e5600343948759013a1c4c04f86b70146015c04d891f124a247458d891a801b003405880a300ee0054692407780ee02c2006c0b1013a1d64389809f0d6e1d7438b8ed501460264250872704f20a1413f8d11199e346466e807f047e00341b78048816329343ac92c8814f1c9c3968a9b168a2aea03bc7131b82012403b409b8e56004c03b83310d561d6438880d2810b12d46974077865a1ca4393872d01460fcca4e8d0280e332fc664866d19a1015e979805680b710049c1874701d5015e07180010759007e00a801e80271d3c00994c126ca004ca60805b00ae191402480f311c2228400d92ff00d247941f0405b802601360268a8a80ab128404a404196be004c3a7800b000e03cc470882d00b6313410c824b07de01040388077048a0a4c9b0877900a901de35d8e8d0dbe148c03b407980ce015687e80548083016c1258041002601a2030c6c7189a0fac030405b80f203cc47088a116de004c3a787790ef64d9402d8a8b255210fc78c80ce80b71de407988e110320054003805b2236031c070407980260064034ccf501f22a2a030c0c90d560cbc05889b700f1004e00980330016000403080f311ca22fc042877b00d249c4449880512d2269c48c898924c2266a034c00b0026018407988e1010a1dec02588e710f6237c7ea88e5117e31345b79143000217d4019837b144226bc07683fd0bfa159401480690262026c07384930b9a1d840ca81d902121bf436786e5186a29145cd8aab24d22fa204dc0e907ca124c6044085989a002c8a18001000e0fac17d80ed016202ca030d1430bea00cc02486df04323a3435d80610ede070c8fb8151041e090437e83e5109101a612581db025e04243ae809a805300cc03480288027015c0008b5f01e623845b78013143e001c042877b14c628b41918a3c814b1b142f980330546312c4e392b8810b1dec5af800101e6238443a8b6f002600cc003830d1612)))) (q (q (ReplayFast.packedGroup 6 0x168c6729367013601f40558acd273101de002800726c201dc01f88ed01224e6201dc0970072169403c85b700f61b147ab803b117a228c8f780a30662038201dc07b0b4a0ed43678f57014200141ce84c500760214934832d004900ee03d85a5076a3d5c05080050b6e4d9c003936100f200ec9cc85d5087e100c28280a7821228fa050c1d300f716942db9367012e00e4315874500f202ac0658651113e22e403d809da982001203dc07b0b22132204bc5a500f22ba437292b325aa00141a985fd015600ac03d85b726cd01ee47993550a9501e62d282310c8a001c9b08233004a339417d831b19ca1b1c1c0832d0cc101863158233066e0d3c39b80610b7a015c9b988a91a7e208418f905080c31cdc03040118022126a030c62b04660cdc9b3800b0a8601ec46888c5113e22fc417865100b2032c0e9800480bb0a4420881c0809f02ac363852519ca029c005936700561514a5f800500ba131c05483ef01c6001c03286c7009e4d8404283370156032c53c8231065a027417180a1052613ec085807880bb1df42929367014e00ac2a2800726c2021419b80ab000a033418d80390c5e01743ea8055001a42bc39c80cb10ba03fc8a2405d800a02c418d80390c5e01843ea805b001a01742184085812e0212071c7d500190386007802681bf155406ec4c70155024606585d526cd00a604894a126910036014800c815300a405440d980520372069c0290209033e01480ee807300a401c40cd805205a2065c029153d03260148ab6818f00a444040c38052280a060c02912a502ee0148962816700a44da40b1805226ea057c02918fd024e0148b82812300a464d408b80522ce2042c029174d020e0148c6880ff00a4592407580522faa039c02913bd01a60148a7280ab00a45b2405380522dfa026c02915a5010e0148ada806300a4495402380522eea00fc02915a900160148c232476001c240801f0062010c2009381000a188402940058052001c240801f0062010c20087470112008c515816f0009010e01480070902007c0118a93172e010c649815b28e2207c43d877d196200cc7ef802a80874d94014800709022e5c00f8031145600cc2ce85f1005632842a3800100a60034571936d01ba288c01c401f8052007a018c02917921df465885b5005200cc01580070902008c54980731925008e9b28001041a00a40118c7b0d8a00cc51583550815008e01480311792001c240802300ea2b8c006823320a2207c43d85a90b6a16f46508c93141a015a018d3650bea014c018802901d20032014c043009a287c322804300d1008e1a780230b6a0c7c3b0800d0b52002c17485bd00ae020c9e38294804700341a785b5063e49442d4800b05d200541a785bd00ae020c1888294801b29040148c75001a00cc0158055151a16d4647800b012215145e2802300fe2e4c0458401015232d203fc055151a001c5a38033005600342da8029191e151417285bd037d01562da803300520034647807f00aa053c1f2800b0bea00cc01585bd228606fc23684e91fae08247a2407f801600cc01485bd228601d40df846d00fe053c35988d309d23c92014ca1b1482021410685b5001600a2042ca41151a001c5a38033005600340578091178a323c09b800b0be61b142de8fdf012621cc9c183431faa17f407e8084815f16d45204091800e2d1c6478073801601ca011c3e3000e2d1c0068a410066008c2098075022a00ac63a8c8f00162a3465a8545026e02a4200809081533fe43b98771007217f43678c32814f3394363807c80ab1aec02a8a40813b1d7c153405ba5e6004e60280130ef216d45fe401380263012002c00500b5026e002825680bf001402f4095800a0b32047c00502cd022e002812e810b001415a407f800a2d3a03ec00525f101de002858a80eb001416d4071800a0872036c00505c1015600293dc80a700144844051800a3fda027c0050ec9011e0028724808716d400940418dbe1dba01bc005038e0fd2015d2f3005600dc020806d0202025401b80470d22014401580410a4a001c027804315622c1407b8b5a808f00ac01b8041008e032c0944051806e0dbc5af4047805600dc020806d0201010e3bd80379646001401b82db005500de59180071676011c5e083370086329456b8233006e31b404a8443009e29e417b8ca90d1e26fc01c404f800e022a024c005132d011e002802b0086265c652404380022c8a01dc005258900de59185b51646002c0158a07041a00a63629143081600a4069402b806e00ac00385bf167600dc01585bf009200e40008ca5150600ec2da85bd0b52011c6408057192a08cc3e2804315ae2f040118c6c8093012401585a900aa08ba024c02b000200dc2df8095140e32942508311007216d42d48c810016020c64a4047806e2a0c01d802b0b6a16f46408057026e0d6201dc02b000e16fc0454037802616d4015d2f306ad008e002802a803700143a3824b08024e0444992d9147e1bac7fc83430d8a00fc477815f270e02bc8c384530036023c30b401b800a224c1a18557120e00ec1168036801b001c0544005929e026c0068057008e006c01180490a5a05f40028051198d0016142800d0092026c00d922b009e014c0028d2280a7003404d801b0092043414282810a5a05f4027802300ee015c3ad87270e5612bc6858cfb1a3e) (q (ReplayFast.packedGroup 5 0x11a019c0510625004e97980130139007e1199051103a205c45f882b066e0162009c001003e00cc01e8037143e002c01c8001004a003402080b3008600ec030801280870034119862f008600ac02488a326e616dc02b4049808208cc14c8337101220bc45e8de327c223649ed9317157e03d40cc83f71da5010e11983370a9a17ac3ee882f117a236428f8abe80830adc99e403d800e00049b040378066287c003800126c2000c3618001003e009400580390e720cdc000862f05324d9c37c86cf12fe09d435183ef117a23142a2854300562b1402d403380020212014c68f01a2024c00b8b1b139217dc029401f809e0342005c00b0dca1bfa005c00b0b82000412d800b137e4b54a10831b0dca3fe495991550002007c0ac87210c7a293429583c71e8244bc26181cd01ca16dc85e401f80524aca005d2b30016007c014c6131499007e0058a4d25aa4acc9e386bb20e21b1c3af942100ae17f43a18001000e1aac29588c3017e00ac00280ab001a110c26380292526035429a80af0116007c01b82331db900a60338043005208cc9e04023898e393c7b8889f0a6a3f54014400b800202fc12d4001800201c493894c100663d5c1da86eb014e057a000c5b5001616fc03a85bf00020034003800b00fe287ca31823300e6530400280ad008201a4024802301a600f402e40498b7e0004024800c808316fc003808300fe00142ea85bd0185002e0208033005616fc00284c70b6a012c064800b00aa1dbc2fe85cb1116228c8a18001001a001c03687931caa01344a5406d81462b9202ac5bf006600ac00284c70002003436786e5073a00e445e88a3108a16f402b404d8466287c026404b8b7e0014000800d0b4a04cc8108057009600e4367868f0aa9010636f86bb09de00cc2da800b008217240a580d6807716a401d404b800a015c322800700664084099859d00561b3c01c868f143e012c06389a900fe08cca31404ba0421bb435580a48077001c9b0803b0466287c012403b967a012c03b802b0076015c002862d00aa1b1c3628025039a02ac9cc844302a501560028077005600ec02b93c700721a3c2d1806e809f1df402a404b813a021403b802b0076015c02580391ff20fbc027882f114646343eb404f800e4d840428337026a4f6c9cc802500da013a025c00726c20cdc03b802b0076015c9b9868f114e4a3443d80650efa29fc2d1804a80ef001c9b0803b00ae1e3c1a98611158a001436786e500ee0fbc01c808526e61a3c44f8555105613148298195223900ee03c85a5000e4d8404b80390c5600ec015878f06a6184456280050d9e0fbc03b8085066e09d414c80250d8e) (ReplayFast.packedGroup 4 0x33c13140118a620d0406d80110ae9007600380b50de100460038573031609f4008828c802f08cc06f4009801200843804009a5e6530400486c50d86002c020872300664e2c00081cd000e00c400e86ff147e021c005806b002d0076a6080050d8a0004005803906621bdc52680430c26149c295802b01ba385a004d4c100123ac4020800b06264e2c00081cd000e009c00e875f0ec23b544e183d7006e148c52680ed0dfe1db44f485df188a15640478081172209f200ec02729820104005800725921c04526801d005e026404f8ed50062091c3b18757008e0254284828504fa15b423a40278d862874010c3310076009a004c0090d8629c2004c02d00424e2c02080012982073400580090e021bfc36280c5147e021c00bc111031e137a004c02d2716000400580070662010c30a808f008a0024142875700720034046805721e61a3c0e4806505d2005c0564009806a008413e800921e501160168021000253040e680bd000e00d402286c50a1217dc0704043947e1dba020c001298207343a3889308024e0c96c808902de017a00dc00b007200343478001007e00ac31780070c964d84012806f115202dc00d882100b6292c049403783563dfc09580368063028c01c8005001a00c406080b1017618bc07d403b80024bcc12d40379f92))) (q (ReplayFast.packedGroup 3 0xc01c8005001a004400385b7002e015c3478191030606242ba875f00521be4380876904f60b1a003c01100020024007871d0e36530400385eb11da00743b587670dfe455408689ce80230024000800f0b6e0004004800f00061d1438e94c10016001c008849d04fa005c01f88ed21e61dac3b38eb100c5005e004873d00021d1421f800b0072003c001800d00ae1a3ca608005000e1c740e6802b00421be43679361004a006c00b40218ec21b14879948501c90046a6080090e7a0014000800f00061d1438d8041039a002c00386eb0df21d7c362801d017200ac01c800d00ae1a3c06c8005042600442fe852b0046) (q (ReplayFast.packedGroup 1 0x4c1d894c10006004c3a3801500020014003800d143e00f4042801f0049001e00180130faa0062001ca1f2982002c000804100121c6c3a2800f0e7a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37596 : (runProg 6 (evenMask 217) (s37596,get4 s37596 0) p37596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h79 h84 h96 h104 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u12 12),Z4631,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 Z1592 127),(R Z5620 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2423,(R Z6896 u104 104),Z2423,Z2423⟩⟩,⟨⟨(R u84 Z179 84),Z3718,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),Z5027,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,Z5766,Z1787,Z1787⟩,⟨(R Z2660 u116 116),(R Z7263 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4072 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5342 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z6390,Z1969,Z1969⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z7613 u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4423 u96 96),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1364,Z5474,Z1364,Z1364⟩,⟨(R Z2213 u44 44),Z6786,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5645 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2481 108),Z6952,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z247,Z3776,Z247,Z247⟩,⟨Z1046,Z5215,Z1046,Z1046⟩,⟨Z1818,Z5812,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),Z7336,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4235,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u56 56),Z5367,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1996 7),Z6542,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z7658 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z631,(R Z4444 u96 96),Z631,Z631⟩,⟨Z1395,(R Z5513 u96 96),Z1395,Z1395⟩,⟨(R u108 Z2271 108),Z6815,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),Z4945,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,Z5672,Z1723,Z1723⟩,⟨(R u121 Z2551 121),(R Z7017 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z296,Z3808,Z296,Z296⟩,⟨Z1082,Z5250,Z1082,Z1082⟩,⟨(R u108 Z1859 108),Z5982,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2807 126),(R Z7469 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4280,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),Z5401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7734,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4472,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5564,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6838,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3424⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,⟨Z943,(R Z4984 u96 96),Z943,Z943⟩,⟨Z1753,Z5700,Z1753,Z1753⟩,⟨Z2613,(R Z7135 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,Z5305,Z1123,Z1123⟩,⟨Z1911,(R Z6162 u116 116),Z1911,Z1911⟩,⟨(R u120 Z2854 120),Z7568,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z509,Z4362,Z509,Z509⟩,⟨Z1322,(R Z5438 u96 96),Z1322,Z1322⟩,⟨Z2145,(R Z6746 u116 116),Z2145,Z2145⟩,⟨(R u126 Z3208 126),(R Z7803 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z703,Z4546,Z703,Z703⟩,⟨(R u126 Z1533 126),(R Z5600 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2344 u125 125),Z6868,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3530,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z784 u12 12),Z4654,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1611,(R Z5626 u96 96),Z1611,Z1611⟩,⟨Z2428,Z6920,Z2428,Z2428⟩⟩,⟨⟨(R u76 Z185 76),Z3735,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5042,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1792,Z5772,Z1792,Z1792⟩,⟨(R Z2664 u116 116),(R (R Z7285 u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4106,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5346 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u104 104),Z6414,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2945 57),Z7622,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4428 u96 96),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1379,Z5489,Z1379,Z1379⟩,⟨(R u108 Z2222 108),Z6794,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4715,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5656,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6965,Z2507,Z2507⟩⟩,⟨⟨Z269,Z3783,Z269,Z269⟩,⟨Z1054,(R Z5235 u96 96),Z1054,Z1054⟩,⟨Z1824,Z5833,Z1824,Z1824⟩,⟨Z2757,(R Z7372 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),Z4247,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5376,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2019 71),(R Z6594 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7667,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4450 u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5521,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6819,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R Z4953 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1731,Z5680,Z1731,Z1731⟩,⟨Z2576,Z7056,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z3823,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5266,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1885,Z6002,Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z7493,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4292,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),Z5408,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z6721,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),(R Z7749 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z681,Z4490,Z681,Z681⟩,⟨Z1475,Z5582,Z1475,Z1475⟩,⟨Z2313,(R Z6846 u116 116),Z2313,Z2313⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z4989 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,Z5715,Z1757,Z1757⟩,⟨Z2623,(R Z7156 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),Z3864,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,Z5316,Z1127,Z1127⟩,⟨Z1921,Z6202,Z1921,Z1921⟩,⟨(R u120 Z2858 120),Z7588,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4372 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1338,Z5444,Z1338,Z1338⟩,⟨(R (R Z2161 u46 46) u58 58),Z6757,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 Z3255 127),(R Z7817 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4574,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R Z5604 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2377 126),Z6884,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),Z4668,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u64 Z1615 64),(R Z5632 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u127 Z2439 127),Z6926,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5049,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1803,Z5781,Z1803,Z1803⟩,⟨Z2674,Z7300,Z2674,Z2674⟩⟩,⟨⟨(R Z386 u104 104),Z4196,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1172 71),Z5352,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),(R Z6442 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z7634,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4432 u96 96),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1387,Z5495,Z1387,Z1387⟩,⟨Z2228,Z6806,Z2228,Z2228⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4926,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6976,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,Z3793,Z287,Z287⟩,⟨Z1070,(R Z5239 u96 96),Z1070,Z1070⟩,⟨Z1831,Z5848,Z1831,Z1831⟩,⟨(R Z2766 u125 125),(R (R Z7390 u104 104) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z440,(R Z4262 u96 96),Z440,Z440⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5383,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2024 u104 104),(R Z6622 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3020 57),(R Z7676 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4455 u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u84 Z1429 84),Z5525,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2279 108),(R Z6824 u104 104),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,Z4962,Z915,Z915⟩,⟨Z1741,Z5685,Z1741,Z1741⟩,⟨(R (R Z2585 u54 54) u58 58),Z7062,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3833,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1107,Z5273,Z1107,Z1107⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨(R (R Z2846 u56 56) u63 63),Z7506,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4307,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1291,Z5429,Z1291,Z1291⟩,⟨(R u121 Z2119 121),(R Z6726 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3078 64),(R (R Z7761 u104 104) u116 116),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z689,Z4506,Z689,Z689⟩,⟨Z1485,(R Z5590 u96 96),Z1485,Z1485⟩,⟨(R Z2321 u61 61),(R Z6851 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z5008,Z969,Z969⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨Z2637,Z7207,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5320,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R Z6330 u104 104),Z1925,Z1925⟩,⟨(R u127 Z2865 127),(R Z7592 u104 104),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z529 76),Z4400,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1346,Z5452,Z1346,Z1346⟩,⟨(R u108 Z2173 108),Z6766,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7835 u104 104) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4594,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R Z5610 u96 96),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z6888,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4687,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u64 Z1625 64),(R Z5638 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2454,Z6939,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z5204,Z1032,Z1032⟩,⟨Z1814,Z5797,Z1814,Z1814⟩,⟨(R (R Z2691 u20 20) u56 56),Z7322,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4204 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,Z5358,Z1184,Z1184⟩,⟨(R u7 Z1990 7),(R Z6486 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7645,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z615,(R Z4439 u96 96),Z615,Z615⟩,⟨Z1391,(R Z5509 u96 96),Z1391,Z1391⟩,⟨Z2235,Z6810,Z2235,Z2235⟩,Z3353⟩⟩,⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨(R u84 Z892 84),Z4933,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z5666,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),(R Z6996 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,Z3801,Z292,Z292⟩,⟨Z1075,(R Z5243 u96 96),Z1075,Z1075⟩,⟨(R Z1842 u44 44),Z5954,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2771 u125 125),(R Z7451 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z460,Z4268,Z460,Z460⟩,⟨(R u57 Z1248 57),Z5388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R (R Z6682 u104 104) u116 116),Z2052,Z2052⟩,⟨(R u57 Z3033 57),Z7705,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z657,(R Z4463 u96 96),Z657,Z657⟩,⟨Z1447,Z5530,Z1447,Z1447⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6830,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z4980 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1749,Z5693,Z1749,Z1749⟩,⟨(R Z2608 u116 116),Z7075,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3840,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,Z5294,Z1114,Z1114⟩,⟨Z1902,Z6074,Z1902,Z1902⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7537 u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z485,(R Z4320 u96 96),Z485,Z485⟩,⟨(R Z1312 u58 58),(R Z5434 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2126 121),Z6733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R (R Z7789 u104 104) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z699,Z4526,Z699,Z699⟩,⟨(R Z1496 u125 125),(R Z5594 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z6863,Z2332,Z2332⟩,Z3452⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3712,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1001 84),Z5017,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨Z2656,(R Z7225 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z339 7),Z4058,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5327 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6366,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z7598,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4414,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1353,Z5466,Z1353,Z1353⟩,⟨Z2207,Z6773,Z2207,Z2207⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z758,Z4604,Z758,Z758⟩,⟨Z1574,(R Z5615 u96 96),Z1574,Z1574⟩,⟨(R u126 Z2393 126),Z6892,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z781 u12 12),Z4642,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u127 Z1594 127),(R Z5621 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2425 u63 63),Z6898,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3719,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1010 84),Z5034,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1788,Z5768,Z1788,Z1788⟩,⟨(R Z2661 u116 116),(R Z7273 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4082,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5343 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u104 104),(R Z6394 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2939 57),(R Z7616 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4424 u96 96),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1372,Z5479,Z1372,Z1372⟩,⟨(R Z2214 u44 44),(R Z6788 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z5648 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2487 108),Z6953,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z265,Z3778,Z265,Z265⟩,⟨Z1049,Z5216,Z1049,Z1049⟩,⟨Z1819,Z5821,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7338 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4236,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5369,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),(R Z6550 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7660,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,(R Z4446 u96 96),Z632,Z632⟩,⟨Z1398,(R Z5514 u96 96),Z1398,Z1398⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6816 u116 116),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),Z4946,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,Z5673,Z1724,Z1724⟩,⟨Z2556,(R Z7020 u116 116),Z2556,Z2556⟩⟩,⟨⟨Z297,Z3809,Z297,Z297⟩,⟨Z1088,Z5252,Z1088,Z1088⟩,⟨(R (R Z1867 u104 104) u116 116),Z5986,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7472 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z472,Z4284,Z472,Z472⟩,⟨(R u121 Z1274 121),Z5403,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),Z6716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7739 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4474,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5570,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2289 108),Z6841,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3425⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨(R u84 Z945 84),(R Z4985 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1754,Z5703,Z1754,Z1754⟩,⟨Z2616,Z7146,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,Z5308,Z1124,Z1124⟩,⟨Z1914,Z6178,Z1914,Z1914⟩,⟨(R u120 Z2855 120),Z7569,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z514 u12 12),Z4364,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1331,(R Z5439 u96 96),Z1331,Z1331⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6751,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z7806 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z704,Z4547,Z704,Z704⟩,⟨(R u126 Z1535 126),(R Z5601 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2345 u125 125),(R Z6869 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z795 76),Z4655,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1612,(R Z5627 u96 96),Z1612,Z1612⟩,⟨(R u127 Z2430 127),Z6923,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3737,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5043,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1794,Z5774,Z1794,Z1794⟩,⟨Z2665,Z7295,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z5347 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z6418,Z1975,Z1975⟩,⟨(R u57 Z2946 57),(R Z7624 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4429 u96 96),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1381,Z5490,Z1381,Z1381⟩,⟨(R u108 Z2223 108),Z6799,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5657,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6971,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z3784,Z270,Z270⟩,⟨Z1058,(R Z5236 u96 96),Z1058,Z1058⟩,⟨Z1825,Z5839,Z1825,Z1825⟩,⟨Z2758,Z7377,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5377,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),Z6602,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7668 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4451 u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u84 Z1422 84),Z5522,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2276 108),Z6820,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z4955,Z908,Z908⟩,⟨Z1734,Z5681,Z1734,Z1734⟩,⟨(R (R Z2581 u54 54) u58 58),Z7059,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3824,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5270,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,Z6006,Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z7503,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4298,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z6722,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z7752 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,Z4492,Z683,Z683⟩,⟨Z1476,(R Z5587 u96 96),Z1476,Z1476⟩,⟨(R (R Z2316 u46 46) u61 61),Z6847,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),Z4991,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1758,Z5723,Z1758,Z1758⟩,⟨Z2629,(R Z7158 u104 104),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,Z5317,Z1128,Z1128⟩,⟨Z1922,(R Z6226 u116 116),Z1922,Z1922⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7589,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z519,Z4376,Z519,Z519⟩,⟨Z1339,Z5446,Z1339,Z1339⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6759 u104 104),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3256 127),(R Z7821 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4582,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),(R Z5606 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),Z6885,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z808 u79 79) u96 96),Z4675,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u64 Z1616 64),(R Z5633 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u127 Z2441 127),(R Z6927 u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3752,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5052,Z1023,Z1023⟩,⟨Z1805,Z5784,Z1805,Z1805⟩,⟨Z2680,Z7301,Z2680,Z2680⟩⟩,⟨⟨Z387,Z4200,Z387,Z387⟩,⟨(R u71 Z1174 71),Z5353,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6446,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z7636,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4434 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨Z2230,Z6807,Z2230,Z2230⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z4927,Z882,Z882⟩,⟨(R u65 Z1698 65),Z5663,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6983,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z288,Z3795,Z288,Z288⟩,⟨Z1072,(R Z5240 u96 96),Z1072,Z1072⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨(R Z2767 u125 125),Z7413,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z457,(R Z4263 u96 96),Z457,Z457⟩,⟨Z1235,Z5384,Z1235,Z1235⟩,⟨Z2035,(R Z6634 u104 104),Z2035,Z2035⟩,⟨(R u57 Z3021 57),(R (R Z7680 u104 104) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,(R Z4456 u96 96),Z652,Z652⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5526,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 Z2280 108),Z6826,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z4964,Z917,Z917⟩,⟨Z1743,Z5687,Z1743,Z1743⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7063 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3835,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨Z1898,Z6030,Z1898,Z1898⟩,⟨(R (R Z2847 u56 56) u63 63),Z7513,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z482 76),Z4308,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1302,(R Z5431 u96 96),Z1302,Z1302⟩,⟨(R u121 Z2121 121),(R Z6729 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3089 64),(R Z7766 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z692,Z4507,Z692,Z692⟩,⟨Z1487,(R Z5591 u96 96),Z1487,Z1487⟩,⟨Z2325,Z6856,Z2325,Z2325⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z5010,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1762,Z5738,Z1762,Z1762⟩,⟨Z2651,Z7215,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z3939,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5321,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R Z6342 u116 116),Z1928,Z1928⟩,⟨(R u127 Z2866 127),Z7594,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z535,Z4403,Z535,Z535⟩,⟨Z1347,Z5458,Z1347,Z1347⟩,⟨(R u108 Z2177 108),Z6767,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7842 u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4596,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,(R Z5611 u96 96),Z1555,Z1555⟩,⟨(R u126 Z2388 126),Z6889,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u64 Z1626 64),(R Z5639 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2462 64),Z6940,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,Z5206,Z1038,Z1038⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R (R Z2692 u20 20) u56 56),Z7325,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z402 1),Z4216,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,Z5359,Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z6502,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7650 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,(R Z4440 u96 96),Z620,Z620⟩,⟨Z1392,(R Z5510 u96 96),Z1392,Z1392⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z4935,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z5667,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6999 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,Z3803,Z293,Z293⟩,⟨Z1076,(R Z5245 u96 96),Z1076,Z1076⟩,⟨(R u108 Z1846 108),Z5970,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7455,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4272,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1265 121),Z5395,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2053 u56 56),(R Z6702 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3034 57),(R Z7707 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z663,(R Z4464 u96 96),Z663,Z663⟩,⟨Z1461,Z5540,Z1461,Z1461⟩,⟨(R u108 Z2285 108),Z6831,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z4981 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1750,Z5694,Z1750,Z1750⟩,⟨(R Z2610 u116 116),Z7076,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3841,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1116,Z5296,Z1116,Z1116⟩,⟨Z1903,(R Z6082 u104 104),Z1903,Z1903⟩,⟨(R Z2851 u63 63),(R Z7547 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z486,Z4330,Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5435 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6735,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z7797,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z700,Z4530,Z700,Z700⟩,⟨(R Z1497 u125 125),(R Z5596 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,(R Z6864 u104 104),Z2334,Z2334⟩,Z3454⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3713,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),Z5019,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1767,Z5748,Z1767,Z1767⟩,⟨Z2657,Z7229,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),Z4060,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5338,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6370,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7603 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4415,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1358,Z5467,Z1358,Z1358⟩,⟨Z2208,(R Z6774 u104 104),Z2208,Z2208⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z768,Z4614,Z768,Z768⟩,⟨(R Z1576 u63 63),(R Z5617 u96 96),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2394 126),Z6893,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z782,Z4643,Z782,Z782⟩,⟨(R u127 Z1597 127),(R Z5623 u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2426 u63 63),(R Z6899 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u76 Z182 76),Z3722,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u84 Z1013 84),Z5036,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1790,Z5769,Z1790,Z1790⟩,⟨(R Z2662 u116 116),(R Z7276 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4086,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5344 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u104 104),Z6398,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2940 57),(R Z7618 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4425 u96 96),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨(R u108 Z2217 108),(R Z6791 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3583,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),Z5653,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u108 Z2493 108),(R Z6957 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z267,Z3780,Z267,Z267⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨Z1821,Z5826,Z1821,Z1821⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7360 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4240,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5371,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2016 71),(R Z6562 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7661,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z635,(R Z4447 u96 96),Z635,Z635⟩,⟨Z1401,(R Z5515 u96 96),Z1401,Z1401⟩,⟨(R u108 Z2273 108),Z6817,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z4948,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,Z5674,Z1726,Z1726⟩,⟨Z2560,(R Z7025 u116 116),Z2560,Z2560⟩⟩,⟨⟨Z298,Z3818,Z298,Z298⟩,⟨(R (R Z1098 u30 30) u54 54),Z5256,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z7481 u104 104) u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z473,Z4286,Z473,Z473⟩,⟨(R u121 Z1276 121),Z5404,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z6718,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7742,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z679,Z4477,Z679,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),Z5575,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,Z6842,Z2295,Z2295⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3679,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R Z4986 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z5712,Z1755,Z1755⟩,⟨Z2619,(R Z7147 u104 104),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),Z3862,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,(R Z5314 u96 96),Z1125,Z1125⟩,⟨Z1919,Z6182,Z1919,Z1919⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7572,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4370 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1336,(R Z5441 u96 96),Z1336,Z1336⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6752,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7809 u104 104),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4548,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),(R Z5602 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2346 u125 125),(R Z6875 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z797 76),Z4666,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u64 Z1613 64),(R Z5628 u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u127 Z2433 127),Z6924,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3738,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5045,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1797,Z5775,Z1797,Z1797⟩,⟨Z2668,Z7298,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),Z4115,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5348 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u104 104),Z6422,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2947 57),(R (R Z7625 u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4430 u96 96),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨(R u108 Z2224 108),(R Z6801 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4924 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5658,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6973,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z271,Z3786,Z271,Z271⟩,⟨Z1060,(R Z5237 u96 96),Z1060,Z1060⟩,⟨Z1828,Z5841,Z1828,Z1828⟩,⟨Z2761,(R Z7378 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),Z4254,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5378,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2022 71),Z6606,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7671 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4452 u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u76 Z1423 76),Z5523,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6822,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z4956,Z909,Z909⟩,⟨Z1735,Z5682,Z1735,Z1735⟩,⟨(R (R Z2582 u54 54) u58 58),Z7060,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3825,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z1894,(R Z6010 u104 104),Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z7504,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4300,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1282,Z5413,Z1282,Z1282⟩,⟨(R u121 Z2115 121),Z6724,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z7753,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z685,Z4494,Z685,Z685⟩,⟨Z1479,(R Z5588 u96 96),Z1479,Z1479⟩,⟨(R (R Z2318 u46 46) u61 61),Z6849,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3692,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4996,Z958,Z958⟩,⟨Z1759,Z5730,Z1759,Z1759⟩,⟨Z2632,(R (R Z7165 u104 104) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3868,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,Z5318,Z1129,Z1129⟩,⟨Z1923,Z6294,Z1923,Z1923⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7590,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u76 Z522 76),Z4384,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1340,Z5448,Z1340,Z1340⟩,⟨(R u108 Z2164 108),(R Z6762 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3257 127),Z7822,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4583,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u96 96),(R Z5608 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2382 126),Z6886,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4678,Z811,Z811⟩,⟨Z1623,(R Z5634 u96 96),Z1623,Z1623⟩,⟨(R u127 Z2444 127),Z6934,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R Z5195 u96 96),Z1027,Z1027⟩,⟨Z1808,Z5794,Z1808,Z1808⟩,⟨(R Z2687 u56 56),(R Z7302 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4202 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z5354,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z6462,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z7637,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z599,(R Z4436 u96 96),Z599,Z599⟩,⟨Z1389,Z5501,Z1389,Z1389⟩,⟨Z2232,Z6808,Z2232,Z2232⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z4930,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),Z5664,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6994,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z289,Z3799,Z289,Z289⟩,⟨Z1073,(R Z5241 u96 96),Z1073,Z1073⟩,⟨Z1837,Z5858,Z1837,Z1837⟩,⟨(R Z2769 u125 125),(R Z7418 u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z458,(R Z4264 u96 96),Z458,Z458⟩,⟨(R u57 Z1239 57),Z5385,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,(R Z6646 u116 116),Z2041,Z2041⟩,⟨(R u57 Z3022 57),Z7690,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,(R Z4461 u96 96),Z653,Z653⟩,⟨(R u84 Z1435 84),Z5527,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6828,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3658,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R Z4966 u96 96),Z928,Z928⟩,⟨Z1744,Z5689,Z1744,Z1744⟩,⟨Z2605,Z7070,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1110,Z5283,Z1110,Z1110⟩,⟨Z1899,Z6054,Z1899,Z1899⟩,⟨(R Z2848 u56 56),Z7516,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z483,(R Z4318 u96 96),Z483,Z483⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5432 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6730,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7768 u116 116),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z695,Z4508,Z695,Z695⟩,⟨Z1490,(R Z5592 u96 96),Z1490,Z1490⟩,⟨Z2326,(R Z6858 u104 104),Z2326,Z2326⟩,Z3449⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R u84 Z998 84),Z5015,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1763,Z5741,Z1763,Z1763⟩,⟨Z2652,Z7217,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),Z3955,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5322,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,⟨(R u127 Z2868 127),(R Z7595 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z545 u79 79),Z4404,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1349,Z5460,Z1349,Z1349⟩,⟨Z2187,Z6770,Z2187,Z2187⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4600,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,(R Z5612 u96 96),Z1556,Z1556⟩,⟨(R u126 Z2390 126),Z6890,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1627 u30 30),(R Z5641 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2463,(R Z6941 u104 104),Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3763,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,(R Z5209 u96 96),Z1041,Z1041⟩,⟨Z1816,Z5805,Z1816,Z1816⟩,⟨Z2719,Z7333,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z4220,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),Z5361,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),(R Z6514 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7653,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,(R Z4442 u96 96),Z621,Z621⟩,⟨Z1393,(R Z5511 u96 96),Z1393,Z1393⟩,⟨(R u108 Z2269 108),Z6812,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z4939 u96 96),Z897,Z897⟩,⟨Z1706,Z5668,Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z7007 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,Z3805,Z294,Z294⟩,⟨Z1077,Z5247,Z1077,Z1077⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R u126 Z2803 126),Z7461,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4274,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1268 121),Z5397,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2054 u56 56),(R Z6710 u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7713 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4469,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1464,Z5549,Z1464,Z1464⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6832,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R Z4982 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1751,Z5696,Z1751,Z1751⟩,⟨Z2611,(R Z7077 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,Z5298,Z1119,Z1119⟩,⟨Z1905,(R Z6094 u116 116),Z1905,Z1905⟩,⟨(R u120 Z2852 120),(R Z7552 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z491,Z4344,Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5436 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2131,Z6741,Z2131,Z2131⟩,⟨(R u126 Z3206 126),(R Z7798 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z701,Z4534,Z701,Z701⟩,⟨(R Z1498 u125 125),(R Z5598 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,Z6866,Z2336,Z2336⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3715,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1004 84),Z5022,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1770,Z5754,Z1770,Z1770⟩,⟨Z2658,(R Z7255 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5340 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,Z6374,Z1957,Z1957⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7607 u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z4416,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1359,Z5469,Z1359,Z1359⟩,⟨(R Z2210 u44 44),Z6780,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z774,Z4615,Z774,Z774⟩,⟨(R Z1577 u63 63),(R Z5618 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),Z4644,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5625 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2427 u63 63),Z6900,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3733,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1017 84),Z5040,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1791,Z5770,Z1791,Z1791⟩,⟨(R Z2663 u116 116),Z7277,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4103,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5345 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u104 104),Z6410,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2941 57),(R Z7621 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4427 u96 96),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1378,Z5488,Z1378,Z1378⟩,⟨(R u108 Z2220 108),Z6793,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4714,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1669 1),Z5655,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6961,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨Z268,Z3782,Z268,Z268⟩,⟨Z1053,(R Z5222 u96 96),Z1053,Z1053⟩,⟨Z1822,Z5830,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),Z7370,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),Z5375,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2018 71),Z6570,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7665 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R Z4448 u96 96),Z644,Z644⟩,⟨Z1407,(R Z5519 u96 96),Z1407,Z1407⟩,⟨(R u108 Z2274 108),Z6818,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z4950,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,Z5678,Z1729,Z1729⟩,⟨Z2563,(R (R Z7029 u104 104) u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z304 7),Z3821,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5261,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1879,Z5998,Z1879,Z1879⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7491,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z476,Z4288,Z476,Z476⟩,⟨(R u121 Z1277 121),Z5406,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7746 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z680,Z4480,Z680,Z680⟩,⟨Z1474,Z5579,Z1474,Z1474⟩,⟨Z2310,(R Z6843 u104 104),Z2310,Z2310⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z4987 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1756,Z5713,Z1756,Z1756⟩,⟨Z2620,(R Z7153 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),Z3863,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,Z5315,Z1126,Z1126⟩,⟨Z1920,Z6198,Z1920,Z1920⟩,⟨(R u120 Z2857 120),Z7578,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4371 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1337,Z5443,Z1337,Z1337⟩,⟨(R (R Z2160 u44 44) u58 58),Z6755,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u127 Z3254 127),(R (R Z7810 u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4571,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R Z5603 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2347 u125 125),(R (R Z6876 u104 104) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,Z4667,Z799,Z799⟩,⟨Z1614,(R Z5630 u96 96),Z1614,Z1614⟩,⟨(R u127 Z2435 127),Z6925,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨(R (R u84 Z1021 84) u116 116),Z5047,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1799,Z5777,Z1799,Z1799⟩,⟨Z2669,Z7299,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5350 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z6430 u104 104),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7630 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4431 u96 96),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨Z2226,Z6805,Z2226,Z2226⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z4925,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5659,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6975,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z286,Z3789,Z286,Z286⟩,⟨Z1067,(R Z5238 u96 96),Z1067,Z1067⟩,⟨Z1830,Z5845,Z1830,Z1830⟩,⟨Z2764,(R Z7381 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z436,Z4260,Z436,Z436⟩,⟨(R u120 Z1224 120),Z5380,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2023 71),(R Z6610 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7673 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z650,(R Z4454 u96 96),Z650,Z650⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5524,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6823,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,Z4960,Z910,Z910⟩,⟨Z1739,Z5683,Z1739,Z1739⟩,⟨(R Z2584 u58 58),Z7061,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3830,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨Z1895,(R Z6022 u116 116),Z1895,Z1895⟩,⟨Z2825,Z7505,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z480 76),Z4306,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,(R Z5418 u96 96),Z1288,Z1288⟩,⟨(R u121 Z2117 121),Z6725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z7757 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z686,Z4500,Z686,Z686⟩,⟨Z1484,(R Z5589 u96 96),Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),Z6850,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z5000,Z961,Z961⟩,⟨Z1760,Z5734,Z1760,Z1760⟩,⟨Z2634,Z7181,Z2634,Z2634⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5319,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z6318,Z1924,Z1924⟩,⟨(R u127 Z2862 127),Z7591,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z523 76),Z4396,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1341,Z5450,Z1341,Z1341⟩,⟨Z2171,Z6764,Z2171,Z2171⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7825 u104 104) u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4584,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z5609 u96 96),Z1553,Z1553⟩,⟨(R u126 Z2384 126),Z6887,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4686,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1624 64),(R Z5636 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2449 u79 79),Z6938,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,Z5201,Z1030,Z1030⟩,⟨Z1813,Z5796,Z1813,Z1813⟩,⟨(R (R Z2689 u20 20) u56 56),Z7313,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4203 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5357,Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6466,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z7643,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z609,(R Z4438 u96 96),Z609,Z609⟩,⟨Z1390,Z5504,Z1390,Z1390⟩,⟨Z2233,Z6809,Z2233,Z2233⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z4932,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),Z5665,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6995,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z291,Z3800,Z291,Z291⟩,⟨Z1074,(R Z5242 u96 96),Z1074,Z1074⟩,⟨(R Z1839 u44 44),Z5864,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2770 u125 125),Z7436,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z459,Z4266,Z459,Z459⟩,⟨(R u57 Z1242 57),Z5386,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2043,Z6650,Z2043,Z2043⟩,⟨(R u57 Z3032 57),Z7698,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,(R Z4462 u96 96),Z654,Z654⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5528,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6829,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,(R Z4979 u96 96),Z935,Z935⟩,⟨Z1746,Z5691,Z1746,Z1746⟩,⟨(R Z2607 u116 116),Z7074,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3839,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1113,Z5290,Z1113,Z1113⟩,⟨Z1900,Z6070,Z1900,Z1900⟩,⟨(R (R Z2849 u56 56) u63 63),Z7523,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z484,(R Z4319 u96 96),Z484,Z484⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5433 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6732,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7777 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z696,Z4524,Z696,Z696⟩,⟨(R Z1495 u125 125),(R Z5593 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2330,(R Z6861 u116 116),Z2330,Z2330⟩,Z3451⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3710,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z999 84),Z5016,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1764,Z5743,Z1764,Z1764⟩,⟨Z2655,Z7220,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z338 7),Z3966,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5325,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,⟨(R u120 Z2908 120),Z7596,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u76 Z573 76),Z4408,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1352,Z5462,Z1352,Z1352⟩,⟨Z2189,Z6772,Z2189,Z2189⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z725 7),Z4603,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1564,(R Z5613 u96 96),Z1564,Z1564⟩,⟨(R u126 Z2391 126),Z6891,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5643 u96 96),Z1659,Z1659⟩,⟨(R u64 Z2474 64),Z6950,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3775,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5212,Z1044,Z1044⟩,⟨Z1817,Z5809,Z1817,Z1817⟩,⟨Z2735,Z7334,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),Z4232,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5366,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z6538,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7654,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z625,(R Z4443 u96 96),Z625,Z625⟩,⟨Z1394,(R Z5512 u96 96),Z1394,Z1394⟩,⟨(R u108 Z2270 108),(R Z6813 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z4942,Z899,Z899⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7016,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z295,Z3806,Z295,Z295⟩,⟨Z1079,Z5248,Z1079,Z1079⟩,⟨(R u108 Z1853 108),Z5978,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2806 126),(R Z7463 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4276,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),Z5399,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u56 56),Z6713,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),(R (R Z7725 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4470,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5557,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6834 u104 104),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z4983 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1752,Z5698,Z1752,Z1752⟩,⟨(R Z2612 u116 116),Z7097,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,Z5301,Z1121,Z1121⟩,⟨Z1908,Z6138,Z1908,Z1908⟩,⟨(R u127 (R u120 Z2853 120) 127),(R (R Z7559 u104 104) u116 116),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z493,Z4352,Z493,Z493⟩,⟨Z1320,(R Z5437 u96 96),Z1320,Z1320⟩,⟨Z2136,(R Z6743 u104 104),Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z7801 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z702,Z4545,Z702,Z702⟩,⟨(R Z1499 u125 125),(R Z5599 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),(R Z6867 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3716,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),Z5025,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1773,Z5759,Z1773,Z1773⟩,⟨Z2659,Z7258,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),(R Z4071 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5341 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,(R Z6382 u104 104),Z1968,Z1968⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z7612,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4422 u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1363,Z5471,Z1363,Z1363⟩,⟨(R Z2212 u44 44),Z6785,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3317⟩,⟨⟨(R Z779 u12 12),Z4616,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1579 u63 63),(R Z5619 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37596 ok37596)
