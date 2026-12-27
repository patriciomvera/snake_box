import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s31444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 7305703377987562766374) (lf 57349)) (node (lf 6644097059) (lf 8265060165114212745244) (lf 6644097059) (lf 6644097059)) (node (lf 963883583311200390) (lf 1026926275673751616) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123710025179345) (lf 7305577262904345001996) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9195012228) (lf 9060286475) (lf 8191291226307494019142) (lf 9195012228)) (node (lf 8633913991695816810634) (lf 1053947873035026472) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6376005711) (lf 8634103159368411021388) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 7231817312605183361044) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 102263910105146) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 7896161321232462676012) (lf 1466515) (lf 1466515)) (node (lf 121510599237829) (lf 7674476113383164837896) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130775) (lf 7305658333195195957270) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 1053965467436007520) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 1053968763756265526) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136354006221012) (lf 6272640657369000624136) (lf 136354006221012) (lf 136354006221012)) (node (lf 3440925) (lf 891802890870751264) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204359) (lf 3440987) (lf 7969903258232626429990) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 9150593952646429409308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460469257547055112) (lf 981901273039798344) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15772475619) (lf 6125012663782550487052) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 85771236016156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1035940071326973992) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 9150593983432754987092) (lf 16040714439) (lf 16040714439)) (node (lf 1071985919098699946) (lf 6789149498030877360148) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161207443) (lf 116553870278663) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 1035930175722176566) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 8191020976244990836744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510730462) (lf 7969822184643240591382) (lf 16510730462) (lf 16510730462))) (node (node (lf 8043618171440365453450) (lf 864776894657396764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 1053944574500208698) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 8191120055436793167880) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408169) (lf 972878680487821344) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 7305793455477668479024) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1008900880973791272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456714) (lf 1053962166686400584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 125909316706469) (lf 972854491231813644) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 126452897726504) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1053962166686400552) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1117010363386036310) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943847) (lf 8781623037976501747732) (lf 16040943847) (lf 16040943847))) (node (node (lf 3691241495) (lf 136348770959432) (lf 3691241495) (lf 3691241495)) (node (lf 8120639529) (lf 128649974579254) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 8781325793804024987656) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 7969930271034297679894) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 774704905331245084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 954868679756546112) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034775) (lf 7231979435594699227144) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506487) (lf 6272640672762163413028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 188423) (lf 3391859) (lf 7674755362948341383224) (lf 188423)) (node (lf 31339370061833) (lf 128649974431784) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510062301381) (lf 1117021358502264904) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577847527) (lf 5682272796012252938260) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433759) (lf 117656804573238) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 9150422824656682041388) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134467) (lf 1117018059967430756) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 909809593067241494) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5972877321) (lf 1117009265149542484) (lf 5972877321) (lf 5972877321)) (node (lf 104466155454618) (lf 116555749425206) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332425) (lf 891787497707929608) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 7969732114849716273178) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 7896071240443822080028) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839618) (lf 8634031095177303195712) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967070927) (lf 8191264170624869285896) (lf 14967070927) (lf 14967070927)) (node (lf 3342661) (lf 7010591500505180471332) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 7305739406784581795878) (lf 155659)) (node (lf 12013838499) (lf 8043735265026314502172) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 9150639008433912496192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709958095056) (lf 8191020978444014092300) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 221195) (lf 85771235541020) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 116553870278696) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 8043744303011894837332) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545428901930) (lf 738671705165398036) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027202705) (lf 105562176553024) (lf 14027202705) (lf 14027202705)) (node (lf 12416606357) (lf 9150548925446248644652) (lf 12416606357) (lf 12416606357)) (node (lf 990910679573217476) (lf 5682263782215928414216) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2039929) (lf 6789167513528898502678) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737953509409) (lf 136347495825462) (lf 35737953509409) (lf 35737953509409)) (node (lf 52232909840411) (lf 7305658325498614562824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 891803990382395424) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3162463) (lf 7305739408983605051434) (lf 1335435)) (node (lf 125905692565667) (lf 1035913683719208988) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 1053958868151468104) (lf 50032947060803) (lf 50032947060803)) (node (lf 15772442787) (lf 7010456379322219577356) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 9328574504) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 963886874261880872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434569) (lf 981902374027870294) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676941) (lf 7969786154746709934100) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 117653516124167) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 918839882200645686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 6051207670890045292552) (lf 119311441748167) (lf 119311441748167)) (node (lf 135255903944894) (lf 7305793441184017317910) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 18143888236557) (lf 1053928081825529884) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 9150503897146556252218) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 7305703361494888349704) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 891820483057057824) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3539303) (lf 7969885249331675054128) (lf 10000343173)) (node (lf 126455045701766) (lf 94565516541992) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 1035951066443415624) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497435301) (lf 6789149493632830849036) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044590002182) (lf 9329049640) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 123152819290152) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 9150612001129799385178) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040911023) (lf 6272586621870053474326) (lf 16040911023) (lf 16040911023))) (node (node (lf 86871553228934) (lf 1026932874287022156) (lf 86871553228934) (lf 86871553228934)) (node (lf 1531963) (lf 963882476215304246) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 6272586614173472079880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 792718200034033690) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 85766739247132) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150469) (lf 1026926274868215872) (lf 55530505150469) (lf 55530505150469)) (node (lf 12913148743045081579550) (lf 7305793433487435923464) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3252619) (lf 7969876249829001691198) (lf 1237127)) (node (lf 58827831894059) (lf 954865381221548072) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 8634031101774372962380) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 6493929535256949604372) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 123154631229494) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 864785693971841068) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 5460866824533992112136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 1071939182068498454) (lf 1859795) (lf 1859795))) (node (node (lf 5972959253) (lf 1053959969877868630) (lf 5972959253) (lf 5972959253)) (node (lf 1564735) (lf 1008926169741606966) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 999873890375434248) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 7453232287984164061210) (lf 3227927) (lf 3227927))) (node (node (lf 4362346525) (lf 9150449837458353291292) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172895966150788) (lf 8634040102376557953088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8265145767599913156766) (lf 8191327221019652587528) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260743) (lf 7969822192339821985828) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 8191183122324250886182) (lf 548883)) (node (lf 15235080355) (lf 8412679153700431380508) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 981896874993221704) (lf 48933703852103) (lf 48933703852103)) (node (lf 6913040483) (lf 6272568601973985820684) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 918820095219302428) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 125351037042728) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 8634040113371674230868) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962059) (lf 828743699054985236) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3422740499) (lf 1053947875249963072) (lf 3422740499) (lf 3422740499)) (node (lf 12349489300) (lf 9150593961442522431532) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573102740) (lf 6493920521460625080328) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16711884985) (lf 7305703369191469744150) (lf 16711884985) (lf 16711884985))) (node (node (lf 102814874558611) (lf 126452897808486) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953567416) (lf 9150449853951027707962) (lf 12953567416) (lf 12953567416)) (node (lf 1558295504352788506) (lf 8191102041038283653128) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309861) (lf 891806189405683744) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3342687) (lf 7969876238833885413418) (lf 1597603)) (node (lf 15369281669) (lf 94561624227880) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 1008923970718318664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 195719848542244) (lf 7674539165976971395084) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112711552835717) (lf 9328721960) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 8634085150467459645526) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 123154362794056) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730988573316399126) (lf 1116998268757737526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 6789077433839769534472) (lf 122610110881943) (lf 122610110881943)) (node (lf 925793) (lf 8191237156723686408214) (lf 925793) (lf 925793))) (node (node (lf 1279038238836817932) (lf 7084324429206577840156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 963872582355566650) (lf 14161600707) (lf 14161600707)) (node (lf 15101305045) (lf 7010591485112017682440) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 999906875724562464) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 7305793459875714990136) (lf 11074117765)) (node (lf 31338833174565) (lf 4832280616) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495239061920104516) (lf 1035953265466703944) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 56631493189671) (lf 7231952416195958210572) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 963864887317676076) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1117021358502264872) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1026943867859796064) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 7674539171474529533974) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214780949) (lf 112159515082828) (lf 2214780949) (lf 2214780949)) (node (lf 1414164371814629402) (lf 1053954470104891446) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348821) (lf 7969687068957837836296) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 891797393312579610) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1035913683047727132) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943859833552900) (lf 1116998268757803072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025195679) (lf 8191237149027105013768) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522875) (lf 8781397866791225835556) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899020805) (lf 3449251) (lf 7969885260326791331908) (lf 4899020805)) (node (lf 90068884532267569981440010) (lf 102262098051112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8117504253868195217548) (lf 8412679180088710447180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805726941351) (lf 7674521155976508391444) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 128649974431751) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 981879282807144492) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531272257522515988) (lf 6051162634893771505672) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147495) (lf 6789140491931134230550) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475593) (lf 1117010364661170262) (lf 3825475593) (lf 3825475593)) (node (lf 11732412989545260630046) (lf 1026943867054456886) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120967257) (lf 6789140484234552836104) (lf 8120967257) (lf 8120967257)) (node (lf 3490073) (lf 7674701303260138422298) (lf 3490073) (lf 3490073))) (node (node (lf 87046201075363972919820304) (lf 981870486714122268) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 981890279399964736) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510338129) (lf 666609712812425228) (lf 6510338129) (lf 6510338129)) (node (lf 3457353) (lf 7969885242734605287460) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 7674728331454972461094) (lf 1138821)) (node (lf 1351717) (lf 8412724189696705167388) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1053954470104891464) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023779) (lf 7453160222693544607756) (lf 15504023779) (lf 15504023779))) (node (node (lf 42333143965709) (lf 1008892087498440732) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 963882476215304232) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 9150566961834990714964) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458690250) (lf 936830091722489876) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013707411) (lf 1116998270033264704) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 1116987273641852972) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 7305577260705321746440) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577847519) (lf 7231952421693516349462) (lf 16577847519) (lf 16577847519))) (node (node (lf 120409073868947) (lf 136348770959472) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 981886979388538938) (lf 1597507) (lf 1597507)) (node (lf 122610245066955) (lf 7010528434717234380808) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 855785088431357984) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 7305739412282139934768) (lf 4630585349)) (node (lf 56628540153895) (lf 918828887084204072) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 117655261069384) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676963) (lf 855760899175350284) (lf 15906676963) (lf 15906676963))) (node (node (lf 7527046280383705464964) (lf 119856096297000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1035945568885194792) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 9150611998930776129622) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856897071) (lf 7969885233938512265236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295408773) (lf 128652189450312) (lf 14295408773) (lf 14295408773)) (node (lf 3825655849) (lf 119852807815222) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 7453160220494521352200) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 8191246163922941165590) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 8264916049926136627228) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 1035930176393625658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832803997) (lf 7674674271766769500168) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 972888576092618784) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 8781532985775163473976) (lf 13221798021)) (node (lf 31338833174537) (lf 119852807667752) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323595) (lf 1053968763756265544) (lf 130306155323595) (lf 130306155323595)) (node (lf 13208400242012121219110) (lf 7969822179145682452492) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 9060286518) (lf 1695883) (lf 1695883)) (node (lf 62126769446959) (lf 1008900880973873196) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 9150639026026098540640) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 828744798566613014) (lf 974899) (lf 974899))) (node (node (lf 2214780937) (lf 1026937272333533268) (lf 2214780937) (lf 2214780937)) (node (lf 105015911276699) (lf 1008922871206674486) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348809) (lf 792708304429383688) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326221) (lf 6125057707475405668378) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 837755297430192156) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 918839884616663104) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 8191246156226359771144) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 7969759141945038684196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 7969930296323065118788) (lf 79791760605864921497911300)) (node (lf 102816082649251) (lf 963875879145439272) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898083468) (lf 9150566957436944203852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16644882660) (lf 6125012668180596998164) (lf 16644882660) (lf 16644882660))) (node (node (lf 3288604689) (lf 9060614198) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 94565516771372) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 6789032397843495747592) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 8781388851895389683734) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573028833030750228) (lf 119856096477274) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12953575599) (lf 1117015860944044086) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930391) (lf 7674584199774221926408) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 747687700647411744) (lf 3277083) (lf 3277083))) (node (node (lf 3422855203) (lf 1053928081825792028) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768226848774) (lf 8634085138372831739968) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510223393) (lf 6493920523659648335884) (lf 6510223393) (lf 6510223393)) (node (lf 3260747) (lf 6494019617145101828134) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 7969786164642314584102) (lf 286725)) (node (lf 6644129827) (lf 918820093407363100) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177349128326) (lf 9150611986836148224064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709890961617) (lf 7453151215494289850380) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9664798854) (lf 117656804573195) (lf 8191327255104513048646) (lf 9664798854)) (node (lf 8633913990596238000266) (lf 105560632983592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 9150611993433217990732) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 7305604288900155785236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 1053944576715079738) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 954857686519414828) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 7969624018563054534664) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023655) (lf 7453232285785140805654) (lf 2023655) (lf 2023655))) (node (node (lf 32437539397651) (lf 123154362925152) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 126451354222646) (lf 1581121) (lf 1581121)) (node (lf 136354476007638) (lf 6494001586253917896712) (lf 136354476007638) (lf 136354476007638)) (node (lf 3490077) (lf 972867685371379744) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3473755) (lf 7969930279830390702118) (lf 1335431)) (node (lf 10773348921001831055364) (lf 8634103132980131954716) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101460473106039078920) (lf 1008922871206674504) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 1116978478823964700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1053954470104891432) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1053958868554301524) (lf 16040845519) (lf 16040845519)) (node (lf 15906726117) (lf 7674593213570546450452) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013756563) (lf 116557292929096) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1053944574500094006) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 8781316786604770230280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510730430) (lf 8191183113528157863958) (lf 16510730430) (lf 16510730430))) (node (node (lf 8043618172539877081226) (lf 85766739132444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5570617411) (lf 102262098165818) (lf 5570617411) (lf 5570617411)) (node (lf 999920078253801626) (lf 8781415865796572561416) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457321) (lf 999900278654697504) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 7674728336952530599984) (lf 4630683653)) (node (lf 127005338427555) (lf 1026915279751708712) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634058123378647646346) (lf 119854284357704) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676933) (lf 6272631652368769122316) (lf 15906676933) (lf 15906676933))) (node (node (lf 647179) (lf 128651921014824) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 119854284357672) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751244) (lf 8486511200076538052698) (lf 123159329751244) (lf 123159329751244)) (node (lf 16040943823) (lf 693636808134836246) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838725143) (lf 954875280248963148) (lf 5838725143) (lf 5838725143)) (node (lf 11511308769138242404392) (lf 7516782646) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9076798002144061571270) (lf 693629111553441800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 8781623039076013375510) (lf 3547567) (lf 3547567))) (node (node (lf 120956816359564) (lf 9150359765465805717532) (lf 120956816359564) (lf 120956816359564)) (node (lf 42336097181701) (lf 963875879145504832) (lf 42336097181701) (lf 42336097181701)) (node (lf 105784551419033653416149022) (lf 7305766411889671651336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 6494001601647080685604) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3424627) (lf 7969930289725995352120) (lf 319495)) (node (lf 10920724719606218129416) (lf 7516635176) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130306155323589) (lf 136347495825480) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911047) (lf 675621310113693716) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695903) (lf 119855827861558) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 864785691287486508) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134419) (lf 1053968764158951526) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 936831191234117654) (lf 2023651) (lf 2023651))) (node (node (lf 5973155863) (lf 1008923973335646294) (lf 5973155863) (lf 5973155863)) (node (lf 104466155389082) (lf 1117009263874179126) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769429) (lf 909801896485847048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 6272640667264605274138) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 8412580074508629049372) (lf 14966841503) (lf 14966841503)) (node (lf 954875284410613892) (lf 954868681635692608) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967070879) (lf 7969930263337716285448) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 7305739405685070168100) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 7453313359374526644262) (lf 286731)) (node (lf 15235063971) (lf 954848890426392604) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1116998268758130752) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709958062288) (lf 8781316788803793485836) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 352267) (lf 85770967253020) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 117653516124200) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 1630361895557480490) (lf 747678904554356756) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 105562444988480) (lf 1204243) (lf 1204243)) (node (lf 12013838485) (lf 9150566939844758159404) (lf 12013838485) (lf 12013838485)) (node (lf 990910679573217428) (lf 666607513789169672) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264353848) (lf 7969759134248457289750) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 85232590957989897410068490) (lf 125353654616164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11806208975238511067168) (lf 864793387868880954) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 50033349713947) (lf 7453232278088559411208) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 936839987327189024) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3244383) (lf 7674674290458467172394) (lf 1597579)) (node (lf 15369281699) (lf 1053928082228723740) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 116555749425224) (lf 58829979623499) (lf 58829979623499)) (node (lf 8634112179769926238370) (lf 7231817308207136849932) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 105562176487464) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 1026937269984591912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 9150566962934502342742) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676909) (lf 7305739396888977145876) (lf 15906676909) (lf 15906676909))) (node (node (lf 5704491029) (lf 117656804573256) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855654) (lf 1008911876090232886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 6124994647185017716744) (lf 119311441748119) (lf 119311441748119)) (node (lf 991345) (lf 7453367393773962166294) (lf 991345) (lf 991345))) (node (node (lf 15944730714125) (lf 85769423487004) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 7896161328929044070458) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 7674638242969750470664) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 909834881834975264) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3359083) (lf 7969903263730184568880) (lf 11074084997)) (node (lf 126455515504774) (lf 1116987273641295912) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388921869) (lf 1053965465221333064) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062975421309026468) (lf 7453250294686092181516) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187979) (lf 136348502523944) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 1117015860944044072) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751184) (lf 1053962167089184858) (lf 123159329751184) (lf 123159329751184)) (node (lf 1076488969238724782) (lf 6789095455934860443670) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963857191810515078) (lf 1026932874555457612) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576050203) (lf 1008918473160097846) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 6789095448238279049224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 828746997589868570) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 963856087936057372) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 1035933474257174592) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195735) (lf 7453367386077380771848) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440955) (lf 7453232293481722200100) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3375481) (lf 7969885257028256448574) (lf 1368199)) (node (lf 58827831861283) (lf 963872580610506792) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793800333) (lf 954875278705459276) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 6789077440436839301140) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957193) (lf 125353386082358) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 9150449846254446313516) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 5534653800828964536328) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 6125057705276382412822) (lf 1859763) (lf 1859763))) (node (node (lf 3825377289) (lf 117656804786262) (lf 3825377289) (lf 3825377289)) (node (lf 35738356244535) (lf 1053962166686400566) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 6125057697579801018376) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 7674593216869081333786) (lf 3277079) (lf 3277079))) (node (node (lf 6509830173) (lf 918820090991411228) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276964839556) (lf 963875880890449984) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1843297) (lf 8781623031379431981064) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 8781478931584518651940) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 8781478932684030279718) (lf 548899)) (node (lf 12013887651) (lf 8486466129995403804700) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 1008918473160097864) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181475939) (lf 6493929530858903093260) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 954848892238331932) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 7516782632) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 963886876006727764) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962027) (lf 855765297221861396) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5570224147) (lf 105562176880704) (lf 5570224147) (lf 5570224147)) (node (lf 101167016476820) (lf 1035922479812231212) (lf 101167016476820) (lf 101167016476820)) (node (lf 1761367) (lf 6789068426640514777096) (lf 1761367) (lf 1761367)) (node (lf 136905708208312) (lf 7969786155846221561878) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 120407060603027) (lf 128652189499498) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953567408) (lf 918836583665827898) (lf 12953567408) (lf 12953567408)) (node (lf 122610379350219) (lf 8781397851398063046664) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326245) (lf 828759092217905184) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 8781541985277836836906) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 837764092583575592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 1026938369496236104) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1603336999258325028) (lf 7969687071156861091852) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552966797) (lf 112159514787880) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 981902372551442472) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1008923971792142422) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929895) (lf 7674728321559367811092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537312389) (lf 125353386082376) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 112155286896694) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 7010438362724686807048) (lf 135804250415303) (lf 135804250415303)) (node (lf 925761) (lf 7453376400973216923670) (lf 925761) (lf 925761))) (node (node (lf 1279039888305586188) (lf 774704902646890524) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235342531) (lf 8634085135074296856634) (lf 15235342531) (lf 15235342531)) (node (lf 15101305037) (lf 7231952413996934955016) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 936857579513495584) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 7453367412465659838520) (lf 13221601413)) (node (lf 22542605918217) (lf 112155286749224) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 1053967664244621384) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61029808136231) (lf 7305739392490930634764) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 94567329038380) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 136347495825448) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 8634112177562782056544) (lf 6107603027) (lf 6107603027)) (node (lf 7583965233) (lf 747680004065984534) (lf 7583965233) (lf 7583965233))) (node (node (lf 1543675913) (lf 1117004867103031372) (lf 1543675913) (lf 1543675913)) (node (lf 1414164371814563866) (lf 112157702848566) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 48934106603593) (lf 738665108095631368) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 909811792090497050) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1053928081825644572) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 7822338327135587500096) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321431) (lf 8781532959386884407304) (lf 15101321431) (lf 15101321431)) (node (lf 3277119) (lf 6494019616045590200356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2751602697) (lf 3473785) (lf 8191246189211708604484) (lf 2751602697)) (node (lf 102816082665643) (lf 1116994970222805032) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707800064226900869260) (lf 8486466156383682871372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870067985174806694) (lf 7969669061156398088212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731785) (lf 128651921014838) (lf 2214731785) (lf 2214731785)) (node (lf 105564995960976) (lf 1008900880974020652) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544182333624451366932) (lf 6124949611188743929864) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147479) (lf 7010501420816051503126) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959241) (lf 1026940570868416602) (lf 5972959241) (lf 5972959241)) (node (lf 106115691405487) (lf 1035951066443415606) (lf 106115691405487) (lf 106115691405487)) (node (lf 8120901705) (lf 7231862342004387381256) (lf 8120901705) (lf 8120901705)) (node (lf 3522841) (lf 7674728324857902694426) (lf 3522841) (lf 3522841))) (node (node (lf 1335331) (lf 1008892084880998428) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 9150566950839874437184) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332689952801) (lf 6051198665889813790732) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490121) (lf 7969903257133114802212) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 7969876236634862157862) (lf 1204357)) (node (lf 24741763391493) (lf 8486511165991677591580) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933166948361) (lf 112157702848584) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772459235) (lf 7674521151578461880332) (lf 15772459235) (lf 15772459235))) (node (node (lf 42333143932933) (lf 1008892087766876188) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125925) (lf 981896874993221672) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458690218) (lf 972858889278324756) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161191059) (lf 112155286896647) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930775) (lf 102259413696566) (lf 34638441930775) (lf 34638441930775)) (node (lf 47834326425623) (lf 7453151213295266594824) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847487) (lf 7305739397988488773654) (lf 16577847487) (lf 16577847487))) (node (node (lf 6862900449933387776138) (lf 774704900767809564) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 1008908577555415098) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066907) (lf 7231889363602151653384) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 882806686598234144) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 7674674293757002055728) (lf 1409392645)) (node (lf 56628540137507) (lf 954857684640038952) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314784459) (lf 1117010363385823304) (lf 129207314784459) (lf 129207314784459)) (node (lf 15369789637) (lf 882782497342226444) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046286980976582794) (lf 123154362794024) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 1053959967663112232) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 8634112172065223917654) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 61030076833839) (lf 7674755343157132083220) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954848892909928580) (lf 9060614216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 123151745351734) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068487) (lf 7674521149379438624776) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 8781541974282720559126) (lf 3318163) (lf 3318163))) (node (node (lf 86321998758028) (lf 8412490002516081475612) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1053944574903140410) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 7969822176946659196936) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 972891874627551264) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7453376419664914595896) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 123151745204264) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871749) (lf 126451354222664) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911075) (lf 7969876222341210996748) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302663) (lf 112159246352438) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 1053936877918666796) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 1117015860944175200) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 855766396733489174) (lf 811091) (lf 811091))) (node (node (lf 3825475607) (lf 1053958870366240852) (lf 3825475607) (lf 3825475607)) (node (lf 105015911211163) (lf 1026937269984591926) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288983) (lf 828737101985218568) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 6272631660065350516762) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 837755300114546716) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 9150503900445091135552) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610245099727) (lf 8781541966586139164680) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178821) (lf 6789194542823244169252) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 8191327254005001420868) (lf 79174032212100)) (node (lf 129205167022243) (lf 981890277923356712) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 8412724216084984234060) (lf 1695823) (lf 1695823)) (node (lf 1884388) (lf 6272586620770541846548) (lf 1884388) (lf 1884388))) (node (node (lf 5436088337) (lf 9329049654) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 1116987273641525292) (lf 3691405331) (lf 3691405331)) (node (lf 119311307530389) (lf 7231754255613330292744) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 6494001593950499291158) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573028832359645192) (lf 1117012563684425818) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575583) (lf 1053967664244621366) (lf 12953575583) (lf 12953575583)) (node (lf 136904298930389) (lf 7969732104954111623176) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 765702099425329184) (lf 3293467) (lf 3293467))) (node (node (lf 6644080675) (lf 85769423749148) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768159698950) (lf 1008911877164236864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738332016672) (lf 6789068428839538032652) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342667) (lf 6789167522324991524902) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 7010591501604692099110) (lf 548869)) (node (lf 11208532131) (lf 9150503880653881835548) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 9150620994035402981440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 7674512144379207122956) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9664798852) (lf 123154362793995) (lf 7969930299621600002122) (lf 9664798852)) (node (lf 8633913991695749628042) (lf 1116998268757737512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 9150639015030982262860) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545429098570) (lf 7674539170375017906196) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456905) (lf 102263910432826) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 9150539918246993887276) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 8190984947447971807240) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023639) (lf 7969741119849947774998) (lf 2023639) (lf 2023639))) (node (node (lf 50031738724379) (lf 123154631360608) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 128650377510966) (lf 35738356162593) (lf 35738356162593)) (node (lf 136354476007636) (lf 6789149491433807593480) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522845) (lf 792724797103849504) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3490139) (lf 6789194546121779052586) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1026906484464451612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 1026937269984591944) (lf 1663051) (lf 1663051)) (node (lf 15504007331) (lf 6493947545257412608012) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 94567328481320) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 112157702848552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 9150639019429028773972) (lf 1712209) (lf 1712209)) (node (lf 15906726093) (lf 7969759133148945661972) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 116553870278667) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 102262098051126) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511405016791359471638) (lf 5682272789415183171592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510599358) (lf 8781478923887937257494) (lf 16510599358) (lf 16510599358))) (node (node (lf 1286173) (lf 963856087935942684) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 1116994970222919738) (lf 6644359235) (lf 6644359235)) (node (lf 990912328639266970) (lf 6789194527430081380360) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195179) (lf 1071957873766367264) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 7969876242132420296752) (lf 4630814725)) (node (lf 95668720124038) (lf 1035922479140667432) (lf 95668720124038) (lf 95668720124038)) (node (lf 8634058124478159274122) (lf 1117012562409111624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676901) (lf 6493992581253686394892) (lf 15906676901) (lf 15906676901))) (node (node (lf 385055) (lf 128652189450280) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 1117012562409111592) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1008926170815397978) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040943791) (lf 6051225692985136201750) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 963882479503720524) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 136347495497782) (lf 16711688377) (lf 16711688377)) (node (lf 8191327264458147414166) (lf 6051225685288554807304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3383707) (lf 747682203089240090) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 837755296490635292) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 981890277923422272) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393756454942) (lf 7674701293364533772296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277113) (lf 6789149506826970382372) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3506547) (lf 8781587028970692018232) (lf 581639)) (node (lf 1400875) (lf 136347495350312) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 7896161338824648720460) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 6124994653782087483412) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695919) (lf 119856096297014) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 8265006130714777223212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 1117019159479058534) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 972859988789952534) (lf 2023635) (lf 2023635))) (node (node (lf 2214764553) (lf 1008923973604081750) (lf 2214764553) (lf 2214764553)) (node (lf 102816283967642) (lf 1053959967663112246) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288981) (lf 936823494652723208) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 6789149501329412243482) (lf 3326223) (lf 3326223))) (node (node (lf 2214846493) (lf 8633941003393546321948) (lf 2214846493) (lf 2214846493)) (node (lf 1026932878448541828) (lf 9150539929242110165056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 14967038159) (lf 8191291192222633558024) (lf 14967038159) (lf 14967038159)) (node (lf 3211591) (lf 7453313358275015016484) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 7674674288259443916838) (lf 548875)) (node (lf 11476983971) (lf 8043744272225569259548) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 954875276826345544) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709823844560) (lf 5682272791614206427148) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 614411) (lf 85771235688476) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 119852807815208) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8412679184486756958292) (lf 7449731143) (lf 7449731143)) (node (lf 131407546245323) (lf 765693303332274196) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1543675923) (lf 1008911878707740736) (lf 1543675923) (lf 1543675923)) (node (lf 12416491669) (lf 8634085127377715462188) (lf 12416491669) (lf 12416491669)) (node (lf 972894631594852500) (lf 6051198663690790535176) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130777) (lf 6789194535126662774806) (lf 16712130777) (lf 16712130777))) (node (node (lf 102815008792731) (lf 1117018060974129252) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 8265006138411358617658) (lf 106115691389105) (lf 106115691389105)) (node (lf 1558297154224275530) (lf 7674593206973476683784) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 972868784883023904) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3277151) (lf 7969822195638356869162) (lf 1335443)) (node (lf 11611185285) (lf 9150638988642703196188) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 1117009263874179144) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 9060286504) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 1053958868151468072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 8412724221582542372950) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906480301) (lf 7674674278363839266836) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981046450943836164) (lf 119856096297032) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 1053947873035026486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 6272568599774962565128) (lf 122610110881991) (lf 122610110881991)) (node (lf 991329) (lf 7674728322658879438870) (lf 991329) (lf 991329))) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 954865383100809274) (lf 15235326147) (lf 15235326147)) (node (lf 14832853197) (lf 7969786148149640167432) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 936856480001851424) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 7969930285327948841008) (lf 13221568645)) (node (lf 1035923583015338118) (lf 102258474139688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 123152819290184) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 7969759128750899150860) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 136348770959400) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1053967664244621352) (lf 12819226795) (lf 12819226795)) (node (lf 123159329734800) (lf 1117012562409291866) (lf 123159329734800) (lf 123159329734800)) (node (lf 7584211025) (lf 7010456384819777716246) (lf 7584211025) (lf 7584211025))) (node (node (lf 117657878806662) (lf 1053954472319729740) (lf 117657878806662) (lf 117657878806662)) (node (lf 32439015923739) (lf 1026932871938015286) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 7010456377123196321800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 855768595756744730) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 1008892084880850972) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 1053947873035092032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025195727) (lf 7674728314962298044424) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473723) (lf 7674593222366639472676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3408249) (lf 7969930293024530235454) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 981886979388424232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 9150539935839179931724) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407143526599) (lf 7305586274501646270484) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 125353654517814) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 954857684640268332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 5682227753418909384712) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 6272631657866327261206) (lf 1728691) (lf 1728691))) (node (node (lf 5972860937) (lf 117657073221718) (lf 5972860937) (lf 5972860937)) (node (lf 34638576148527) (lf 119854284357686) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769417) (lf 6272631650169745866760) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408153) (lf 6494019610548032061466) (lf 3408153) (lf 3408153))) (node (node (lf 53328528777233) (lf 954848888547246108) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 9150548936441364922432) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 5534689831825006821388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7305793448880598712356) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 7453340380972290916390) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 963856089681149980) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1026932871938015304) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778806339) (lf 6789077436038792790028) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 963856091493089308) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 136347495497768) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 9150548947436481200212) (lf 14966989007) (lf 14966989007)) (node (lf 131407411765419) (lf 882786895388737556) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659219) (lf 105562445316160) (lf 10134659219) (lf 10134659219)) (node (lf 11946721428) (lf 1053936878321745964) (lf 11946721428) (lf 11946721428)) (node (lf 52232775721031) (lf 7010429355525432049672) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 8781442895090918227990) (lf 1941725) (lf 1941725))) (node (node (lf 120409073885339) (lf 1117021359777448042) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115624272048) (lf 954865381221662778) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610379350171) (lf 6494019600652427411464) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 891809487940616224) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3514795) (lf 7969930282029413957674) (lf 872488965)) (node (lf 30239321546787) (lf 864785690750451752) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 1035945568885194824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1603336999258325028) (lf 765688905285763084) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 116557292929064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1008923970718318632) (lf 4228259887) (lf 4228259887)) (node (lf 62127843385361) (lf 9150593984532266614870) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929871) (lf 7969876226739257507860) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670533) (lf 125353654517832) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558569) (lf 116553870278710) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 7231799291609604079624) (lf 119311441649815) (lf 119311441649815)) (node (lf 794689) (lf 7674737329858134196246) (lf 794689) (lf 794689))) (node (node (lf 86322065875085) (lf 7527046286976412385308) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1008908578629353530) (lf 14161633475) (lf 14161633475)) (node (lf 15101304989) (lf 7305739390291907379208) (lf 15101304989) (lf 15101304989)) (node (lf 3260721) (lf 972886377069330464) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 7674728341350577111096) (lf 11074183301)) (node (lf 31339370061863) (lf 116553870131240) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912724082885) (lf 125351842578504) (lf 114912724082885) (lf 114912724082885)) (node (lf 65427854647335) (lf 7453313345080875483148) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 94562832269356) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1035951067114553440) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 765694402843901974) (lf 974947) (lf 974947))) (node (node (lf 3825393685) (lf 963886877550231636) (lf 3825393685) (lf 3825393685)) (node (lf 1414162721943142426) (lf 1117004865827602486) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882133) (lf 747672307484590088) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 936833390257373210) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 85769423601692) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 8265060184905422045248) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162911) (lf 7674737322161552801800) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 6789167521225479897124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899086345) (lf 3506553) (lf 7674755369545411149892) (lf 4899086345)) (node (lf 102815948431523) (lf 105557948629032) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 963882477960216652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16711999717) (lf 8191029990041315360788) (lf 16711999717) (lf 16711999717))) (node (node (lf 3288473609) (lf 128649974431755) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 1035922479140896812) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531270608053633044) (lf 6272523563778688778248) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 7453223278585886048278) (lf 8121147447) (lf 8121147447))) (node (node (lf 5973155873) (lf 1026940571136852058) (lf 5973155873) (lf 5973155873)) (node (lf 106115691405471) (lf 1053965465221333046) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622509781) (lf 7305649318299359805448) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162395) (lf 7674755346455666966554) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 1026906483658915868) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 8412724209487914467392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338081) (lf 6124985642184786214924) (lf 6510338081) (lf 6510338081)) (node (lf 3162443) (lf 7969930278730879074340) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7674737338654227218470) (lf 1335429)) (node (lf 55528357437477) (lf 8634085118581622439964) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 1117004865827602504) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789635) (lf 7969669056758351577100) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 1026906486276390940) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1008918473160097832) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 8634085149367948017748) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458493610) (lf 999880487445200916) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403111059) (lf 112159246352456) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 954865381221548086) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 7674512142180183867400) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577716415) (lf 7453313350578433622038) (lf 16577716415) (lf 16577716415))) (node (node (lf 8043492070650799079562) (lf 85765531172892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1026922976333332538) (lf 5033730115) (lf 5033730115)) (node (lf 122610245001371) (lf 7674611221371986198536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 891813885987192864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 7969822198936891752496) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 963864884028997672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 1008926169741606984) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15369789605) (lf 891789696731185164) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046286980775231620) (lf 125353386082344) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 117655261069352) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 1053959968065929302) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110620845065368920025317422) (lf 7969903248337021779988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 9329049672) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 125351037042742) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 7969669054559328321544) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326211) (lf 7674755344256643710998) (lf 3326211) (lf 3326211))) (node (node (lf 120956816408724) (lf 8486276978811053899804) (lf 120956816408724) (lf 120956816408724)) (node (lf 55530505150531) (lf 1116994970223247418) (lf 55530505150531) (lf 55530505150531)) (node (lf 8265136760400524181660) (lf 8191183105831576469512) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424567) (lf 999917870841004064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7674737348549831868472) (lf 1105927)) (node (lf 26940786647049) (lf 125351036895272) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1117019159478976584) (lf 112713566560397) (lf 112713566560397)) (node (lf 15504007367) (lf 7969885229540465754124) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433735) (lf 112159514787894) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 94565516623916) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 8634112179761805312100) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 882787994900365334) (lf 811059) (lf 811059))) (node (node (lf 5972959255) (lf 116557561593940) (lf 5972959255) (lf 5972959255)) (node (lf 102816351084699) (lf 1035944469373550646) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401673) (lf 855758700152094728) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 6493992588950267789338) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 864776895194464284) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 7896161332227578953792) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070935) (lf 7674755336560062316552) (lf 14967070935) (lf 14967070935)) (node (lf 3195205) (lf 7305703376888051138596) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79174032212100) (lf 3383707) (lf 8781560015069509140550) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 1008911876090232872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 1008918474234003532) (lf 5436465227) (lf 5436465227)) (node (lf 2031846) (lf 6789095454835348815892) (lf 2031846) (lf 2031846))) (node (node (lf 5436219409) (lf 136348502523958) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 8633995055385167888428) (lf 1532083) (lf 1532083)) (node (lf 121510330785941) (lf 7305541231908302716936) (lf 121510330785941) (lf 121510330785941)) (node (lf 2040055) (lf 6789149499130388987926) (lf 2040055) (lf 2040055))) (node (node (lf 10330573028833030750216) (lf 1026943869403299936) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 12819325103) (lf 125351842578486) (lf 12819325103) (lf 12819325103)) (node (lf 123159866687700) (lf 8191093033839028895752) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326235) (lf 792723697592205344) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 1116978477548503068) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 9150593972437638709312) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025212121) (lf 7010429357724455305228) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457357) (lf 6789194543922755797030) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548871) (lf 3342673) (lf 7231952430489609371686) (lf 548871)) (node (lf 11476967587) (lf 7896161312436369653788) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 1053947873438023744) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 123709958095064) (lf 7969660049559096819724) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 106507) (lf 85771235426332) (lf 8781623070961850581072) (lf 106507)) (node (lf 1417261) (lf 112155286896680) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1117004865827897420) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545429098538) (lf 7969687075554907602964) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940553) (lf 1116994971498381370) (lf 14026940553) (lf 14026940553)) (node (lf 12416606373) (lf 8265105209906579554348) (lf 12416606373) (lf 12416606373)) (node (lf 121510330671253) (lf 5534689829625983565832) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 6494019608349008805910) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592289) (lf 1117021358502264886) (lf 4362592289) (lf 4362592289)) (node (lf 1794139) (lf 7231871349203642138632) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 828753594659684384) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3539291) (lf 7969786166841337839658) (lf 1204363)) (node (lf 11611185315) (lf 9150611967044938924060) (lf 11611185315) (lf 11611185315)) (node (lf 50033081294923) (lf 1035944469373550664) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772442819) (lf 6789095450437302304780) (lf 15772442819) (lf 15772442819))) (node (node (lf 95117487743109) (lf 9060139048) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 1117004865827602472) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412361) (lf 1117009263874408532) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 7674638249566820237332) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 116557561364552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 105557948629046) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110882003) (lf 675614713043927048) (lf 122610110882003) (lf 122610110882003)) (node (lf 15973728446) (lf 7453340372176197894166) (lf 15973728446) (lf 15973728446))) (node (node (lf 18143888236565) (lf 1008892084880736284) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 918836586081779770) (lf 13356277955) (lf 13356277955)) (node (lf 999919527894007962) (lf 7231916385199915925512) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 972881979022753824) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 7674737344151785357360) (lf 9463472261)) (node (lf 1035923583015338118) (lf 1053936877918584872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1026943867054456904) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 7969732107153134878732) (lf 15369543845) (lf 15369543845))) (node (node (lf 647215) (lf 9060614184) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 1053965465221333032) (lf 12819243183) (lf 12819243183)) (node (lf 114912791199888) (lf 9150593986731289870426) (lf 114912791199888) (lf 114912791199888)) (node (lf 16040911055) (lf 6125012669280108625942) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 981896878281670732) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644571321) (lf 954875276826345526) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061571222) (lf 6125012661583527231496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 765696601867157530) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 864776894657511452) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1008911876090298432) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393488019486) (lf 7969849198544423469064) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359035) (lf 7010510435711887654948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3539315) (lf 7305793463174249873470) (lf 1122439)) (node (lf 58827831877675) (lf 102259413696552) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 8265096220299510841420) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781959) (lf 6272568606372032331796) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600842271574581133446) (lf 123154362794038) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491159056) (lf 8633941012189639344172) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569875) (lf 1117021358502314090) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 999881586956828694) (lf 2023603) (lf 2023603))) (node (node (lf 3825475605) (lf 1035945571099918422) (lf 3825475605) (lf 3825475605)) (node (lf 855786745484361882) (lf 117655261069366) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 972852292208558088) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 7231871359099246788634) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 864776897878818844) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 8265105220901695832128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 14967038111) (lf 8781587002582412951560) (lf 14967038111) (lf 14967038111)) (node (lf 3227975) (lf 7674674287159932289060) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 7969822193439333613606) (lf 286739)) (node (lf 12013854883) (lf 8265105201110486532124) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 963882476215304264) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859683) (lf 6051207673089068548108) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 918820094950866972) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 123151745351720) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8486466160781729382484) (lf 7449862223) (lf 7449862223)) (node (lf 131407546245291) (lf 792714901499150356) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1812127763) (lf 1008911878976176192) (lf 1812127763) (lf 1812127763)) (node (lf 12349489316) (lf 1008900882047959084) (lf 12349489316) (lf 12349489316)) (node (lf 990909030104334484) (lf 6124985639985762959368) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130745) (lf 7231916392896497319958) (lf 16712130745) (lf 16712130745))) (node (node (lf 120407194837147) (lf 1117018061242564708) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 864793390553235514) (lf 106115624272048) (lf 106115624272048)) (node (lf 1558297154224275482) (lf 7969741112153366380552) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260709) (lf 882798990016725024) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8781478934883053535274) (lf 1597587)) (node (lf 15369347237) (lf 1116978477548830748) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 981902372551442504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 195719848542276) (lf 7453178237092054122508) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112710479093893) (lf 4832165899) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 116555749425192) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8486511197877514797142) (lf 62128917192781) (lf 62128917192781)) (node (lf 1067481769849749676) (lf 7969822183543728963604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10537312403) (lf 123151745351687) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 105560632983606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653084887) (lf 6493929528659879837704) (lf 135804653084887) (lf 135804653084887)) (node (lf 991297) (lf 7969876227838769135638) (lf 991297) (lf 991297))) (node (node (lf 1279039888305635348) (lf 774704901438930972) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 8265105217603160948794) (lf 13624729795) (lf 13624729795)) (node (lf 14832853149) (lf 8191147077034557440008) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 972885277557686304) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 7453340390867895566392) (lf 10000375941)) (node (lf 26940786663461) (lf 105557411676200) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1117015860944044104) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808365607) (lf 7969786150348663422988) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302673) (lf 94567328710700) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 128650377510952) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 8634103170363527299168) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 7453178242589612261398) (lf 7584210993) (lf 7584210993))) (node (node (lf 117658348609670) (lf 112159246647372) (lf 117658348609670) (lf 117658348609670)) (node (lf 1414164371814629418) (lf 1035940071326974006) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777753) (lf 7674539163777948139528) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 882790193923620890) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1026906483658768412) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 105560633049152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321435) (lf 7969876220142187741192) (lf 15101321435) (lf 15101321435)) (node (lf 3506491) (lf 7969741127546529169444) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7674737355146901635140) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1035930175722176552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 8043744298613848326220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805726941383) (lf 7453160227091591118868) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 126452897726518) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 963864884029227052) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531272257522516036) (lf 630578716770140168) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 135255098540210) (lf 6493992586751244533782) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5973155861) (lf 1117010364392734806) (lf 5973155861) (lf 5973155861)) (node (lf 11732417495893935505438) (lf 1117012562409111606) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510288969) (lf 6493992579054663139336) (lf 6510288969) (lf 6510288969)) (node (lf 3424537) (lf 7453250302382673575962) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 963856087936204828) (lf 6510092321) (lf 6510092321)) (node (lf 47833655337027) (lf 8265123235300205346880) (lf 47833655337027) (lf 47833655337027)) (node (lf 53332690018337) (lf 5682263784414951669772) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408201) (lf 7674737337554715590692) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 7305793449980110340134) (lf 1106053)) (node (lf 8338730055520019054755) (lf 9150548916650155622428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1035940071326974024) (lf 48933703852101) (lf 48933703852101)) (node (lf 7181492323) (lf 7231799293808627335180) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 981870490002604060) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 954875276826345512) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 981901274516242516) (lf 16040730831) (lf 16040730831)) (node (lf 129207851638955) (lf 891794094777696276) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403094675) (lf 1116998269764829248) (lf 10403094675) (lf 10403094675)) (node (lf 12349374612) (lf 9150638997438796218412) (lf 12349374612) (lf 12349374612)) (node (lf 52232775720983) (lf 7231790284410349322248) (lf 52232775720983) (lf 52232775720983)) (node (lf 1933532) (lf 7010591492808599076886) (lf 1933532) (lf 1933532))) (node (node (lf 120409073901723) (lf 136348502524016) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953518256) (lf 963872580610621498) (lf 12953518256) (lf 12953518256)) (node (lf 121510733373595) (lf 6789167505832317108232) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 972874282441244704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 7231952435987167510576) (lf 2483101701)) (node (lf 30239724216359) (lf 94562832187432) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 1053959967663112264) (lf 120410416455883) (lf 120410416455883)) (node (lf 195719848296484) (lf 828739301008474124) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7526974222789667537028) (lf 117656804573224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1026938369496236072) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 8634103164865969160278) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856929839) (lf 7674737328758622568468) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295474325) (lf 126452897726536) (lf 14295474325) (lf 14295474325)) (node (lf 4362543159) (lf 117653516124214) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 7305586267904576503816) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 7969885235038023893014) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 7822194192156302082076) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 9150593969139103825978) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 7453313342881852227592) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 999907975236206624) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 7969876246530466807864) (lf 13221666949)) (node (lf 26940786663433) (lf 117653515976744) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301387) (lf 1117018059967332424) (lf 121510062301387) (lf 121510062301387)) (node (lf 13208400242012121219142) (lf 7674674273965792755724) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433739) (lf 105562176487478) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 954857684640120876) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1053965465624068192) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 792716001010778134) (lf 974931) (lf 974931))) (node (node (lf 5972877333) (lf 1008922873824018516) (lf 5972877333) (lf 5972877333)) (node (lf 105015911276715) (lf 963886874261880886) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401685) (lf 765686706262507528) (lf 5973401685) (lf 5973401685)) (node (lf 3293453) (lf 972862187813208090) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1116978477548355612) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 8633995066380284166208) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321423) (lf 7969885227341442498568) (lf 15101321423) (lf 15101321423)) (node (lf 3408193) (lf 7010528450110397169700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899282953) (lf 3187075) (lf 7969903274725300846660) (lf 4899282953)) (node (lf 129205167038635) (lf 954868679756480552) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 9150548943038434689100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16644882660) (lf 8781325800401094754324) (lf 16644882660) (lf 16644882660))) (node (node (lf 5435957257) (lf 128652189450294) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1053936877918814252) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 6493884492663606050824) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 7969732112650693017622) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155849) (lf 1053962168901124186) (lf 5973155849) (lf 5973155849)) (node (lf 12953575611) (lf 123152819290166) (lf 12953575611) (lf 12953575611)) (node (lf 136903762043093) (lf 7453223270889304653832) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 7969903251635556663322) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 1035913683047874588) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 8486511185782886891584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 6272559594774731063308) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 8781623046772594769956) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 7969885243834116915238) (lf 1597573)) (node (lf 10773096719422698307588) (lf 1008892085954936860) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12101460473106039095364) (lf 963886874261880904) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369789603) (lf 6051225687487578062860) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 1053928084040663068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1026932871938015272) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 1008922872280514644) (lf 14966972615) (lf 14966972615)) (node (lf 1062978719843958954) (lf 7674584206371291693076) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013723795) (lf 112159514787912) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 1008908577555300406) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 7969660047360073564168) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040845503) (lf 7674674279463350894614) (lf 16040845503) (lf 16040845503))) (node (node (lf 8043618172539944263818) (lf 837755296490520604) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5570601027) (lf 1035930175722291258) (lf 5570601027) (lf 5570601027)) (node (lf 999920078253867210) (lf 7969759126551875895304) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 936849882931986464) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 8191183127821809025072) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 981879282806915112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 1026940568519524424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307497681061) (lf 936825693675978764) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 647185) (lf 125353654517800) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 1117010363385823272) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 9150639020528540401750) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503516619794991923246) (lf 7969930269934786052116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3691175955) (lf 136348502523976) (lf 3691175955) (lf 3691175955)) (node (lf 4362543145) (lf 126450682888246) (lf 4362543145) (lf 4362543145)) (node (lf 135804653068439) (lf 8191029983444245594120) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 7969903249436533407766) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408716) (lf 8633850931400998748188) (lf 120956816408716) (lf 120956816408716)) (node (lf 46734412161093) (lf 918839882200711232) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 8781478916191355863048) (lf 1826911) (lf 1826911)) (node (lf 3473719) (lf 1071975465952673824) (lf 3473719) (lf 3473719)))) (node (node (node (lf 73735) (lf 3359091) (lf 7969885253729721565240) (lf 73735)) (node (lf 31338833158153) (lf 126450682740776) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871693) (lf 128650377510984) (lf 130305886871693) (lf 130305886871693)) (node (lf 15504007335) (lf 7969930265536739541004) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695879) (lf 116557292929078) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 1116987273641377836) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 9150639028225121796196) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 891795194289324054) (lf 679987) (lf 679987))) (node (node (lf 3825393673) (lf 1117009264881107028) (lf 3825393673) (lf 3825393673)) (node (lf 104466155454634) (lf 1053958868151468086) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901719) (lf 882780298318970888) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 7010501423015074758682) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 7822284264148849655836) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 8265096213702441074752) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610245099679) (lf 7969903241739952013320) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227973) (lf 7969786163542802956324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 85770966892555) (lf 7969930297422576746566) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 1026926274868150312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 9150593979034708475980) (lf 5436465223) (lf 5436465223)) (node (lf 2031844) (lf 7010456383720266088468) (lf 2031844) (lf 2031844))) (node (node (lf 9731940489) (lf 136348770959414) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 9150503889449974857772) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 7453115184498247565320) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 7231871356900223533078) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028833030733832) (lf 1035951068658057312) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 12819325087) (lf 1117018059967332406) (lf 12819325087) (lf 12819325087)) (node (lf 1117015867454570708) (lf 8781388844198808289288) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375389) (lf 828752495148040224) (lf 3375389) (lf 3375389))) (node (node (lf 3422871587) (lf 7896125283639350624284) (lf 3422871587) (lf 3422871587)) (node (lf 127008023109831) (lf 8634103152771341254720) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212113) (lf 7231790286609372577804) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490125) (lf 7231916401692590342182) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p31444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5441848078faa201a3f0c7d50fc120be41788588f2320bc3c8482d90ae20b23e2c8570f891e2642b87888e7321e439c47dd90f21f723c5c8790f151b8643386e090bf2194370473d90be1b8200ac73d00291ce639c8014848b01ac122510d8b72443288bc701222d43ae04990eaa1c7024c87150e58126439221ec095087902f604780bc8173023c05c443f812a10fa221c095088509260358248848f01ac123424b80d6092a142c093050909f6049827c84ff024c13f428181260a0284ac09321290a0e0498282880701b4201414980d205220a7c069029d020e0338082816f023c05b40b5811e02d205dc08f01750536034814c829701a40a5508d812242320cec0910339066e048819a834302440d0440580da1012203c06d080d10060368400a18f0ebc863519d820e44fa126c06b0499466e16a9152a25301a489451998c4e00ca8cbc6a50e2d1eb642e87aca27b0ad407c838505c51e9689e87a4a32b008401784028ef302243bc518d870a0dba8afc16d1e7d102603684088ef3062c138915f0ef1454637287249e074544781831b2015454619183191e391fee3ea87fa8eeb21dc3ba4a4f863a095452750af810e03bc147803d013d425e035918c8ec3454413840c98126425a03dc7610191011e023806700f5012e02590aea327042424a80e698df147463751918f2a028a042c04d0109463e16482f28ecf215c3b344b98da212e28c6c665048d462e3f18746a313017c046873f22ed461e1d09170a30704248c151858fca1fde43c87f6a307024c16180e688830254220475b80be03243ad88770e8e01e40019122a30317c42e24445812a11128bfc419096d45f606980e505e145ee06982f2a2ef11f402f83a122ed45e602f917788260fda3afc75f019145d63ca809e8ebf1d7c3a580788ecb1d9406451738a0a16128b8c683086942a62f990a8a2df1d6c0645123a24608fa430c87b10c21b828b6c38505cd447607080db223945ae2f984bc8fa7215c3e95169819e0384179512d802a032489687388f5320bc3d4516780d20784298814a8fbf21a43ef47ed8faa1fb2897c38d05e51e563ca80c88ebb1d740644187869603248978186a153032425e90a90eb5459608a911a84db0d2c136516389aa17042c7515580d645528b0c08b04d91f2643d87c8a2bf215c3d3515d82020a74178515b900e1f543ac5159819e0bca8abc7a9105e1d5a8a5c08f02020a748a5473b8e76201a122c2c504891e8e42e87a28e831d044085155858a447240fc87b103d21be438886e8ec71d8c064480b90f6202a8a9c49701cd446e034911aa2a3032489687a4a29f012c86b514d80ce041c041479990d21e623a5c8690e950206033804901011da603080c90ed2051a3e3c87d0f8d1d4e43c8752a297014405a514590f21e9289cc06322891e760e381a9019202843cac75b10ee1d4239fc7ed0e77032439f87648e6f1e543ce87370e761d1c3f59138a2931d7c0645139a27201e23f3c8690fcd451e3ce882f0fd545160fe823e9773099c5dc5143874214741fd5141959e099c538513f809642b289ec8790f6144ee04a849101cd1da63b488690ebd1ede39d87b6a27300141fb513785a244d60358244a267215c3bc477790f21dda3f1c8770fc544c6064912f8eee44b643c875c833f02440cf512b819e0bb203dc0ff00f544a608a81488ed71dac42b879aa243024c89050c5812a4312893c73b0f39213643d884ca24b040417851238f3a032439d8762a2430b3414041a3812204740d1511f80d60b4488ec2050489446e0ef8148a23302440d147c3893e18123a1c7430f85445e2bb8712a22b083c10886ee8e831d0443a5113830a06ba888c6f707e61482887d0c90065443626b8577026e142a3dcc87d0f71442e26984f0a2130514196486390c61b82883c781101b21c440651058dfa1c8a881c2c90725440609186ee8ee31d043b8481d80ee157469e47458e8a20742c650ff8b1e0d44412c825106a1f3a87ec80921f721f440e50f98b6a06fa87bc58f21eb1b84410887110c543ce404881590fa2052878c36106c60c0c13f50ef8dde43b6016802f0c5543a62dd90e8a1d70854167827ea1d302ac0df50e78df6156c0a28522a1cb0b3413e50e3859609fa266c5b70d520f6423744c38986034c26650e18aa6437e26884eea1bb006c01783e2841308241038364a1b70d841b28093040e0b3413f50d986ee0d82093c53d0a72049a86bc0670101152e1d7854aa1ab025424c83af0889434e32e86ee8fd31fa442b876aa1a3100c867c65d0cce1bba866c2fd061d432e06c80df00654326104820b0ddd431e03684990801431624d8444a1871c442c250c1823613a285fc5b308e942f637186e90a8d20a643b8828a177045409d50b98d5a1c5a85bc6fd0e2542d624a84caa16719fc33d90b18dfe1c4a857c067020a01fa856c06700fd42ae25b87e3215321dc40050a78dfa429638186768a97025424c843c8a8b152c3728544a14717fc38b4455812a0ea422a50a18926427e03683a7080501f6033810700f9115622a84910879427627084e30dda0c3c84dc231045600ca84cc5bb0e2d425e1678280a12b083413e483990f620e2849c6ad212316cc38b508f88561642846c1250339422e26d84dd0065422617c836b069d093610682cb049931fe25684b118fd) (ReplayFast.packedGroup 6 0x3a4e396872b130938e69628e93035638e2968c7c90f7539fe73f8f4c8097012c1cb52cf8ba6181a23ac4cb08e94b368f7872d11354b2e04a809109be1692964c95b0ac6260248cc9190e6a2622963c7010e2538c60d681a71c61241639589049cff39fc0d68e28a58b069c0d48dfca58706ac72052c180a602e254bcaab152e0f0454452bf8daa1b6c29052bd8426085437752bb8dde08541b25185890a0e841fd918508694ae632983f8a56f10fc22292b58b5a49d27b4c08d090e1fd27b3cf69089a3d9a2f7c5ef0bee3792959c5ed0b8d4ac60ed835b0335116e2d9845b0e2d415e82b841920c54abe2508406a55b0b0c17852ab8926131a954c2c305264a9e103827ca53f01a494f52a589be492a31ac6130c694a8e02c91ca92934a54073809106c92476951891d078a2522951c3c7077e24ca7a1c44b089237fa785c72b180d3b063998ccc9d4b20344274e778e662cb2737ce6f1cee054c0b68f430d063c2a73bcea502c2399c3418e769d4b3a943418ec0a543381c0b08deca53f01b42a2432f89421c82194c3290db20cba336c52d07661c843368402a5331c0494c529d8b1210ba94dc41d08323cba94cc5790ba6151a94bc2c707014a5604982cd01cd4a4e234926ca523048c88c528f8e721d226a0cd410d0634e2946c0590065458617586ad015a0aa23d2c2b105c61e948b0528b8c961aa435580bc84df0ac40fb828904dd0b9e36882e6a51314d4943c1d9250b04740a552838a5a4a0624f8406a4df1264937527f83b60d6c1668380a4fb0a8417ac10101710bbe17a80d105dd49ee1cb91d70c1949e63088630a4ef16c4284527589be1682939c117033549c626c8508a4df0ebc20143eb8c5e20d442743e187c2007c1f5526d820602e2935c6eb0c9549a62d584d90a15499e17e8364a4cb202c41c862f0db613ba931c4d90a1d49861178314a4bf0bf418a525d87b2143a92dc4d70a19496626b850aa4af0f64325525584ee0d92929c80d0f95494630d8698a49f16b421d859ea49b16bc925c1950b414926410880d09e104d609a850ea48f187c30e8032a48b13642cf52438dca167a920c137062948fe16a86ca8eff1f1c3bf504f84ee1a6a80ac20704fd3c9e38e83609e073c9c781904f202948f6309868aa477134c2c8523980c61fac3f391272292002c11f52378b7643a4073808f037d48d61d38400a467014c05b437186960dc28c5c3f7231601e23f4c0610a3a21643f48146a463188434c522f81de113401f8878a45b16d40e1522ba452412420d9040a453103c20a90449e4f3c0c793504f86460c7482752278122175c2e780e7004206722edc5db09be167a912c59b2119488e3828722a443048c17e819aa43f0414042521d83b2052290dc4df0b52172c2cf521984660bfc1885217874e14f48e351c98d46472290ac19b033e04942cf521385e203942635211820a020a907c5030af9466608482f08c5318a48cc466f8cda19bc377515f80f620b42e34ebd8b6e1c5a737ce6f02a6457a737ce6f02c23af2906c08f0381482e2e98604a41314d40a6520787660ec4377520588c61c5a0c3c08b0576061a3b0c08b05760d2c3b05203a35e0d3a900c2c7071a47ea8ffc3ad07c547f62498402a3f7042417951f989021fd28fbc027029147d63988998a3e70b1c8f8c10105e547be38285d30e4947b60f08148a3d71a9434f51e98d861c828f3c01b2159479600c90aca3c7077c163838d07010bb616482eca3c30b2417851df8cc6100a8eec109098d476e2c3818aa3b3078c1c051d7858e078c8c951d58276046418751d38c421a7a8e8c5f7096d473e1cd83f4a39b04540a5519b83be01a48cd51cb875a0f9a8e4c61b0d3d471e24f8400a38b18f437751c3889e02828e0c5b70a1546fe3888346a37b124c20051bb8c8e46e6388867ea36f193433e51b58c921c5a8d9c03107c911be354846ea363432411951af8fa21b828d6c5130bd146968d28380a35714c40a751a98e9601e28d3c7ed07ed469616a8720a3470e6c1fb51a18e0a1c828cfc801096d464632383e6a313040c23280b8a30f0e9c1f343ad875a0eac377517f83a61fd28bcc46d0e2d45c688d814f023e0d948b7c38105aa45b638285d30e4145ae1518716a28f012485651438c8a1c5a891c4d3077e13ba868c535080d21f6388867c90f7451c1fb4879810e464243bc06322451e76076879c90e301b48684869890a462239bc0650e6d09b6045826c90cf03dc8bf4865890245aa431c2b522d92176046917090b702348c34859890e450a03fc06d00fd215e23f917880f3017c03c423d80c608f2051c087014509be045826e831302240c4418b8112062a1fbc06507ed027e043809e8863023421843f580ca0fd21fdc06507f50fe603283f88483018c120423f80c608fa0a3c061028d10be046842e8867023421940a1810e0282052c087014909c60458270886b023421a483b90e2218a40cc87110311ef643887bc8edf21c43b7483590e220ea3d5c87b0f551e36434878c8feb21dc8b747d990ee1fd23e8c7d90fa11ebe3ec87ae8f0b1f643c247738fb21dca40dc8351035204641a88108fff20d43ff47f3906a1fca3c1c8350f05214642e8850908f217442347fd90ba1ff23f8c85d0fe120f642e883c8e7b21f439e484b90fa212a421c87d10851f563ea885a9063)) (q (ReplayFast.packedGroup 6 0x35c0149135071a025404988fb112222248e486ab1326132438b88a10b6a3a4a264c0d90196069473c88d512f2061438b85030b6216dc264898512a210ac7a94889871a2244047809313160c3444482aa9123023c04881bb1142227471c834b112d222646486f5071a0ccc0658095011e006404887150d5a1a9c14f81bf12a2264c4508613215a222441e862f07760f1c4ae88d512f206144628f6725b63532444c8730e163a4c2af91ef12d9221e047809305520a9438a86a70d561cac47d89930dea0be44c5861304320ccc18692d7106e20f439e8873099e1c2c2a7856b0a162572437c345120a228a34ec34511461a7448247cf811e024487c47838b6215d492c4429884e10a4896469d868a228c8fb808f012602444b887830d3a1f3c443889d1cf223542db88b91166061404e8e228f9f0ccc3e7830d113e024c44e888910de4b3444a81451cce34b40b28ed490df0be437a834f0f961cb4437889b0b62224c2b5870a8f9f224404980911eb61f3c04880931eb6035c0149135071a2392448c0d7005244d414380cb0126224444f88bf1b0209741788ff8917f023c049825311da34b467a838d1b32355c19181a91111227e06591e491230a1c06b80cb011e024c04888bf1c451a763c1871523ee0d14451897101ae00a489a828701960254049826711220e3444f91e10d3923167068e21064638a244fc8f7113e252c44b8e790b6239fa44bc08f0122398471c489184ce1e0c8fb8345114600a414380950032024c448889711ba254a448c9710726099c38a8287012a024c04889471296472434e869f0e3e1ba42d388c5112216cc749494b92f616a473f4947812a0064049802904660c348e488f7113e25ec96285ab0b5225a42bf895b259205140958e7291db094c1278d9491bb08cc8e488dc8f070d1445187831d251f3e0498fd30f9e221c16e88a091cb25843e78888912322440c28946918b25344cc8974917f0a3c1788f6c912f023c048828d051238923c1c345114625c438b8783112e231444e8267117e23763958992917f061414380d70196025400c809300524724352823305e222fc4a988b3043a252a44bc345114625c438b878311ba22a444b897704ce227246ec345114625c438b828701ae032c04a8019012600a48e486a504660bc445489751332251a454c0950122173c2d1489d812639ec44e81a903563a3244ece7b011e024c6fb81a71c691f3e04780931c8606a47bd47839cf22354065914700520c3406b9135011e02443c18889115223940c2889d11ba02743e78e1e913b22a406b8029226a0a1c06586a90d4a23b417889888f0739e446a80cb228e0c346a48783113a266444888b3128e061410e89529333023c4a6889712f222e404e82dd043a39124a6c8bf118b1cac45048bf811e024c0488185013a254c71282891c45227614392d48f070a1c18680cb228e39e446a812901ae0bc46a48095011e024c048839306d21e0c8e4894b113a22fc4ba898b013a061416e8e248f07023c048878304ce227c462894d12f602744a987cf9c42094c676478385f20d3c3e787830e5622844bc8093012206140d8899912a5352614380d701961aa435282f11a922624395898a9a931cac4644989812608744a9897b04ce3f4c6b682571f8125ee969889e92e3023c04890f91d2525867eb8eed06463f02483c42b0b19235604a80910b56235247fc6fb22112336268855709e1228e8fb8907119a3524451818512f623fc2d485ab1312258473c812b0aca07ac2c28e9a91ff241c8fb88cd1a92228c0c2897b11fe025404892cb0b4616944b885bf099e13644b08ec58df605142ab812b0a4643cc2784e79804e006409d4d499a8e16d47ba4d47811e02440df4999851e3db24a9c08f0126024470f8f5b05163d7246ac4d90b4923366a388a311fe036406b80cb011e024c0148091226a233446a8d491cf21c542dd85b50552254c4c4899909920e342578f711ed60c8c7684e79811e024418681c09a93023c04980910556263e38a81be919b233406580191a9242b44c74d499cf202447a28d489cf30a1c04a808f0032024c0148091061a08cc0e091c90b7616bc4ca895312f6099c2158f6e9a93023c0488d49061a06ea6a3c0950032024c0148d47050e39e41868233239226541338e7a9cf339e46a380d7005244d46a4c8cd0196023c00c8093012242b44c78e1f1ebe3b147ad8d4505160e340ac8f48931f02540498091043a263c8e4899504ce35241298f629cf3351c47f80d70196025400c80930052024473c9135119a3d1410e898f239242b44ca92db04ce3d8a6a3c8ff05f223546a392d89e8b3d641918ec49a8f23fc06b80cb003200a40488e79215a44d446692db1e8a351c0ac8ec6a5b70c8c69282531d8939e606b8029226a23fc0478091061a398673c83231cc23b0c0d68e0ca5b3032c0478019012602441a887cb106a353415482a50d561a9c10c898f25ae26526a6c38d1d9a42b47a681591a9947de06a91f6a4f3196c3774e79811e02447a28e79035a38828fac26706aa1a1c7bbc8510f993dd68fa89889e8f087493c4e7b811e024c0488e231e8e06b473d4f53812a02447bb8f530bee3dd296bc6130c614b361b492cca5ab035c06582f0a5a706144bb52c5812a024426f85dd0b4d39fe39689809c73023c0488e391cfd) (ReplayFast.packedGroup 6 0x264603680691e3641440a985051d55222e4998913027e15dc38888d9125605147de888b026e2642445c93100d2222c0f58ed8932301a43b5497d84ce3c22499c913027e15dc499893111b225f44954933922604fc2bb87111da224cc258896b11f225f60a289130e223b4403480671a620ce496c493391ce258c96f88ba827f244c3888ed100d2019c01280171cca264473f83e7027e239c4988957126625f209fc9130afa144c01280171da226441f38711027e22b40348067114e22d445e8933878a36cc18e8d34827f264433d864d027e236411ac4b111f104fe012801707ce01b4034806700ba0ce411a8d311b6636d409f847f0736102c1fc8881124624cc3f283cb0e714b7e0348067028a0ce46984e7f9da239944c889130e22009400b83e71cfe3e9e498873112753bfe0a0813f225939fe0368413083239fc828499193224b7a73fce7f02be01b40348f2908263ef273fc025002e39fa732c9130e223b440358069004a008400b8fa70a264b8497192e502d6057c7328eff02760f8c973d0f321314b960358025002e401c73fc3e71cfe0f8a971c06b00d2106446c92e31dfa05647c352e38072106407b806d00d601a40af83391e0201e423f839b0e8e1f8c1fa52e180d6019c0348d85228f34ac0ad8d54a1e7009400b864307cd3ef646c833911593e9e2be89129ed71aac38b4913a1ee43cc76880dd019a01a448988a7228e3dac7728fbd05e6231c1918f970da23e9c38f8fbe9227244c87980dd019a01a4179914704ae3c4c0ac8f969227244c8798067216e0d147b38d66922743cc76890b7068a244a96fd2d91175244e96e80cd00ce359c06e8f6b12262434179898305c236b2489c4b103de244a96ec06d00d2104c96dcf3702b23ed296cc8ad0962231a87bc345216d3b4e035806902c205cc76950f3a1ee1c3c85b4f4582ba354a4c8c6751e8a43cc25888f9047226427e4cfc904ba4002969c70121f14b36036806b00ce104420e8d88a5934b242a8856112554b26498855312c53d1633a8f44a58b235c17088f8a3cb093c1298daca3a7399c69d51a99dee35ec0ac8f82a31b34340ab8d28a28f01ac03480671b1e3fe678281591f193b4676886fd1ff243de87b90f9221344244b1856f125544262ad855d126143e6036806909ae152287bd0f70ad2159449850f792ae15bc49150f391ce08e44bf4ff99da2037c06680671ff2132c6f14ff99da2399c0348fdb9e8205647dd4fc79f8e01a40338d671faf349c0b18d5a9f8f01a40338fc71b7605746984fc780d2019c0ba815b1a793dd63b58f751f8e3f4e689815b1a0d3f1e034806702ce3dee0a88d309eeb01a43b580671a4e342c0aa8d5a8ed71dac0b8815902ca39aa3b5c76b1d22057c731476b82a605ac76c414784821dac0a34f718a061c5a7b7c1591f453a760a981591d393dae45d81ef11553d9e49881ef12113d8e0ac81651ce13b463888ed09ebf0ddc1c94f5d8b5e1c5a7adc6ad04653d66036806900ce3c6c6da81591f393d4e6b8824f1b493d2612b82531fb53d1646c8239126d3b4606f80cd099639f2749c6ab045e3a36935830e9cff03740668021002e1aa41cb871705e216ec117813b062d39f603480671cf63c7c6dc81591f3d39ee03480671cf634ec0ad8d649cf705c40af8ee29cf301b40338db504ae40e2460c6751181399e06f8e61819a132a722d0ad003a44d2721c2b310ed1cde39b823e9c731ba437682169c6b14d40a54e298b5e070a712c39b081a0fd2710c1f51c3f0afc11f4e1b896e46a44024e17809a435a706c4a10805371622e8d99875210f26abc59b2231353688a91349a9316240c5499989c2262e1db86ee910f1c7c8c68dc48bb716b421b85da90a713043044823837e48b408b91188de3127434883b7087d1b662ba92ce8daf214441146d58de21bcc37a86d90dae1b54396872b0e5e221c42987d116ee2d9c8f785d306d2262c597837716da2c942d49275132706041a8498b965e47bc8b682d506d20dec1bb8b8311f623e459286c70d820d3c1a880e7170a099c0c0818515ba275405490f8910f2ddc5b391ef22da174c35882d513262cbc1bd8b8311f623e436386c101ce2e144438685085627545a984c112e9221e1bb8b2506d2262c4438826932745b43588b8316da1b0490d8b85084a1a124c5c2d50d620dec1bb8b8311f623e459286c70d82039c0c28b8523ea1a1c8478add04ca45845a9498985f2061487b49858e061c824bdc4db07c925e61e289778c2618ba4bac5b50c1125c626f859f24de15324b6c3c10c5d25a61e292648fff11443ff883e87d7184c1f5868492c30c04098831492bb014c05e495b812a024c8e949538c5a19ea4a8c905113523a639888e89297252c44d494d9b0a401c20790089297241433d49479ff6402c3419012920b023c04988ed8d5608bc155431b86363f1a472c809102a148a46ec267028a3b22469c12b1199231631086c10d4122fe03b8db29173087431b48a9825213c2451c2f1071d22864508e1b0892385a450c44b089a3cb244fd1e1072d227606c80cb012a023c35484749137132406b80cb112f0bc41cb48958af642da449c579258d217e42f8891902213ba444c81110bd221e3e8818506a121be7488e7d035237ea34ec5a9115113268fb834511461a7443784c90e56234a264c8870e56))) (q (q (ReplayFast.packedGroup 6 0x1ac6c480691a6e153c02e8d0d064e0c84191870b1b8621b443987f10842174c4418ed10e3e1c746ed84830c9e21841cf830d1aea01140fa8efe8c9f01b4035860f0c9e19cc4b34d0f8dde18e433f4d0d8ba62382676c51f00ce01b406185cf1bb1147e0618ced0a3d342606f80cd08b2131a676c40f083201b403489830c023ce40ac8fb6930701b40348f3502b23eca28fc1110a3e030a4bfcf9f08263e7228dc5050a35221626388338d5219fa3cec025002e146a28fc0250042005c28f850507ce0f8c32ac13b0ca31aa484c451f80da01a428f841320a23ca228fc51f0c673cb40ac8fac8a3f180479881591f61146e1f383e30d5221fa061c0c3027e146c4c343a3861a0e8c28f455980da01ac80f92cd2039147e7f8841d1fdd146e3958982822304440ffc06d00ce34640348e6d02b23a5a088c111018607fc733840f082a104c7598ebf004a005c011851b1d3e464432382330a0242e41f2451b80d63a8c1d1c253117507fe0888415082607fa100c0df019a131a0ffc06903fe3a7473a41ff80d207fc7b18e9883ff01a43008e7302b23a6a088c0671a26348408881ff027e15e468f8411081a0e9468e82011a2d07fe08880671a42030c0338d1303fe10442068d1d1a2e0e941008573130d0806033805d004a005c2e5878308aa464487983e31a16346c686844708ca33b4046848519d21e7468441ff8a26019c68f85270a5e07fc3c185fd0c02347449990f30e2d07fe03389871cce347423f8201074646dc44281ff12fd0e8e03380fb1a15080603480671a0e072468541ff80ce344c1d2806b1a1e01a4683805d25d20e8c69182f724f104460338d21022204fc88485831a3d0446033806b1a1e01a46838d1301be017468581c902ba347c3008d1d126611fc20580fb0e2204441f9851b0a3e08041d281ff010e02340448ce91a3634242ce8dc4874b019c0358d0f01ba033415e82b31a2a44bc68841ff83921d8c89381fe8403019c68f8d130e2201ac68781f50402044c686883710d6191c319870b131907fe0a28240822708040ff873c8223019c0358d0f00d2341c02e888312de4ba41d282bd064645243b487e70022044408983fb0caa194441943a580ce156469143a3a2921f9c1fd8011074a0e8c3b4832710654ba632982bf22921f9c1fd8011074a0e8c3b48327064220ce385873d10d51dbe68f84111a39156638f8d148187019c2f581410ab2030c2fdce671a39030e2f585590282030c033806d0bd6399c6ea40c3818615640a085fb01be033403384cb061a35e22fdc1410ab2037c0668067099636e2061c5590282030c2b785fb10661dbc0bf479d807a1e72973c5b710fd45ce37486e30a91030e06f80cd0ab2132c061487f8042005c84c813a8187050403380c30ade378a061c0670282379409f91731b9a16141cd80450a0621fc0618dab25c7399438b4ead8cfe19f430c864a9ccb0374066867f0d560bc2061c06900ce34ec0e4806b1b1a07d412780f90186221a43fc067010e02246808d4f03d606d443f4887856601743b191271dfe08f2061c06b00ce363415980691a76072406d805d0042030c24683f1090a379c11f8ddd0f2e1e6c39c87d3021e353c2ce91190692221a2acc141027e01a4732855922e63ab420792e325cb399c0ac8f2ca5c704fc8b9918b81be03342658fac9d5b037c066806d1d5a132c7d94ead81be033403680690996056479a45598e5a156420a8e651d5a050409f80df019a01ac2659023061a3fd412988ca8ab304fc8c5856d0ac215644af891312dd462e0a080df019a01b4265907ea1f31c1c87c4e658282037c066806d1cca132c75b4f518b6e4962732c141004a005c011840f082a399c7598ebf25c614047a883e52316399474f518b80d63a8c129918a9ea301ac751813f0c8e3d42971c40f1cce3acc0358ea3027e46447a8ce9f04a63d42756c14101be033497184cb1d594b8e0a0856f25c6399c83152e3827e01b42c285051cce4b7a970cf1902b23e6a96fd05d24bb103c82a5191804a005c8c8518b827e3d4639688ca9c5b38b47a881ab1c7938b60d681a71c5941460ac8fa8929f1c5c354894e9ecf190c38b4f5980da01a476f81531d2d3d4e26b85b724b93b46035806d00ce362415f82bd1bb61c7c6e14141896204fc0a04e79874210ba676c0db004242640ce49138e0a43e2486c90d1a1633a40d48d08921b243467781ab1a8524360d681a719d905063968996827f019c7688913027e1c440a08f67121a39e47a98413081636cc282888a9ea71c447ac4e7981ba0334036806b1ea6402496c82f31cf13d4e06e80cd00d6019c01280170826102c6c28db307ce4b6432382f31ea524363888067004a005c486888b1eb2104c2058d5b1b6607a428283e325ce22627d1ce7f1b6908d611a88e69ecf04fc7b388d71eeb0cfc4534f67827e0cdc19c88aa9eb708e477e4141827e244c3888ed100da01ac034806700ba24244408f6711b20cdc7ce8f871ab63b647d1847f064603dc0a081451f321c7c7d282bf0e7e4ae2279c6fb09a2239427940038026000c8c54eab8c2218ba73fc41308324142732cf5b0e2d26462d68716926701b4499841308323ac2499c06d00ce34642058d16911701a40338f74827f244c3888ed100da01a409f89331116104c20c899102d6057c73685051e51) (ReplayFast.packedGroup 6 0x147e0ac8e8e896b16cc03485211ce10e961d1804503fe122c19080c300d20e947338e7103ae12d4702846b22f108ee159825701ea01748a480710fce221c1fd800f04761da225ace670e22111c25a8ea71cca1c5c28090c2896b03ac01a806b1d46017400b802304ae0acc46d88791d3e0a1c3238232874b019c2fd43a3808a07fc2458321018601a403384131a0e14741d183d9074a17ac86143a580ce14541d280691a0e075c223805d096a145c0788ce908d6253a28bc73b097512d625a84608a2b021c0468ce908ba346a230c067074a01a468381d700ba457a210c8310b8d0e8e19091b9018507fe06181ff0a0a1e72190c88b0f3a030c2828e9100d239ac03381591a25044636a870a818704440128021002e030c2d985b50b620f8c190813b07450c860108017027601b403383211a32106c7584321882a103468b40c38186044402285bf253e037c06684c508c20c8488483a380da019c68f8eb9081e3ad2190c1110e2a030c06f80cd25ce1312061c111008a16fc94f806d0642147c2f784210186156428a907f1f6a17cc1d1451580da01a4964841b083a41bc79a85070a2e2552210c5bf0bde4a7c0338421259210542088515081a25542838dcc884316fc94f806b00d2108420990231e820c3428e8ff504a622da2f7c021002e16d42d8813a8a3f01b428f85ef1d72107475b45ef882a104c75f451f80da019c3b78d18864301b43d88321082a104c8314321a0be107482e4111808a16fc3038e670b7e4a7c0888321221210862df929f00d2019c6b38de31a7a17cc28e8962864301a420984151fb5044673385bf253e01b4061910925ba41fa061c5bf253e01b403480671ac2375c2f78d370a2e258a022c11101860c84022851f0826103c20a85ff08421834209840f082a17fc06f80dd019a263426345ff928641ec2ff90788843011428f81110642108243fc1fd10ed108643f8415081e037c06e80cd00d601a402e80230e2e146c797901b2452342407a82b31f5e131c83b81c9088e1ab43528469090a09fc72d8421206121fe20a840f082601ac034805d004a005c811907920c63d048268717061a03d412b864321e63fd41f2887f006e111c356846d1cbe0a3c46888da8a3f04440618321008a01b4034851f12e610740b08f3492e701b483f841912e641c2676c2b92271147e022832100d201b428f92da8a37037c066851a8a3f011420d806d0a3e21ce4398fa8931b42e4178487380da01a40ac8f28884300d4210451f819a037c26380c302220c84022851f0bfe481228fc0df019a01b4841841b083a41cc84088730a3d011619080c3022201b40338045131a375c6ea841712e637224c6c067131a378c20589731b9d23460a188d0931b019c208840d1b9a25ce3068943804a005c28388e38b660f8a3d8c06d00ce36d46dd84111b7101161908fc7008a0802327c78b0f61011606181110642193c471804491b70acc0fa828f10f2028c1f887550f3208fa022c30d088e17fc06e80cd00da01a4033805d004625cc6eb8d3d1ace35ec6e781c9008a1c5c68486ad0d4a11a46ef82f104fe340c2428dad128603b446d887892e701b4034806712e634dc0ae8d6092e701a4033840d1a6a05746af4967849e390a4accd291e8a35ea4a1c06b00ce0acc1588d8091c7044423180c30642428c32748db85160a3c6b6488f8d821c8a441cdad1ab20574697487fa1f24b4c33b464f80da019c6f48dd9082210346f28dd10c9e21ce012801708c2141c1f1464f80ce01b46ec8de9081a37442088de50a43037c066851f8e2e146e23184c68643030c08880670a3e0c8430086031b7a35a403387110a364b8c6d7451b80d2019c69f81c901f2037c06684c700ce0e7c6e88717088e019c0358d91056601b46ec80dd00ba008c68486ad0d4a11a46f0827f1a0a12146d0803f08430a2c43c439f8a0a1082190c51f0222019c012801706420e7c6f2840b0a363742214c0dd019a0bca1cfc1110186147c19085fd073e102c0338025002e1484214851b1b6514860358067004a005c28d8d868843108443f442988521c5c0668067002e1084388867f0d521aac32280b91ae600f467d442980d2019c38b84211a6a357c0e480fb0e2211fc033805d0852366c04582b90fea1d44290867f01be03340338025002e1aa43558645017210fc6b98cfb1b960a3422580a288530374011842904fe1486351867e88531aac33f44218a0a43ca1cfc0c30bfa1c5c28f80671b721c4441980c30b9e0e7a1e1cddd089a34021cfc51f00ce04440618db9073e14146e685751aca01a469d80df004a10f46ee84210a42019c06f8025087a377404680691a7607240358d8d019a017400b83c10786113468081b524fa02e46a78dab05461aac08782b301f235e44b981f5085114864a2814511b5108606e80db019a019c00b9227016e353c68081a9089a223a1cfc7110bfa160438b83090a5e149c6874327923a250c1e089588643147c03680671baa019c28f806d1bb20444012802119da0c9c19084fb0a4e13a2193cced0a3e019c0368db50e2201a469b854f064e1bcc385886b102a148426a814511c50c9e0a288fc8643147c033806d1b6a1c440618dd90bfa0444190896f0aea14bc4af8717061243cc3778dc90c720f144c643218a3e019c0368db5018637646b080fb0222)) (q (ReplayFast.packedGroup 6 0x122442e485b890a216a42cc06510b1180e2d7896681db11f4301403b807603b268ac5af2549343e08e921c9a1b0bf41af4d098d464942092c1dd024934162bb92d299df077491249878d2643aa4c1c2cb212925ce220843f00620ed4925828292df1c5439087270dca0d6c2d0496b8ca6000a4b3c1950b45258e38a81950b421bb41b2495f89460b3c0734957893e14b491a49558dce0d7a4a7c2052269251619983969287045400d802f07ce3d441f24933840a0922489d20723f9238e17e83608177040c05d4737893a0b3c34a86ca8007000c39b48db8bba49d23d8c7b125863d5a468c5b10a1505be0b78d0691330f1c1e28a86824b04946ab4885809242ea3cec6470f1b081c119476f8b521d9e26c85a08eab03c424188788e731bbc1d686338c4a00ca301c39d089210ba2ffc6631c1917be10690e28ab33f2412b85ee8a37047488d423d83ea08f4111878b0f2d131668f815f1ce508ee2ab855b03ff157c65041418106435c069801f080101163298e1e808301a40a0804103fe011411d8415074b0594772423b80d2019c0948d3d0822103469d8d350a361ce41d2416982d2349a0a0c06900ce01040ff823b0282349c06f80cd0996104c0348ee2828301140b2823b008207fc022812901be03340348067004a005c0a08ceb035a156426283a31a760f8c2ff850103851566022804100d2019c0a08ceb035a08ec094845b0bfe474a22dc5bb03850506033804100d208ec3b781ff1cce0e8c69d863302821c449718d2f22f2019c034806b1a56009400b83e50c8e34a412788ba847701040ff804508b608ec207860300d21c5c28d81651db908ee22d80410ede07fc25a851b0475116e020876f03fe0e8c388889908b5147e3aa878d0441116e0ff80410e720e8e034851f081e104c796412d8b6e143a020c04502a601043ce80450ede019c0a88711025a116c3008603074635a222dc045008205442ac412d8e22160c09480df019a1c442c284d70a1e16dc2628558808301040a8804480831e74020812d0089080626984ee825b037c066806702a6359428d84b5099501060228151008104360fa8966808307fc209879d008a04343b7812900ce116c1008cef0e2218cc97185830b0a356427580411ea61e748dc876e8083019c0358d55019a009400b83e5017202dc3168647050e06946a9804103ea093c110878f0ece04b2100c79d0ede080444248998c8619fa443c797047d116e3ce876f08b61404442c7170c8646e222dc097004a005c1f1888508b6430a442d0f3004a005c1f184a5217e430a439c59d033920ce27486ee8f6306b40d38e328f3b01140a9879c874b44240128017074a244c1f1479d808a055c3ce43a580da01a42a28f510b7e04fc1d285610ace261a3cec067008a05446b3476f808a04a4445473b8af619fa39cc2010e2d18ce012801708d618ca0ffc0450e7204a47ac81fe8e7301140b281fe828317ac0a046338a020f8a2ffc141113117ee15f82b9206517be1298fdc828317cc0a040ed835a03b22b6c08b03fa1ce2076c0ed014111862dc9258874b255c2b6895e8403009400b85b111c507fe022806700da01a469b81511ac1030e374850e808b037c1d280cd099608040ff806d00ce01146da8db3081636e2022c1ff040211840618711008a16fc0368069074a160c2c284fb0e0a15322acc06d00ce10866af8d65081635821d2c20103fe030c02283a50e2215641d1c7170b7e0e8a1d2c3a50402019c6ad43a5874a17ac10081ff018601140368067039a17bc6da8db30916102c6dc8603084217fc2fd8cf88bff1d6406f80cd00ce0174010808701da00fc3b282bd0572131c6d88d97088e02840d281a92562352a210c06700da36d40348d310a3a122c21045fb8e2e037c0668469098d17be06180450b7e07fc10085590e2e1c441d145598042005c30185b10b6a04ec230451f80d2019c69a8515881634ea230c067126634721d1c7150746182211dc06900ce34d4205823b1a750e9610081ff018601b403580671b1236146c3840b1b1a08ee301871107490806036806b00d2080411d8f0102b23e221d2c3a30e2d08ee06183a50476118425ac6030e2d118606f8e61047708ec20c820113050e961d2823b0072106410081ff008a037c06e80cd00da01a402e802325be3c6c68481d7098e416c7ce84470d5a1a94234848701e609fc7299029057221e414582f120710e96061823b0832080438889830747037c0668884873f0a3c051423b83fe08040368872840307fc034840f25c2030c11d82010b661c44190c8330e2d08ee209840f03fe01a4972918a84030804209840f03fe01a431941ff81860c843888025002e08ec1f18505008a07fc06f80cd00d20e7c1d18413098e39c428e896f0e5625aa1d1c0c3073e005c012823b00ce0f8c28281ff008a01a4683851d128a037c0668067098e25ac2568d1c873f01142df806d00d2030c012801704760f8c27c854d0dce14141f28647062908ee061839f008a07fc19083a3074a12d428e85eb0916019c11d8d1d0a2a11946748d0b01da118211dc0c306421c4402281ff07460e9425a851d03ae16cc245806b25c6147c290846508ba3a8c7538ebb011a0e8411d452182b237c228fc4470b6612d438892e301d600d40eb806b00ba19fc323851f00ee056474588db1d11) (ReplayFast.packedGroup 6 0x1962955d105094636423ebc5e1086e168a3d5c7d70f560a428b1c1450df613542e091631b43368429151b7893a262c2225077a47641d636b86849f8f00c42744f1586fa44141678d0c9cb713d47388976907f1abc38b47f3907e1fcc2114de588560f1c1008de5101e06044288fc706c932365ad81451919206626a8818998f417c1b2802d198d20662e0881922c5331e01884e925791a2617e834525bd178e34491b70bc60bf472d90f106ee06040ca818d1a1a4bcc9778215040e0c5409483931d620bc406992ed0d961c0c37790eb099e16fc663858f10422034278856b0ac5331e9558cc69cb7178c5fe4dd1868e0c4266ac3bf20f241dc2258e5a8bc74b7434485e3236e2f7c63ec733193d178e96e85e297ab2f9c3998cb28bc7178c3448651236e0bf496d90d724ca36bc5f78bd5098617bc1df842b18fa06042b48de498fb0bf486d8dd1219a190c38890751b96107483b4bd598fa1ccc5ea4bef97de1ccc66245ef978e1ccc62645e38ca216bc38b92f70bc61a248848daf032a236c17e88e306ca053c177871f0bde19d478a873319662c3c5648cd5028a0b6c11c8efa91cb1bdc268885e8d131cd4398872d236e1a2465392dd17c51a268db865111ca4bfc0c087310e5a4bf45fe83771a1a0994666868919cd4bf632888e50e6a1cc496e8c0717b24bf45f852ff8e6a1cc48788c0717b22fc45f192fd8ac22f3a472c7350e6219448db81950b5e06f438b90f111b604a497b8b2f17c62fac2df86fb028a23342a884d111c94bee2b7855b183d4be62b4855718613c561778bfb15ca2cac5f38bf7258205143598f14a5ef16bc0ca89630b454bd62b78c2ca5e70ddc68692ef04fd4bc635885bf1ead4bbe07282cf25db488c2f487268d1704840a64689990e10ac3448ca70dae42fa344c68b0d12185c3588ce525d71c0c39152e98d620da488252e789c23b12972c04112754b8e24d8440a5bf436c18752dd85fa0d14187831121b619140db8716a5b704cc969c23106294b3625784ab18554b261b48d90a5871ac47ab52c185be0b7453e50f186ee43c295cc49b087d37461b28361059a3742959c3bf21c14ac63588720a5571cac66250f5a1ea423a913c70521d51586269842b0ac20efc25584ef08a21ff440750bf89a6423a6e8cdd104fe345600e803107c5159e2ee8d148ac715942b48c4e88eb035485f423b811e025406580d908e907fe0ff85630ae208ec64a41ff83fe159c9135229a45248120ffc1ff1915159e2aa856718614a96048802920bd3abe7908dbb02a63aba913cc4f0aa632d28dbc5b9244e0f641eb83df05fa04dc18a822b236d489e2dc8651244d44be37e837721d6441425185e901aa44ba932c44124a3126c24e8f56a497185c3598686a44f0bf409b850f23160c5426d84dd0462426c0669226a453037413f512586be0e4c1619124a44f02e40e152258122024c1b1521d8b723d9a906c4d71d8948168c880330323064482f51d38abe15cc61851c381a617a28dbd18b038606f49608191019a00ca8c8c303060a00ca8c5c091241943c61b1836101261b9c878517986d21c9275cceb908ed457e1bb8390a2730b0c13f512f83ba42fa884cb770e662caa878c37721e20d8c87ec2cf0e4543e61af89870ddd43ae1bb8724a1c70f641d4843ea187128420050bf81c2078c87850958d52192a39cc7030e712066410881921cd368640c882092ab36844aa5083809e02d2840ca850e6a2b2a83dc6250ddd41ce08080b4a0bf0d941b082cd04fd416e38386eea0af16ac38b50518b56136402c80550a1d37466e8827ea07f134c448503389a222461e28979112220fa818c3c71bc93fbe1e383c51831374630f8dd09fb70f1c9324f51878e25ce7a8880f09dd25be00f90ac92c71c544b18973093a25ba7e4c1490a993f1e132923c92ab0ddc4aa4fb7821a37d2408c811107d3ea61e3862e832f065c1bf91510b413e2602089229ec7204c3b9817e9eb30514409877302f13d5e37e87209ea320f44bb498b876a262a7a4c4cf09e13d1608180b69023204427b4f3989ce06642d04f31892210fa780c3c721bd3b461d78499087d25564aa87249d8b1c143774ebf8dfe19ca730c0d101a6398275dc7070ce5387e1708e1e9d73111424884789d6f07ac4f141358b6e0f6c09a4eb5904a0d52759ca8f0e6a29d2758ceb10e621cac6504eb1993e1cb46534bfd97fa1ccc3978ea78e6a336a5fecbfd0e5a1cac5fd4bfd98161cc45fe4ea385860a1274fc85124793a763978c069d2313840194e8b876e1112744c5790e02150a73ac7030c3219ca738c811107d39b638186729ccb0b3c3934e61850a00c42224e438dd21b8c2a14da186ee3682719cea509e126664cc84449c3f40ec7c985f3207d386e0a2881c9bd3138c3774de589a648ec87e84ee9bc3415c6dd4dd985d60ab232bc3f30cad3746103864a9b8b10043394daf9b5e1cd43998cd69b5f2fe43988c069b431c9c39287030e6d364637e87248ac715842b185511875355e07b8e1a904716d4411466d8a6619b20c3c1d1030d1d860e8876085cf03f41734d4989024aca3f4c1d70fd10dc615d837090d303dc434439f807a0e7a691c2591e9115b6031856c9a43074c6a44d1d891a4ae268dc0f12385346608492aa92cf1344762426d857609b2432c0fb10c9218e07c886290bb)))) (q (q (q (ReplayFast.packedGroup 6 0x2422663cb050aae2c220cbd3110aae33043998bec8323065c0c892a50aa21b9495d8cc69e533cb469a84131e5141de2a491ed0a853fde5e18145164d3fce596814517d104d6952855119ca04d41be8de49fd71c2433f4e9d8e563a727f2c72b25c93f560ca85a4826b15442da92a519ca0d7c7a38279059e1c8c3728509026a0f4c9144f479e8e3792760cfd91fe61a0c7fb4de58b6a1f5c306493f9faa3fac3418fe48d130e9c20244378c261a12011c0230aa216d417e813706221c5c0e186af08da46e42884373826e15442da87170d5e0dcc28884630c190dce17e8137062215442bd8346836b010449f4023804615446f281b50b6a1c5c35782fd06e615442da8b6f06ee0e4c1af82c305e2214c2df8ec10e5632f4665871d1709008e17e85511bca2dbc878819506ee0d7c1c982c304fe081c0118265031a06040da872b0f9e16d438b83150d5e449417881290fae214c2df843720ee1a2221bcb61192e10dc649507789a613446544f47804609fa6f2c2fd1bc93c2e0a28f209d1721b43854de5836a065c3978f0b0e561cbc36a8e8b17e22cbc269833d1bca1c2a760c72b19452c0e3958b029d171cac719c72f17c532ae1e39204836b0bf40da49638ba6258a32bc6b30cad30162e7924c96df0ddc8f741b5836a3a2a25dd15b097506d65b781b48c6b18d41004b6f8aa2174c8f7896319ca4a94732837712ea1f5c48bc9170e66265a4b1c5b50af2181a454c145066e3c643888f2e88eb063423a48198b02181a38ec4d10df6051440c85230302205c0de880b1151180e1a28390886f135440c4373832a0d841b98375254a15440ca905f21d2008c07384370b9a180a279c6fd258506d667281970aa2064495285b5036a43c41bb839306be0b0c13f8023006213a4985883f03021f5c4ba85bf0bae039c22280ab12c6116c1dd812909e64c242c78821101a080464a881916c513ce64c8cab09e62dba0dac5510b6a06d438b86af0dfa065c760930926221c0c38e8733180a302238ec71d19cb0dfc0c683608e3b1bf43818ce5132e2c6498492a50aa21c740c08e330b7e163c4108ad3106a3d1a719ce651c651c7637e89970aa24a941b0837d0e3a38ce3eb8974980b184c2a892a5122e2fb45988c0b180a1acc4b98e33077606040c69077084a258c73285bf103106d60da8e8aa40b0f1460e4e8b8aa216d441f41b5a61a4c442a892a50322065c66392bb25ba0df40c68181261e4c240da8733132e1f5c4ba85bf260d06d6377860f0aa24b741be818d0302065c95285b51816245c60493010fae4bf47459205180a4324359831512e641dc0da92eea6232f943998ca6a61f065c760cec117e54c360cb855103224a9466392bb261a1ccc96192f38046005c979833325c94c3696189098046005c979890906660102985c6fd25b939961be8e6506bd3a2e2a8818d0fae189490280af12ea175c745845b00ae258a984c4d309aa3252983cca7171233042698818a6030eb41db8962a5fb04cc6e852f384660c3a976c04112114b7687c8722a5871bbc0c68197254a154478a92c3062a4324119801f00b2258c9288444a5871f5c09989750bae3a2c8e58962a577063437284e9004a0eb41da896321fb0df487e835e92c716d43eb8471015625d42eb80e68faf130425f80e6832f154495285b5032a173c1b0905f032e180c38b837d0046258c87487d701cd4ac62dc850a8daf1b5c84752598e0e1bbc319c6230c6548f640484f0a25f0b74789510987a6143a873c031046540fe2df92b08bc7051476c45518aa2178c33f4e3385fa436c1b2831504ca04a47194e718e6a2baa6f2c86d1072202c96b92ed09e1206637d881897b30d1c86646899cb613c41dd880f08e22144212923c8aa315445ec85e30d1120660a288189b430f1c1e28c1a97df1344309885e97b315448788195225d15462f1855117b22fd43998cd097b3178c2a887310e6a300240ccda10b1d15462a8910905fa20643998b0f17b2443409b8bd525e60c442f781450aba2b2417782db24b12f662a8881917b22fbc3998daf193e134c98185ee8c6b39c431a4bd98aa21ccc58782fd221206542b390db17aa4bcc56482ef028a087416d8eee90330bf42a88ae510322f7c886813725e60c4417793009033154440c8bef1b5e134c9818bc6903315445fd8ae505fa44240ca856721b62f9c9798a7d25820bbc96e45518aa21cd43988b2f25fa44340c0819517d620645f847458e8a20da2a8d0e7207e154417e8daf0e6a1cc45ec8de517e1439e2a89306a07f1cc439a8be28aa31cc439a8be30aca15446d785e3207d154639885bb0e6a2cbc6d786130dfa06542b38beb037a154437d84d10252233440488150e7a439c17b85bf25864aea983c5e30b5e20fa982c07b105a170a981c3c50ad225ca0c8c02d03214c065958be717f62f1c96081450aba496297fcd91255617a297ec5b9026e06f297bc49f1ead49663888f1289e7051427949998aee4962344c70105fa0d148868689061e0c440ca81b5026606dc1cb83910e2e0b1c8cc82330d5e0bc401880d307ce266423852f3a50e0534016830520bd222637d8888a5df0eec2128470a5db04a410c83149bcb15946f252bb837a0d9495d812904ca133c719ce3325bf184c34352bba576417a81fcc01179e40fc5f852dd843a051477746598472) (ReplayFast.packedGroup 6 0x23da5b2c6e70dca0654793924c965b1a5421f4015a34e0052591c4df15b717742a648e7a51e01e245dc8e71175274e17c836b065524c637784fb0629239e498833911cd24c6020893091ef1a9c82742e7856e0b9a1b8c1d106e123ce2d78fd4873f1aa492b40ef81de0e7a3f8c5a9264d064e2d781928db316ac93844ef8b621b62239c0611dfd11c60ef917088df11cc38a847088a7194c43d804485d30bac17480e6840316a49994143a672050c37e84530fe2153c2bd857916822d7c5b284d126762cb4100860912ea43ac6c885a90b6613bc4e98b2306d20dec5b58b511012204c0958185033e0efc87d87c70f0a48ec0d8835108960bdc7428f7300ae47fa100d33b165a050c22987f10a9e2d042bd8b5f0af22d94268846f102e1e8447b88f30b7e173c2ec85d722222dac0738b8114c201dc73b83330cea2dec1cb83c505d6080456d880f107a22e273bca61068a0e5c33a82d705d62dec131821d15b523d61a2915e91e3015c86e813a8fe3050c47b88f30c1a182c2d485b10b6a16cc2df85d30bb2175c5b58b5f13a62d445b280e709aa155c09584f11012204c87d87850b1e16340c0818516461fc459681e91f76112c0d947f186ee0e4c17590f088a71bf40a180e1084e173c2e98b6b16ca1fc438f82c911e218342da90fd16460e4c2298b2c91e31fc43648b81084e174c5b285cf16d613542df81430a9e15ec5a08b5f08de205c88847f181ca034447b88f3220a4cd499d8b2c88a716c42da8b5f13a6155c0f4910682872e140a18e76884f1bf439082d51b21050e99c86fd02862d445a0842716ca157426084bf11ee23cc99a87231b22176430080e70d922e042038a6101060fcc03b8dd6884f050c5a88b85098212fc47b88f323ae47ba0a1d345028647bc2e9916d05aa2e14365872b170e15e433185451d12138c88d414391e22e145b29345088e12945a084c70aba1cac06880cf01d204240818107170e1b2c0a781430af62d7c1df92b3101e1fc4211807714c1050e5c28b410e562e1c2ae87030c9a111c47a84530e4a173c5b584410cca19d45bd8a61078201dc40e90211b5a363c2118143084e04343f788390c6d114e1d28b410e3e181c38a85b10b6a448c5af89d3101e0efc3fe8453013a2b6c156830d045e1c4c33f48f191e24ce28ebd3351ced23c68b68f570bb2053c3008b65268a111c5a0855d11e219345b28b41098e101c1f981071f6a375c0ac8f3691e33d5c300916d0bb2053c22393450b9e11045b588f711e644148eb8b6511ea23c45a084c714c203a40838077103a37ac6d68ddf02860adc21387650faa1afa9a2c5d7092e3d5c99c53438e061b2439151238b5216c45b5912316bd4d0602b83e2a67f0c04188481f88923eea237c80b103e13bc30485bf0b9e2dac100858d07760efc1e2842516a211bc5bd44ef8b6613bc1df8b50a67b176430450fd8e460b3c87e83630246067299dc73317094ce65c3872b1709441e269812b09e2441c889533787224cd61bd837901cd440e1bc91030e454cce2e786089d5f05ac7575331855a0aac17482849bb302a46ec532f80a6015c0dd532d8d36260c3394477811e025423b532b82ca054469752f587be4bd2994c4e107714b7611892dc8523099c14853278b9649d27bdc76b1ab63dec68950278b96181a7f2c3d709b6143a6f4c7071bd1347e04a8d1e9fb3078c1b04e4d9c9a409c727828d1fbd39367ec8289051e39327ecce4705163f620c9c1931fc94c961618280a6470b0c164869aa6430b0c13e512b81c244aa68dc03f1a35131617e831082d713140b581551a79412e0ed9118a04340846ef82572095347e1d48032874b0e9474d8d1f02b239ca1d2d31f074a34f298fc15102a6359a98ec2cd05094c6e1da843ca633077c0a553179b7640f412b900ea62b0b441235313893e100a988d1190379411e6d59043081e411a4bfc97f1ab54c3e0c785a0a5bb426c980812f0621474e1d393009a474b746b88d231f8915c62b891d2a61b0484377530b8a4e14bc8645309825e00ca983c347061d4c0617f830100654bd61eb92f4a313014c8c452f38a6e14ac377522989be48a296ed2f325b922b602088aca5fb15ac2b88c22a5eb04dc97d4f6f9b7a3dbc7914ca1868e0c5a2b1c56325ea328297dc961062a0bfc01952f384ba093c6c24373826e0c5a0c8c37303214bbe2b292faa5bb3ff46918da4a5774aec961c337067e299295dcb3106722a12952c11902361bba94fc6a70e2d48a62d7859ea417047c2a452058e2241523b0c1fd0ec1449605481be9047039c05488229fcb139c2d04f478e122ff2796c6a717bb16d438b447597ba15a423a4bdd97ba15745e0419183222f921b9c56b06e511d62ab8bc2826b139421f40238046153c09a85510b6a181c23a87cf06ee0e4c68682c31e8d0dce2af8bdc832f0dcc0cb44f389e615a42ab8c3a9ccb329c2ab8cc08323155c5f64135804604d40c84de58ad6157c58041358a9e0bf46f28137026a0c441998fe49bcb15442da854f05fa4a946728de50ba6482c732929f0fad3796395872f179e2fac2a98be29213116438b43738ad2155c61b419799221574614419185fa4a94011854f0aa233940c885d31cca4a7c6f241918aa216d438b82fd06e6008c2a7860d08d206fc0c8819689e732542ae8c2c8323064427992f30e66)) (q (ReplayFast.packedGroup 6 0x4ebe3408284a75b057470353a980ce041407341cb83960ad43fa534781160aec8a4518385660ae46fc91831bed4a361d6928c81ef4ea407b5285838a07240e38ded1bde14c494240f781f6019423e808d242237e49a480f7100a45240e581cd0392071c6fe8e091bda37bc08e93471fa6459c70353478da21c7c70551ad83c2052a07bc47d0fce3a2428980fb00ca02349a480f71c1207342f9851d00f637b44169287268e37ba07bc7e71d12144c8d681c9038e03da8d6d34900ca023423e80fb0eba1fdc3fa88010fce46b407d847d1c0e47449d5ce171e8546b623e808d229e37cc7db8e01275617ac70b80831bfe033c069840b01da3a242c391ac9f6f4a0c326866b1f6d4eae23e88011c2e37fc7a1840b096d4d2615782b105660adc6fb8df52692382a9d4c40b1c2e37fa07bcded250e37ba03cc0f700f14e9e144824f05c94e0624d9380810b0e740428dfe90ff022c43f519d849e095c6f98ce92746467470253a3a746453c67453a58ca612343f3879907ee004c02253a381fa0afc12b841312d54c3e35e84470d0210fa97ec1df029e0524298801b1c0e104420a8e0500fa33a289ec653073612341fd47b5a27a0e140e587b4a4f3198493c52e18d563ab288ad1151b9e104c83c51158816103c6f145638ac615cc97e4e7180aa04ea713ce71162121be713886e8a6714cc29486ee9faf14e429d91149cc7398c6b38fa102be3b92731cfd702c205dc76c4e1382c205b40b98e629c1f383c14682891c25383e707828b1ddd499e2a086eea49316bc9875185a5c205c40af8edca0eb39343d889be9fa711fc2fb841109793e6602c83e89ef70d940ed835e8b1b134c924858c93433dec0f781eb13413dee53e81e9134d3c5e091819a8ed71dac503856913dd1dae2ae855713d905563b58f7b1fa6342c0aa8d269d07135c82d4e4b826e16e48c5455589a215542784e378d5238da711c4d3025613c2481c267012a023c0498091013a392c711842b030a240a3d8c7b11d0538de2db83d908ed38b621590750b19364e35690989a833e640ac8f169a5b023c04881ba99ef036406a88d50af615dc2f44cf59c5a38da42cccf510b233c41448cf690b30a2c1468d6e8fd3035c06a889b070109ae6a08d2c813736043418d928133073c08783a1090a14742c487e910b246143f287770fee34840c4842f04d209ac04c809b08e53656049809124cd33d667a8d6d051e36529d0c6192709030e2db83d901860e7a83dc70320f54e7e77287111db14e76049809523914e6e1559399820202da114c61f04520e7a8d0c5dd234121263a18848a72f1cac5f15395802608fa9c9cc2b0e5630b23edc7e30fb54e46232923289db1cc46274043808613b29c7c26706a9196637c865886bb0d7467790f8a71b18849c5c6c10d354e269be8672a70f0b4488f9135041e0c3a9c2c2cb0ce54e0e29690c6a7030ed42cc8444a36700748d9537f809e02f29bec2d11a994dee17f830ea6f3106482253778b6e0f6428453758d823d5a2f3c7050bce1c929b9c4a3093648c27ecc1dd1fb10cae11c82f906554dc602f937081eb03d407c80fd1ac94dc603080651a6d193e0e781c71a4d0b8e07a82b103ee00dc144825d05c6193c10f536f80be03d4158807aa6db1c1c9b5c52b1a994da638a82a888a707d4129845295fb11341468afca6c701449364745852e0bba317c4d30c260f1c317842b0e893d2e3c185b10aea015c284490789aa241a713d3631c4e06ac7a55367822e046c2d053658b72143a9b1c1ad1c4d25ae246896a9d2f1b2c25187249d2b0b3c14249d38df208e44e94e87a66a1c92715ce2b0356069c71d4e2b9c5606b47a74e379c6e3802741ce071d0e06a474d4e819d0206a474a4e379d2e06a47414453891a0e6c20684529c4f38dc0d38e26a6c300bc0a5535f8c22262228fc03d051e147c07747578f221d5a9adc2571e091ed60f887890f6905d69ad817502ba056c6dd4175a6b634c40ba8d3ca6bb4d740b981591e254d769af8d2e96f74d740b98b7aa6bf05746d6535d9af60574694535b82e605c40ac8f20a6b33c4c69784151e214d5e01583e4a6ab1cac4e05353a57a09f29a8c1db06b648529a7c02d02994d3624d8d98a69705746835349841a425a9a3c5890b894d1695e90e4a677197c3774ecd83963b3299cc5b10e2d1bce37a86f3166d4cce06780e3098d4cae090814aa64f0be41a8528f83c2053a7e9c1671fa539a6734932b1a213f4e3b58fd2a4e3022c0448e228f4b07dc14487a48adb0ae42b64a1b82a2056c6fd43199de20c6477549cd939a269c11c8a1a859708341659134a3cf053c0a680cf23cd495e24c83af081148e691c83f7001a004c43b49e183de07ac4f051d188224742926c3a9257139de3518e76910f123c35f456d8ada221a91dc5a90b9e1682914c1150299475e169824aa34f077c0a751719a1e1532891c6e90b4216941db92b8a2231c1439085dd21fb126c21e4de58dda1b9c2a34cc79bca331a827c5b708f140863e383509fab17749144825904a163a7b9c6ad05dd12e607e84b89e4f14ec29c92bc8ebf017c3af4effa22a0922452c093011e0a944524e2588fe14647124e89890a0e841fa44ed8736103427683cc9cd305940ac8e689cef186c34d47678b561d9a5c0c80b0fdd2dee0ac8ef696d703d403c48f78c42) (ReplayFast.packedGroup 6 0x1a543b0c7611bed215642a8e090916121c7008e0304234d3c108926690ab1fe4700885b090a380a3fcc53d269d1e6e05f8729023a37bc0e880c71bea018c0448121023e0314017807b10aa38243cd847f08fa3804701853d0cde495a3cdc02f023e048405f811d1bde074404480c5018e37d4031872900f6009c010800308f6039c42a8e090f360da40168e052326041c6fc8ce904ae1fe470084851c06216c3268ced1bee1a545b5485b8d961a4438c86ee90ab122c70087f98cde3832394c021004e000c074896f01ce125c70240bf823a37bc0e88369018e37d408f80c502160084013802d0006382c39480e912de039c7028493092a12447008e091c06194c2c480bf10aa1fe4443885b03db1a045b58df6817f25bc70284951c1212447018589017e44cc41681890b8a07b46f847299c1604746f781d1018e37d40318089018a1ca43d3807b229220b43f38e610a2635247008653227a34741fd8dff002621dc70b807719d13526289811d1bde0744017853d0a6a38247038d4923fa3812730c003029d1e9e08f811d091e12342448e091c02380c09392568e53000c3948707029d1ca6705811d1bde07441b480c71bea018c0448121023e0314085802f005a1bbc3108b6b1bee07f41a587a704e21a0c7018e6100f644cc0c58587218a1ca2730c11f023a00bc2478483091a38247028e01024e46f23d3c089018a042c3d3914522661d740c5848d0912161c70090d51c052dae1b082848f1310d4361c349275d0abe001814f0e0e4cea062c0c5055e031e0169134818b0abc017801b0042009c0018df5057e0acc7058df90d864ea46f88ce91cc2464406286cb16d649e2062cdf5057a37f415f8e0b018a1c7c70440c59bea0ae46fb82bf1c161a547018681057a37f4730835b1bde0d2436180211be21e2470280c7018a042c2f985891a421df43fd8831086a10cc2e183a11e86144c91a8e009cc337d41598df90006009c15786c3057a37f401080e7057237dc01690e505d60e025b5c12127651b0e6fa82bf1c16127470184a31c1200843c48e05057237dc15e8dfd018e0314157810b005a1b0c142834906b637bc2c48d210efa20c42e285f31be11e2615f8e0b0006125c8c145ed905a1722108c49d0d224ada107c7891fae382410782110a66381c1068031003a100c7058df701a6126470186a10d064c342f6841d22da312a3c4c03108091dbe0e68e60849b37d4332824c8ebf095c5b5475b8a624a3a338c5130b0e170a290c64d10f90ec6164915283c3144c0a741c5871a37c40b88dfa818337c407c92851f6e453c6f940038f1203041d88e050006380407184191bfe427c331876f1c1503061d88e05018211f470184811c12000c70081c52706381a0e2c3b11c0a03042408e0903c237b4086c15d1be103061d88e0512de1d7c2908ce901820ec4702896f0ce237d40e280cf227e48446f9810d1bf103061d88e0512de000c70086711bea038c04680890182380c6f783af03b2076c6f68dfd0012144c20045219be214840448def03b24eca290c6711bea14840018e010ede382c33183b11c0a25bc3af86711bea07143ad82591bf621f4868496f81f637c23afc64d0ebe33a40018e0101c6033c4b784028ebf19340018e01076238143388df500c6071407191bb080649bc1cc83a71c0637fc0468f43007243448a4875f0fbe09641e78dfb0c5a46e28ddc6711bea148615e8520800719c46fa936b1bda077c6fe82bd038a07646f78089076238146f880fb00c64db4674841308fe45243f392a1276e000c1fb825304b20e6c6f98dfb237637fa9dbd36b1bda077c0f0864d1b2219f29dac0391bfd171e2f985c6a6d737c40ac878887630ec43c4d36d19d10ec61d88521a6d637f21d8c5211bda37c407981d91bde02240f08e090ce237d415e8063038a038c067876f21a205c47058dfb09961c442f583b11c02122c03d87890fa620b49da8df9070a07c41b781850b894ed699980e3019e132c8f086ad09694dae0ef91dba76637c284bd2bd0509391614284450692476a3b4c0f91be119c63388e4519d119c684b80e10ede4344705824b0ed219c49b55097a6da425c705876f19d1425e84b80cf003a42b46f88ce9276705646f642899bee37cc6fc82a5051228ca722c0cf01c239129cac1dd0e494db60678082a12f038484b52a19c0e37c40678173010633a23b7c76f21a3381c0b98df08edf37c407081591bda1dbc6fa824b26da1da23b7c0e3254205646f681711bf61c441d88e0101e6071402f81df1bfa0b040ec8def011201ec4168763105e45243cc87e703c2382486888870d024e54289876ea72b34741fd807727291dbe7048def038a038c2c185810bd61dbc2e285891c06111422083a909b604b21d8c535246a10042c18581076216c428750d18c9a194c8688e00a543123c9d98e0903c24a829d9c48d091e12247008e092706380a9d8c51d07f14d3e25084088ed34d3c89a424188fa0e742184147a40e100a005c34b031500260ea8061064600248a487690f32003c12040098012002c0a3530da15a33a2880c11f261942a62908ce89cc31204854453b80da0d6c092849f03c64a549d88e03218e1674730853b22321a5c88053b186b6127c0f1929501d20b34030808d08fa1d943fd815d1c0e255c2968dff1e8610041ce84310062))) (q (q (ReplayFast.packedGroup 6 0x103c01c83ce80fb095c98640738016004c70582d31bea018c08e8def05aa37f41678df7069607f41648df90ed2031c0728089018a042c01787970f3245143bb914904e2062c242868100f901160098e0b0242047c93c4013818e002c08e8def0112048408f80c5002637e4162807f008a48446748073219e3802039cdf500c61234192875c808b01fc3cb800b002637e41628df500c604746f782c31bee07f40638089018a1e9c3ae80851c020114908807319d1021600580e5232901fe08e8def0016004c6fc82c71bfa0b0c6fb834b058a37d40fe80c701ca0314085802f228a1ddc138818b0d021a0c03ec587088a380a009c0131bea047c090802d055e0922009c00b01a2006c0098257233a33a403f8e0080271da403e8e09091e031c031811d1bde022406291490fce1d8c8938003010a38043298045002607841fd408580160394090811f005e21c203ec02f00fa120c2468e05017e380203ec0630ed2031c005811d1bde0224090811f018a00bc00d87630f6e449c0428dfd024e33a46f888630da201f47024127818e018c08e8def011203148a4800b01ca00bc00181271c024e9420a91ab1c0d049e29e8400810b03941668df703fa01140428e00818f04740e28dee810b14f418f400b9be2002c70081b31c1600bc042848f0906382470280bf8a7a46f2042c11d1bde071c0f681271c0606cc70580bf004e0084001808501ce03a40638df500c60224062810b005e00b403d8763226620bc43f86bf1bee1a0472241ed80163804042802f0c9a100a005c1271c0606cc70580bf004e0084001808501ce03a40058dfd018e37d4031811d1bde022409080c5005e194c2468df1038e1d8c0f6882f0b421a0435f41278366382c05f80270042000c04280e701d2002c6fe80c71bea018c08e8def01120314085802d0912049c70086531be2071c03d876303da21fc899882f1c1237dc69086c30d7d049e0428121023e00bc093831fa19e1022093c1b31c16122401380210006021407380e9018e37d4031811d1bde022408f80c50a26049c70481d30b1217b403d41eda5fa48e20d9c0bf004e0084001808501ce03a40058dfd018e37d4031811d1bde0224090811f018a042c017802d0e361c7c3778e0903a606cc70184870b1201ec3b29133105a1fec69085c90692144c0f682851bee21fc32686ca83db1a043108435269e0e8470040bf810a048408f802f017e21c470040bf804e0084001808501ce03a40058dfd018e37d4031811d1bde0224062810b005e02fc7058653233a12346fc93a9021233a46f88e0504b2071c6fd807b0ec621a48f19133105e380c1a4818b0b0e1afc3408444817f00bc08e811f0242021401380210006039c0638df524f22154074800b1bfa018c6f78089018a1c6c377871f1c12074c3b287fb017e380c0d9c6910b4102fe1d08589086a1a043654085801637f40638df500c604746f78089023e031401380d308f607b405f81b3010a380418f8e0b2336128c24e83711c090c7e8ce8df9242233a412c8dfb06ca478a042c1b3018e37d40f680bf1bee07f423d80d3001637f4031811d1bde0224062810b093e12642508e091c06382c0e985890d061d943bc87fb069221740428ce904b2095c6fd91e31bf106ce0638df503da02fc6fb811d1bde048418f8e01093e12642508e090b4e380c70581d30b121a0c0d98ac0863f0dbc70280c71bea07b405f8df708f6018c08e8def0112031418f8e0b094612741b8ce091c06074c2c4807b105a460218fc1fd08f604746f780c500360114329879f10fe1fb40e9831f1c120e8424d8e0286df07b405f8df708f6034c0058dfd018e37d408e8def018a009c249919b092a38047058e090ca6074c43f41ed83da33a4192c0f31be107b66f880f9242237e205fc11d1bde02fc0e2c1c71be102fe23d80d3001637f40638df500c604746f78089018a006c03d876322921d9489991270fce1fec05f8e0b03da12642488e011c0a194c18f8013073601146ff919d1bf2487c17981c519d10c7e0698857261907b608e8def0112031423d80c71bea018c03d91330eca1fec05f8e0b22921f9c069810b003600b470181b3050a0d246908e09093e12547008e050ca645dc98641b39c06382c23d8089018a018c3b287fb22921f9c3b1882f0d0234240d985891c12127c24a8e011c0a194c1d086bd07ee12b421841b388f600bc00d843508660e7422383e51bfd02fe23d810b005a1284251849d1c02382470185891a420e843c4400b818e37d4031811d1bde022408f80c5021600b41b481d1017e1ca43cd9133001611ec25084a3093a1d947008e091c061fec2c48d2107420d2c0f68434801702fc090811f24f21e6c89980bf0e5204746f781d106d2031c6fa8121023e042c017802d10aa15040d98e0310b62dac8628df70b0e002a0d9c02f017e1504394811d1bde03140e880c71bea018c08f812110aa1e6c3e9913306d2042c016876116d637dc38c834b030e0dc4377818b06de0c9418f860f0b1620ec3c0838703651d8603186810e321bbc34987608a8302fc394811d1bde022406281d1018e37d4031802f023e048442a87650ff61e6c8998369021600b470488871c061624690834b1bee2dac34986810dde10d41d08e010a824d3a443cdef10b61686222843f0b5a168242dc0630d02) (ReplayFast.packedGroup 6 0x40c9c8471d8aae1c7228dc6ff1b8911c628d84708fd7055c98f44f38fd613ca645c055221d06de2d9860c821b077408b81b702190b3e167869520290c7e18f9115082a10442068dcc863f0c7c645841b082e3752645d06f083a372218fc31f20e131be7d1905c98d716c42bd860485a30b441254ac183d607bc4f24a9f9b26154254bc12b1d3525b60a28f408fe725b41e087f294371c447cf498da4220e5a4b7c2f911fd22be2bd850a913316c42bd932b239a142a443c5b524f60e4243fc5b50c19218e2da860690bb157c785431f863e41fa42dc4d920a246c242ac5cf1ead21266a08db0905f3e9479281591b7d1fee24b84ca8a931c1c2a445df8bbe49223fcc6c124621a8435389828fdb08bc65047eb8ae6157c2b58c1e8fbb4bbc97c8c230aba322a04bc0971c1e38423eac549022a41da3e9c3770d8244123cdc19520bd1e6685b91671b211b5e7c38efd02b236122b6c56d0fa62b8c1a28af911261b5a2b6caf90f321e6c1a287b3061e0bdc2a7834515de2b5457684d102520e441b4923d028a1bec3dc832d067228da0fec1fd0ad91e6e3e98ae30f6615ec3cd47d38e662be23dbc6430cf51ece1a287b28eff06140f4836b22261dfc99347b3861e1b9c38947a789fa1c5a36bc73115e51a1621586d70d091e7e0c293268f372bcc3988af88f331ccc57147918d4a4262062c6a301891e2617c88608f033f147f083231de11dee6d08c2b078231aa3bcc15902ba340a370c6110dee1b823bbc66523ad1da638185d70ec31b1c390475f80da474a3a6c19b034207742cf47499b9a112c6e546bd91423caa2f6c5ed0d7a2a7a04bc0971c1e3bb41478f068e5300d401e803f1ae51c6690384008d870074016813a8d7f0b448ec46bd952e17b41df8a908ce304cc09786328cb3015c8e545ed91322a5a23cc4790b5a111423745c98e061c922cad1a50e49162e91491650bce05222a0c491087914ee243929c8a4306fc02781bc8a2f015402881c0894703441c0449984ce492a247c3c71cb5046e08d8e9086570cac424865889131a1c7bb834e8867491c11782468813045c0ce43fb809e3d121fbc04f016d0fc638884c487b70c040a643b1845e09c638a827124d60c521c4cda52076106481b4387870e0e246ac82531f090e2612e824f1aa90e1e7be8d5304ae3de21b8c02d003608ca1b7d20520f10d9e1bb92aa86971bb4969412d87b604b21a4c1dd2231058e7578163069239ac0b68d30869305840ab8d12864b3dbc1928ee702be35a2192c17102b634fa18fd1150832375a173c6210c3619da172c6ad098d0b4e15c887e855f042485a417582ea398a144c4d726ed09c61eb83df0a0e4bea126c301025e4982123c6ab0c95088635382770d3d05be21d91ea82d708b409c831482330c3c18b8119009e06e405b85b70275058e0b5816302ee05ba108cecb03523852107c58918dd07b607d91f883c311bc35690d50b5a11e20e2c101052a4ab2005c6a52461000e0018ded001642a20d9c0d1226901e601c841900f1062e33192ae821b16540ce40f7898e01f485c40c7882601e2060c25303ea00dc03c82210f221d32005c00b1c16030470085ff003e435a060c00b1c1648446fc9349229a38144b78df1000637b40e4806108fe05747038a1b1c2e453c6ff8df3081603048a487e70a42049a060c08b115e37dc127824c801748446fc8df1000637b400593ad1c02453470280f71bea4674063400ba29a381424186b1242237e49a4896f1be2000c6f681c9001637d4060808b011a02246fb8e031bde431c93785130c9a00246fe853b130903068a68e05090648446fc80031bda062c704810d0182381a0c5d14d1c0a25bc24180031bda01849088df9269237c40e4876510621b442f98517088e062c70190c70ce2152a0c5d14d27563812005d14d1c0a19ac10782488007002c0018148824f11fc20591a281ef37c407b8e0308fe48440418e1721ae049c6fc80d101a637fc00e801f0fd61f9c15b86d10816091c41788050972193498740c79c021b4415b8df108fe25bc0638df52746194c6f98e210f3e1e643ea87b30d7a0b9443193a70d020a1c6fe8df722420d5c18a40c7818e1ecc3f3812788fe020c70b90d701a237fc00e840b0736091c32683f6818f37c41738383071246fc6fd40c58c36192a05fc663213e17fc365867707661a8c3254085874e17fa03fc4c700fa04244c6407d898e16cc2654073839a3da2022c1090761004e34a8e948017006c00590d719d1002e8ed80c5021600bc08e811f024237bc044800b018e004c70582c905aa0b3c1698df91bfa37dc6fa87690696018c02280731c021fe470482111c063484243913080e7000c0a7800b0026382c1698df5059e37dc0fe80c5003603441648df900fa018c08e8def05aa37f41a58769023e0d9c06380890242042c016828900e6062c3bd91330f5201ec136848b050e3824119853f238901ce00d800b01a2004c70582d31bea0b246fc807d059e37dc03981fd018a08fc8568ce900c61da4063811d1bde02242c3807f0e921d74242847f07e2380c702875f08aa4ed203fc5870016004c70582c905aa047c08e82cf06ce37bc6fe8df70696006c0688df905a637d403e828903fa03148568ce901ca00bc01691450fba09b413882870d0208cc222862d0c8e380c6ff83a10856)) (q (ReplayFast.packedGroup 6 0x4904376850a80cf356c6de85f31b7101064558314804b0c341d240218b7e1c7200bc02101be03340358069002e22ec39687310996265c09f85f50be223e4771831d1f15005e01080170e56036a00bc0210666005c47e889311c242dc2bd88df09a2153c47c804101be03740368067114e01dc01286751fae23bc365814302270fcc3598dda804b19ec4758fa31122050a00bc021002e0ce4465401780420ccc4498017067222da00bc021066642dc2bd854f0082037c06e806d00d20ce40a28113002e23047eb83f3118e230c3658236802f0ccc85b857b0dfa037c06e806d00d2019c012801707ce06d419385b3232e1b2c3908601074639ec20c8d36846f1acc79d41b586663f4a089c6751f4622d445e90331185036e463833b11f101067de8021808200840da872b1275008602089370042224c7d3405d828a3d6a010c8ad1f12010449584d1110224dc06d806d00d601a4033805d0aae23640a286fb1e423bf478d8d310afa222c0948021119a0e4487988091db20da478c87b9102a044c079839b007223fc29182fb091607344738237225924de1a280da915b3414020806b00d2019c4958fe1126e3e9c2bd88d9028a22b411c8f051da634aa7f0c0411f4e036c37f857b068a1c4a733c2fd1dcd22ae37688d0885316ac93140db91561ccc06d84290e22399a77dc24f2319248e1c3935d02e605745bd8883849e34aa214c4291246019c77d80db06660104455806912760b844414efb9246036c7f0902702a6408477d830d1d51408649180db0666010481088aaa04f01ac034935b1e253f8649180db066601044558fe120430b8449d4fe182c205cc0348ed69df7248c0358efb02c23f7c12990029df701ac0348eef04a63bea7bac8591c9a058404b4f718dda143a05cc0b903753b9669381571a15156e2ad8ee49cfb04dc71f4e6791561cbc4cb4e1f8d562f72491c8ab0e66231a48bc71f1d75036e455872f01b6245a48ec13726ca0cd63768310846b46146d940dba16e22ac06f80dd019a0bcc06d857b117604fc2658e1e81b7037406680db05e619d445580df004a005c1f3891d112604fc26583350b7e08d4456491d81ba033417988ab00d20cd402088ad25ca236449582e1028a3c32193c91d064e248a19ac3371ee9036e37e90b701ba036c03480670cf60cd439091050b7e0e0409f857b02aa008432290cc866b037406682f311560cd444988bb1cce04fc70fc5bf1cfa4b6419f8e1e866b19ec06e80df1ee21b2a11ac8bb115601b40338e1f066a236411a92c5208d387e70f92e49ee31a8c7b88fd78d4642dc2bd888b0043008400b8bdd02753dc637e90b701b604fc2be85bf0b2a3dc426248d78252442a455d2ed11560ce446b4d6f84aa35ba76fcd27081e3b7a7e9c06900ce3ede8c28d351f4b056c6af4fa380da01ac7c2c6210d8239b27bec25d1b1d3de626c908c9eef1cb46264f6f8bc21d9a7b4c05924313d361668da0974f2e9c5c984af17452e9e25584b1174d3a663ad91a71b2138fe2dc85108aab04ac2aa4e2f83c626120d5ce2f035606a474c4e2f8006069c71f4ce18d324cc23d7c7af05212f466708bcf0e562f42670c72f0e66318a3edc44f007e102c1cd81270fb60f3a2ccc087011a38ba24dc59909364c6a039c5f300e5300e601873319c1123624683f89e9710ac81840a388fa112c25b915b01453d1607880fb1c813d0e17082df13351636215858c9e7b16c42884f2ba116143a70cc6ef09cb139c272803291432e24605836b17791af645086bd1c32113c79e4ecd88fe120c23e907c9d872b4c52582df150912f624186d10979350e8fd80e51c8934962d490268c9f13fc86045978c2e1acc716422188d648ca0eac22104ee1a9c92a8f7b0e2e165c37e908d0ddd07463278d43039234920e7c1d1039e07240ea8f4c83a33b0c0e381d11db53b0e7668ec2965b1274596495f8126257a78bc08922fd01ce23e80fb00e6467a1acc1db06b23c5a4b5c10923c2125c07b40eb81d625aa783c0cf01c6132a773c37706bd0c6e18e831a9bfb37f485e4eaf8b9e26122e6c5a90b9a168a748c1491cf3077c1c8912a8e7f071c39f4e619cc206ea731c1bb038616bc8254e619c52068a045c08b05624522722c1090995388628985710ab6313a708c3c710223ea2707c571187615bc65a441f8aa643845c0841e9c1b12941004e0b8e3219ca704c1eb0aca441a4e9cdef25a2274a144c5770511381e3998b76976b1ccc5da4e05a64647ea701c705074e0cbc2014e018d8248c26ffc01926ad37d60788df49bfb4c4c8b94dfb830a134c412c825264d37e602c8647230d152626b8e830cba15226fac44b1be937de26b92769beb11f443c4df38e662ef26f8d021101137be1b593269bdb3c5c877819a9b7f37146df4dcd8e4a37260ed859485770af415d8ffa95832b045fc81e914393716378859e9b7f137c2ee88db0e0a1c9476281db1e2d368637386ed212d0cbe2f2832e9ad3047c98c474d8e9a1692091c12303411fe631087f8953f1e4454f458b822a162a6a4c48b2761350607d8fd293a70cd44e94d3f81164dba25cc4830971008e3168022890b121473c424188920902457c5b1115d1fee08487fa869704e41a549918d5a2642690c5b72211214e2d988529a3b16ac9224d13810e49c2674c4d71e95068e0ec81a29943) (ReplayFast.packedGroup 6 0x494c993482789a62bdc4d98aef0c262224711435395aa27245a081851c46099c9298352901b134c1a286fd11360e441b490b70a9e16ec8cb87ff0afa208c17c873115e6312c216c26712e60d3c1dd87cb085a203446b48238e622cea3ffc017068a0e441bc837b11261f5c1cb814f12ea48442eb8155246e04bc825442d802e42642dd839106f60c4418b86eb05fe0c049488517006643a40e0933508be0cbc9944351868a0e441b490b70a9e30fc59e84d305f210b44fa818506a21f1c4048e22885b10b43e8c731188d00865ce8b99068a42dc58d854f004227641a284d31c461cc44078809173620f42d98893232e2e5c5d086fb0c264b5c39e86dd84320bdc18740219732005c4808345072216ec1bc837b16361cc45cd88930fae2e5c01089748c631cc44f9448f836219fc134848f0d5a42446c986dd12761ab48488631068a1ebe0c290b70a9e1cc459d839105f2388c1b48df08c63005c1a286fd1b2622341c8837b139242dc2a786ad212215f433d89a3270e0ce43d781290d860204885880f107a18c410c830f1a46475437582e9009e49443638ce08c634b5c31889f90c1e4dd4360852d1d751ebe00b839106f60c4418b86ed0dd60bfc180822d006605241fe89170a991b7661f89f51c12311a247c6ad21220f2e3988b9a84d323bc33f81b111c2123c13488f686ab0f2c96b426989a6239c1aa8bcf15f22d0c17c836b0dba317c352909913f606146fd8def0b7e1f2c9ba8c5b0c2209a236ec36b05f2184c133908909121cd43e586b1189a20ec8b686fb18711a1e62f937518b50d5626986dd0e660edc57185b30d0e27740c28355179a1ebc1b491051b2247bc36085bf17862f2c37d935e8f5f061417c84d306a220943e585bf101a181c2a78e2286ab0be4309826723ea0d5435887cb22da20ec37d8bc28d0f0be484c89630d4a2f0c5e686fb0c26099c41d87cb109e0d3c97486868dbb1ccc593448f8d5a424424785f1979e163e39a8c4c891f1ab484883b78e620eda216c01706f20dec3eb801706f20dec1b489750b7e175c4128181246d02ce35680b305550f2e3d78840869b0874546431b85f22cca134c6f91075079e309842b09a60f1c7a58f0110be203c1a68e9e83630c6c3ff848f1822247c5c98c1b1832246c6068c1512e22efc33d8a870e62304c41189eb036207962a790f68363134c0958e5b07960614309910b220e203c404881303ce079441e885121f61f1c3c286310b22163c0d8821d085a16fc43c82690be11a1600b839106f60ba41cb448f86361ffc49a8685125a30846218c410e621ccc61e8bc50cf6208c4f8812b091e133c2688c2f23de4a648b69279023e446a342c93506361ffc46586fd0dba184c317892718561ccc5e08731184619ec41189ed030a1a1426784d5183e45b42bc85d30cc6150a342c685211e1ac441391050fa20da49938b3492574b3461146dd926a0c6c3ff88cb127230a462f8fef09a61ccc5e6867b0e62312c4c1882313f204ac27a880f101220f487d87c71f52163c36e85bf25920d42411c0170ed21bf45ee86af2206208c4954983927206040c28ba513f124d618d87ff119630fc6128c5318aa134c49b8bc90e62311c4c18935217e209c3e88c510d6244141b493271679314685f88270fa2134c34286dd06a20da43014935926a06040c289f5174b2f7449586ae930731546298c510d66165c30b86850b7e06147ab842713ea2366365849712e9232e5d08b9d172a2e64317c3c7085618bc97883ea8fff23649c9831b0cee1c0c46187ff1886317c21583c713051ffe465831b11860f1c4cb842b12ee0fac36687fe932f1cac63049838c5e40fc1f548239046033c0ee8e869257005c3b485b50e2e4494290898f266a49f41c943b78e662f1a18dc3b70dca1ba4376867f125619ec9ba86c11c021fe444788c506361a9c87292071e4e127c28d49718e66306a4aac02d1f8d23e647c8ba292571b9498d849b23d10ede1db8715125619ec3108e010a9623f249dc731187924de3998c5492570edc38a86770e0618843608e010e461a3e2a59388876f1a3c2a5867f24a210f41db867b11fb1bf43608ebf26fa441246fc73118451a3e34788c50cf51a3e46f88fd220a1a3c38b48fd91be19dc447c703111d23e63958ba491ef310c3998bc491df30ac475c7331781239e62a8733179123865d187331715237e16687170d4e429c9a948d9983a1cac60d48cb8e563112463c72b1855230e62b872b18a9230639989fa86c744143478362917b16b421d816f26a2168a45dcc2d1956315a348c5a90b9e1ba4371859f0d22229a45bc6fd09b23d5c6c887671a3a1a441ac86ee916b18a437748ad8b5615ec2fa4629802e18a2455c6c111ed229e2e78720911716b48cb488186fa1b1439147819c42383a3a4d0eb0dca16a44aa859e8caf160438292751a1e25c22fac5cf0c0d17c638185c90e420da4358834f0dba1a1a291c6c113090f362d485ad18250e8e1ad819e83ef00f414681f7013e455c1364327802e04cc98441679abe059c0ad8d17239a34d20a5d10102950c6e31086a70d42260c75f43198e9233ea17dc40f203108de30b8656836b057c775413f8f020c6c18c8ef281d749f40e140df857e03aa06ec39b0799036e11782ac819b1aa4848406d9ee20c52035c13724821bb49b24069826e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb600a8bc90b6a258c0118bc308ea2efc26883c71e023d444078bcd107a3cb431b8ae3079b087453a435386a60f321e4c2fd06fe3f646c8435386a62f4400a873313f607a409583c90b660d341f68c3887930bf44fd8c55183610b461c85791a4a310c1e4862f18bd10b609581e907db155c46688130ee62a4c19f8179028a2d0a0eac2fd03aa183c7d4435386a60f36399858e87930f2437e867b26ea1b0431090fd0dde1a8429c93848793189c9734353802a2f442da893700460f84399877b12c630e417e8ce50aae2d0c0a788a8869f1c4478e43318b9e493a011d0b90f22008a18dc54d005e05220d7c1db0336139c6f641358b9e48ec09a85a282df177418d40f7a18e19ca010d243114d005601080f7002a05bc61581af0302237a0d7c8ef02df008400a80f706a605bc1e48c551116317c30983450b5a42e457c8c5f04ce0e445a1836906f20be40d7834f066230e21e4c02101ee00540b7818106a60f2439885ad2172222c14843c981ee008400a816f03021f42198c4d10df646ba0d7c5ad0dfa06ba148caf31896184c133834507220da459d82f9069e12243e686cf0f5a0a4410e8a8e835f137c2ee85db2342236c365866322e1060634e842c82df05bc2f883b702df005407b80210b5a173c42a85f50d6215e4473816f179e30e419889fb03d204ac466880f102621443c281af0302168c212843b086e317a198c0f700421bf41988014877b10ec2d1416f81ee00841a9801511ce264437e85cf0e4a0da442a86b10e662b8c0b78b27179a0be41de43318b9e0cc21dec6130677099c24443318e4a16b484c859503b625d422c85a2802b005419888df18550cc600a84ed01ee008419d85dd06620d1485b854f08a216fc1e38fdb102e0f2461c84d11e023d444078c5f107a3ea4755860f257e316c1f686c11d7e0ef447e43c99fb6205c1e385bf0dfa1cc43028c31101e134441e8f511f523aac625860f257e312436083ed220a3afc9c483bd89361fe219dc4ed01ee00841de831b0a4a0cec1e6873118350cee01080f709da0ef418d833b002a0f1c30a90b70a9e0f2439889fb0256384427b86db0d0d0f264f9812b1c22184c30883c88c2b03dc1a284ec8a4b137c6df8f568637137c6c8837b1eae1bf42d7819306363f521dec4ed01ee00541de445198361cc460943c998924dd462543bd8afa43da19dc01506631f4462a431b8e2e05243468ed10a99005627683e101ee1bf41a980210b9e1a742d48855069a1ebc39291a70a9e0da41bd831b124a24846128c0d183e2cd419889ed0e22005419c8a88840748542d140158df60be40a285cf1e463c6447f83bd07921eec3e087430f92206c19d9327069e14943c486e10306080c245801486631c44022431b8dfa173c392837b06d21ebc2a7869d0b520d3442a87cb08a2303c18d8b3309a2051437d8345008a27ac4b3812b119a20243dc87c7102a1cf447f8331069e14943088615067233b4245887a88a31bf42e7872506f61a742d4834d10aa11441a2804513de04ac70886130c2230dc9ba8c3488a30f1c37e85cf0e4a0dec34e85a910aa3c0440787fd08a2168c90a8345008911462128e0d08a11f2e6198b3d09a20be41a2804513ea04ac27888090f7223fc19c8a90808b005c4ba8045072d13b607b802111ce13b4615877b179e163c60d85cf0f5e153c2bc8c3909a23c04343c80f107a3d4475586868dab4ccc4ba44ed804213b42e783b68c0b3c043988c3089db239c07b8021076e1ebc2a7857911d61ccc5df8bc3078e1344780880f107a3aac5e593751ea22f3219dc4cf0dbe264c91d40f786a60084461833b0daa318c5e880f70b9e13b207bcc6309da005c5a282f9128216b442985cd18ba181430884bf266a3a1c07b87270dca2bec358923b249e06048fa8c6082df173c2d6843b0d22493c2d1816f0dca49fc39246d580421cac36a85cf1eed1b565e8872b0676230c1a980211eee005c5a182f9127a16b442985cd18b6181430884bf1d0e4cd407b86e50e4e2be491d924f0d6206048fa8c5e8c0b173c32b860486774e4c19d86d509da318a36ac33b0e563dda19dc8c300421ebc2a787cb1836318c36a833b1fb63a2a19dcb4306762a4a3e5c0210f5e230c3958c1d1176153c2d485cf0f96261429186b118c20fac7a88425099e167a3e5c5cf0b52195a3d7c5a90be9173600b87030ed23a1a247c2611b0d0d4e47c8b95173a24040108ba311c20d4c5c983cb085b005c2d686fd0b9e109c6c8885306f63a1c3eb92510b9a25d490a435387960f1c2e785a9069a17d45cb854f09a2437c407883d1d562e7c9ba8f5117410b360c289d284d30a1474a82cd0e4506c6310932c804306c433f826900422e546158c2518420d141c88b3506d20d4c57688df05f216cc4499197183e30a426a884086a71ab484888de804309a433f81b1004231545d18c4306a62be4269893d0dfa0d1485b83911686153c1b482f9107627ec2dd87ff232e15f42168c5e86a71ab46c9909113f6382462643518d4a4e2a1a6c579259d00860d8867f04d2123c010889b06a20d141c8836906a62bc459c82f9069a3104352909112750d36133834f0f9620d41a692d686a70d141c88369216e153c40683530f5e18c21a9c5b31126465c1a982f909a6209c41d89ef13f2210637d861304ce480a41dc1851c46) (ReplayFast.packedGroup 6 0x213e08b90da81b71aac06d484b8c3a187c3d54841889a2a1a2e8c5a90ba2182227cc4f90ddd20f630e8dfc906f16a438b483580621d3600f82328bbf135c2a645ab89be177a2d2c4d90b561d3408b85a4904b0fb4377482389b21bba410d28711c51eae09c87aa8faf1c5430647d389261c623e8c11703411ef6133902c8f5704c4019473d8d921b1c07346cd8236416a338c4e10c6d18c608b813a8bc724ac60645e18aea37da1aac21d06a916462d993328ab71f3c338886287b70c541ed83a481ef03dc918454985f2099c0d74453a57a0a0a1e5c5e90b290e2e2d585a4835f10ac26a81851d6a16420c6c05907d9008e2af8b96802b00540c6867f035e008c4fd83cb189a07ac1c58345216e445c74c8c390bc60ce454943cb802a063433f82918af643da0e0c09702c221620d7c38b002a063433f802311ea0d1485b91170af63a640e084530796156c46a85ab072206bc2f0871f0e620d141c8837b186205142fa8291232e130c2a48f250d9a3c7a2fac34505d20e5a2adc345222e42dc74c857b11ea1cc46188c3d072205140c2837b033e3b2c2a4c339151d0f2e33f818d068a005485b857b11ea0f2a229c67f031a0d1400a90b70af6008c31841c1802a19fc0c68345216e15ec3e841af89b21bf47ab88b70ece07040d743b7830a458a1c5c015031a19fc1a290b70af6208c5a14363867a0d0452843299d2e1c8a150c83710964b7a0c6c01500460634150838b17a22f3c1db84ef0b62181c2ec88990bae22b485b86fd17920bf41b18ff714ea19ec1b4871f06522b8c177873d05ba08741b28eef05960c343bd850a88771a9475e432987920bf400a89dd12162f240b588ab06522f1c0f5843b09ae152431b91291286496a21dcbc31fee053c2ad4329979a184c85b816b21ae2c9c19986fd0b6213bc45686070ed242e45e18ff711322f142df92e30e322efc26a89071c5a10ac4108f3f1e6634e441a87bd12ee4b5c229832887170e2c2f843638cf60d8c6c8438b97a2005427785b1031a1ccc30385d91132008c1508937118207a461c88ad216e0ccc17e87170cf62a4c1b1836908762be439e82db043a0d941c582650f5510ee5a18145188642e43538c1b24ca317c2158ee086c70bf488288e319de49e2150c3631792008c4ee818d002a2f44593867b0be22e2c2d884ef0542181c5e18bc50b7e135437d8185104a26241b48613220a1b045e6436789ae18da1b1c5f1031a005415084ef0b62008c3998ba313f62d0c61c8c430c0e0be41b584d5030a16fc87f42a18b6217d20e2c7030c661bba0e0c35924f1063600a8bd10af617c2011c0150b72070438b87d706ee48940e28f5f00460d9c882867b031a0b243e9843b0aa107160e087d706ee00542dc871700460d9c88285770af62a7c7af818d05921abc1788363019e065497f418d9ebe0ddc91282a1037e063417440238fae00542dc81c50046230a0e2c1c10fae00542dc871710821abc41e81c51ebd21063eb81c1002a16e438b82a1107b04dc0e142a185423d7a3ebc015026e1f5a413c15904a63dfa40ace151de20a3478447d7902a19fc37e80150b721c5c8c5845b037a02bc236845f002e143c01681250fad205600a81371029207e40f816102ba358c6af84491ac9207e40f81591b9e378c2248dde903f3ebc40f8fb890373d0479784491e7d205e5498731151d113635e831902be11341e1c3c30896112472843c3a0a6113c72a431986320f0c224844f19fd113672b9061089a415240ac67f038200542dc881509b213740de81252096364240ac5b90e2e4d940e1805324fa20361a283968faf1f5c39247ff9c9a2bec3958af88e4f1b2c39347fda09644642ec87248ec31c142f287608ff3412c2f391188faf347482547cd95261cac54a47cba4da412c0df41c1838217c23d6c2f3054907060e0801517a216e42bd87cb0f5a31523e5cbd1002a15ec0e085b90e662f243d6c0230f591f0627a887e8f5b16e409b80691c7e234402c897a8f2331142af8c2e8f134d747cb41c197a200542dc8717038217c61db85f0838304dc2dc857b115e01a471f84db00b20f94231846d18d604940e0478583be15320eac13703a91dee37486ed1c151b560ed86d512ea11a44c7474983b606f20eac6ed1ba1005633f81d511ea00523a1c6c306291cf60ce840906e2497a182ccef033a0c1487c41c5838a040477382f10dce220221dc86310fe176421d47398b9e1d2200bc0171e551b8600b895e8db7005c99b46cf802e3862272c01709c91a1e00b8c8a8ce3005c44343b1802e0ec2219c0170865046e00b811a8c67005c3194637802e4962317c0170ce109c600b82708c4f005c89d4615802e4a32308c017248d0ba600b82e88c1f005c99a4605802e347a2edc01725b9163e00b93008a4b005c97a44f5802e1f5a276c01725f5139e00b87388913005c94a4451802e252221dc017232510de00b909a885b005c84e40e7802e039a019c01700650fb600b908a879b213442241d583aa23ba1a7c34f1e7d0d4e1a384c483ab0d4c5e783b706a62f445e4801507da277409581d515c610b41e38bbf0b6642441a686a517862f34466880f107a0f3496b442d885a203c41e88b914e907560ea9093177d07565e483c7085a203c41e81d512ee2f32216c9dd0256233427b84f51786153c2698d251789)) (q (ReplayFast.packedGroup 6 0x8446348b5f185224f455684ad00ee3c7c8a68d30842315ec2118445068a224c4ec8953083e24ac12488f502860e4447e83972422084455d8cbb04721b5a108c155028a114476c89a9110e0842228c6d7028a08e4698807718b1107e6408cb718a620f425683bf083d1116066867a88470d14449857b13b2108c5af8c29127a2ab403b898d1a61108e33a8229084632046298a23159a10a625680770185108e1a286750af608a41f0889313b23fbc1cb921104690d9e03b8aec845316cc1a286750dfe15ec44990b90ed223d446b889b0dda1bac1c883970db6130408088530e3e4e24863923508dd02d660480b5179a15742b7856917d22fe42778be0816b36bc5e68c0713ca02d45eb84ad150201dc0618be10af613bc5408be91fe6234440e914d1e81030e1df812b08462e0427b40b59b5e24444f280b501861ce41ec857b045608c41f69276818736bc2d9834d13ca2f840958bcd150201dc5f488cd10261dcc7f9817a816b16cc5e68bff016a2f844b483c502561db43f78a8100ee05ec21184a50c1a15e47f940b58b66301c488857b016a3fcc46890b915ce0bbc8978a80816b16cc449899919d2114409883670cf5005e0618e3707b216dc3548fe51d72014400b8229016a034c081844509991096017819a87d734743b3842524e610a41f545678ace16aa154c093011e032c06b82f3055116ae38285aa90731b9c74a83570e451fb67f2806d07be13b23e4c6831b2d10a61dd84288ee31c0c2cc86ee8dbb184c41c88610dba4b5a37ac3d908510ec61d88905045e05ac9308fe507be163a181c30304ea1b7e1b28f7b081115ae1ea858e8abf1aa4756412d825a0c4209ec13d0abe1cbc2b593968abf1cbc2af41d58b7204dc0ea850a8abf04f42af87090e56259c5f5466f80aa1e322aac85d1d2504f609e8e9c88a72a444fa413d93c61cac09e433d83d62b9209ec72f027905f630c8e82827b114c3f686f5067a1c2c43a877110d61ee4436880b0f92279c574872d17f605f45f185550256388c2788beb17e2133c36f8705117645b42e987af0b3204f40d3c66f0a9905f6541833d0e120d1c5e7807714322fac0a2817b02fa04a40d384c511aa2e3a3f6cfeb08a61c241a3872f0fd92b8e0f486f890bb22e418747ed922a08bc3f68e93061e015c2c783d723a9114e3978ae31fd62bdc395833d0e120d1c541891515d2176c017801f10ba10b45e790d700ee19f4338870705fa114c5c782671b2d21763848347029a160442e4af79e8e387c7f54af387fa2bc62c2907695df16144774aed828a34c2571cfeb0e120d1c548c91d1c960f5c2ed4a5185563a8c1564a1f87ae163a50cc7830aea02046dd413d827a1d6c8bc832c93f3447c1658d0c93eb0dcc09b8f69123927c66d082a693c71cbc3958b2e922f04ac51548cba1da3b1245dc7090e562ff44f38e3322da245c711849704022fc2425c6e711dd20f666e83f318a502e60a792872452033c05c4739873e38dc42580c28df3279c0f78a1e82d7258421982470dd605aa37bc9e303d23adc5fa466d865e19b2096c6ed025912f630c883c83031ce40c040fd81fa12f2344ce030d11171e24085c68c9f03ec37b45258a4a01aa2ccc6e7117501ae725806a8943392c46543a383b60e8a034c5b900d10eae1d5864e865f1c14197435d811216621abc3571e990cae1ad835c83971be419540bf894202fa04cc08d013103e607c81ca83db07340f645c7839a171a004c2bd00111bde23f91d0876324141d84433920a10ca11bc6f7046d176e2ed88ea93c7278c0f78a1893df015c8ea49d9a4524cfc0a64461826e1182292ce4b0a49274e2c290bc8f6b41a482287b51f5d264e1e283c1168e0514632495f8e0e1bac4af858e88a31bb41848450931345b45fe4927a4363b4449348bb8dda22ec91d43e980ae0fa2412c7031049260e36386da92f71bbc1d684ff268125de1e28b46815f135c3c18ce9026218da02dc0af00b52096319882492e7365417e84c502620d9a4b8c62325cd259e2778bfc92bf0ff43394949a596137c31b49418156116a228cd2102590dfe26c85cf1b9a48ea096c2ff0f5604b42c7437d86fe0df4228493d828a324249dc37f1fb21722307c4db0f5517962f2860e926f16d49168117037d24d67a486ee925708ac3a148d585f24e3a035c13700d64d9411888d490bb21745f549278b9623e21a0c33d06810bd643d829d853a0bd21a0c34114c5217619e885c91a3053491484dd11a1249624a8497130924862e9860a9237482c3774917a3de48fc8b64907920e26a2485c9a9148e241e04e8aa28b5716ac2ee859491fb0d640ed9273062123e62d584df03263f2247bce790722078c2a648ef8dda0c0483b48eb861e0c5c099858e91cf0c9c18a48e1864e163c18848df842205e246dc0550065235e187831106e239c21bac0e104fe0dd23a1c2ff0e850dd61ba8d0c913316a4371889891ab08ac1f648cb8b7204dc7f280690a16137421b41af85f206ba461c5a524d123063568ebc9177173c1ac8724860b1c0c1bb90f10e7243ac39181dd060922e61eb82ff0f55063e3fe818f0b9e165245bc4e3086d22a608a91ac8c8316c42c144f98c8213e244cc6e90b9e37144534889a4da263a443c10107ed2206952813a90f7014402a81c290f3174c304485f87da1422428d1411491) (ReplayFast.packedGroup 6 0x19ec1c88767224205ea1c5c6fd1eae39b4863849f0ef60e2c2f446178dd6188c31284a98f560c420bdc4a9028a3c2478d83f302f512a65928b8315ba0fcc133902883a74a049578f5682f72ee458940c38186153c87b84f2818721d4061858103a630ec4fe8c2d0256234c409877309522a541e68b45028a39cc0bd86c3061a3bdc129825d1e0a091478944a98b0230ec4ec8f0b16890f360a791a7251e038406780e3072601fc3054203828a2dfa0e9c1d310ea030c2c0867d0c9a1da438187af06aa160433f862d019a110410183cd05a6285c55f842918ed0b4e0a282d2879b275c532842916a90d568d3928f0e490b4e79f8263103a011c70b8141229a38747978f370fb63d02131caa708562b12101c581192a2ac45b18c6d193201dc0a2842b1e7e479c6ef41d390ea030c5178cc1194e04ac46988130ee62e24569814500ee05ea03ac64d1a623c247658f1f1e4601d403b84a90826074c1698f1b0cd63bf20bcc2dd06a9030e0bc834513b223d4061801512561294066867504920e441b488fd0406098c16bca8b172e2cdc0e58c3484c7098c59f8ad513922c6c4698ea50931098e0a28efd04c627dc11c89a284c7234c09588131cd61dcc9bf88de84072cd45448c2703962e52061c34511ea42dc0bc89d904c605fc16b80c30cea08a41018a11134a27fc3098077095a1fca101c33b156e10a463840c38cf60e4449584a5019a0da412480c314ae272c2148b488187080c03b80c31b0a08e4509420394d60be410140c380ee030c6c2823918e5080e55c820314790b5e1a290b702fe23d426883cd0cea08a416b8145260629744e7842916990f3633d839112561294066836905060f3430b899d135e01dc6cb82671389185e469880f108e08dc5a7842914bd0f360a28f091a6201dc1e6899f14de234c11b884310110f364b782670f76266c40588d2867704ac0f24263868a23d485b8263140e2d5c5d5839111fa2aa40bf938700ee36146a58239030a323c64482290ed20cb62d4813484c705e41a288f513b205fc196833b028a3234252867504c50cee6988077155629a449584a5050625f451d432d868a42dc0bf89d90c5a19ec11483e105ae05144c988bf14a90b5e1f08f191a6201dc2f6426396ba2c7456b8237079a1262101c6170d660cea0f2c3c5102225e20bcc34513b205e400a8b43187219d4495814507222a4c62d93151eb505fe040914f062d05e61a288f5110e05e450a8b6717620e441b4837b11fa20ec1018ca882f30d1447a84d102f227544ed81450df60e4417c8369065a1eec40586dd256628940668a0282f30d1447a88d30256203c40488130f461ee43b981790c060e5c0f2836911fa0b5c908817f00ee098c6a58219035247540278cf882ff29c44b78a6282f305e40bf814500ee298a443c34513b223d45058b6119262eb40a2839106f623f47658185192e080e2d485cf0302080c928813490eb221c1a288750fba30ec4fe8c2d189e2d140f588d302563d6243ac34511761f7475888cd068a1cc45108acb10ea234c095807710261dcc0bd48cd8e6232d245dc7dd15a6318c66d8a2f1982329c03b81eb02563d8c4694887872215f43ee886f216e0dec0a78fa11e42221c3988874910f32d40f58a1690eb05145bc486fa16e33044ec8f0b17112186492885d9c8a0e5a429ce7f081636ca0e5c6170d66072a41ec71f2711079630181e5072d1fbe20c8f9a8f7f089c18747a1861e0c4402a90ba8f070b2436545ab8a9e42da0f2c4c5062e23f48a5886e816b1cc462f40af816a16ac0f2899518c215a42ae856f194a32fc66c87830f420c24057867c8f4326543c185e10cfe1db6323885c8da7113460c45ab816a084451685ab170e2b446308ce7132a19fc3698ca50e6233642d893390c8a190c4b087ed0bc205340408e1b197d1b4e03b80c3190a1aa4398909119b116ae6308ad100ee2e1c5168ce7132a19fc33e86190da616ac2ba85b1197e051499c86450d52190c4b087ed190a053409c8081251633ac355809d162d1b4e6308ca50b0a030c0668c84818712b406145ab8e62336218dc6450c8618e418790cd062e0bfc14181392516205210ec7670cfd084610e8211068a4b1c4ec8b851e1632f2108c31b068a445c65e8a2b0422335c0f589d9170a05149cf431b8e1a28ac1088cd7068a15f4651915f07222eec1bd88fd1c12332c26f85dd2342169c95a8ed1093a0c6c95b421d868a087485b44238c8e4ddc8a784c31bc1087610e82110b5508761a28423222e2764108876d043a1cc45ba8ac71962051403b87a11a621b4c9088f0c8f4301dc1cb921102aa36e428190b909850876108834522be445c1c883690e62333c5ba8b0d17662b1c65882f900ee0b7410e88ff04c61e8c3df476d84220d14211911713b219d41c893870e622dd46698ac700ba32c23b3ce930a0a0ec2266c4fb0ddd108e108857d0846084426685ab8e62312a266c211068a133433d87610b561cc44c086848b571cc46678b0d158e25a416e821d00ee1e8413144cd84220d14495867504921cc450e8b7519a62b1c095807704723a840408d84894b3a4c117845193de0c5a211c731193908461a290b7068a224c2bd8211170a328c65e8c5f122e13440a284f110261dcc0bd8077159d107e7928f1f0da23c32108c345112615ec4ec8423088a))) (q (q (ReplayFast.packedGroup 6 0x168633384b5a40e432c38c41d18cfe08bc8cc84ed01ca0334722411381860ccc0bf80c3066607442d0867b02260e441bc84a50f451016130825f04b23f0a089d1050c5a030c199830f05fe09243d983171ad20d5c252857d23aa033400f8057009e3a3438a87bb080a182495c84b50cca026c18c825115422a1c5528113153112d619984b5089a46140af8367150d1eee27683968ee309446c0828d19e519966ba8d7f19e235ac6bc8d730ca61f6a30bcd771afe1a0c6b645fb9aea35e42058d728b43074406187c3041e180a114c5fb1b19083e19990cd061e0bfc74a86630cca0c5c8ea804f00ae007c4ec87b30afa19d432686eb0dda0d6438f80150ed21dc411485a1072e25ac30b83190f760c942a0820f0bda09442fd46178666185a3e1c0c306660c5c8ea801f0f6615f418786eb0dce1bb430187bfa6fa1da428d47bb9a5235146ba8d7719e235b404c8d7c896b097c12c8fd11f821a0c7e541d181860ccc1cb860301861eec0e883330cea12d41b888d726321d561858154896b196c37f822d0eaa0c2c25a475591020c420e8c6030cea0ccc163911f0e9a074400a474d85e2235c06986eb05fe1d3428d41d18666074418884b59ad205520e8c293045a0a7c14386ff0cea447c8a58333061604ec3d0802f022e0f9c0e8865d2549074619986ff0e2615f438b84b5212216a422181d10c2f1b742f691848bf7361c2058d8883a34dc436381d10c2e026c0c18319081600fc2fd87551bb51ef606c8983130a127c9c447bb81860ccc33d822f0c8a25143018773858e0bc485b86fd01a61c5c2be86cb0bfa1c8236ec25905f70bec20c8413202d0bee17d901c8d8f33ec680840b19f91ace6cf8deb0d06377a312cda7081636a204dc09b1b1509ae135815b063a355230bcd9b1ba61a0c6e545f582be0d9c79445419f4a3ca2107cdd51bba353c1078d3a86cf10642078f34869f015c02c83168307379c6ee86831b3901b6061805d030601b41a783670a9e16c4288830d027249dc26e84db0dd21b9436c84c9084619f433f92e10abe4a2c1f991bd09da4ccc0ce85ab0a8221642f493a08b57153c20d8415245609747f643f3a4ee1ba437285b108460fcc18f45418aba2c22264c55d157d0d9e2d882d39ece19fa036c0c300ba060c1a7806d07d502ee6ca84c880db16c433e867f0c9a18643168367099a25840b5855f00da053499980bb061213b42d586e509b2136c27d8f790a820b4c72685e9237a4e822f4d0f101910b4e58482d315bd16ae38186ee89db042490944cd8b62450a1f5c0c300ba060c2d8842307d51266357907308dd108e040914f1c2e01b21f5c34f0cfa19fc30c818306ce0fac33383f38b621c5c322806d061224c41f7c7c30e310fae18f86190b621c5c322806d06121c0c498409d945e33045698b191712321c03b809d028a33aa1c5cad3163201dc42c43678b623d9a1a7c183069e16c438b867d0cfe03343228639061e0e5c1c886ed0dce25ac68c9388869f060c2d8817f0e2e19f433f80cd1ed6190c322834b061e433418b90c70cc60bfc4ec82830272092c05e83c318ee2bfc5aa814510290d2e637885324ba36e2096c50507a604b20c1c18305af15bc2ae8cb485232614391837b06ee0b5a131c4ed24be1322125d06520c21a0c81541838b06060c11b867d04960a44363867f0cca198c18d84c318fe0c7c8118de30c86191c87190571fea4214129826286371aa475e42918e06160c11b89850e460de41bd837709920b5c148867e85af431c24f88c30bd10a4630c87031cea20f44a784db069613b439c84ff09860c7a125ccdb145e2b4c0f580771acd08de040914f1c2e07f618a86ed0a19060e2c1886f22be0e5c33e886120c631fc25885b7176e42e499287bd162101761a285ab00b901c607281fc80bb0d141488071216e0d1447a80150c0627643b3867506d20de4125805d03fa1b2c0c182d683fb034c44b41838c060d1400a867513b20de4125805d02fe1d9c0aa882f0a061acc38b8b3f15ea051418d405d98b62d0c61c805d152501c61a280710f661c4c3728423216505ee8aa937b048905e62628617099901d63b3867a80e30d1447a817b00e219d4301837b11fa4e1c03a818302f208dc398896482f31dcc3988cad156a05e45834075868a01c433a886102fe05ec4ec88f506f623f49c381830e3e07f403a8e9506ae1efa03ac34510c201d40a288e9046f1b1c2fa41fda24201d40a281fd0e622c7a0fec73114b62dc40bc8ad883073d5c1c58cf70c2d01c61a2817f02f6276447a81d30cf60e443b3837911fa4e1c89080710c4a1acc3d186dc80e3448403886b3046e0fcc1a788451b6a05144268077146212645264071830601c44e889bd028a25f20c1cb2106ce29ba038c3eb1e363b2c7848d311dfa0fbc0c1807100ee07f23d1c6cb01a6227a3bdc3b90b1d1b7681786dd0ee71cc45d746dd84ce1cc458346258e6232ba1a7cf1b1d963c941f986cb0e3e49447b784971e460d3c78f85890962330a1f5c1450e622dca0bdc34502fe05ec6598a15157a07ac03b8d5a82f70d140bf88f502f619d4312814513aa23ec5be8a63164a0e4430b807706f623f49c3838b1a961ac438f818507d62db2312c34510c2276447a8d311e3e01dc20988c91e360e4430b86630cd60dec47e838a82f70d144ec88f503a6) (ReplayFast.packedGroup 6 0xf5c25442458232012403a90b1112e04e433f822b0c320c2c09891550b421c0c33986ef23c2032c1f6421d82c6095436e8da9208e102c6d34119809201d42c18675043a1bfc08c86af07d5087602c8505243104662db8335027213ec8d840758092143c08c80750f6619f208cc0490a1e04642d88f6b043a0a5a08cc0490a1e046435582970b06091440642978f6619fa122c50f061e0bfc12282eb0dd6160c14b8095218e260c75f42978b060a5c301405d8e1201241c1805d015d0a5e024850f02321aac00a82eb0a1e0c3c37580490232433437386ed0f7a0c5c2d285830e12141414b81390d5a4e6417f8245098627640bb8357072a185c200802b05d2078c192844d153a2a642e08a9a8c2f1bac37683b90b1e1134459439584a201dc8a3435786ae21141ca86630c2e057c3e443958bea17ea1abc0771a52056c6a94119861e0bfc866933102320a9c1ab839482330c5c09c82eb2732046485c44c98ae61322287c50f045e19ea10ec57b043912a62c784a88a1f1fec1cb4335866a143a2b8d0b10cfd11de02484c3101a16dc23b858310bd0b5e2b882d6912f0cd428647fb80920a7c117867f0dfe1c4c1f5ce990e2e140c0aa417787060fac057416182ee403c0b08efc82ef05dc0af8f048fb7194c6f5462789863c1c3fd862700151816062860523910b9e1738d8d08364062173c41d082e361a024c2e70092453c0bf8e17068a031433f47bf9c9e41143ed9048888b1b040d842e78f7e1114279858107b601243df867f088a0314173867d0e0621ba446cebf271209141c747bf888a01241a28451018a19ec18b91d5003e1ecc2be830f0dd61bb438686030d821efa409d00908264032330cdcf1bc6375c3ed8d02888b11141a28661102613cc2c080249043431c3318d089027469c4104445902618f41188661098a2234222867c911b23d433048138cc2012433f867b068a188437f84c500aa22023a6c97716990ed61da92788cc31984406858109e60e5c18688130725198602492a90e9a160433f867d09e60b9c11782310c8a39dc99182f10cc2033c440814f07491d361a290b70c060b1c1a289d900921c3444b81d10e9a08c431e888c8e9b19ec360874c912f1c341a2822f045a19ec310888d91020552443c245226e0e4a43ac87523ca35ec12b8fde90eb400c7be8fce90df015c44048619af63fd42098ff08677290c523899b067628ea429d3792099203e4078d8e90a33f8c2098fe68e5b2a3c3968a94909b015486486ef0d0e187411948479272247c48088cf111a240c496480fa036106481147ef8fde3e7a3e1c64706310afe15c82bf1b451e8e7e28e49051a3fea1e6c3cd1b1a10446c443cd882a107480e42fb8472305a130d31704c2095412c8dac84c3363c13090028453203c6c742119b1e407c2099022832f40e481b840f1b49050e7ff840f200101260a180470092065c0bf8081229e385c0418345062a497c3a18ead01a2033c08285810cfe0a14355922120e9058e17d8228828701240cb838302860ccc057811110da1cac4058a2b197a234c65141438286058c3d9867f0cfa18640248451061e0c5c25287c30dda1b9c8ea801f041e0c7c20080e501a61ef4451416382c6050c02481970706084433f867d046218f41e687a306660c1c057870302221bbc436872b099e202c651891709e1058e024838302c60ccc057872b0e5a335a0b1c211028627640b1867d0cfe18f411884458e062202108c14321ed083e4cb8c5e828701242a785810afa0d1410889d9109a1144187831723aa013c428820f088a1eec0a1859924ca211a107c20f0b0121462c08345094a19ec107c603109a16041a2831723aa007c18786e70dd61bb42a78049042215f410787be909b21342c088510c8a19d43018581068a1dcc1cb48518b020d1442688d7061616041a289d902a921362c08345094a19ec11689d9072e05541758581068a15f409d80270ed21b6a235c46b108f0ce4422c44d154511ae2268b508633439c1f341d1a2aa447c1c7404983a2011c024870909e61604040914f21ae020c92f8743003603440678105050a066c3d882a51c9a4d52182c02f003e04ea0e8c0491fd61c2433e81d1108a1c0c18c82fd060a43ac86c925f0d56043438b431980920c6438484f3108a19f43b48feb0b0203343d784410e060f340e88619125611ac141884711e20e92423c67d0b0213cc75687150e06181c3b483cd0c1a13b4263839301a21c7c89a8e6d0d661c641848e6e88d7091c355846b0e2d21160248feb0e1219f418c81d106661864279811110da202c38187090b0213cc75883db108704a4184893488d74cc4029846b04424e648ff80d113e1207673786b283a3074402487090b0213cc18c83cd004907460e8839300921c2418c830d0b0213cc409d1a7074920463338718901f406c207901e83a301247f582310c8a191c18c830701761c2433e86191256452c122871703a21c0c36785bd08de431c8db86728633012438483188fe727640ba47c99df23bb43418ef4835f1f246db41138e56214455e8ac3135629c40d78aa48187124c722404b88020c7a024c0c30666044c0258317009242b408283968097030c199804b0227044c0618333063327642c0817481370c6404d861704a22a9a3e1c31723aa129402b855f0f751e8e381888102c5)) (q (ReplayFast.packedGroup 6 0x21fc0ff867d2452088c381820e844730ec5a2805d12d9083e19986f30e1621b44058843118d02e60118e7d023221fc0ff867f0e2a3ab41178231061a02e41d241778cfe19f430c80231cfa046443f81ff063e19ac333882102ee3dac38b85510c8a0f6c09781330612083638c84b501ca0a0410b41778cfa0c7c33386630e2a3ab41838719093e261208cc67f004604642da8863092a19f40668f6b09da131c0818937037e1ebc3818f5f0ff9046601184c30b760c8202ecc63183a12bc62740498b7216ec1f04023809201741a28023046e1904211406d85fa417c1ba84088047008c0bb8031003a01741a280490cfe08ac32182630a0e1c5a011c06d009201740bb802d029a0bfc018801d068a19fc33e822b25c21ce430f80c52516192c38a820f04461b6428486e502321e4413091bd266613b484682d3041a0d940118b4518762bec0a280968047008c3958b4318362be44fd85491871098602e83450522098208cc17700ba0d1433f861f0456192c38a80490446142437280310e72031436c806d0cfa4b8400e928b05fe04648de933309da4234169820d0ffd0b4e10b85e90ce504660bb8031009201741a2867f04561ce406282230db2110c036861f0c961c54284867d25c2083c00e928b0c5a00b40a682d30f9a0bdc1c683351a1a04641a0c81f10350cd699282c311c60bc40678f7885ef193443a820d0cd61ddc76086b304ba1efc82642d380ba0d14148c67f0c3e08ac3eb864a84d7085c3708672844701741a2867d02ee19fc1158049003a088a036c05d02ee0d14036822b0cfd01b6024805d02ee00c400e826300da141c089c34505a501b60bb82ff0062007402e8345009219fc33e8ead25c21ce40628715017a01b413586d90a12110c148820d0cd61ddc18f933309da42341b281130ae601dc6e78d9f0d66377c6818afd1af5044e2648e4d148e044c518429180ba0d147568715009209ac28486e502ee00c433f8739018a1b6433e92e10c720bfc10b82f7237a430c1f9829085ef1b9418f8673266642342f4426b80ba0d140248177003a19f4111c03104c60bfc27d907a82ef0174024817701760d1433f83df0c8e0f5c3d5826282ef01240bb896100ba02ec1a2867f0cfa3ab438a87ed02720c2441240af9f2a3e043d28f9080db0174199838300da02ba0bbc05d061a02ec1a280490cfe08c426683ed0b06143202ec17f00b9026e20e84131cb9017604d805d062e01240bb867f273a1db4062417780920c5c09c830f05fe1bac37386ed219a1ecc1b385050a06031494f87170cf60d0c2548177218e198c35093450c0505de37586ed07721a3475f409b8092276402e809b0cfe1a8c99c858302e9048e16587771ced026e85b805d0092143c04d867b0d460faa08ccb3318262e4c4f58c0f076e304204dc1d10c4219d441a80710d82146a03ac4af167501761118317009201d41a1830f013622e402e85b10e2e04e417f84a907a61aba04ec26b02be05c47708ed50d063ba204dc39700ea088c187839106f20bc4080805d009216c486686ed24ee0e3c08c86090bae1c7c2cc857b05fe0a0c4ec867f0e72110404d88410da60cd449f8947089a094c5998aed181d026e02e80490b6201d4111830f0dda49dc08c86090bae16642bd867f0e7211041c8837905e204041b4854f05ee276404d809d0682044443587b9089a2d4c47f8c748137017402485b100ea088c866830f0dda49dc1c781190c12175c2cc857b0cfe1ce4220839106f20bc4080871f02460bfc14189d902ee11ac3958357013505de3958176871f088c18786ed0dce0d9e0bd937d071d0d8e4098d8486af057c35e8a0517522bfc63c8267030a3b2216bc363066a2a5214bc31d048b3ca41b382d6844701d4024822300b20d0c14b8075009201741118059216616c428283110686163c096871707ae1aba111c04900ba091411143439b2a226a111d2770dca1c4c2d88222866b0d8c19c8b44848b012402e85b122861cea111d1430cfd04661c882c7233101760248119061e0bfc18b813900ea433444d84a900ba22e428383d3107d017608c830f0dda012402e87b30a121c54756416788420cd42a0405d82320c3c37686eb00920bfc18b813900ea433444d84a90b06140c38b824500ba1c241cc828313b213ac1c1807102ce1abc05e862d0cea101c12482230ada0d0c04b815f10b10d0e0388391058e1b2c40b81b5836a1dc433241b584be09640da422382c617d42fd86c704a207d439482230f1e1e4c3e287e106860c747948d3b089e0f420b3c119061e1bb4375804905fe0c5c09c8075219a226c25485830a061c5c122873902ce431c24c880c82cf046402485830e72433418782ff062e04e403a889b09521bb437585030e2e091402e89d90c0600541bd85f50842059c19ac15b05af145469b42458986217422c84930771046612281190cf9091685b8049048a0b5c28091b485af091408c804900ea160c038840710ba0b5a174cd9512950b5e118822b00e2191431e9057101a452c96a84a907da0ee48278440848b19ec08cc119048a191c2b8426185ae1e02122c11900ea09142b8822b0092225c09c830b026242c4322847705d2168418f878104c222c441242e98c321b643358669063e1bbc1f68d951c6e211a122c119216201d402492d5048a016433f82978456) (ReplayFast.packedGroup 6 0x343c1d240b981721bac183864a81730c5496d80b8817f01ac2c2812f02660c3418484330c22031433e8ead0aa24c9405f83350e2a49f410b81bf0cd6343c092854485ef1834303810903031254263411180da0a3408881810c862f720c0c111051a191c088828d00da02ec1a280450a4a43742c2818124be0c5437388ef0ebe014c05941818a4a345486e813306121844366867c82230a340368045022206042da839317ba06f47b587490d46088c18383210c7e21fc4ba85270a5e1bba111d25f062a1b9c493929083030a3405d8345008a060418382f683030a34036806b068a158c2c28111062a0c040c0411180da0a3403580bb068a01140978133061a0c243088433018a192c33e8715066a18dc2678111044621fc2938974844701b41c98309025e011409983450cfa25245b7835e8223154426185630b0a19f4094833307060e4c8909165042e19ac18f87892352088c2f1805d09e21d04088435f825e04cc3e54321861a4d8c91642e3a52206ea162c50511e106861628d4c80db02ec1a2804500da0c1c19040bf8e0e1bbc32e907680db0d14022806d071a0a3405f80bb052206848f78584834301b405f83150dce0e341a2804511de19f43319222817f0a3405d8345008a0c241db8743017e03342c282e2817f01141a2806d051a0c241db88f1017e161433e8ead0e0e4b8430c871509da1bbc2938608817f0a340228345017601b418483b711e203143a18887071a19f4756870725c2186419a838b0e2a13b489c92a5009e137c306835f0342158c1dc92230592478405f80cf063e44a41d5872c877335446e38de31a06367c6bd8d671e8a06a40fb43b782fa19f21d5d1a904a63fe21cac65d0a650e3e383813b0236220408a865d0a990e2e38390d30fa90de676292e7116d0bee17d8b3286eb1884057435784560cd630c80ae80db01b418380bb068a0114190c28d05ef08c405cc22b0c7a02e2089cd271a0e06b467540b98cfa02be6f486710065026620c8413208101b605c828d019a01b402280b9051a0d1433e83150dda0c0430c83932236025c331916c812f1c1c41e854c80db0a341a280b9022619f430c80450e0e15d43a180bb066604a418488f1018a4b8437788810a66133c26f84e10a4e14ac027844300da1f44141864d0aea153c1c18393110e0da42e680e90132025c17b8afa812f216404b8159070e2a2453389a3151a056488340998a9e026405782f707162bfc582842913850bde088886d101613c458140af947e28ec4cd8a31107628ca04cc859012e01dc0ac80af081e3ec47d58f4f1f1e026471d40af9c7a02bc7c88267120d044e1a280450cfa1c1c089831511de198c05c916d0089044e05c8045051a044c1a2867d0c3223c43258715259d044e02285b10226178217ac11b24f102e605d8345008a02e414687390b0a1d0c171c55f07aa0f742c78033062a045425e8de90cf90b4e0719128825b00bc1f340b9868a02e405d812d0b0a0a34148c2710fd90a361a2867e84c7098c25584b11549098e56484ad153908de373895f07fa1c7c2ef412d868a02e418a8301025a158c0c0c39322360e92096c0b9062a1bb405d83450a1609c433f40b9868a04b42c2813912c2011426b8309017602e2096c39322ca0d14022812d0ac61d0c478888710ea08dc02780bd030217b425e8246846f0d142b1887511e21d0c8b283090176011411b84bd018a091c33e84c30e0e1b34377801f09be110c03690e51c9a28e451d8cd5146d08de43a85ed03033cbc6e781591f5d04b609c8961008a135c18480bb068a02e631b867c808b0114011914f0102435c041804724be006c08280b39cc60e4a022c023017208dc1a280450b7603ac2be839101661314188812d037902ce0118237068a02e402280eb0afa0e441cb85bb232e02cc0c0822f0d5219d43b94181804602e411b8045068a03ac2be80b307220e5c163915d030109860f186d48303008c05c8237008a0d14075857d026602cc1cb85bb232e0e44163830b025e1f3c0df81db09ea424c304870d239621349c0846e81670d141c88397058e1f3c2dd919711d643341878031263a02cc09690e905e104b60ed8181252103ae725812d123901160118237068a03ac2da826304c2450c1a2826302660112131c3970b6a0c5c17a922c84c3008c099812f046e02e40758345072e16d43e7804506160a7438b829f0d5e18a42bd870d072e16d40df87170dde0a7c3dd88350c12166c2744045868a0e441cb87cf219a0c3c5ee927d131e076c94888550b9e0112075c023046e02e42be85b9068a04dc38b891d069e03ac40642378172008c11b85830f9e16d41cb8581026e24740e1834f17ba04b493e4237804602e42c081370b0616e405d867f00d61fb43248bdc817302e41a287f2831b3d0494d8d3c823301241f08dff236604dc034818d0a1502e605c80230232156c11b85bb0cfe191c1ea889d11d508de08c8023017219fc25090dd029a05d208cc0230cfe194408c42259b5a413420990488447378c1719034841f00f414790af0eae08920bbce1d0ef2390208cc0b90cfe190c01184a109e619f486e8023029a02ec38b83a50b5e04cc18483ab09cd03066dd90631fd240b472c900f051a030205cc7f3004619fc328867f0cfa18640118e7d023221fc0ff817701721c5c32283db0046)))) (q (q (q (ReplayFast.packedGroup 6 0x12ac19c8b5283432b0c5578561154905f66718acf170a2c5419c82390f45027604e836302fa092c13181d1035e20ba0beccd3158e08e45ba409d82fa02745b48b4b0b1a2d620becac706722dd2098c343003201b401585db008a10b4548867d022300bc3838af2816318141858378805700ac406867e805700ac058801900da01140888311026608cc18c82e7041619fc96392f30a66059c00a411180560c2c17f823300a20c0417e8110824b326c1df8c7a8223006433f80c19cc6180a058c01900da27d2015c06d00320c3c37386ed062e04cc097834311d60dcc022802b034219ec4af83fd046d025e66883c5193d02561e083c518cd01f65ac8b7103ca2dd2038c60322ca17942a6402b8dce1bb457883fd0ced006600c806d008a224c015812500da0e5c038806d06220c0403e82c705e2033c0a4815480fb01b41c84071805601541858343003201b4022807106ae224c33e402b805601b418b807d1ed61294283816a80fb0064036804500e3224c33f402b80da0e5c036830f0dd61b9c37683170032011401582c705e2033c277916d0ba644a4440854d003e17fa015c01923de011200cc06d008a030488b802b094a00641a787c308a1006603680c10056011488b801905d210b403886a90e023a34118863d0dde2204180860306f605240368154805719ec00cc06d008a0304380911700e219d404b86ad13220064188830f0cb21b0c116807d015e02541c78623218a0b5c406401980e20304022806d012e1ab417e82ff00560064116834f01624cc415582ad05860bac313846f08721b6a06cc1dd143500ae02287010dda0d9c04b86ad0cea445c06c802b07ce01f206cc2ff05fa257c3608e9522c2260a04bc675222e4b1c46b86ed0dd60c04301837b02920b4c04b40c38cc63d5a03ec08f00fa08ea04ac95b06e901f604a80cb01b201f423740c18cfa01c40608111044601b402283fd01860c5c188830103c10446049808f1b2a226c9b4817c8187011411180710642015418583570cfd030611180c100e201b4061833502620c5c188914b0602044423783af03c310dc33f413180e2030411180c3066a078493781312296015417d846e866b006404780951b2a226c2378905230d0bee1d39187080608bc8be413180da011418786ed0dce04c20f0c223018201c403680450e0e0ffc72283212296015418582fb044e08bc1ba91cb03c10bee185870705f6235a190c06d061e04442af867e85f70c2c216884d0dde04542c284bc85cf45f472242d7a2960abc237422385ae088c33e42d79b2a226c482867e84470114060806d05ae0c4418780550d86088a16bc0450e0e2bba111c707023616143ea417d9b2a088c44d40c180e219f402280c102fa19fa111c6ad047505f67a9830b02f9030639c867e80e301b402280c10e024b1c88b80710a5214b411182d70cf649bc31e86450dde1c5c2de85a706b2180a16bc045258e0b4e29687010cc61c82111c04500da4b1c2968701222e0c5c8ea801f0bfe1c820eec22304be09647e641d18dae094c4138ef0836b0ce403acb4300ea2cca038c0c100da01c440681d1008a1c0488b81b5094a0bac14f822d0cf61c5c2de84df15b647dc3d0898312bd06d60228701222e4b540da867b046210b431e86450c8e1bbc38b83010b1e16f499485931d2215320dac1d10e02445c33a837111ae1bb4375867311ee05240ee407180da030402282d3101a01b4022911708a219ec7498071062e031418786ed219a1d0c1418887098608dc88b91d5003e1c0433d80c5087e18b402788f72252059c2b688410da606d4125894707860bea0b3c34b0bea059a169c30f0dd61bb488b87430e0222344068317222e475400c830f0dda08dc1758982846f1c0447b912903bb180c38f854c826316148ea801f2626100c1698546818319f4098806d008a1c1c060831706221bb418082ff046d03060ee80450cfe18640608055061608ac11792d5015d0306022870703ba01b418786ed034219fc09880c0844735e41288d8c82f700f46fa40c185fe433431684c30b0a158c47891d5094a23bc062801f009e45f499085ff087e05ec16b80c082f702fc6f0817b04a209646bd417b84c6421c72f9035210a1a0c48541318cfa01b40ee817b02620c4418b80450cfe0ec41188222826301b40ee8045027225cc098830b02fa19fa098c06d0cfe0c3c17f804502620ff44a887aa82630c3c0988139008a1c1c0bd84d720ee1d9c111d2d504460e4210ec21d069508de03680450b0a41dc33f83fd094a08c41a180328447163c180911b046d07760368396824b08bc33f4111869e1d7a05fc2e7101d026e04d8e5e817302e405f841b083a410a05fcdab082e369a05cc8531b5901b605c806d0ca20a3205cc06d01760114088838d051a02e490e90dd1a2a02fc2da8bdd1ed60bdc35184ed227225d468685270a5e17542e58125262102fe036828d017248741a28585008a0d1405d806d051a02e405f846121ba191c92f83150dce23bc3af8053265e38a4730911903ba379205fc12f026e04cc18493410ce219f205cc045068a02ec0368111051a02fc27680b910fe25d42da8bdd0a4e14bc2ea86a3024a48b40de927d10f6088a092c12f02660c2430886ee817f08bc97040b9808a0d1405d806d02220a3405f806b0ac6161405c8715037a) (ReplayFast.packedGroup 6 0x19fc0c2867d002e04d409e8ea7030a005c33e8135027a2b4c382916d09de0bac053819f05de032413341358c321c1436081e51a1204d433941858cfe1cac33e80170e6606140f38be517fa47bc17582e906d2153c173418597fa1cac3998a85030a19f400b870509de0bac053819f04760bbc57582dd0499079e30c839f1ea60c2c74141858cfa005c0a9c6c1131104d61fe86c12221008e39a8ac8802f00645fe80170cfa424c1c680230247006409a40238cfa005c1c6909302a60dec01181850032048c0f341858cfa1c0c0cf8017071a1da4849844102a6029c1bd8cdf144e3324641818508560d541018ece814f1c0c355822f1ed64b8468a82690556030405382208047008c17d41238e66048c5984153802e0d9c33f412385f2054c4f48bed18122fcc37d8613030a135487a402b8d8200ac0918e7486bf0d7c50384d514110e3684987030c421a9c36085231c0220dc975849b0d1d0dee00b867d06f61c0c31086a70d821a6c16580f6802f006400b437f84fa4a9c3a14017802e2ff2015c8210cfd005e00b802b0cf9099e58c8bbd145e339c6058ccd04ce061416d8f6c849b27a45c88c09071e2fca015c1b1027a00aa0d8c7030c421b040f2867f104219ca00bc01917fa006433f838d036219f4381823b06fe067c1c882ef068e4aec00b82fb0e66086e5758c0905ba099c8124017849a086c094801687230bbc5258ad114e626b47618ac5071f099c0c28f6c871b0dec0d8c1b10cf90dee00c813c83631c0c360867f0d46342486381b086e30d1c2524249849224cc9bd4367920a0ec41178023068e15521afc4d309a2283200bc6f5002d0d66569873315090d5e00c83468687191441b4335830a3b1a0d3c70322da174c0d3433197fa0bae8f787f103b645ba16bd1ef04c22f7205ad2c30e6602d458c897d19cd079e5c48cc119ce329c17582f909a21bec30991ae80571c0c01581918b021eba015c3550476067c01581e703220bea0f3ccc705ad064639989e916622fb45f98c09030a237209ac7690e0604d200ecc0303221ccc5de8b89198239946738ca7003a0be437d8bee83232cc45ed8bed17222fcc604819117ca1bec0f342e793d22cc41738b90826b173c2d481351b92172204cd04701321892190c4df1d890c6617e88e30812038c7ec8726862316ec2e788188417082c32542fb9be62e42175ca2f177a22845c4879f199900ae6058a2f1cca07a401542e98b664b3a173c83b17e50b5e56f8ae113862c145758b0b06d620ea169c4270d950b0e8b281150f31007600e8c86857f1a7c34c86c5254d0a7627188ca852f1d6c2ca42919c563a04001428d8b5e2d940ca8365224609d43674113874a384c68587eb0225080e1018cb8849b339c6438b8919822c645178ccd0a922ef2125c3fb0c1908568f68214847703248908722846f0e0419442239d4e302a10dca2f177a302c5c4877f1999085688d8724833f067c0ed939482a71ccc5ed40c79cd23a3c6ac81531dad00de01b80c684170eb441941d183de07420f2c6c10e06148c35f872283c7173c3488331117a45420f0c6a5212107460f489b883971b7c10a81bba0be10240dac0e104fe3dea0d7c7150a161bb418a41a1977a28bc5c48ca7107633320c0c17723520a3c3c4417d8e52391c01b8d0282bf3ebc7dd84191acd026e04d8d02808b05f40af804482fb419c6e0841520d105c61ef8a1e82df0604303415f883610346e1415b87ba15aa058cd5b01623e6a098cedf1db903661a5829702c503069cd82a680bb31fc02e40bb8b523ce205acb89028a3302059d06d1b8e104c83540b1881e3e72048c849012205c40ad8d3281233b6c0af8d5c80e31fbc6ad406d9a1e45941b040459b8e103c835402b994e28bc66691071779007e37386ed03c61e1200ec3c7194d00660228019003a453c04090d701060c5400d801f019e034c37686e7029245b42e991df0a9900760158019229e020492f90d7003a020c0688047020a0c5437686e7006209f4067801b0166488400f810701a6385c05d8345051a0a44062855f0ac6161421f8e4d0f6226d44d98cd5136d00c615282ad0d4e425a015c17f00330064022802b00da224c2da80311ed619fa018c39707220b1c2da82f1021221e2015c01900da01140158031152208bc12686ab1d2624142168317061e23ac6ec83a70dce01c45784031805600c46ca894b008a006433f8d9323ee023c0498091221a0f84261806d258e06ec4c7801505560c2c1ca816680630064022867f221a00ac6c983e100da1c0403a8031005e007c270867b0c660ff44469329093a1a1203ac8eb044e08b4470402b80560d0c00c806d0bb6187400f802f008a10b403a82fd0ce21bbc380867c80eb01b41cb8019005604c4328806d0686176c00f802f00ea0c5c14e80c0813b12c45a94075805604c41a1801900da176c01893210ca2011433a842d0e023bfc30e86ef003e00bc54880b122fa1e0c185812900624c84261804500da4b1c380839906860064301836922ca0dec36d816f0e4203a40809291088216fc2968d13013a15b406c80b5102e05f44a3893f049620540fa825304363b3403a82bf08e505f626181b503b903666258c4d17362cec6248a8f0672072a04ed17d08821e0c01893210986153c04e873102fa068406c80770bf2060a06cc97f01b2)) (q (ReplayFast.packedGroup 6 0x4a9439c8654800700641a382670f6e1bf41aa817517ba000c1d88e17017b006401e406b80d63f7201ec3a508ea384c3b581e91dc9000e3db80c702ea2f7437e864724be1ebc0cf862d007a000a059c6fd04b608da001ce17077606dc4ae8002807b191c92f87b7018e05d45ee86fd0f5e067c31d8e1704d2074c316817107be0f6445780bb18d602f411d819d0032497c177803d013602cc5938b8b178a3fdc4ee8bcb04720cd2059c73313f6316c5a18ba3059a310a04dc87500ee0f3477d8d1102ae4d6201ec01905de04f401e855d14f21ccc55e403d84220894430809b01660acc147803d047a28d41b58a3282eb385c0ba83b104e505d63238e1702ea01a413941758c8e18ec70b86fd04e60064177925f1c2e18b40b883df07b2208c37780bd07da067c10740c78c8e497c31d8e170f6e0eec37e862d003209d43d78bdd033e328413b800301b61d0c7028a508007006417783a5018e000c23a8e13121a25647a181fb03f227ec5148a1502ea282a13bc7b704ea2f7465086fd0c8e497c3d7819f1c2e18b400c83df076222bc1f682ef041f07cc001c3a5018e384c4868959041e000c0ab8cea84eb191c70b84c30e7209ce3ee83a484d30b448eb910484cf00648df42238446085a12fc1eb03d22f1a12dc0e30bb2085a128ce5319f2104c72b424fa5024abc390424da30a05642078f1a8447125c7ab4221a012122c808421b8cea005a10bc2d31ead06ae1488cf5081606ac7aa81ab1c623a12105c0d32105082653b83c514e907fe39a87311505079e0f381fe84070ccc7db41ff880a35bc6b541e784b6094412f8d8283cb47041f2850c82eb154c47240df9ace3efc7c68e4101be3ed2012c02502e907563ec919e8183030452841c583d6277a092c62d024902d638180b4836b084c41c416b845e05aa0d8c3c9002d069e78a801681f703ec3b741a1884a3cc2092c3c10029025604a812481e3236439040a381e2028a060c04f0181067638f849b0d31066635582ac8323138c382891a818303041fb80d105090616375861d0c3e239a0a9c07505e60a9a091c08f10ea048a05ac62106a202d209eca750e662a4a091ce4d1149046e5208735146902ee05d86ee816b188405a86ee8223024c04780cb01ae1eb2086d39d086e031205dc21707d902d6291849b1189012e025801480eb033c8e1402ba29a183200bc02b002e02d417e8d95021a399c9838347017608bc08880748177005c0868e67068e365401580bb016a04bc38282fd260e2134216867e821b043405a80171b2a00ac05d827505fa0c9c973861d022325c433c410d80561c1400b8357021902ee00b8357098902d60158705002e0bf405a84df0bba43ac05d836503320bf46ca83471a1e4334262854d240e1a1a05dc01700561c1405a85dd21d6137c08d80bb04ea0bf43778d95068e1314036854d240e1eac4e940b5802e0bf405a8e67022102d600b8123023602ec05a8bfc8247046c00b84c505fa498413b802b068e43641bb85e7033a423491192790539046e0158705002e0bf46ca811b1cce0d941a390cd098a015436f81170c621364426411b80561c1400b82fd021a0d1c86c8377244e0cac911410d85fa365486684c500aa081c08d878d0dde213430d884e817702ec01580171b2a006427782fd068e1e841b890cd098a089c116811b0c6204ec0d39255053902ee05d802b002e006427785d30e0a0bf42d487af09be1bbc08686190cad02ee00b801905fa02ec088c6df06a502ee00b802b05fa365400c84ef22da261c7628347085a043205ac2fd1dce09cc13b837721b2102449d831880570064015406b8ab236241278da88057005c17e8d95005601ac98381950b5e2d941b282090a2e1b3c2728c0511e61a5c54f828d0f3501ae5fe80171b2a044405a822d0056089c272806b05fa173c05d81c50cf10446035801705fa0434035801700562f64852885a821b0d1c46b40f78c4203da035cbfd016a0d0c015c67f17fa005c17e802b260e19145ee402b802e0bf4035802b0cfa1c0c33f86ab045e18641b392a5041503ae15092d6805719f400b82fd00d61b7c015866f016b2f6400b402b802e00ac5ec406b86a6005a015c0170e060bf430c822b0dde00ac82f81b5211900761b0810d0e49005e00c801d066201ac00e8991003202d400b806b003a04f40758311030902d6035888b003901ae00c8bfd00d6044400e8123016a19e2088c017003a1a9c7ae40b5802e00742d78f6b00d700645fe8019002e0074175834708a6064200ec019003901762928a91094201ac18384f8803b2ff400b8153027a19f400e870325760d1c5ee909303420d5411d8f73016900765fe805d002e06c40a9813d0342007202ec0170cfa06c40a9813d25760d1c0ea89190bb604442bf81ff044601742619062822310b408841d5802e054c09e867d0e064aec1a385b503420d547b582ef047602d61ac82fb016a086c60541b1868e2a4433f40eb868e03ac0ea41858afe07fc0c24153802e054c5fe81a1a3de0b5c8b741538362054a0c2d0812576088c1a382ef1c4e0b7481e415397fa005c5ee86a30cf104d695e8268802f006400b40a787d23e6418a40178cfe029c0c2867d002e079c09a8c0b1d4e228417582e90a9e068209ac0170cfa054c09e40a7830a19f400b80a7181604f409a867e814f) (ReplayFast.packedGroup 6 0x4412025c6ff010204dc32c831f059604bc00c8bdd009611a425f84c101260df4975404b809602d43574045836604dc37f86750cb204cc0978081003201143ee887500d616ec6c99099153e465c6a3862f041a0c7c33984690192393408d406b8986098c2f6836e808b04dc37f8659025e020400c8bdd0b6a01d402284bf098211a46c9806b01260df46864093831e263a035c5b5232e024c11d86071fb2069c3e040458dfe020409b86590b6a01d43e98bdd0bd6069400c87691f0a131c35780e9224a0a1c025927f008a01ac2f6820f0f6901ae43a806b08e901d61f7831e809716d415280a902dd00a600e813700320d1c00186ff061219d432c808105de06046c9871903f2477418f401d810248a41868019068e0074388802901ae44d4065808f0126044417981230382023c4588157119d007600c83470e2200641a38003010248a418683090dfe19d40258961027218cc37788230c1e13fc26d87a7002a007406d80750dbe0c0c165827b0d5e02e48de80bb10ea26840e540bb83762684098856f02e102e618f90c70802082c237407580321bfc4b081390c66208c05c8f0700e902e637f8961027218cc41187d100320204377860f09fe1e9c06d81f309b6193418f815f0172431c3358401017602fc07280d301c611ec1c081cf01ea230421d828081eb0acc07a83f706ba06ec43b40db9a861d1418f866b1c71007600c834700060c2418692290cea012c37f8961027218cc37788230c1e00543d384fd09fe020406d81090dbe0c0c13c827b0d5e00740d884f48213258409c86330dde136c27e860f0c0e18348de81090982176427a824304d5042637784db09fa18348de8607092a208c3e8860f03e613fc040864d0032092c263933301a203a41c08723111e01143bb86af050e04240be8875045205dc0e582bd047e1e5c3a9878b013e087c0d48f6080d70e1c1c285ab00d610346d34109837615740fd8a7906d629aa06dc0191ee60bda025c019068e000c33a808124520c3418486ff0e860c1432c80db00961f740fc815f237a072c4d08d4310ea0b2c89b8d0c809700641a3800306120c3491480db0cea1bfc32c83050e8602040fc81a703621da489a80e70802012c08484c103a6083e0dd82098ad2157455441d390ea072c2f681d283f706ec2ae8a5683f300641a38003036719d400a40db8cea1bfc32c83050e86020400c80db0fba00540af91bd1e0e072c4d08595055e42d40d9887482bf0c7c0af866b0802268443a818181ca45ea06dc6750dfe196418287430102006400a81f90b66465c85c871705de0a0c00e84690f5e4304377865f01b621d40c0833a803b0c7c00e90c708dd07e632c8305010200643d787692182012c93c9333098e128c97541d39e5e05646e74003800600641a380d51b2a035c1c0870f0cf64e7419441cb9f5e3ed42078d66838306ec2ae81c08137157404d81c1838228f20cfc6930c55055e1c381570301000e001867a833b0204023808303f2497c18a80cf0b5e0b8a096c01b025906161048a7e82e3296c0a28ab482271574089856f141d037e02b83090e1e19448ff40db838215a42ae8b008183015c387863b110100961f6850c803b06dc9bf400380320d1c37e81d306aa09a41338003004a0c241868081018a007409b8651025e04cc0c284330c961bbc177871501821f74261819e8183133c00c82ef026604dc04087af0c0e25542df85d710fe49b4263819d01a209fc06088751c9a28e4524820f148d030617781fa803b000c012830d018a0c2400c834704ce1bf41aa801d0182130c78386a90c961c5c23385ad25fe480415681cb00e90306062808104d2074c00c831f04221b0c3ee81710d56088c06081a701b6013c9cc819e81b70064062862d01b60bcc069878301bd088e3ee83050102088c056819f05e6463c1639104844711bc928847882e30bbc0b888751341084600c816b06360bbc9bf819c82e30bbc0b8401d8006009418680c5061200641a382670dfa0d543d780cd003a0fec108830521821bbc31c90a30445084606287af019a020413480190b6205ac93b860705ee133c2df819d03f621d40bb81811472242c524820f947e165c52241fb8aba06ec54c8ab9157a2acc2cb8aba83770e1c03b815d16f6220c9ae419d810215b40c0815702e30e1c09e415782e605745bd935d051e33aa00ec267003a16c4306401d80320d1c134826703a600940408003063e033418680c50dfa1ebc932830906aa0c1436190c10dde18e438b801d05de06ec11d937f1eea15b200ec6c3019a0c34062830901820074040831f0c5a0064305871f02ae037c027939910ea0d0454340df863e05c41d589a301be07a453a41719b1e375c3ed866082af00640b84025800600641a382670dfa0d540ab805d033a19145ee87dd229e00920cec6510dfa017400c80c705de09a40e981850c961c540ce87dd0986067c0fcc0470385067e43a831f1d65067618a830124be1bf43d787fd037905c623a87331856155c61c4157800600641a382670dfa0d540ab830702e101d62ca8075216905c60ab8231045618f437e86ef07da02f68a780bc82af1bf400c80c524be055c0b8827302eb020c06880cf046d05c6138851082af3cf405980d1010600f2063d261045e1bac123400380320d1c37e863b0c8e000c184805712f6))) (q (q (ReplayFast.packedGroup 6 0x5046c281051ffa3e1c15b82b120263fec5968695088e4354077803b0b5a3f147509367040e236a0a0cf87010b02140b28ea0814706a47b240859f0e01bc0678084800f049c8068481019e028c40288030e961f7c3fb8753000e3ff408081051c923e1c6c2844b00763a84042c1730dae403c29a91cc800f049c80682b5056e0ac480290131ff60214724800701da346c2c38589034a0e8c7b2408581fe36148098113024e403404290070072112403c839d04820f3c12e80ea8147044c093900d01d212dc22584491c92401c0808ffd056e028a000c127201a404424081130002392407f81011b0a3ff40a080fd00c2404c80580850096401a0a0cd8500be3e1c093900d090203a44008f1702e61b5c7b29289201d01860898127201a03a425b84470a96044c093900d01fa404c33186f10642495a000c127201a4044240811301d2034c04380011dfa01840eb87f50eca200441884b7088e113c22590072016152c2c385c30a2648d2000c0011f0d028e0429012800f02148034001810e049c80690110902044c06881410a26054c3ec81ed00be00040038d85020a3ff4863900b0896028c2188287051e0a2c3408fc5202a3fea0a9c113024e40340748801096e112c863900a828340440e68087024e4034240811301d2054c3fa93051002161c25b8447089605020a9c113024e24a449785350c15044e0a98127201a044c80784112012105c8038f87242e057477e41579d42045c8054153824e4034089900f082e401c208900901a6427c33380850e4105062a5900a82270504093900d01a6054c042818b0cc6144c296811324de404408280ff07863ff47248f87026a1d4441485c682a70504069901302a6055c803909f0cce1c820abc1532022049c806848301d210646c2810501fe3ff47248f870da2113c09a85f30975054e093900d0906050407480d3019e255c9c1852d200e402c2008419011a11240178d85020a03fc71a8f871ffa392477e8135056e01840e487948283049c80683632012102c70b900682730ea4596843f07ca3fec340864704de3f1209ac0ef229e3f1208bc1a503523d9408b88728263473477e4127820e048e067811082371b5c0b2853111523a82071cd851f0e1b5c0b28ea1239a144c29a80e3201104668e68ea08227361480683630832427c80341119f0e361436b816522523a82084c6fd1eae476439140d7802e1bf43539375271a1b0445593730e4638bc03f8488815f08144a7911d1266035c334865f015e4cac37740f78b3a43f207ac0f501ee35942088d6681ef104c20a8fba81eb3ecc6b0841d1f69039635d843081c7473c1fc90590ca6401a06dccb305c22ad2064c3ad0d0d02fe8a7819c817b097c4f940bb8df207ac5718bfa80eb1ddc03a40b983ce348a035c6fd0eb601ac6c840b58e6a2a0a054d25f002e0c5c18a86fd0602085405483450e22000c42585ff220a01fc041804081530c0437680170dfa000c1fe871120ed029e201866710e214e438c409b8a7221c2049c44f2156049a028c05122d608ca03fc0d1019e0e02035c1df052d01a625e909480b7038c06780e100fd012e23e844910cd01264aa90c8808f115c4844045875a029a020c3a51c2601043f581688083384c9a58d0a807b05145bb402ba52e0b1c8ac400b924621d2001c019068e000c33a801d00320d1c014800b0b721c4438b8069256239f426d805900560f92005c019068e000c37f800b060e4a8c00c83470e22000c0058307003a00a48a78015007a0c7c0228bdd0b6a48b443d82a3252500c614f82ee801700740148019068e1c44005804902321c5c015c46d0385002e00c83470e22000c00e8029062a0c040a682ff0dd6067492f83330062431c335866300561f7400a800b008a44140da8e2f252e21d4020404589864264234845a801748c400586a10d4e01ac9908874808308240c6881d15760514530403180320d1c388801d00520c5437586ed033a34b40158015063e130c02d909908b21dea015c019068e000c00e8029062a0c0492f86ff0b6a063c0de402980320d1c3888029229e00641a38003003a19d4018802b002a01040a6868b003600bc0f24041874a15742b78bd4807b1bfc33192f70e3100c600c8347000619d4014801d005622bc79e84db0b62016438b83e508c606da015c019068e000c014801d0dfe0d5405e4029803a497c00c834700061bfc02586ed060200ac01480470106385c06880cf020a07f4018819b0fba0dfc3d88e4d13821cc44dc4029803200ac0258301029a0bfc3768347000619d400e8015007a0bbc13981fd035e3af44ae8029226e01141d240298cea09cc0fe895d09860064177801524be1bfc9a19105226a4d4c3318028807b497c37f801904e649a40d78041226e00f2020d343220a17243608e9502a500f600c803d026a024a01ec6c101ed00ae02583010dda000c00c83470cea007492f86ff008200f402380830282385c8a6802b01a2033c08287150b5200c40cd844506fe00540d5835f0ed639344db89bb112226fa01ec04b003a0c040a68019008200f2049ca5123e60a9a03ad1050d7e3d5a025c01d062901160dd89a1022500a604d83a4803b00641a3871100320d1c001801d026e0204914830d06121bfc19986750cb200a40d980450eee19ac18f804b09863c1c54f85950d7e) (ReplayFast.packedGroup 6 0x402408a805f0a2614ac29b80131c92013c00388b5257a2daa019c06f022100460378d0f0dad003e0078e490dce01bc0b9900f001a40440e681651d421b5c08a80f30222459468792292412035407090051eca144c80482210352004447c803300ee0d8c4a684552016162417e801914b229b41b58a7a80673d9480290110026401c02b830b05fa163c7e28399075207dc1fa900b1ff61f942c48da10fee1a0421a4013a00a00d4043805f0002473c3f287e70ea6452404f82b5050e0bc47fe4011a01201bc1858fc50022401c4a6839b07ea1f943a990af1a363ff402d900c80231bac373850510dd003e37586e700de05cc807800d202207340b28ea10dae0454079805f0002013c08881df03b23d949149209001e02dc1858881073e14144a68014801f0884804851301124014070804f011e00040d28007042600cc1cc800f07ea1f9c8a482b505823ff4809829505da489c13e400f86c625342329332800f40240448ffb0576061c9a387630022003c3f387a904da0fd4143836323122532000cf870002033c0038efd02a23a8404086d6800f047c0a44005828a271a000c0011b0a001c807816102da3a8406791288003001c80780010226049c80680e9019e03fc7248f870bee004c803844f000a06940d681a91d423d9408b84092016161c23e81d501d9001607f8e49024e40340099007089e00148048007201e3e1c0828ffd0002044c68d8759100e12e4809815d031614f477e4013800a402400080d3074e029a002c0ff1c92021c7c381051ffa001c8078001024e403407480cb0026401c0268005088e112c80583a9093649349a680f70b0e3d940d481c7006e0624085810f116a3bf429f91ac806f11fc03285f70efa44cc3ba880700f61e1c6a082d903e10016093900d08fe3e1c07f8e49000e403c0008113019e193c40288030fce1fdc3a9803b1d4200dc00283f50a261464098403781fe39247c3803b1d4203a406780a1006e06940d4858708123d92009cf8701fe39240898127201a03a4227803f0c9e201440187e70fbe1d4c71280dd0086028477e84eb1d42069444240078002001c80480131c92012c0299007024e403422781051ffa044c03090130972200c3a9813480c30194093900d08fe113c0308f87020a3ff404380f90ea204d2030c71f2009014e70b804b801a000201bc0e9019e00ec050848502ad004e00080ff001b3e1c08d8d84800f0004069852d10224a02000c001024e403480885f31f0d000680880012012001c7248f87001a021c0328127201a120408980e901a6073400981ed0eba200401b9145096e3614223844b089e041480590071ffa013409c4013801a049c8068481022600dc6c281051ffa0ad415890051ff6012c40288030fce1fdc3a9801320160e842258e890a7610bc28e8f650b0e3bf41ad81a28027049c80680e901a21a5402980ef1f8a081c80a8013050e0d6c05180a480a7111c2278b2d0752401a025c113024e403407484b7088e112c03c900a806f01bc091400d80ca049c8068481022603a4809800d1ffa04147c38d85006e402c1d0844b096e01cc402880300961fdc0724037a02600347fe81051b0a3e1c0328113024e4034067803700a6219440088290b8e1b5c0b285130231014e0068ffd1f0e07340828d85024e4034240811301d2034c35c8093200e012c402882b096e171422385871b31012e08980cf0fce12346a485131dfa059408c40379b0a3e1c0e68087024e4034240811301d2033c0f6914910021f9c0b984b702ca403c2238ea101c6015c28283a907c500360438065024e4034240811301d2033c15b80fd10021fd478b81d71eca3bf408e8148800f000480480652022044c093900d02023ff47c38007201602340069013056e1b4407d400da0160e847c381011ffa03fc6c28065024e403480881130d6200dc0069006806f120401c804b0892355c402880300e609743ef87f705620f3c0758240801b402c7c381cd02023ff407f8d85024e403408980d301a200347fd82b110d2193436591c900290036029900b1f0e04047fe80ff1b0a049c806800d006e0a643ce40379b0a02e401b8fc4801b0e840468065024e4034240811301a6033c06887470fc603e48bb83f5200a1934289851d0d963bf438d86930295001e7c381cd02023ff40328127201a120408980e9000e1d1c3a7874b0fc6201c0458061096e03f47fd8399088e2cb480940079f0e07340808ffd00ca049c8068481022603a400384b701fa111c80980791ff60ac4045800d0fce018203ccb2d076a1cda006c1011ffa019407480d3001a0e6c3ae9007228a014c09c40618226049c80681011ffa03f4809848101d212dc2238f87039a03fc6c280d3019e0fd442b85130a3a193477e87371ff634fc41685c50b0e4d8421e40079f0e03fc0328127201a120408980e9100a20043f3800703da3c5c00686d71eca0fd42899286800f04047fe80d3056a0adc158900520263fec34a8007087e1c6c4c5400782023ff41588ffb056e404c07f8d85024e01e48064001824e403480884810002001c80583af010a392407f81011b0a3ff415b82b100c2404c7fd8805165a1d2c03cc0ad08ba0b3c80380b900f102168088001000e402c093900d090205043ac880700c23ff40828f87010a36120a0d0110002001c80583af0196)) (q (ReplayFast.packedGroup 6 0x2c00b90b70006006c23080bf068a1bf433a8761002a009c05483072546009404f84c31282132a013c0170cea005485b80030ec20d1400d8567017e0c242c5812f00be009418f85450986132c84c8a9f01560d244c7402592e2005c3b0866301363d5a005c01b0cf619442618017216e000c33d802504d2118405f80270612037c0058089063e012a013c0170dfa010418a83010429009600b90b7061a0c1c31e8d2d06f1006e00b90b700061bf401c801b04d219ec02b80a500160094183914f0c7a02240504025802e42dc1a2801b0072015c052867b04d2002c06382ef004e1bf4062925f02ea21d41c3805b0aca07ac4f6400b802e42dc0018345061a162c04084bd004a002a02bc0170cf609a485b8003068a018426b80630a1a05ac186858b05de002a013c017216e0d14013805b0bdd009e00b801b014a004402b867b04d200e47c68027152e273202bc01b002e42dc1a280bd00d2016c0088057014b005c33d90b700061a240564057802e42dc1a280bb003619ec1348039004e015c17780a525823aa4801812b139902b600b90b70dfa385c31d80c1014301040c882148113005c37e832f028d01a600b867b216e000c37e806109ae0a24261806324b60c7c184832f240e21c2031c0170cf642dc00186890c76212c9064057818e009e00b90b700060d14186858b010221d425e8025848e0bba00dc0170cea005401c90b7068a000c28986fd00ee015c0548307229e01a402080bb042a343c01680270036138c4a18de906ea009405790cf24f2390c560805b1b1e027c6eb8deb216a373c6a88063227a1adc35a80e901121cfa02bc675068a000c184808100be0e2c02b805b1ace373c37b83c50142004201cc017216e0d1400189a1009600e433a806901520c24040805f0716015c02d81cb0a72030a034c0170cea42dc00186fd061a0c1c8a78041042a00b4013801b09c6250c01290cf00b6072a01cc017216e000c37e867b00720c34183914f0c7a01041bc8027042900e600b90b7068a008c4d0804b015a19ec3168269000601a42618d43229a0a24354805b00723e0c7c68f97039607d428f84651c8101a600b90b7068a008c4d0804b015a19ec00180b10512016c7dd84b10022269c0958e9b0b16030403440b184c62a742b78fba815b005c85b8003088e12b42618fbb00b6018407a8d650d12106c7d640a78dfa0f2a052c1d1067a26c2051c5670ff102860f781c4813f46fc18f409d802e42dc03582c30989024e1f085ed00dd00d61a580d9089a00d2042c085216d023600b90b7219a0216035816680e70214039408b8e9a04941df8b5a810f0c747874085810a369c12c8ffe810b0954247407b80f20c74697840f1e2101e60a18d8280e7065c00082571b6501be101823480cb02046ad40619c2e020492d405f8e020c2432c8057071619ea021c5790ba6010c305405b8ade15a400840578dca135c0018712809f1ccc014404d8e6200a60148ac9003202d2011c023150500fe040867b0cb20e540584023804600a600c8a83009a298c00c8a83066e00fc55e81450dfa0d5402789ab03d200a476c4053801e1ff2027c01915060134025800f1586013c2da80191506258c37e8895157a2abc0bf8053019e298c0a78337028a1c740aa8ed91a6216fc0998f570c1216540c584c105fa47fc1264053809e22545578963157a003c56185b500a6015c7ab405397ba013c44a8aaf1192258c55e800f158616d402980578b7e1c7453140538b6a3644213860904c2125c073404f802e258c001404d8e5e2b4a025c0190279011e4288d70807706048ee4013849208e400940218e22369200ec019176a2e32007c0170d3a003c3b48eaf0d92008407387af0b520d3445685cf0a461c0c10084f5020e2264196814b0e22011c01d8f39003a0552023c00f1d5e008434e87030d92080427a87690b9e148c1968019032606540c74021801e173c2e485a903b6168c2e880472665003e33e85cf0402008410b85a900961a7421387af1b2201340738107001e0d3437e814b0e220552026c1db077a4cca007c20100421b8c348800e8043173c2d48491092e0082025c201009a125c2e7820100a6006402581e3009e005c6c8807f098d013e02985a90b9e4d9c02784d909be0072027c5a9009a012c2e7804f0b3d01362e7804c8097080402588a7092e003e00786cb114d014e02585cf0e4a006402981db032a1652029c8a7001e173c2d485a301e21a345ee401d803a001a027c68d0e2d01367ab801680971bf400b403f8af245b401f892080871bf42ca85910c0d00fe37e85d323de00fc88d8121005e17fc2a1403f8a8a379433189128077068490a4039a3fa42841d9864a806f12ac04e403596520cfc529400d837e1484081800c80670924000401386720002008cc7d00322f7a007c5cf114e0b54392400d88d20b9493640078276015486640019f0e001c6c280010105001e037816502e61b5c750900f022a4824007806f02e6403c006901102ca3a8436b90090442004401980070f421414803894d0072077c8028f650112073408a80f300be238c1878013229639e49548e49050e0aec0d4917480270e6c04481cd01e6017c7fe82b522921f9c1fa85130299001e0ef80e101aa40440e6811501e60694187814d0a5614dc064806f129a401c8028f650442) (q (ReplayFast.packedGroup 6 0x24c039808b000e01dc19283391ab636dc6cb81cd090e000467c82b9245d004e005800d002e1bf40028893112a003c02480090b6a2f74097864500a601440df40098016003402a8005002e020444986fd06aa225485b8305110204ec31e812d0cf60054004865b02ce18047ab4011801600341858017000a006485b800f0dfa0bbc8b4803105262f7438b86df0bfa1652006c005002e002c04080191126225485b86fd219a00348498011007645a40158595220a17f40c58f6b002a0f840464011800a005c006909300321bf4866800b0102007c4498355112a02e402580931c3e0042006c019219a002c040801f05de02e4009800d0dd60c3a006c005002e225401480190dfa002c040889306aa4a94029800d10de01bc3998184801b001400b800b0102225444986fd06aa006404985b30cf61da4025802905de2f740df90e903c20034047846d08be08ec99e806f0e7a00840c2882f071201c420f82df0da205640c18a468027005c002800b0102006400f82ef0172012c37e90cd11260d5433a824f00264a9402980cd00222f7409986431112059a008c00b002e1bf400992a5000a224c33a824f003242dc0408355112a0c14437810d0021004e00b800511261bf433a824f003242dc005808106aa18ec30d801182ce02cc30084268017005c00288930dfa0d540bf81548013198c8e38f56800f065c03c807b010d001600b800b0e22008c009800b002e004400e8675002a006404e800700ee34c400485771ab607ac0f78155026e00144f040098026002c00b8011003a006404e80230cea005403b8d31003e000432680070afa144c00d80271b7212c425384b3001236c401580b902aa356c033830b00aa07bc05d930b12e22454470401b8066005c008800b0afa004c33a80150032027400386fd05fa131400d803f07820f140f581ef17a62a7c4ef4033802e0044005857d0026006400f801d0cea005437e803305fa433426292a3004a00fc7c2834b0dee15446c984c28067004c00b8011003a00640118675002a01dc00380271b7212c460081ef1ab5009e00880170ec2008c00c801f0016007404e86fd1e0e350c265859502aa02e40688527061649e40844023809a001a009c019000e1cc40094021830a0cdc52a83c514b9007e0108016803b453c04080a8802700a419c833f165d004633d801704d2001c00586fd00320274008865100ba05fc261857d0026191c3218689069e0f8c86e90cd062e1c5c1d480a30372007414381990056073c2f8817f26e243340ff801f006e2e9c19c813f1e0602441b6817b04a1007e0ee8033008e094c6dc401d85de0072009c0190022005c00586fd00ba15f432884c302fe02741348e93003e004c2f8401f8cda0224937801f0d46031417e82be80270bbc04c821d048a0d2c06c81630046293c16f8a308023006404e801704d2001c005801102fe07fc3aa8012803f005c941832f042d004e05c82ef120a3a4c18b815b0589004600b801904d2002c37e801105de004c2be824f003e433418987390102141426180b9010a012a00fc0170dfa191c11582310c7a1bbc26d84dd07da432c0868cf7042d004e00c801105de005c13480070016004c1898081003b02e40ff4013802e1bf431e86ef06f2149c6ca87e91b210046117830e800f006400b801104d2001c00e800a8023002c00b87110016001c0098027003229f45958339013a000400a8077002202a48668081017234c40158323012100460038017003229f4009801500ee002c0138b2b0672000404e8bf5121e1bf48a78d31028a0c8c5f38db10aee00441e28db3003637e402c92a300fe257c00f873c804f005c00c8267004301d44fc90cc803b29f45958bf7067208e438880008027005c33a800b002e1c44003801914fa2cac0098bf6800f002c2a780170706001c00e803900420bbc0c0822f1ed600ac33a910505921e0c8f880c511da0eec43e850104ca0c5c008812909ee20243e390891c0d008600b803d04d20e0c005800700d600e402786fd0042385c041914f01a2033c062823680431c4405c822f004e0cfc0108f0d02b23e4a01ec0170cea00e600580170e22001c00e804f0706002c2a780170cf6005401c803d00d601d40548129010202e4177802b01ae02441b5807c807b00e41b9804f0cf6005c00a8077067e001c1c1800b00ea02a4040850500ca02e46d981e90dee0bbc1e088c1140100e60278017002a01dc19f80070706002c8a780390aee01ac69880411b4a0b8401e80da8083005c0c091690062415c0534039802e19ec005857d229e013c00a8077067e001c1c1854f00d600e401082ef005600c40aa8227045a4414154830b05e900e60088219002e00541c186fd05c2009c668809701ae08b46d98cd7230e18d45918cc4800f0bf46ca800700721314866867b0016191431e871706f2483a01cc2670015009e17082db161d001e10d800b002e001c54f80390e2205fc013403987e2005a013c0170dfa002c01382fd008a01b4388806f012a0052003c03900161ba400b86fd004e0fc49528711000d00e610d80170dfa002c0138011009e0cfc17e83830dde1c4400b86fd0016009c6ca82fd013a131431780150afa006c01f83c50ded009e6ca82fd0aee000c0bc401b802e19d438886fd05fa13140bf8025007e19641268db28017) (ReplayFast.packedGroup 3 0x1c00b800500020d1400180430cf636540054007801200040038307002e00143888003004a174c2a2400b8002001c183863d06f2000a004c001000e0c1c00b86fd000a0d141aa8215024247bc8b6802d005e1bbc93c84710c7a067a003c0050002001c2778002800f005c37e80050002001c3768301042a4a640014007802e00040028711000e258c2e9916d062a162c18285ff0a89001e00180018012004c6ca8011001600341858055002e1bf40028893112a003c02480810032007c1aa90b70b6a2f7409783270c8a12d430a8835131600540289371050e424c14d80350c02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31444 : (runProg 6 (evenMask 217) (s31444,get4 s31444 0) p31444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h90 h91 h94 h100 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,Z7581,(R u1 Z3 1)⟩,⟨(R u1 Z827 1),Z5005,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1813 u100 100),(R Z5640 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2485,Z6894,Z2485,Z2485⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z3927 u100 100),Z7824,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1073,(R Z5123 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1986 7),Z5739,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2719,Z7060,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),(R Z4376 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5268,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2173,Z6726,Z2173,Z2173⟩,⟨(R u121 Z3047 121),Z7220,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,Z4660,Z599,Z599⟩,⟨(R Z1600 u91 91),(R Z5499 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6806,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3454,(R Z7404 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,Z7619,(R u65 Z25 65)⟩,⟨Z887,Z5040,Z887,Z887⟩,⟨(R Z1842 u52 52),(R Z5664 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2544 121),Z6919,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,(R Z4112 u120 120),Z269,Z269⟩,⟨Z1118,(R Z5143 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z5772,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2771 u125 125),Z7097,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4473 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R Z5426 u91 91),Z1355,Z1355⟩,⟨Z2210,Z6745,Z2210,Z2210⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7253,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z650,(R Z4908 u84 84),Z650,Z650⟩,⟨(R u1 Z1672 1),(R Z5528 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),Z6826,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3509,(R Z7449 u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,Z7705,(R u1 Z43 1)⟩,⟨Z943,(R Z5066 u84 84),Z943,Z943⟩,⟨Z1921,(R Z5683 u100 100),Z1921,Z1921⟩,⟨Z2596,(R Z6942 u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),(R Z4170 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5168 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z5814 u120 120),Z2071,Z2071⟩,⟨(R u127 Z2862 127),Z7169,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4508 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u12 Z1414 12),(R (R Z5450 u91 91) u100 100),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2235,Z6763,Z2235,Z2235⟩,⟨Z3337,Z7283,Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),(R Z4934 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,(R Z5588 u100 100),Z1724,Z1724⟩,⟨Z2402,Z6848,Z2402,Z2402⟩,⟨Z3578,Z7489,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,Z7754,(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,(R (R Z5098 u84 84) u91 91),Z987,Z987⟩,⟨Z1961,(R Z5703 u100 100),Z1961,Z1961⟩,⟨(R u116 Z2644 116),Z7037,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4334 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1200,Z5233,Z1200,Z1200⟩,⟨(R u121 Z2123 121),(R Z5860 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7196 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z555 12),Z4584,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5470 u91 91) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2253,(R Z6786 u80 80),Z2253,Z2253⟩,⟨Z3386,Z7316,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),Z4982,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u100 100),Z5613,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u127 Z2441 127),Z6871,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3641,Z7522,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,Z7590,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z5013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5648,Z1817,Z1817⟩,⟨(R (R Z2504 u80 80) u128 128),Z6898,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z5128 u84 84) u100 100),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5753,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7068 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4422 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1317 90),Z5283,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2183 u122 122),Z6732,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3071,Z7228,Z3071,Z3071⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨Z1623,(R (R Z5506 u91 91) u120 120),Z1623,Z1623⟩,⟨Z2310,Z6811,Z2310,Z2310⟩,⟨Z3472,(R Z7416 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,Z7645,(R u65 Z29 65)⟩,⟨Z897,(R Z5048 u120 120),Z897,Z897⟩,⟨Z1876,(R Z5668 u100 100),Z1876,Z1876⟩,⟨(R u121 Z2551 121),Z6923,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,(R (R Z4132 u84 84) u91 91),Z287,Z287⟩,⟨(R Z1126 u94 94),(R Z5148 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2036,(R Z5793 u120 120),Z2036,Z2036⟩,⟨(R u126 Z2815 126),Z7124,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z440,(R Z4477 u100 100),Z440,Z440⟩,⟨Z1362,(R Z5432 u91 91),Z1362,Z1362⟩,⟨Z2217,Z6750,Z2217,Z2217⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7265,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z654,(R Z4917 u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5540,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2377 126),Z6832,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R Z7461 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,Z7714,(R u65 Z63 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5070 u84 84) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1925,(R Z5688 u100 100),Z1925,Z1925⟩,⟨Z2605,Z6961,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4180 u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5175 u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),Z5826,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 Z2869 127),Z7176,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4530,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1447,(R Z5455 u91 91),Z1447,Z1447⟩,⟨Z2239,Z6767,Z2239,Z2239⟩,⟨Z3352,(R Z7296 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4954 u91 91) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1731,(R Z5592 u100 100),Z1731,Z1731⟩,⟨(R Z2427 u63 63),Z6856,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3591,Z7494,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7772,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z5105 u84 84),Z1038,Z1038⟩,⟨Z1966,Z5713,Z1966,Z1966⟩,⟨(R u116 Z2648 116),Z7042,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z334,(R Z4344 u91 91),Z334,Z334⟩,⟨Z1210,(R Z5244 u120 120),Z1210,Z1210⟩,⟨Z2131,Z6713,Z2131,Z2131⟩,⟨(R u121 Z2961 121),(R Z7201 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4608,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1553,(R Z5481 u91 91),Z1553,Z1553⟩,⟨(R u12 Z2257 12),(R Z6790 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,Z7326,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z770 12),Z4989,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1763,Z5621,Z1763,Z1763⟩,⟨Z2449,Z6878,Z2449,Z2449⟩,⟨Z3647,Z7527,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7594,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z5023,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R Z5655 u100 100),Z1823,Z1823⟩,⟨(R u57 Z2509 57),Z6905,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4080,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5132 u84 84) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5757,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2757,(R Z7072 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z401 1),Z4456,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5296,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z6737,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u116 Z3117 116),Z7241,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z631,(R Z4698 u120 120),Z631,Z631⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5519,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6815,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3495,(R Z7427 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,Z7663,(R u65 Z33 65)⟩,⟨(R u90 Z910 90),(R (R Z5058 u84 84) u91 91),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1894,(R Z5673 u100 100),Z1894,Z1894⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6927,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z292,(R (R Z4144 u84 84) u100 100),Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5798,Z2047,Z2047⟩,⟨Z2825,Z7145,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z476 90),(R Z4486 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1367,(R Z5441 u91 91),Z1367,Z1367⟩,⟨Z2222,Z6754,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7269,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4924,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5556 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2386 126),Z6839,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,(R Z7465 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,Z7741,(R u65 Z67 65)⟩,⟨Z972,(R (R (R Z5090 u84 84) u91 91) u100 100),Z972,Z972⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5693 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2629,Z6993,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z4218,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5188 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5840 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z7183,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z547 12),(R Z4544 u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5460 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2243,Z6775,Z2243,Z2243⟩,⟨Z3372,(R Z7300 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R Z4961 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1737,(R Z5596 u100 100),Z1737,Z1737⟩,⟨Z2431,Z6860,Z2431,Z2431⟩,⟨Z3596,Z7500,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3861,Z7799,(R u12 Z156 12)⟩,⟨Z1049,(R (R Z5112 u84 84) u120 120),Z1049,Z1049⟩,⟨Z1972,Z5719,Z1972,Z1972⟩,⟨Z2657,Z7048,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),(R Z4353 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5250 u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6717,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z7205,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z563 12),Z4616,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R Z1579 u63 63),(R Z5488 u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2261 12),Z6796,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3437,Z7365,Z3437,Z3437⟩⟩,⟨⟨Z782,(R Z4994 u100 100),Z782,Z782⟩,⟨Z1771,(R Z5629 u120 120),Z1771,Z1771⟩,⟨(R u64 Z2462 64),(R Z6886 u80 80),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3656,Z7548,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7607,(R u65 Z20 65)⟩,⟨Z864,Z5036,Z864,Z864⟩,⟨Z1831,(R Z5659 u100 100),Z1831,Z1831⟩,⟨(R u121 Z2535 121),Z6911,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z262,Z4094,Z262,Z262⟩,⟨Z1108,(R Z5139 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z5766,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2766 u125 125),(R Z7077 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4464,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1346,(R Z5310 u120 120),Z1346,Z1346⟩,⟨Z2198,Z6741,Z2198,Z2198⟩,⟨(R u127 Z3254 127),Z7249,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z644,(R Z4724 u120 120),Z644,Z644⟩,⟨Z1659,(R Z5524 u100 100),Z1659,Z1659⟩,⟨Z2332,Z6820,Z2332,Z2332⟩,⟨Z3501,(R Z7444 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z7690,(R u1 Z39 1)⟩,⟨Z926,(R Z5062 u84 84),Z926,Z926⟩,⟨Z1900,(R (R Z5677 u100 100) u120 120),Z1900,Z1900⟩,⟨(R u116 Z2587 116),(R Z6937 u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z296,(R Z4160 u84 84),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5160 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,Z5805,Z2053,Z2053⟩,⟨Z2832,Z7154,Z2832,Z2832⟩⟩,⟨⟨(R u90 Z486 90),(R Z4500 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u12 Z1402 12),(R (R Z5446 u91 91) u100 100),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2226,Z6758,Z2226,Z2226⟩,⟨Z3319,Z7275,Z3319,Z3319⟩⟩,⟨⟨Z696,Z4930,Z696,Z696⟩,⟨Z1706,(R Z5578 u120 120),Z1706,Z1706⟩,⟨(R u126 Z2393 126),Z6843,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z7475 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,Z7747,(R u65 Z71 65)⟩,⟨Z978,(R (R Z5094 u84 84) u91 91),Z978,Z978⟩,⟨Z1953,(R Z5698 u100 100),Z1953,Z1953⟩,⟨(R Z2635 u52 52),Z6997,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4322 u91 91) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1191,(R Z5215 u91 91),Z1191,Z1191⟩,⟨(R u121 Z2115 121),Z5848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),(R Z7192 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4566,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1485,(R Z5466 u91 91),Z1485,Z1485⟩,⟨Z2247,(R Z6782 u80 80),Z2247,Z2247⟩,⟨Z3380,Z7307,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R Z4967 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R Z5605 u120 120),Z1755,Z1755⟩,⟨(R u127 Z2437 127),Z6866,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3620,Z7508,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z7808,Z164⟩,⟨Z1060,(R Z5118 u84 84),Z1060,Z1060⟩,⟨Z1976,Z5730,Z1976,Z1976⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7055,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4358 u91 91) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z5255 u100 100) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6721,Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z7214,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4640 u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u127 Z1588 127),(R Z5492 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2274,Z6801,Z2274,Z2274⟩,⟨Z3446,(R Z7398 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z819 1),(R Z4998 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1790,Z5634,Z1790,Z1790⟩,⟨(R u64 Z2474 64),Z6890,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3666,Z7567,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7584,(R u1 Z6 1)⟩,⟨(R u1 Z830 1),(R Z5009 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1814 u100 100),Z5641,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2491,Z6895,Z2491,Z2491⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3939,Z7827,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1074,(R (R Z5124 u84 84) u120 120),Z1074,Z1074⟩,⟨(R u7 Z1987 7),Z5741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,Z7061,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z4408,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5274 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z6727,Z2175,Z2175⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7221,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z605,(R Z4662 u120 120),Z605,Z605⟩,⟨Z1606,(R (R Z5500 u91 91) u120 120),Z1606,Z1606⟩,⟨(R (R Z2293 u76 76) u100 100),Z6807,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3456,(R Z7407 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,Z7623,(R u65 Z26 65)⟩,⟨(R Z888 u26 26),Z5043,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1844 u52 52),(R Z5665 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z4116,Z270,Z270⟩,⟨Z1121,(R Z5144 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R Z5783 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2803 126),Z7102,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4474 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5427 u91 91),Z1358,Z1358⟩,⟨Z2212,Z6747,Z2212,Z2212⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7254,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z651,(R (R Z4909 u84 84) u100 100),Z651,Z651⟩,⟨(R u1 Z1674 1),(R (R Z5529 u100 100) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2345 u125 125),Z6828,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3512,(R Z7450 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,Z7707,(R u1 Z44 1)⟩,⟨Z956,(R Z5067 u84 84),Z956,Z956⟩,⟨Z1922,(R (R Z5684 u100 100) u120 120),Z1922,Z1922⟩,⟨(R u116 Z2598 116),Z6947,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4174 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R (R Z5169 u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5818,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u127 Z2865 127),(R Z7173 u80 80),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u12 Z500 12),Z4514,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1416 u26 26),(R (R (R Z5451 u91 91) u100 100) u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2236,(R Z6764 u80 80),Z2236,Z2236⟩,⟨Z3339,Z7289,Z3339,Z3339⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4935,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1725,(R Z5589 u100 100),Z1725,Z1725⟩,⟨Z2423,Z6849,Z2423,Z2423⟩,⟨Z3579,Z7490,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,Z7759,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u52 52),(R (R (R Z5099 u84 84) u91 91) u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1962,(R (R Z5705 u100 100) u120 120),Z1962,Z1962⟩,⟨(R u116 Z2645 116),(R Z7038 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4338 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R Z5235 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2125 121),(R Z5863 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z7197 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z556 12),Z4594,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5471 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2254,(R Z6787 u80 80),Z2254,Z2254⟩,⟨Z3388,Z7320,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),Z4985,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1760 u100 100),(R Z5614 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 Z2443 127),Z6874,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3642,Z7524,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,Z7591,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z5018 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z5650 u120 120),Z1819,Z1819⟩,⟨(R (R Z2505 u80 80) u128 128),Z6900,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4074 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z5129 u84 84) u100 100),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5754,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7069 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4424 u100 100),Z387,Z387⟩,⟨(R u90 Z1322 90),Z5290,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2185 u122 122),(R Z6733 u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7234,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z625,(R Z4684 u120 120),Z625,Z625⟩,⟨(R Z1627 u30 30),(R Z5509 u100 100),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2313,Z6812,Z2313,Z2313⟩,⟨Z3489,(R Z7418 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,Z7647,(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R Z5051 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,(R (R Z5669 u100 100) u120 120),Z1879,Z1879⟩,⟨Z2556,Z6924,Z2556,Z2556⟩⟩,⟨⟨Z288,(R Z4138 u84 84),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5151 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2041,Z5794,Z2041,Z2041⟩,⟨(R u126 Z2816 126),Z7130,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4478 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1363,(R Z5436 u91 91),Z1363,Z1363⟩,⟨Z2219,Z6751,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7266,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z657,(R (R Z4918 u84 84) u120 120),Z657,Z657⟩,⟨(R u65 Z1694 65),Z5542,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),Z6834,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3528,(R Z7462 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,Z7719,(R u65 Z64 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5071 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1928,(R Z5689 u100 100),Z1928,Z1928⟩,⟨(R Z2611 u122 122),Z6976,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4182 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5176 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5832 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2874 u120 120),Z7178,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z541 u76 76),Z4532,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1461,(R Z5457 u91 91),Z1461,Z1461⟩,⟨Z2240,Z6769,Z2240,Z2240⟩,⟨Z3353,(R Z7297 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R Z4957 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z5593 u100 100),Z1732,Z1732⟩,⟨Z2428,Z6857,Z2428,Z2428⟩,⟨Z3593,Z7495,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7778,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z5106 u84 84),Z1041,Z1041⟩,⟨Z1968,(R Z5714 u120 120),Z1968,Z1968⟩,⟨(R u116 Z2649 116),Z7043,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4346 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5245,Z1222,Z1222⟩,⟨Z2136,Z6714,Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z7202,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4610 u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1554,(R Z5484 u91 91),Z1554,Z1554⟩,⟨(R u12 Z2258 12),Z6793,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3427,Z7327,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z771 12),(R Z4991 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1764 u100 100),(R Z5622 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2454,Z6880,Z2454,Z2454⟩,⟨Z3649,Z7530,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,Z7596,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5024,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z5656 u100 100),Z1825,Z1825⟩,⟨(R u57 Z2512 57),Z6906,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R (R Z5135 u84 84) u100 100) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z5758 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2758,(R Z7073 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z402 1),(R Z4458 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5304 u120 120),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2189,Z6738,Z2189,Z2189⟩,⟨(R (R Z3120 u122 122) u128 128),Z7244,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z632,(R Z4712 u120 120),Z632,Z632⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5521 u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2323,Z6817,Z2323,Z2323⟩,⟨Z3496,(R Z7434 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7672,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z5059 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1895,(R Z5674 u100 100),Z1895,Z1895⟩,⟨(R (R Z2584 u52 52) u58 58),Z6928,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z293,(R Z4148 u84 84),Z293,Z293⟩,⟨(R u7 Z1135 7),(R Z5157 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R Z5799 u120 120),Z2048,Z2048⟩,⟨Z2826,Z7147,Z2826,Z2826⟩⟩,⟨⟨(R u90 Z483 90),(R Z4490 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1394,(R (R Z5443 u91 91) u100 100),Z1394,Z1394⟩,⟨Z2223,Z6755,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7272,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4925 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5568,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2388 126),Z6840,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,(R Z7469 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,Z7742,(R u65 Z68 65)⟩,⟨Z973,(R (R Z5091 u84 84) u91 91),Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5694 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2632,Z6994,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),(R Z4244 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5190 u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z5843,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2898 64),(R Z7189 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4548,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5461 u91 91) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2244,(R Z6779 u80 80),Z2244,Z2244⟩,⟨Z3373,(R Z7301 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z4962 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z5598,Z1743,Z1743⟩,⟨(R u127 Z2433 127),Z6862,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3610,Z7501,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3862,Z7800,(R u12 Z158 12)⟩,⟨Z1051,(R Z5113 u84 84),Z1051,Z1051⟩,⟨Z1973,Z5720,Z1973,Z1973⟩,⟨Z2665,Z7049,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z339 7),(R Z4354 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5251 u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2160 u58 58),Z6718,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3021 57),Z7206,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4626,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1581,(R Z5489 u91 91),Z1581,Z1581⟩,⟨(R u12 Z2262 12),Z6798,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3439,Z7372,Z3439,Z3439⟩⟩,⟨⟨Z811,(R Z4995 u100 100),Z811,Z811⟩,⟨Z1773,Z5630,Z1773,Z1773⟩,⟨Z2463,Z6887,Z2463,Z2463⟩,⟨Z3658,Z7553,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,Z7608,(R u65 Z21 65)⟩,⟨Z876,Z5037,Z876,Z876⟩,⟨Z1833,(R (R Z5660 u100 100) u120 120),Z1833,Z1833⟩,⟨(R u121 Z2538 121),Z6912,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z265,Z4096,Z265,Z265⟩,⟨Z1109,(R Z5140 u84 84),Z1109,Z1109⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2767 u125 125),(R Z7078 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4469 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1347,(R (R Z5419 u91 91) u100 100),Z1347,Z1347⟩,⟨Z2204,Z6742,Z2204,Z2204⟩,⟨(R u127 Z3255 127),Z7250,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z646,(R Z4904 u84 84),Z646,Z646⟩,⟨(R u1 Z1663 1),(R Z5525 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2334,Z6821,Z2334,Z2334⟩,⟨Z3503,(R Z7445 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z7692,(R u1 Z40 1)⟩,⟨Z932,(R Z5063 u84 84),Z932,Z932⟩,⟨Z1905,(R Z5678 u100 100),Z1905,Z1905⟩,⟨(R u116 Z2589 116),(R Z6938 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z297,(R Z4162 u84 84),Z297,Z297⟩,⟨(R u7 Z1143 7),(R Z5161 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,Z5807,Z2054,Z2054⟩,⟨Z2838,Z7158,Z2838,Z2838⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4502 u100 100) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1403,(R (R Z5447 u91 91) u100 100),Z1403,Z1403⟩,⟨Z2232,Z6759,Z2232,Z2232⟩,⟨Z3326,Z7277,Z3326,Z3326⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4931,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1712,(R Z5581 u120 120),Z1712,Z1712⟩,⟨(R u126 Z2394 126),Z6844,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3574,(R Z7479 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z87,Z3825,Z7748,Z87⟩,⟨Z981,(R (R Z5095 u84 84) u91 91),Z981,Z981⟩,⟨Z1956,(R (R Z5699 u100 100) u120 120),Z1956,Z1956⟩,⟨(R u116 Z2640 116),Z7012,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4326 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5218 u91 91),Z1193,Z1193⟩,⟨(R u121 Z2117 121),(R Z5850 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z7193 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z552 12),Z4576,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1487,(R Z5467 u91 91),Z1487,Z1487⟩,⟨(R u12 Z2249 12),(R Z6783 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3382,Z7308,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R Z4976 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨Z2438,Z6868,Z2438,Z2438⟩,⟨Z3632,Z7512,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3875,Z7812,(R (R Z188 u76 76) u84 84)⟩,⟨Z1067,(R Z5119 u84 84),Z1067,Z1067⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z7056,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4360 u91 91) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),(R Z5256 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2166,Z6723,Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z7216,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z570 12),Z4644,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u127 Z1589 127),(R Z5495 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2280,Z6802,Z2280,Z2280⟩,⟨Z3447,(R Z7399 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4999 u100 100) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1791,(R Z5635 u120 120),Z1791,Z1791⟩,⟨(R Z2476 u46 46),Z6891,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3670,Z7568,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7588,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5010,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),Z5645,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2501 u128 128),Z6896,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3947,Z7833,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1075,(R Z5125 u84 84),Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z5748,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7063,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4412 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z5275,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6728,Z2177,Z2177⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7223,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z609,(R Z4664 u120 120),Z609,Z609⟩,⟨Z1614,(R (R Z5503 u91 91) u120 120),Z1614,Z1614⟩,⟨(R (R Z2294 u76 76) u100 100),Z6808,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3458,(R Z7412 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7633,(R u65 Z27 65)⟩,⟨(R Z889 u26 26),(R Z5044 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1871,(R Z5666 u100 100),Z1871,Z1871⟩,⟨(R u121 Z2548 121),Z6921,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,(R Z4124 u84 84),Z271,Z271⟩,⟨(R Z1123 u94 94),(R (R Z5145 u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨(R u126 Z2806 126),Z7114,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4475 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R (R Z5428 u91 91) u120 120),Z1359,Z1359⟩,⟨Z2213,Z6748,Z2213,Z2213⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7256,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z652,(R Z4912 u84 84),Z652,Z652⟩,⟨(R u1 Z1675 1),(R Z5530 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2346 u125 125),Z6829,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3519,(R Z7452 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,Z7708,(R u1 Z45 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5068 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1923,(R Z5685 u100 100),Z1923,Z1923⟩,⟨(R u116 Z2599 116),Z6948,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4176 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5170 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z5820 u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 Z2866 127),Z7174,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u12 Z503 12),Z4518,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u90 Z1433 90),(R (R Z5452 u91 91) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2237,Z6765,Z2237,Z2237⟩,⟨Z3341,(R Z7294 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z705,(R Z4952 u91 91),Z705,Z705⟩,⟨Z1726,(R Z5590 u100 100),Z1726,Z1726⟩,⟨(R Z2425 u63 63),Z6851,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3585,Z7491,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7762,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5100 u84 84) u91 91),Z1023,Z1023⟩,⟨Z1963,Z5708,Z1963,Z1963⟩,⟨(R u116 Z2646 116),Z7040,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4340 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,Z5240,Z1205,Z1205⟩,⟨(R u121 Z2126 121),(R Z5866 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),(R Z7198 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4596,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5477 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2255 12),(R Z6788 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3390,Z7322,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z759 12),Z4987,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1761 u100 100),Z5615,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2444 127),Z6875,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3644,Z7525,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,Z7592,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5021,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z5653 u100 100),Z1820,Z1820⟩,⟨(R (R Z2506 u80 80) u128 128),Z6901,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4076 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z5130 u84 84) u100 100),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5755,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2748,(R Z7070 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z389 1),Z4442,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1328 90),Z5294,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2186 u122 122),Z6734,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u116 Z3105 116),Z7238,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z628,Z4686,Z628,Z628⟩,⟨Z1637,Z5514,Z1637,Z1637⟩,⟨(R (R Z2316 u46 46) u61 61),Z6813,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,(R Z7419 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,Z7648,(R u65 Z31 65)⟩,⟨(R u90 Z907 90),Z5052,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1885,(R Z5670 u100 100),Z1885,Z1885⟩,⟨Z2560,Z6925,Z2560,Z2560⟩⟩,⟨⟨Z289,(R (R Z4142 u84 84) u100 100),Z289,Z289⟩,⟨(R Z1128 u94 94),(R Z5153 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2042,Z5796,Z2042,Z2042⟩,⟨(R u126 Z2818 126),Z7132,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4484 u100 100),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1364,(R Z5439 u91 91),Z1364,Z1364⟩,⟨Z2220,Z6752,Z2220,Z2220⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7267,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z663,(R Z4919 u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5548 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2382 126),Z6835,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,(R Z7463 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,Z7723,(R u65 Z65 65)⟩,⟨(R Z969 u91 91),(R (R Z5088 u84 84) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R (R Z5690 u100 100) u120 120),Z1931,Z1931⟩,⟨Z2613,Z6978,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),(R Z4184 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5179 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5835 u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u64 Z2886 64),Z7179,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4540,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1464,(R Z5458 u91 91),Z1464,Z1464⟩,⟨Z2241,Z6770,Z2241,Z2241⟩,⟨Z3357,(R Z7298 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),(R Z4959 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,(R Z5594 u100 100),Z1734,Z1734⟩,⟨Z2429,Z6858,Z2429,Z2429⟩,⟨Z3594,Z7496,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,Z7787,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z5107 u84 84),Z1044,Z1044⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨Z2651,Z7046,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),(R Z4348 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z5248 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,Z6715,Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z7203,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4612 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1564,(R (R Z5485 u91 91) u120 120),Z1564,Z1564⟩,⟨Z2259,Z6794,Z2259,Z2259⟩,⟨Z3433,Z7332,Z3433,Z3433⟩⟩,⟨⟨Z773,(R Z4992 u100 100),Z773,Z773⟩,⟨Z1765,Z5623,Z1765,Z1765⟩,⟨Z2459,Z6884,Z2459,Z2459⟩,⟨Z3651,Z7539,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7599,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5026 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z5657 u100 100),Z1827,Z1827⟩,⟨(R u57 Z2515 57),Z6907,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4088,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5136 u84 84) u100 100),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z5759,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2761,(R Z7074 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z415 65),(R Z4460 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5307 u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2194,Z6739,Z2194,Z2194⟩,⟨(R u126 Z3207 126),Z7247,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z635,Z4716,Z635,Z635⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5522 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2325,Z6818,Z2325,Z2325⟩,⟨Z3498,(R Z7437 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7678,(R u1 Z36 1)⟩,⟨Z919,(R Z5060 u84 84),Z919,Z919⟩,⟨Z1897,(R Z5675 u100 100),Z1897,Z1897⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6934 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z294,(R Z4150 u84 84),Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5158 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2049,Z5800,Z2049,Z2049⟩,⟨Z2828,Z7148,Z2828,Z2828⟩⟩,⟨⟨Z484,(R Z4492 u100 100),Z484,Z484⟩,⟨Z1399,(R (R Z5444 u91 91) u100 100),Z1399,Z1399⟩,⟨Z2224,Z6756,Z2224,Z2224⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7273,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z683,Z4926,Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5569 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2390 126),Z6841,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3548,(R Z7470 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,Z7743,(R u65 Z69 65)⟩,⟨Z975,(R (R Z5092 u84 84) u91 91),Z975,Z975⟩,⟨Z1951,(R (R Z5695 u100 100) u120 120),Z1951,Z1951⟩,⟨Z2633,Z6995,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z324 71),Z4248,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5210 u91 91) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5844 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),(R Z7190 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z549 12),Z4554,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5462 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2245,(R Z6780 u80 80),Z2245,Z2245⟩,⟨Z3375,(R Z7302 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4963 u91 91) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z5601,Z1744,Z1744⟩,⟨Z2434,Z6864,Z2434,Z2434⟩,⟨Z3613,Z7502,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3863,Z7803,(R u12 Z159 12)⟩,⟨Z1054,(R (R Z5115 u84 84) u100 100),Z1054,Z1054⟩,⟨Z1974,(R Z5722 u120 120),Z1974,Z1974⟩,⟨(R u116 Z2694 116),Z7050,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4355 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5253 u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6719,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7209,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z565 12),Z4628,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1582,(R Z5490 u91 91),Z1582,Z1582⟩,⟨Z2269,Z6799,Z2269,Z2269⟩,⟨Z3441,Z7383,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R Z4996 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5632,Z1787,Z1787⟩,⟨(R u64 Z2464 64),Z6888,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3661,Z7557,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7613,(R u65 Z22 65)⟩,⟨Z877,Z5038,Z877,Z877⟩,⟨Z1836,(R Z5661 u100 100),Z1836,Z1836⟩,⟨(R u121 Z2541 121),Z6913,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z4100,Z267,Z267⟩,⟨Z1114,(R Z5141 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5770,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2769 u125 125),(R Z7079 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4470 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R Z5421 u91 91),Z1349,Z1349⟩,⟨Z2207,Z6743,Z2207,Z2207⟩,⟨(R u127 Z3256 127),Z7251,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z647,(R (R Z4906 u84 84) u91 91),Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5526 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2336,Z6824,Z2336,Z2336⟩,⟨Z3505,(R Z7446 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z7693,(R u1 Z41 1)⟩,⟨Z938,(R Z5064 u84 84),Z938,Z938⟩,⟨Z1919,(R Z5680 u100 100),Z1919,Z1919⟩,⟨(R u116 Z2590 116),(R Z6939 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z298,(R Z4166 u84 84),Z298,Z298⟩,⟨(R u7 Z1146 7),(R (R Z5162 u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,(R Z5811 u120 120),Z2055,Z2055⟩,⟨Z2848,Z7159,Z2848,Z2848⟩⟩,⟨⟨Z493,(R (R Z4504 u100 100) u120 120),Z493,Z493⟩,⟨(R u12 Z1404 12),(R (R Z5448 u91 91) u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2233,Z6760,Z2233,Z2233⟩,⟨Z3327,Z7278,Z3327,Z3327⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4932,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1718,(R Z5584 u120 120),Z1718,Z1718⟩,⟨Z2396,Z6845,Z2396,Z2396⟩,⟨Z3575,(R Z7483 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7749,Z88⟩,⟨Z982,(R (R Z5096 u84 84) u91 91),Z982,Z982⟩,⟨Z1957,(R Z5700 u100 100),Z1957,Z1957⟩,⟨(R u116 Z2642 116),Z7018,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4328 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,(R (R Z5219 u91 91) u120 120),Z1195,Z1195⟩,⟨(R u121 Z2119 121),Z5853,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z7194 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4580 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1490,(R Z5468 u91 91),Z1490,Z1490⟩,⟨(R u12 Z2251 12),(R Z6784 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3384,Z7309,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R Z4979 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z5608,Z1757,Z1757⟩,⟨(R u127 Z2439 127),Z6869,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3633,Z7515,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3881,Z7822,(R (R Z189 u76 76) u100 100)⟩,⟨Z1070,(R Z5120 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1981 7),(R Z5735 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z7058,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4362 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5264,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2169,Z6724,Z2169,Z2169⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7217,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z571 12),Z4650,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u127 Z1594 127),(R (R Z5496 u91 91) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6803,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3449,(R Z7400 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),(R Z5000 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5636,Z1805,Z1805⟩,⟨Z2481,Z6892,Z2481,Z2481⟩,⟨Z3675,Z7578,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3696,Z7589,(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z5012,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),(R Z5647 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6897,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4052 u84 84),Z7845,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z5127 u84 84) u100 100),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5750 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7064,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4416,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1316 90),Z5278,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2180,Z6731,Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z7227,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,Z4666,Z620,Z620⟩,⟨(R u64 Z1616 64),(R Z5504 u91 91),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2295,Z6810,Z2295,Z2295⟩,⟨Z3469,(R Z7413 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7639,(R u65 Z28 65)⟩,⟨(R u90 Z895 90),Z5045,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1873,(R Z5667 u100 100),Z1873,Z1873⟩,⟨(R u121 Z2550 121),Z6922,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z285,(R (R Z4130 u84 84) u91 91),Z285,Z285⟩,⟨(R Z1124 u94 94),(R Z5146 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2035,(R Z5786 u120 120),Z2035,Z2035⟩,⟨(R u126 Z2807 126),Z7123,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z436,(R Z4476 u100 100),Z436,Z436⟩,⟨Z1361,(R (R Z5431 u91 91) u100 100),Z1361,Z1361⟩,⟨Z2216,(R Z6749 u80 80),Z2216,Z2216⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7259,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z653,(R Z4914 u84 84),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5539 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2347 u125 125),Z6831,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,(R Z7457 u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,Z7713,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z5069 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z5687 u100 100),Z1924,Z1924⟩,⟨(R u116 Z2602 116),Z6955,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4178 u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5174 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5821,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u127 Z2868 127),Z7175,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z519,Z4524,Z519,Z519⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5454 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2238,Z6766,Z2238,Z2238⟩,⟨Z3351,(R Z7295 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z4953 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5591 u100 100),Z1729,Z1729⟩,⟨(R Z2426 u63 63),Z6852,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,Z7769,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5103 u84 84) u100 100),Z1032,Z1032⟩,⟨Z1965,Z5710,Z1965,Z1965⟩,⟨(R u116 Z2647 116),Z7041,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4342 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1207,Z5243,Z1207,Z1207⟩,⟨(R u121 Z2128 121),(R Z5869 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),(R Z7199 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z558 12),Z4602,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R Z1499 u125 125),(R (R Z5478 u91 91) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,(R Z6789 u80 80),Z2256,Z2256⟩,⟨Z3417,Z7324,Z3417,Z3417⟩⟩,⟨⟨(R u12 Z769 12),(R Z4988 u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1762 u100 100),Z5618,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2446 127),Z6877,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3645,Z7526,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,Z7593,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z5022,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5654 u100 100),Z1822,Z1822⟩,⟨Z2507,Z6903,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4078,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5131 u84 84) u100 100),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5756,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2749,(R Z7071 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z398 1),Z4444,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5295 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z6735,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u116 Z3106 116),Z7240,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z629,Z4688,Z629,Z629⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5518 u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6814,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3493,(R Z7426 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7651,(R u65 Z32 65)⟩,⟨(R u90 Z908 90),(R Z5054 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1893,(R Z5672 u100 100),Z1893,Z1893⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6926,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z291,(R (R Z4143 u84 84) u100 100),Z291,Z291⟩,⟨Z1129,(R (R Z5154 u84 84) u120 120),Z1129,Z1129⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,⟨(R Z2821 u120 120),Z7133,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4485 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1366,(R (R Z5440 u91 91) u120 120),Z1366,Z1366⟩,⟨Z2221,Z6753,Z2221,Z2221⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7268,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4922 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5552,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2384 126),Z6836,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,(R Z7464 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,Z7735,(R u65 Z66 65)⟩,⟨Z971,(R (R Z5089 u84 84) u91 91),Z971,Z971⟩,⟨Z1937,(R Z5691 u100 100),Z1937,Z1937⟩,⟨Z2626,Z6988,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z320 71),(R Z4208 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5187 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨(R u64 Z2887 64),Z7182,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4542 u120 120),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5459 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2242,Z6774,Z2242,Z2242⟩,⟨Z3359,(R Z7299 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R Z4960 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R (R Z5595 u100 100) u120 120),Z1735,Z1735⟩,⟨(R u127 Z2430 127),Z6859,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3595,Z7497,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7798,Z141⟩,⟨Z1046,(R Z5110 u84 84),Z1046,Z1046⟩,⟨Z1971,Z5717,Z1971,Z1971⟩,⟨Z2656,Z7047,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),(R Z4350 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5249 u100 100),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6716 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7204,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z562 12),Z4614,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R Z1577 u63 63),(R Z5486 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u12 Z2260 12),Z6795,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3434,Z7337,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z777 12),(R Z4993 u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1767,Z5625,Z1767,Z1767⟩,⟨Z2461,Z6885,Z2461,Z2461⟩,⟨Z3653,Z7547,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,Z7605,(R u65 Z19 65)⟩,⟨Z859,Z5027,Z859,Z859⟩,⟨Z1829,(R Z5658 u100 100),Z1829,Z1829⟩,⟨(R u57 Z2518 57),Z6909,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨Z1106,(R Z5138 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2013 71),(R Z5765 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2764,(R Z7075 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z418 65),Z4462,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5308,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2196,Z6740,Z2196,Z2196⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7248,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z641,(R Z4722 u120 120),Z641,Z641⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5523 u100 100),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2330,Z6819,Z2330,Z2330⟩,⟨Z3500,(R Z7440 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,Z7689,(R u1 Z38 1)⟩,⟨Z922,(R (R Z5061 u84 84) u100 100),Z922,Z922⟩,⟨Z1899,(R Z5676 u100 100),Z1899,Z1899⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6936 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z295,(R Z4154 u84 84),Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z5159 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z5803,Z2052,Z2052⟩,⟨Z2829,Z7153,Z2829,Z2829⟩⟩,⟨⟨(R u90 Z485 90),(R Z4494 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u12 Z1400 12),(R (R Z5445 u91 91) u100 100),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2225,Z6757,Z2225,Z2225⟩,⟨Z3318,Z7274,Z3318,Z3318⟩⟩,⟨⟨Z685,Z4927,Z685,Z685⟩,⟨(R u65 Z1704 65),Z5570,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),Z6842,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R Z7471 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7744,(R u65 Z70 65)⟩,⟨Z976,(R (R Z5093 u84 84) u91 91),Z976,Z976⟩,⟨Z1952,(R Z5696 u100 100),Z1952,Z1952⟩,⟨(R Z2634 u52 52),Z6996,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4318 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5212 u91 91),Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5847 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),(R Z7191 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4562,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1484,(R Z5464 u91 91),Z1484,Z1484⟩,⟨(R u12 Z2246 12),(R Z6781 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3378,(R Z7303 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R Z4964 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z5604,Z1746,Z1746⟩,⟨(R u127 Z2435 127),Z6865,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3615,Z7503,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3866,Z7804,(R u12 Z161 12)⟩,⟨Z1058,(R Z5117 u84 84),Z1058,Z1058⟩,⟨Z1975,Z5723,Z1975,Z1975⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7052,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4356 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5254 u100 100),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),Z6720,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7211,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z566 12),Z4636,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u127 Z1583 127),(R (R Z5491 u91 91) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2271,Z6800,Z2271,Z2271⟩,⟨Z3443,Z7384,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R Z4997 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5633,Z1788,Z1788⟩,⟨Z2472,Z6889,Z2472,Z2472⟩,⟨Z3663,Z7563,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7614,(R u65 Z23 65)⟩,⟨(R Z885 u26 26),(R Z5039 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1839 u52 52),(R Z5663 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2542 121),Z6918,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z4108,Z268,Z268⟩,⟨Z1115,(R Z5142 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2021 71),(R Z5771 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2770 u125 125),Z7090,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4472 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R Z5424 u91 91),Z1352,Z1352⟩,⟨Z2209,Z6744,Z2209,Z2209⟩,⟨(R u127 Z3257 127),Z7252,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z649,(R Z4907 u84 84),Z649,Z649⟩,⟨(R u1 Z1668 1),(R Z5527 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2342 u125 125),Z6825,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,(R Z7448 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,Z7694,(R u1 Z42 1)⟩,⟨Z940,(R Z5065 u84 84),Z940,Z940⟩,⟨Z1920,(R Z5681 u100 100),Z1920,Z1920⟩,⟨Z2593,(R Z6941 u80 80),Z2593,Z2593⟩⟩,⟨⟨(R u7 Z306 7),(R Z4168 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5163 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z5812,Z2058,Z2058⟩,⟨(R Z2851 u63 63),Z7163,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4506 u100 100),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u12 Z1411 12),(R (R Z5449 u91 91) u100 100),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2234,Z6761,Z2234,Z2234⟩,⟨Z3328,Z7279,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4933,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1723,(R Z5587 u100 100),Z1723,Z1723⟩,⟨Z2401,Z6847,Z2401,Z2401⟩,⟨Z3577,(R Z7485 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,Z7750,(R u7 (R u1 Z89 1) 7)⟩,⟨Z984,(R (R Z5097 u84 84) u91 91),Z984,Z984⟩,⟨Z1960,(R (R Z5702 u100 100) u120 120),Z1960,Z1960⟩,⟨(R u116 Z2643 116),Z7027,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4330 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R Z5220 u91 91),Z1197,Z1197⟩,⟨(R u121 Z2121 121),Z5858,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7195 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z554 12),Z4582,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5469 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2252 12),(R Z6785 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3385,Z7311,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4981,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z5610,Z1758,Z1758⟩,⟨Z2440,Z6870,Z2440,Z2440⟩,⟨Z3635,Z7518,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3899,Z7823,(R (R Z190 u84 84) u100 100)⟩,⟨Z1072,(R Z5121 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z5736,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z7059,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4364 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5266,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2171,Z6725,Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z7219,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z572 12),Z4654,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u127 Z1595 127),(R Z5497 u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2291 u76 76),Z6805,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3451,(R Z7401 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z825 1),Z5003,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1808,Z5639,Z1808,Z1808⟩,⟨Z2482,Z6893,Z2482,Z2482⟩,⟨Z3677,Z7580,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31444 ok31444)
