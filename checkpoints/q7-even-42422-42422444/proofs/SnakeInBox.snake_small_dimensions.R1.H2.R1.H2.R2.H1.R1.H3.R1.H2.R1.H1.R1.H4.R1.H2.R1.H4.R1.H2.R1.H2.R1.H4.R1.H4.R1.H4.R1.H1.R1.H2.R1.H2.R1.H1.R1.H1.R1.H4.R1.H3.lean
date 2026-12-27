import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s21475 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026904286380720152) (lf 90117) (lf 90117)) (node (lf 1008894837687255184) (lf 131949851967574) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436465223) (lf 7305703374689027883040) (lf 5436465223) (lf 5436465223)) (lf 3195179)) (node (node (lf 1400971) (lf 11275124776) (lf 1400971) (lf 1400971)) (node (lf 92919873962120) (lf 7305604282303086018568) (lf 92919873962120) (lf 92919873962120)) (node (lf 12765696389844703002650) (lf 882809987549134910) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424613)) (node (node (lf 84672462880915) (lf 1080962874132316212) (lf 84672462880915) (lf 84672462880915)) (node (lf 797232803100295312) (lf 6051225687487578062860) (lf 797232803100295312) (lf 797232803100295312)) (lf 7047258153) (lf 98965106901044)) (node (node (lf 120407060603027) (lf 125358553464916) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 855765300040679444) (lf 125908377182403) (lf 125908377182403)) (lf 679987) (lf 7527046284777389129752))) (node (node (node (lf 1597575) (lf 10469425180) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 125352782119012) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966972615) (lf 936836690403262496) (lf 14966972615) (lf 14966972615)) (lf 3391803)) (node (node (lf 253969) (lf 112161729380396) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8191102041038283653128) (lf 1417261) (lf 1417261)) (node (lf 123710025195727) (lf 1071964470836527172) (lf 123710025195727) (lf 123710025195727)) (lf 3342703)) (node (node (lf 117110136316053) (lf 14630469686) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309015) (lf 7010501415318493364236) (lf 4228309015) (lf 4228309015)) (lf 7315742797) (lf 13690830859)) (node (node (lf 1279039888305635348) (lf 14630764634) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356253318) (lf 6272631657866327261206) (lf 13356253318) (lf 13356253318)) (lf 3318163) (lf 10200989720))) (node (node (node (lf 10000343173) (lf 8265123215508996046876) (lf 10000343173) (lf 10000343173)) (node (lf 96218610196643) (lf 909815093511405600) (lf 96218610196643) (lf 96218610196643)) (node (lf 132506252353741) (lf 999889284209819684) (lf 132506252353741) (lf 132506252353741)) (lf 3195211)) (node (node (lf 1433759) (lf 8412697176895033917484) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 7674728314962298044424) (lf 1433647) (lf 1433647)) (lf 15101206689) (lf 3441021)) (node (node (lf 711652314142883974) (lf 1026943867054456886) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 104466155389082) (lf 8191246158425383026700) (lf 104466155389082) (lf 104466155389082)) (lf 69826438324303) (lf 1032203)) (node (node (lf 2080595991) (lf 954875278034370636) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 7674728322658879438870) (lf 1663051) (lf 1663051)) (lf 3178773) (lf 10201382936))) (node (node (node (lf 1630343) (lf 7527046293573482151976) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 7305541231908302716936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531287650685190164) (lf 8781650069469870669862) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3408215)) (node (node (lf 11879456909) (lf 125356405981236) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 6272559594774731063308) (lf 12819226795) (lf 12819226795)) (lf 57731273482279) (lf 837753102903230488)) (node (node (lf 10268893333) (lf 8855355991966666555450) (lf 10268893333) (lf 10268893333)) (node (lf 12819316910) (lf 6051252713483388846100) (lf 12819316910) (lf 12819316910)) (lf 62129856716849) (lf 8412417942723020161048)) (node (node (lf 8191210140627843104918) (lf 1026937271729553492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1679437) (lf 720660609754202138) (lf 1679437) (lf 1679437)) (lf 3473693) (lf 954846692342661144)))) (node (node (node (node (lf 286731) (lf 8855491081263790243864) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1026940570264436826) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 7231979448788838760480) (lf 6375989323) (lf 6375989323)) (lf 3522861)) (node (node (lf 42334217805837) (lf 8412670153098246389800) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 7231844327605877866504) (lf 58827831877675) (lf 58827831877675)) (node (lf 14899962010) (lf 8781541996272953114686) (lf 14899962010) (lf 14899962010)) (lf 3359079)) (node (node (lf 46732801155093) (lf 8634058110177997701172) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026295952) (lf 7231817308207136849932) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 61030076604459) (lf 1105974)) (node (node (lf 120409073901723) (lf 14228111444) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182341) (lf 936830093333495828) (lf 125908377182341) (lf 125908377182341)) (lf 958517) (lf 8264916047727113371672))) (node (node (node (lf 1597587) (lf 10469687324) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 1080992560946430054) (lf 125905424130181) (lf 125905424130181)) (node (lf 6510223439) (lf 6494001601647080685604) (lf 6510223439) (lf 6510223439)) (lf 3244351)) (node (node (lf 81605370723245044590002182) (lf 123156845821996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 7674611221371986198536) (lf 26941055082509) (lf 26941055082509)) (node (lf 123160269373598) (lf 999907975907491910) (lf 123160269373598) (lf 123160269373598)) (lf 3457393)) (node (node (lf 7822122132367603810436) (lf 15704342582) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421721) (lf 7010528436916257636364) (lf 3691421721) (lf 3691421721)) (lf 7584194605) (lf 1138774)) (node (node (lf 10805813403) (lf 131956428636256) (lf 10805813403) (lf 10805813403)) (node (lf 4765294601) (lf 8191102048734865047574) (lf 4765294601) (lf 4765294601)) (lf 3211529) (lf 1026904284635512856))) (node (node (node (lf 11074117765) (lf 8412724189696705167388) (lf 11074117765) (lf 11074117765)) (node (lf 95668787273862) (lf 855777395541000234) (lf 95668787273862) (lf 95668787273862)) (node (lf 1008921229322190992) (lf 8191147093527231856678) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3342667)) (node (node (lf 1187857) (lf 8634103141776224976940) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 8191246156226359771144) (lf 7449485359) (lf 7449485359)) (lf 7181492323) (lf 3359103)) (node (node (lf 86871553228934) (lf 125352782102582) (lf 86871553228934) (lf 86871553228934)) (node (lf 1482925) (lf 6493929535256949604372) (lf 1482925) (lf 1482925)) (lf 110621361578709332299202606) (lf 1026937272333533268)) (node (node (lf 6375596055) (lf 8634085144969901506636) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 8191246163922941165590) (lf 120410416455883) (lf 120410416455883)) (lf 3211543) (lf 7822338305145354944536))) (node (node (node (lf 92919001391241) (lf 774711503340535848) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046766629) (lf 5903624711100845686792) (lf 7046766629) (lf 7046766629)) (node (lf 1540282755446358086) (lf 8191210146121038413866) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3359067)) (node (node (lf 14026940553) (lf 12080627764) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 7305577262904345001996) (lf 16040583343) (lf 16040583343)) (lf 61029808136231) (lf 83571944112152)) (node (node (lf 88520954912905) (lf 8412724206189379584058) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 7305631310497920057364) (lf 5033730115) (lf 5033730115)) (lf 13577312604388730732592) (lf 702645113209454616)) (node (node (lf 53328528777233) (lf 8855491114249139077204) (lf 53328528777233) (lf 53328528777233)) (node (lf 12249124496039062568972) (lf 855768598575562778) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3211553) (lf 83569729519640)))) (node (node (node (node (lf 548899) (lf 756690505076899868) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 1026943867188707424) (lf 93469629776035) (lf 93469629776035)) (node (lf 7449862223) (lf 855771897110446112) (lf 7449862223) (lf 7449862223)) (lf 3260721)) (node (node (lf 112710479126669) (lf 8855464068462118993960) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 720650714149552136) (lf 129205167038635) (lf 129205167038635)) (node (lf 1826911) (lf 936853183077679166) (lf 1826911) (lf 1826911)) (lf 3359083)) (node (node (lf 83418980732527781374738436) (lf 8634103146174271488052) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 6051252709085342334988) (lf 3959873587) (lf 3959873587)) (lf 131407411765419) (lf 9060401206)) (node (node (lf 8043618172539944263818) (lf 835670) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1026937276495052932) (lf 7305604289999667413014) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1007675) (lf 8855211858086892765208))) (node (node (node (lf 872488965) (lf 128653330300956) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 738667312554737676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192781) (lf 765702103586127908) (lf 62128917192781) (lf 62128917192781)) (lf 3547567)) (node (node (lf 1433745) (lf 131952938975276) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 792708308187611144) (lf 11611234469) (lf 11611234469)) (lf 1843297) (lf 3506547)) (node (node (lf 7822230220957885309060) (lf 112157031759926) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 7231979437793722482700) (lf 1531963) (lf 1531963)) (lf 1957999) (lf 15033171975)) (node (node (lf 10805813397) (lf 131956697071716) (lf 10805813397) (lf 10805813397)) (node (lf 7047094341) (lf 7010555464011580047382) (lf 7047094341) (lf 7047094341)) (lf 3178765) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 1026906483793362972) (lf 13221798021) (lf 13221798021)) (node (lf 2751782949) (lf 936857581996605510) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069898653840) (lf 8191210143922015158310) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3342673)) (node (node (lf 2214731785) (lf 1053936879261270060) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 936823496263729160) (lf 4228243495) (lf 4228243495)) (lf 107598678076771388835266596) (lf 3473791)) (node (node (lf 18143619768329) (lf 128651317035062) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 675621314945531924) (lf 1564735) (lf 1564735)) (lf 131957436268750) (lf 6346382606463792283672)) (node (node (lf 12819112095) (lf 1053954470105104460) (lf 12819112095) (lf 12819112095)) (node (lf 129207314784459) (lf 936831192845123606) (lf 129207314784459) (lf 129207314784459)) (lf 3162395) (lf 918817893713018904))) (node (node (node (lf 756688309476966532) (lf 92365822279720) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 57727649128457) (lf 5903633718300100444168) (lf 57727649128457) (lf 57727649128457)) (node (lf 1843413) (lf 8191210149419573297200) (lf 1843413) (lf 1843413)) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 8633995059783214399540) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494582086001678942224) (lf 666609717644263436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13208364209916567142438) (lf 83571944243224)) (node (node (lf 720660063086346376) (lf 116561923440716) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624729795) (lf 6494001592850987663380) (lf 13624729795) (lf 13624729795)) (lf 132507124760752) (lf 756688306053644312)) (node (node (lf 10625756950164884619280) (lf 119853613269078) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713566560397) (lf 7674737332057157451802) (lf 112713566560397) (lf 112713566560397)) (lf 3195173) (lf 8412697165899917639704)))) (node (node (node (node (lf 1335429) (lf 8412490002516081475612) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 123153758863456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040730831) (lf 7674737335355692335136) (lf 16040730831) (lf 16040730831)) (lf 3227961)) (node (node (lf 7527046280383705464964) (lf 8412526040109193527340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 6494001586253917896712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 69825364451415) (lf 8191246189211708604484) (lf 69825364451415) (lf 69825364451415)) (lf 3162479)) (node (node (lf 117108525670547) (lf 102263037575222) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363716796102272647188) (lf 7305631306099873546252) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15772237994) (lf 12483387450)) (node (node (lf 18143888236565) (lf 123159932829786) (lf 18143888236565) (lf 18143888236565)) (node (lf 6912925767) (lf 7010483406417541988374) (lf 6912925767) (lf 6912925767)) (lf 1720444884832075870) (lf 810731501582188568))) (node (node (node (lf 1409392645) (lf 981870486714236956) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 855766400424722454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553901350691461298487312) (lf 7305766427282834440228) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3342663)) (node (node (lf 1695883) (lf 8855355984270085161004) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 8191210127429340741640) (lf 97318390243469) (lf 97318390243469)) (lf 1585320401457250336) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 1080980466318344246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 7305793435686459179020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 69826572574799) (lf 1106022)) (node (node (lf 2214846491) (lf 1032294) (lf 2214846491) (lf 2214846491)) (node (lf 1477237857751449668) (lf 7674701301061115166742) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 3244303) (lf 10201251864))) (node (node (node (lf 581639) (lf 1053928081826037788) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 1071978764957499486) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 8191246172719034187814) (lf 1744981) (lf 1744981)) (lf 3473749)) (node (node (lf 5436088337) (lf 116560312827956) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 5682263784414951669772) (lf 11879702695) (lf 11879702695)) (lf 15369535652) (lf 756688309341978648)) (node (node (lf 2214797333) (lf 123157785346106) (lf 2214797333) (lf 2214797333)) (node (lf 11732412989545260630046) (lf 7231817312605183361044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407344681134) (lf 7526974227183351070744)) (node (node (lf 14966579355) (lf 116556688965716) (lf 14966579355) (lf 14966579355)) (node (lf 8634004080183119200394) (lf 7010483408616565243930) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293467) (lf 8043735262827291246616))) (node (node (node (lf 352267) (lf 11274993704) (lf 352267) (lf 352267)) (node (lf 97318121824393) (lf 7674521149379438624776) (lf 97318121824393) (lf 97318121824393)) (node (lf 15034122392) (lf 7305793463174249873470) (lf 15034122392) (lf 15034122392)) (lf 3490145)) (node (node (lf 1812127763) (lf 954862085505450036) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 6272568601973985820684) (lf 132503030849705) (lf 132503030849705)) (lf 7584161895) (lf 1080956277062172683)) (node (node (lf 85232590831888008332066826) (lf 131955086458956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6778691653) (lf 792714905257377812) (lf 6778691653) (lf 6778691653)) (lf 958547) (lf 756688308737998872)) (node (node (lf 8264866511433774596240) (lf 125351171489878) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 112713499443340) (lf 7010510433512864399392) (lf 112713499443340) (lf 112713499443340)) (lf 3260711) (lf 1008889887871205400))))) (node (node (node (node (node (lf 155653) (lf 1053925882802782232) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8412724223781565628506) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 7674638256163890004000) (lf 6376005711) (lf 6376005711)) (lf 3244331)) (node (node (lf 1663115) (lf 131952670539816) (lf 1663115) (lf 1663115)) (node (lf 96768366002312) (lf 7674539163777948139528) (lf 96768366002312) (lf 96768366002312)) (node (lf 12765696389844702937114) (lf 7674737351848366751806) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3457381)) (node (node (lf 1220629) (lf 98964502921268) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 6125012663782550487052) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 7584161833) (lf 981883683873701940)) (node (node (lf 120409073885339) (lf 14227914836) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377247941) (lf 882786897804951572) (lf 125908377247941) (lf 125908377247941)) (lf 13651140117477859147826) (lf 7822194189957278826520))) (node (node (node (lf 1204363) (lf 85767678771228) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 8855491123045232099428) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040714439) (lf 8781587015776552484896) (lf 16040714439) (lf 16040714439)) (lf 3506491)) (node (node (lf 385041) (lf 116559775957036) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 747672311913824264) (lf 26941055131685) (lf 26941055131685)) (node (lf 123710025195679) (lf 8191291226307494019142) (lf 123710025195679) (lf 123710025195679)) (lf 3375473)) (node (node (lf 117110136348821) (lf 15033172022) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 738667311682322444) (lf 3691307031) (lf 3691307031)) (lf 7315742765) (lf 14227767307)) (node (node (lf 1279039888305635340) (lf 125359358771296) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13826056326) (lf 6493992586751244533782) (lf 13826056326) (lf 13826056326)) (lf 3350935) (lf 954846689523843096))) (node (node (node (lf 11074084997) (lf 8412697168098940895260) (lf 11074084997) (lf 11074084997)) (node (lf 783718705347707014) (lf 936836691275677728) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 132505178579089) (lf 7010528451209908797478) (lf 132505178579089) (lf 132505178579089)) (lf 3244363)) (node (node (lf 1695903) (lf 8634058105779951190060) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 882780300735184904) (lf 3288719403) (lf 3288719403)) (lf 123709957996704) (lf 3473789)) (node (node (lf 711652314142883974) (lf 1053965465221333046) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1532085) (lf 891789699013197836) (lf 1532085) (lf 1532085)) (lf 69826438291535) (lf 1138814)) (node (node (lf 4228112411) (lf 8634031101774372962380) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 882787997316579350) (lf 58829979623499) (lf 58829979623499)) (lf 3195157) (lf 128653061865496))) (node (node (node (lf 1122313) (lf 774711500656181288) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 630578721601978376) (lf 3288670245) (lf 3288670245)) (node (lf 14295802005) (lf 7010555475006696325162) (lf 14295802005) (lf 14295802005)) (lf 3424599)) (node (node (lf 14026940557) (lf 12080431156) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 6493920523659648335884) (lf 16040452267) (lf 16040452267)) (lf 61029942616135) (lf 10201653272)) (node (node (lf 88520954929289) (lf 918836587021303866) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819316894) (lf 6125039689778361270292) (lf 12819316894) (lf 12819316894)) (lf 62129454063665) (lf 702645111598841880)) (node (node (lf 1318945) (lf 1053958868151615572) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 7010510430214329516058) (lf 42336231399437) (lf 42336231399437)) (lf 3490077) (lf 981868287690981400)))) (node (node (node (node (lf 548875) (lf 1080947481909264408) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 119855223980122) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 7305766425083811184672) (lf 7449731147) (lf 7449731147)) (lf 3178801)) (node (node (lf 80999653353768227677749252) (lf 1008898681950879784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 7305631303900850290696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122060489179290) (lf 8191264200311683235902) (lf 122060489179290) (lf 122060489179290)) (lf 3408231)) (node (node (lf 46731190509573) (lf 981883683269722164) (lf 46731190509573) (lf 46731190509573)) (node (lf 1080961228892078224) (lf 7305604284502109274124) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 109412288176133265261609034) (lf 442379)) (node (node (lf 120409073868947) (lf 14630469718) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026937276964839618) (lf 5903651740395191353366) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1040507) (lf 8412490000317058220056))) (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 747672312786239496) (lf 125906229502117) (lf 125906229502117)) (node (lf 7583965263) (lf 8191102056431446442020) (lf 7583965263) (lf 7583965263)) (lf 3277119)) (node (node (lf 1187979) (lf 125355869110316) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786243596) (lf 765686710423339016) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008928926708908190) (lf 8781650087062056714310) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3482023)) (node (node (lf 7822230220957885309074) (lf 16107044918) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691323417) (lf 765688909446594572) (lf 3691323417) (lf 3691323417)) (lf 7315693645) (lf 14630469639)) (node (node (lf 10537361557) (lf 15033417824) (lf 10537361557) (lf 10537361557)) (node (lf 7047094343) (lf 747680008495218710) (lf 7047094343) (lf 7047094343)) (lf 3227913) (lf 83569729257496))) (node (node (node (lf 13221601413) (lf 1008892085283848220) (lf 13221601413) (lf 13221601413)) (node (lf 95668720124038) (lf 96764875833392) (lf 95668720124038) (lf 95668720124038)) (node (lf 1080978823360118928) (lf 792724800862027814) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3391821)) (node (node (lf 1140957193) (lf 8855464070661142249516) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 891787499989942280) (lf 3154468903) (lf 3154468903)) (lf 57731139018789) (lf 3383707)) (node (node (lf 1253401) (lf 128649974825014) (lf 1253401) (lf 1253401)) (node (lf 1482909) (lf 7010438369321756573716) (lf 1482909) (lf 1482909)) (lf 110621361574202983892762670) (lf 123154362794070)) (node (node (lf 6375858207) (lf 8634103159368411021388) (lf 6375858207) (lf 6375858207)) (node (lf 129206509478091) (lf 891795196571336726) (lf 129206509478091) (lf 129206509478091)) (lf 3227927) (lf 918817892639277080))) (node (node (node (lf 6198790635083801870468) (lf 98967321215016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 7010429355525432049672) (lf 57727112224777) (lf 57727112224777)) (node (lf 1540282755446358038) (lf 855777394668585002) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3391835)) (node (node (lf 11879587985) (lf 7822338320538517733428) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 7453151215494289850380) (lf 1450033) (lf 1450033)) (lf 13208364209916567371846) (lf 981868290979348504)) (node (node (lf 10805780629) (lf 8634085135074296856634) (lf 10805780629) (lf 10805780629)) (node (lf 5033746499) (lf 7674566191972782178324) (lf 5033746499) (lf 5033746499)) (lf 132507191877809) (lf 756688303906160664)) (node (node (lf 10625473221738958618640) (lf 1053958869493825620) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12249124497688531337228) (lf 7305793443383040573466) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3244321) (lf 1080947480969527320)))) (node (node (node (node (lf 1106053) (lf 8264898035527627112476) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 8634103170363527299168) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 7305793446681575456800) (lf 14027448523) (lf 14027448523)) (lf 3309873)) (node (node (lf 112711552966797) (lf 1080956277062680616) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 6125057697579801018376) (lf 102816082649251) (lf 102816082649251)) (node (lf 53332690034775) (lf 999903577860980798) (lf 53332690034775) (lf 53332690034775)) (lf 3391851)) (node (node (lf 83418980840614172431630340) (lf 1026919679543509044) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 6125039685380314759180) (lf 1482805) (lf 1482805)) (lf 15973834954) (lf 123154362794038)) (node (node (lf 8043618171440365453450) (lf 15704342614) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276964839556) (lf 7674539171474529533974) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1007725) (lf 774702707247513624))) (node (node (node (lf 1409359877) (lf 10470015004) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 792710508083281932) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 7010555471708161441828) (lf 7584096337) (lf 7584096337)) (lf 3227975)) (node (node (lf 1695889) (lf 11543756844) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 7231979435594699227144) (lf 95119232770189) (lf 95119232770189)) (lf 53332689952801) (lf 3252619)) (node (node (lf 1237015) (lf 1080976068271767606) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 7305766414088694906892) (lf 34638576050203) (lf 34638576050203)) (lf 62129856929895) (lf 15033491552)) (node (node (lf 10805813389) (lf 15301853284) (lf 10805813389) (lf 10805813389)) (node (lf 5436383241) (lf 792716004769005590) (lf 5436383241) (lf 5436383241)) (lf 3244301) (lf 8412553050711841521688))) (node (node (node (lf 73735) (lf 8634103132980131954716) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 936859781019861066) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 855775195645329446) (lf 5839167571) (lf 5839167571)) (lf 3375445)) (node (node (lf 3288473609) (lf 12080037940) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 999873891047030792) (lf 7449468967) (lf 7449468967)) (lf 107598678076773038304034852) (lf 3506559)) (node (node (lf 2214797335) (lf 131949851967542) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 6051225691885624573972) (lf 69823216705591) (lf 69823216705591)) (lf 131957436268718) (lf 6641530511643681980440)) (node (node (lf 14966595743) (lf 1080976069211586636) (lf 14966595743) (lf 14966595743)) (node (lf 120410416439491) (lf 1071939182069088278) (lf 120410416439491) (lf 120410416439491)) (lf 3195163) (lf 8855355973274968883224))) (node (node (node (lf 756688309946753158) (lf 92367432892456) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7046766601) (lf 7010438362724686807048) (lf 7046766601) (lf 7046766601)) (node (lf 15101239449) (lf 855780693203468336) (lf 15101239449) (lf 15101239449)) (lf 3375457)) (node (node (lf 1204243) (lf 918833288486420532) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 8781316788803793485836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 62129454243941) (lf 83572212875288)) (node (node (lf 1269787) (lf 13690912844) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7010510426915794632724) (lf 1613893) (lf 1613893)) (lf 132507124760752) (lf 8264898033328603856920)) (node (node (lf 88521357631641) (lf 1080983764853276758) (lf 88521357631641) (lf 88521357631641)) (node (lf 114912724033677) (lf 8191246166121964421146) (lf 114912724033677) (lf 114912724033677)) (lf 3162407) (lf 981868288496320536)))) (node (node (node (node (lf 1597573) (lf 8633850931400998748188) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1053965466563592288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 8191246169420499304480) (lf 13893198023) (lf 13893198023)) (lf 3277113)) (node (node (lf 7527046286980976582794) (lf 8633886968994110799916) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 7010510420318724866056) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 69825364418639) (lf 891820485338775620) (lf 69825364418639) (lf 69825364418639)) (lf 3260783)) (node (node (lf 117110136283283) (lf 13690830902) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 7674566187574735667212) (lf 12148056213) (lf 12148056213)) (lf 130857655943338) (lf 981886982677020730)) (node (node (lf 18143888236557) (lf 125358956118106) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 7305631311597431685142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1720444884832075838) (lf 8264952076524132401176))) (node (node (node (lf 2483200005) (lf 1008892084881113116) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 936831193717538838) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085573325) (lf 855774096133701668) (lf 123709085573325) (lf 123709085573325)) (lf 3408201)) (node (node (lf 1302663) (lf 8412670155297269645356) (lf 1302663) (lf 1302663)) (node (lf 11879686285) (lf 855758702970912776) (lf 11879686285) (lf 11879686285)) (lf 193520556703776) (lf 3375485)) (node (node (lf 84023517546408279848181766) (lf 116556688949302) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325099) (lf 7674728317161321299980) (lf 12819325099) (lf 12819325099)) (lf 69826572574767) (lf 835595)) (node (node (lf 2214846487) (lf 131957099724906) (lf 2214846487) (lf 2214846487)) (node (lf 1477224662940811272) (lf 8191210135125922136086) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 3260687) (lf 119856968712216))) (node (node (node (lf 1122439) (lf 1080949679992913948) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 5460866824533992112136) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531287650685304900) (lf 891803992664358950) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3490133)) (node (node (lf 5436219409) (lf 12080300084) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 5903624713299868942348) (lf 12819243183) (lf 12819243183)) (lf 15369535652) (lf 810731499300257803)) (node (node (lf 1677893641) (lf 125356808634426) (lf 1677893641) (lf 1677893641)) (node (lf 11732696719070564040734) (lf 7305604288900155785236) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1974385) (lf 7822122132363240767512)) (node (node (lf 12819095703) (lf 8265123246295321624660) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478226456714) (lf 7231844337501482516506) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3375389) (lf 8412670144302153367576))) (node (node (node (lf 614411) (lf 119858042454056) (lf 614411) (lf 614411)) (node (lf 97318121808009) (lf 8191029983444245594120) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794139) (lf 7453367415764194721854) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 10134659219) (lf 981883680853770292) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 6493929530858903093260) (lf 132503030833321) (lf 132503030833321)) (lf 7047274537) (lf 11543085063)) (node (node (lf 85232590957989897410068490) (lf 14227783764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 7231979442191768993812) (lf 55531042086981) (lf 55531042086981)) (lf 1007715) (lf 774702702415675416)) (node (node (lf 1008894837821505688) (lf 125352782102614) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114362968211596) (lf 7305658338692754096160) (lf 114362968211596) (lf 114362968211596)) (lf 3309863) (lf 1026904284770107416))))) (node (node (node (node (node (lf 286725) (lf 1080947480969658392) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8855446081551400173658) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 792721502327144480) (lf 7449747535) (lf 7449747535)) (lf 3260715)) (node (node (lf 1155085) (lf 11275321384) (lf 1155085) (lf 1155085)) (node (lf 96768365985928) (lf 693629116385280008) (lf 96768365985928) (lf 96768365985928)) (node (lf 122610245001371) (lf 8191246185913173721150) (lf 122610245001371) (lf 122610245001371)) (lf 3506533)) (node (node (lf 29139004497941) (lf 8265123228703135580212) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855234388183685070992) (lf 6272586616372495335436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1925227) (lf 98965107228724)) (node (node (lf 102815008776339) (lf 128657088397396) (lf 102815008776339) (lf 102815008776339)) (node (lf 117111747289221) (lf 7674737328758622568468) (lf 117111747289221) (lf 117111747289221)) (lf 958565) (lf 774702704563159064))) (node (node (node (lf 1335435) (lf 102265050841116) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 1053967665586847844) (lf 99517145063557) (lf 99517145063557)) (node (lf 16040845519) (lf 999887085186564128) (lf 16040845519) (lf 16040845519)) (lf 3522875)) (node (node (lf 647185) (lf 11543429164) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8781397851398063046664) (lf 26941055131661) (lf 26941055131661)) (node (lf 123160269373646) (lf 936857581124190278) (lf 123160269373646) (lf 123160269373646)) (lf 3408241)) (node (node (lf 117110136283269) (lf 15301640246) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 7010510422517748121612) (lf 34638307581975) (lf 34638307581975)) (lf 7584194661) (lf 1106006)) (node (node (lf 1279038238836817932) (lf 15033221216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5436399685) (lf 7010510428015306260502) (lf 5436399685) (lf 5436399685)) (lf 3482023) (lf 83568655515672))) (node (node (node (lf 13221568645) (lf 8634058096983858167836) (lf 13221568645) (lf 13221568645)) (node (lf 783718705347707014) (lf 87968782811168) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 132506252353681) (lf 7010555472807673069606) (lf 132506252353681) (lf 132506252353681)) (lf 3260747)) (node (node (lf 1695919) (lf 8412724198492798189612) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 7453376393276635529224) (lf 3288719399) (lf 3288719399)) (lf 6913040483) (lf 3506557)) (node (node (lf 83573018345606) (lf 123153758814262) (lf 83573018345606) (lf 83573018345606)) (node (lf 1532077) (lf 936825695286984716) (lf 1532077) (lf 1532077)) (lf 69826438291503) (lf 954875280248963148)) (node (node (lf 6375596059) (lf 8855392030659290234956) (lf 6375596059) (lf 6375596059)) (node (lf 99740291179273090748661770) (lf 7453376400973216923670) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227925) (lf 131951596797976))) (node (node (node (lf 2751668233) (lf 8264916056523206393896) (lf 2751668233) (lf 2751668233)) (node (lf 26940786647049) (lf 5534689829625983565832) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295793812) (lf 792726999885283370) (lf 14295793812) (lf 14295793812)) (lf 3473751)) (node (node (lf 10805715081) (lf 128654940913716) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 7010429357724455305228) (lf 12819226791) (lf 12819226791)) (lf 61029942616103) (lf 10200743947)) (node (node (lf 10805780631) (lf 8412670162993851039802) (lf 10805780631) (lf 10805780631)) (node (lf 105015844126878) (lf 7010483405318030360596) (lf 105015844126878) (lf 105015844126878)) (lf 13577312605488510992464) (lf 8633778871607937433624)) (node (node (lf 53328528793629) (lf 1080980466318491732) (lf 53328528793629) (lf 53328528793629)) (node (lf 12249124497688531386436) (lf 7305658335394219212826) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3522845) (lf 1008889885857857560)))) (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1053962168028708954) (lf 11476967587) (lf 11476967587)) (node (lf 6375989319) (lf 7674701306558673305632) (lf 6375989319) (lf 6375989319)) (lf 3211569)) (node (node (lf 81000833945388945089052676) (lf 1008898683964227624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 7674566185375712411656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698496154) (lf 909831585313407038) (lf 14698496154) (lf 14698496154)) (lf 3424615)) (node (node (lf 46732801187861) (lf 8634085131775761973300) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 7674539165976971395084) (lf 3691421747) (lf 3691421747)) (lf 109412288176133265261609002) (lf 1138742)) (node (node (lf 6862900449933387776138) (lf 15033172054) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 954875284410613892) (lf 6493947550754970746902) (lf 954875284410613892) (lf 954875284410613892)) (lf 1007723) (lf 774702705636900888))) (node (node (node (lf 7158066364012550996100) (lf 125354795368476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 74774643277832) (lf 125906229436549) (lf 125906229436549)) (node (lf 6510223437) (lf 747687705076613156) (lf 6510223437) (lf 6510223437)) (lf 3309887)) (node (node (lf 1187975) (lf 11543560236) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 7010555456314998652936) (lf 97318390292645) (lf 97318390292645)) (node (lf 123160269275294) (lf 999913473465630800) (lf 123160269275294) (lf 123160269275294)) (lf 3359091)) (node (node (lf 7822230218758660702340) (lf 1032246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557105689) (lf 7010555458514021908492) (lf 3557105689) (lf 3557105689)) (lf 7315693613) (lf 14630469643)) (node (node (lf 10537361549) (lf 15301656676) (lf 10537361549) (lf 10537361549)) (node (lf 5436399625) (lf 6494019608349008805910) (lf 5436399625) (lf 5436399625)) (lf 3260681) (lf 1080947480969265176))) (node (node (node (lf 11074183301) (lf 8634085118581622439964) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 96765278486576) (lf 1384489) (lf 1384489)) (node (lf 8855446076609906966672) (lf 7231979452087373643814) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3457357)) (node (node (lf 2214731789) (lf 1026915281496997932) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 8781541966586139164680) (lf 4228243499) (lf 4228243499)) (lf 107598678076773038304280644) (lf 3408255)) (node (node (lf 18143619768341) (lf 131948912361526) (lf 18143619768341) (lf 18143619768341)) (node (lf 1417373) (lf 7305586274501646270484) (lf 1417373) (lf 1417373)) (lf 132507192090831) (lf 9060532310)) (node (node (lf 10805829787) (lf 8855464088253328293964) (lf 10805829787) (lf 10805829787)) (node (lf 120410282221763) (lf 8781541974282720559126) (lf 120410282221763) (lf 120410282221763)) (lf 3277079) (lf 8043699234030272217112))) (node (node (node (lf 684626317392527492) (lf 11274731560) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288670217) (lf 7305577260705321746440) (lf 3288670217) (lf 3288670217)) (node (lf 1540278906820018198) (lf 8781505956480817807402) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3440987)) (node (node (lf 14027071633) (lf 8412634130898297126964) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 7674512144379207122956) (lf 62125695672361) (lf 62125695672361)) (lf 13208364209916567371814) (lf 1008889888743620632)) (node (node (lf 10268876937) (lf 8855464078357723643962) (lf 10268876937) (lf 10268876937)) (node (lf 13356277955) (lf 720657311219318804) (lf 13356277955) (lf 13356277955)) (lf 16175186128) (lf 92369177608216)) (node (node (lf 87046200935750735069642768) (lf 1080980467258097748) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912724082885) (lf 7674728324857902694426) (lf 114912724082885) (lf 114912724082885)) (lf 3277089) (lf 83571340132376)))) (node (node (node (node (lf 1138821) (lf 756690507761254428) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 1026943868799320160) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448519) (lf 7674728328156437577760) (lf 14027448519) (lf 14027448519)) (lf 3424565)) (node (node (lf 6346382602072256233604) (lf 98967589650476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 7305649318299359805448) (lf 129205167055019) (lf 129205167055019)) (node (lf 69825498701915) (lf 1071961172301643838) (lf 69825498701915) (lf 69825498701915)) (lf 3441003)) (node (node (lf 86321931657363) (lf 1053941277307781172) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187605) (lf 7010483400919983849484) (lf 3557187605) (lf 3557187605)) (lf 15973834922) (lf 9060532278)) (node (node (lf 8043618172539877081226) (lf 16107044950) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 8781343815899115896854) (lf 1630279) (lf 1630279)) (lf 208915397509228) (lf 810731499434704920))) (node (node (node (lf 2483101701) (lf 8265096193911231774748) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 76973666533388) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223377) (lf 792723701350400036) (lf 6510223377) (lf 6510223377)) (lf 3260743)) (node (node (lf 1302667) (lf 8412634126500250615852) (lf 1302667) (lf 1302667)) (node (lf 11611234445) (lf 7305766411889671651336) (lf 11611234445) (lf 11611234445)) (lf 193520556818512) (lf 3449251)) (node (node (lf 47832447000599) (lf 116554004594742) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751532957909034) (lf 8191210129628363997196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 69826572574827) (lf 15033171979)) (node (node (lf 720662262378037388) (lf 15704342630) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7046995977) (lf 7231979443291280621590) (lf 7046995977) (lf 7046995977)) (lf 3162383) (lf 837753100420202520))) (node (node (node (lf 188423) (lf 8855464061865049227292) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 999913474338046032) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107603027) (lf 8781505954281794551846) (lf 6107603027) (lf 6107603027)) (lf 3391829)) (node (node (lf 5435957257) (lf 1026919677798301748) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 1071931485487693832) (lf 7449600047) (lf 7449600047)) (lf 1876164) (lf 3539327)) (node (node (lf 1677910025) (lf 116560715481146) (lf 1677910025) (lf 1677910025)) (node (lf 69823216705567) (lf 6125012668180596998164) (lf 69823216705567) (lf 69823216705567)) (lf 1080995317913600174) (lf 6862891440528599253016)) (node (node (lf 10671579287) (lf 981901273039814740) (lf 10671579287) (lf 10671579287)) (node (lf 129207314768067) (lf 6051252716781923729434) (lf 129207314768067) (lf 129207314768067)) (lf 3244315) (lf 918817895323631640))) (node (node (node (lf 106507) (lf 102265856147496) (lf 106507) (lf 106507)) (node (lf 97318121824421) (lf 7231799291609604079624) (lf 97318121824421) (lf 97318121824421)) (node (lf 1745049) (lf 891809490222497840) (lf 1745049) (lf 1745049)) (lf 3408225)) (node (node (lf 1543675923) (lf 8412670159695316156468) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 5903633720499123699724) (lf 97318524526761) (lf 97318524526761)) (lf 7047274597) (lf 10469212171)) (node (node (lf 50031738724379) (lf 125358016593996) (lf 50031738724379) (lf 50031738724379)) (node (lf 5704884293) (lf 747678908983590932) (lf 5704884293) (lf 5704884293)) (lf 16174940336) (lf 756688307127386136)) (node (node (lf 88521223381137) (lf 1026943867054456918) (lf 88521223381137) (lf 88521223381137)) (node (lf 114362968260804) (lf 891797395594592282) (lf 114362968260804) (lf 114362968260804)) (lf 3211559) (lf 8855419023669752184856)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 1080987064327864416) (lf 99517145063587) (lf 99517145063587)) (node (lf 14966972619) (lf 891800694129475616) (lf 14966972619) (lf 14966972619)) (lf 3309881)) (node (node (lf 7527046286980775231620) (lf 11543167020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 7305658325498614562824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 69825364418591) (lf 936856481612562500) (lf 69825364418591) (lf 69825364418591)) (lf 3285391)) (node (node (lf 99516071190661) (lf 14227767350) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148048020) (lf 8191075021639542636556) (lf 12148048020) (lf 12148048020)) (lf 7584194667) (lf 1008908580441292858)) (node (node (lf 15944730714125) (lf 14630568026) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263053914246) (lf 8191075027137100775446) (lf 113263053914246) (lf 113263053914246)) (lf 1720444884831944766) (lf 810731504266543128))) (node (node (node (lf 4630814725) (lf 1080949679992782876) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 936833392740794394) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132505178595533) (lf 7674737337554715590692) (lf 132505178595533) (lf 132505178595533)) (lf 3457353)) (node (node (lf 1433735) (lf 954857685848326188) (lf 1433735) (lf 1433735)) (node (lf 11611185293) (lf 8781505937789120135176) (lf 11611185293) (lf 11611185293)) (lf 15101321425) (lf 3391869)) (node (node (lf 84023517546408279781031942) (lf 8456421430) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550758555) (lf 882782499758440460) (lf 12550758555) (lf 12550758555)) (lf 69826438324327) (lf 15704342539)) (node (node (lf 4228128799) (lf 15704506474) (lf 4228128799) (lf 4228128799)) (node (lf 1477237857080344584) (lf 855766399552307222) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 3293455) (lf 123155503644696))) (node (node (node (lf 1237127) (lf 1053928083168247836) (lf 1237127) (lf 1237127)) (node (lf 2751782921) (lf 5682227753418909384712) (lf 2751782921) (lf 2751782921)) (node (lf 1531287650685304852) (lf 936839988938145830) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3539285)) (node (node (lf 9731940489) (lf 119858847760436) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 6051198665889813790732) (lf 16040468655) (lf 16040468655)) (lf 15369535652) (lf 83571943850008)) (node (node (lf 2214797321) (lf 12483084346) (lf 2214797321) (lf 2214797321)) (node (lf 96114251522628260181950494) (lf 7674539170375017906196) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 62129856913489) (lf 702645110525100056)) (node (node (lf 14966579351) (lf 8634103163766457532500) (lf 14966579351) (lf 14966579351)) (node (lf 8634058123378647646346) (lf 7305631313796454940698) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3391773) (lf 954846690732048408))) (node (node (node (lf 1155211) (lf 123156577386536) (lf 1155211) (lf 1155211)) (node (lf 792726454291169416) (lf 675614717875765256) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 52232909840411) (lf 7674728344649111994430) (lf 52232909840411) (lf 52232909840411)) (lf 3375461)) (node (node (lf 10403094675) (lf 1008905279020646452) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 7010438364923710062604) (lf 132503030833297) (lf 132503030833297)) (lf 7584161893) (lf 11543085067)) (node (node (lf 120407194837147) (lf 119860995244116) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 7305766418486741418004) (lf 117111747289283) (lf 117111747289283)) (lf 1007699) (lf 6862963498122637312024)) (node (node (lf 1008894837821505680) (lf 128649974825046) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1695823) (lf 747685506053357600) (lf 1695823) (lf 1695823)) (lf 3326247) (lf 8634103130781108699160))))) (node (node (node (node (node (lf 155659) (lf 83571340263448) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1026940568653824090) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 8781442900588476366880) (lf 5302214727) (lf 5302214727)) (lf 3457325)) (node (node (lf 42333143965709) (lf 8412634124301227360296) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 7010483398720960593928) (lf 1400875) (lf 1400875)) (node (lf 14899962058) (lf 891817186803892286) (lf 14899962058) (lf 14899962058)) (lf 3539301)) (node (node (lf 46731190542357) (lf 8412697181293080428596) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026328720) (lf 7010456379322219577356) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 61030211084387) (lf 442375)) (node (node (lf 120407194820755) (lf 131955623329876) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311429) (lf 891794097059708948) (lf 125907840311429) (lf 125907840311429)) (lf 958549) (lf 8043555118842196099096))) (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 1080989263351119972) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 1071944679627227168) (lf 1712209) (lf 1712209)) (lf 3162431)) (node (node (lf 647199) (lf 119858310889516) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 7305676339897124077576) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008928926708908190) (lf 8781587036667273412678) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3441009)) (node (node (lf 6641530511650192507012) (lf 835638) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421737) (lf 747674510937079820) (lf 3691421737) (lf 3691421737)) (lf 7584194637) (lf 704523)) (node (node (lf 1279039888305586188) (lf 128657893703776) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7047012421) (lf 7305658333195195957270) (lf 7047012421) (lf 7047012421)) (lf 3178761) (lf 981868287690719256))) (node (node (node (lf 10000375941) (lf 981870489130188828) (lf 10000375941) (lf 10000375941)) (node (lf 92370185240710) (lf 792723702222815268) (lf 92370185240710) (lf 92370185240710)) (node (lf 1080987069898670284) (lf 7305703377987562766374) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3293515)) (node (node (lf 7600842271574581133446) (lf 8634085127377715462188) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 7674737322161552801800) (lf 4228259887) (lf 4228259887)) (lf 7181475939) (lf 3539325)) (node (node (lf 86871620378758) (lf 1080989262411497526) (lf 86871620378758) (lf 86871620378758)) (node (lf 1532061) (lf 5903633724897170210836) (lf 1532061) (lf 1532061)) (lf 110620845065368920025317422) (lf 1026932874287022156)) (node (node (lf 4228112407) (lf 954875279644983372) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 7674737329858134196246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162391) (lf 10201579544))) (node (node (node (lf 79790579942186610048679940) (lf 8412490009113151242280) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751766537) (lf 5682263782215928414216) (lf 2751766537) (lf 2751766537)) (node (lf 52232641372183) (lf 7231979454286396899370) (lf 52232641372183) (lf 52232641372183)) (lf 3490135)) (node (node (lf 11879456905) (lf 131953475846196) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 7231790286609372577804) (lf 16040452263) (lf 16040452263)) (lf 57731273252903) (lf 918817895927611416)) (node (node (lf 10268893321) (lf 102263037804602) (lf 10268893321) (lf 10268893321)) (node (lf 12819218590) (lf 7231844334202947633172) (lf 12819218590) (lf 12819218590)) (lf 13577312605488510992432) (lf 8855139800492854706200)) (node (node (lf 53328528777241) (lf 116556689096788) (lf 53328528777241) (lf 53328528777241)) (node (lf 12249124497688531386380) (lf 747682207518474266) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3178785) (lf 1026904284635775000)))) (node (node (node (node (lf 548883) (lf 7822176177757792567324) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1080983765792981082) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8191210140623480274976) (lf 7449731143) (lf 7449731143)) (lf 3244337)) (node (node (lf 81000834017446539126980612) (lf 1026913080863129640) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 8191075019440519381000) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122060489179290) (lf 8191291221909447508030) (lf 122060489179290) (lf 122060489179290)) (lf 3457383)) (node (node (lf 83417800140907063963435012) (lf 1008905281033994292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 693631315408535564) (lf 3959857203) (lf 3959857203)) (lf 109412288167125515646877738) (lf 116557292929078)) (node (node (lf 8043492070650799079562) (lf 15301640278) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026932878448541828) (lf 7010456384819777716246) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1007707) (lf 8633850929201975492632))) (node (node (node (lf 1089541) (lf 10469818396) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 720652914045222924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7583965261) (lf 7010528450110397169700) (lf 7583965261) (lf 7583965261)) (lf 3350935)) (node (node (lf 1302673) (lf 128654404042796) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 7305703361494888349704) (lf 11879686315) (lf 11879686315)) (node (lf 122610177917086) (lf 1071978764487688286) (lf 122610177917086) (lf 122610177917086)) (lf 3473779)) (node (node (lf 7822230220957683957892) (lf 1026932871938015286) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171527438139416) (lf 792710507210866700) (lf 171527438139416) (lf 171527438139416)) (lf 7315497005) (lf 14630871130)) (node (node (lf 88521223348365) (lf 128658162139236) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047012361) (lf 7010528442413815775254) (lf 7047012361) (lf 7047012361)) (lf 3293449) (lf 83571339870232))) (node (node (node (lf 13221666949) (lf 1008892086894460956) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 936853183950094398) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069898670224) (lf 7305766428382346068006) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3490125)) (node (node (lf 3288473613) (lf 8855491092258906521644) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8191291192222633558024) (lf 7449468971) (lf 7449468971)) (lf 107598678076773038304280612) (lf 3441023)) (node (node (lf 1677910037) (lf 8456552502) (lf 1677910037) (lf 1677910037)) (node (lf 102266662387868) (lf 7674521155976508391444) (lf 102266662387868) (lf 102266662387868)) (lf 132507192090799) (lf 9060728918)) (node (node (lf 10805829783) (lf 1026932873683042380) (lf 10805829783) (lf 10805829783)) (node (lf 129206375243971) (lf 8191264178321450680342) (lf 129206375243971) (lf 129206375243971)) (lf 3293463) (lf 8412634115505134338072))) (node (node (node (lf 756683911430455428) (lf 92364748537896) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7046832169) (lf 7674512142180183867400) (lf 7046832169) (lf 7046832169)) (node (lf 1540282755446259734) (lf 7674737340853250474026) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 3277151)) (node (node (lf 14027202705) (lf 918833286875807796) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 8191020978444014092300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13208337187768711561254) (lf 1026904286984699928)) (node (node (lf 10805780617) (lf 1053944575842664506) (lf 10805780617) (lf 10805780617)) (node (lf 13624713411) (lf 7231862348601457147924) (lf 13624713411) (lf 13624713411)) (lf 16175186096) (lf 7822176175558769311768)) (node (node (lf 10625756950164884652048) (lf 1026940568519524438) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912724082829) (lf 882790196339834906) (lf 114912724082829) (lf 114912724082829)) (lf 3293473) (lf 8265123213309972791320)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1053965465221382240) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 882793494874718240) (lf 14966989007) (lf 14966989007)) (lf 3522869)) (node (node (lf 7526974222789667537028) (lf 7822230229749414133804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 738665112659066888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69825498701911) (lf 7674737355146901635140) (lf 69825498701911) (lf 69825498701911)) (lf 3457387)) (node (node (lf 99516071190675) (lf 1053944574500094006) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557072917) (lf 7231844329804901122060) (lf 3557072917) (lf 3557072917)) (lf 130857655943338) (lf 12482723851)) (node (node (lf 1286173) (lf 1032278) (lf 1286173) (lf 1286173)) (node (lf 5839118407) (lf 6125039690877872898070) (lf 5839118407) (lf 5839118407)) (lf 69826438225983) (lf 98966247473176))) (node (node (node (lf 4630585349) (lf 954848891365916700) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 720658412006014998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583965201) (lf 7231979450987862016036) (lf 7583965201) (lf 7583965201)) (lf 3293511)) (node (node (lf 1433739) (lf 8633995055385167888428) (lf 1433739) (lf 1433739)) (node (lf 11879686309) (lf 7674701293364533772296) (lf 11879686309) (lf 11879686309)) (lf 193520556818464) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 116555078336566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 855760901994168332) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 69826572574823) (lf 15301640203)) (node (node (lf 1302559) (lf 16107044966) (lf 1302559) (lf 1302559)) (node (lf 7047094281) (lf 7305766419586253045782) (lf 7047094281) (lf 7047094281)) (lf 3211535) (lf 116558433779736))) (node (node (node (lf 319495) (lf 1026906485403975708) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 1071971068376105040) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 7674737338654227218470) (lf 6107619411) (lf 6107619411)) (lf 3424597)) (node (node (lf 3288604689) (lf 112162266251316) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 5534689831825006821388) (lf 11879702699) (lf 11879702699)) (lf 1876132) (lf 702645114081869848)) (node (node (lf 18143619751945) (lf 12482953274) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216672815) (lf 7010456383720266088468) (lf 69823216672815) (lf 69823216672815)) (lf 131957436039342) (lf 85772107743256)) (node (node (lf 12819095707) (lf 1008922871206690900) (lf 12819095707) (lf 12819095707)) (node (lf 8043708269824413548682) (lf 6125039693076896153626) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3277083) (lf 954846689658306584))) (node (node (node (lf 221195) (lf 116559507521576) (lf 221195) (lf 221195)) (node (lf 92919941079177) (lf 7305586267904576503816) (lf 92919941079177) (lf 92919941079177)) (node (lf 1843353) (lf 999895881279586352) (lf 1843353) (lf 1843353)) (lf 3440993)) (node (node (lf 1812111379) (lf 954862083894837300) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 6051207673089068548108) (lf 132503030849709) (lf 132503030849709)) (lf 57731273498665) (lf 1080956277062172679)) (node (node (lf 85231410240267290920763402) (lf 128656551526476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6778626117) (lf 7305703368091958116372) (lf 6778626117) (lf 6778626117)) (lf 958563) (lf 8855193843688383250456)) (node (node (lf 725166411895472272) (lf 1080987063388209238) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114362968260748) (lf 936833391868379162) (lf 114362968260748) (lf 114362968260748)) (lf 3227943) (lf 981868290106933272)))) (node (node (node (node (lf 1335431) (lf 810733703289798684) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 1080989262411513956) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040714443) (lf 8781541979780278698016) (lf 16040714443) (lf 16040714443)) (lf 3359035)) (node (node (lf 139275) (lf 102266124582956) (lf 139275) (lf 139275)) (node (lf 8633913991695749628042) (lf 7674593206973476683784) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 105785658228184424664121374) (lf 999906876395864132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309935)) (node (node (lf 117108257235077) (lf 704566) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309031) (lf 720652913172807692) (lf 4228309031) (lf 4228309031)) (lf 7315742821) (lf 102263910547514)) (node (node (lf 18143888187405) (lf 131956025983066) (lf 18143888187405) (lf 18143888187405)) (node (lf 113263053914246) (lf 720658410730946582) (lf 113263053914246) (lf 113263053914246)) (lf 14093884496544365527102) (lf 837753097467379736))) (node (node (node (lf 9463472261) (lf 85770363387932) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 855771897982861344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353743) (lf 891802893152731172) (lf 132506252353743) (lf 132506252353743)) (lf 3490121)) (node (node (lf 1695879) (lf 954857687458938924) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 7305793433487435923464) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101321377) (lf 3416479)) (node (node (lf 87421443301523) (lf 119853613269046) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015911211163) (lf 7674737324360576057356) (lf 105015911211163) (lf 105015911211163)) (lf 61030076833871) (lf 1106046)) (node (node (lf 6375612447) (lf 16107159664) (lf 6375612447) (lf 6375612447)) (node (lf 1477237857751433224) (lf 7305793441184017317910) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 3326223) (lf 125354526933016))) (node (node (node (lf 1368199) (lf 94569274638376) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 5903588682303826657288) (lf 7046766631) (lf 7046766631)) (node (lf 12544308434414017740820) (lf 999890383721447462) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3359063)) (node (node (lf 10805715085) (lf 123157382692916) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 6124985642184786214924) (lf 11745452199) (lf 11745452199)) (lf 57731273482311) (lf 83572212285464)) (node (node (lf 84122774184073) (lf 8412634134196832010298) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015844126878) (lf 693635713455046676) (lf 105015844126878) (lf 105015844126878)) (lf 62129856913457) (lf 8043483061248158040088)) (node (node (lf 14966841503) (lf 8855464092651374805076) (lf 14966841503) (lf 14966841503)) (node (lf 8634058124478159274122) (lf 7674566195271317061658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3440925) (lf 8855392002071987912728))) (node (node (node (lf 1269899) (lf 125355600674856) (lf 1269899) (lf 1269899)) (node (lf 96768366002340) (lf 5903651732698609958920) (lf 96768366002340) (lf 96768366002340)) (node (lf 12765696389844703002698) (lf 8191237178713918963774) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391845)) (node (node (lf 10403111059) (lf 1026919677798563892) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 7305586270103599759372) (lf 132503030800529) (lf 132503030800529)) (lf 62129454227497) (lf 12080021515)) (node (node (lf 102814874558611) (lf 123159530176596) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311491) (lf 8191210134026410508308) (lf 125907840311491) (lf 125907840311491)) (lf 811091) (lf 94568200896536)) (node (node (lf 1008894837821472912) (lf 8456552534) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436465227) (lf 7010528447911373914144) (lf 5436465227) (lf 5436465227)) (lf 3162411) (lf 8855464059666025971736))))))
set_option maxRecDepth 524288 in
private def p21475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a30ec6710c3919be34e866e8c371a7430d45ed8d3a17b22f8c6b90be1165636385948d871b142ca46bd8d7a165235dc6bb0b291b0636185948d631b042ca45838d62160a357c6af0b051ab635685829a8703440298d429b370ccc0e182cd06b1366602981b901a6055c12c80330332350a6bfc0571afd347e07c80551a3d365e06e803f1a39355602f8d549ab3163c6ac459d8b161672679c08119e50ac604082b0997f018465f43d781060f5a04ec07d0139026603e809887b3020c1ec43dd81060f72125c05f0495091e02f8246848b017c122424980be092214fc081053d0a5e04082968533020414c429b81020a6a65cc08119710a76040829c828f01740a3414980ba0522039c05b00e5025e03e8096812b01f404a409b80fa026a0a2c05d0289050e02e8142831f01fc0c7418d80fe06320c9c07f03250e8603083a0874701841d1439d86e20e726cac045040132d602f8cb49b2700fc06e806c9b230ba46a64d439a86019a69cc0d31a71058e06f807d057a02520a0c05d039e058c0a04d3581ae0bba694c31f1a1d175e03c81c30666175c0bb46019a5218020f5cd3503d5356e0e18057064a356a1cfc01d00520e7a68bc4c1089d18a625f81fa8c0b172c31445d7851e18142eb462d8ce218b2687c2d100ae070c68b85f71a1d363e0e08005864600122fbc5f70d6618a2324c62f0c9133ae0218cea8ba31adc2e84d8d81ea053409b4d8b80fe07646c24d898052005c1c8406f80b601ba669c04319a5346e68d828e9987011466145bb85c61562228c4f908a102a62dd80a89b0f03bc20a80c69b0b03bc2dac417018d090e02980a900a616d435b85a700ce09341214d839a6a07c26c0c36b1add1aa635480a89aff0b2c6874d7d81de35ea320c6b90c8135ee04082d7018d0f6e04183da85fb0bf40634d258152349409c43df81060f7a6bcc05f05b2031a6bac1c300ee35d26bbc325000935d607c83251a8135ce6b983de811f00c404746038b56180a6b9c021018d16fe2df80a89ae3165c1ae4d6f8a120f1a6abc1511aad35b62da80a89a7f02a42da86b71a7d35ae688823884a7014c129803500cd345e19983588bf705440688259058a001602980030ce217ec11b800d000a345a001c0530b5e173c00146a98d5208f2315c69d0c5535a62e585d49acf0b742ac4d65818a113a31cc62f0c71358e106822e8b6f16dc0544d6185ba15b26a1cd4303d5357e05783009abb16ac2d94d5b81f204da6acc45709261202145c0790515188635f86209aaf014c06881bb03d604dc69ac5cb0bd5181634e86048ca301f407082b91a69168e2d186509aab0b64121406b815e02ec035466b8d7e19aa2dec5bd0151354e333867b0da5195635f86548b3b125c2ce4d5186220d4c19b41af81be06ba6a7c16300e1353620c80c69a9710942554d49808201c2698c0dd1a61346e0548d1b0c0117fe35b85fe9a8f0824274823e9a8b1acc2fb4d438bd616ae35985aa9a73015c12c8d389a8301540548d25027934fe30582f28c3f1b2c30f4d3d81da13040ff4d3b8c0234a41784d398066019a65dcd0b05e11b262ca8cbb0d9134de65b867c9a6b012404a4d338d721802354c6a90bed34be02b8d2e9a6301f401f80948b4702a42d185be8b7316e405446338d6618ca697c209047134b61b58467073505a602081689a5703e4309400380ce000c09b4d298d721832035c04100d5349e0418413018d184e30980a88b971acc2e54d258b961aa635985b88c2716ec67181368b43168430941af80fa06bc35445c78d6e171a691c055006a03440a88d0980ce02a468485a69a431a742eb4d1f838204da036c05b00d9347602d806a8ba71ae42e94d1b8d7216da2f3c5e703d917ce02b8257046e07ac2f986b70bcd34660f580a91a12179a0c8c07f032117362e6869d0bf1345e09b80671a2b171c35b85a68b871ae42e14cdd81063372689c5a10bf51a4e35f86929a2317ec05485a10b79343e10482369a1b0bbc685c0a90c16342635b85b48d53011c04a407180b601c22d2c5a50d51332600d802b045d0d8e0228cc8860b039c182419580fe06521b0c36301820d82683c1e7096d341607681fc9a070e642344d01818a12b267fc58b0b3933f6213856c994f14dc1cc8ca68caf1ad432b46698d9619a267dc0eb060133e62348cf78ca6197e365865e8c2b1ad430a4cf5826a11aa679c2df053133c61e883f488a3162c2cc85650d921b2c3514447888e02cc2284cef8b0e114c22d4ced802e00a41c642b1841a0ac414b4ceb80b6039c13d806a99d3020c20d837107bd339e17885f30d6e182a313c6b70c4d07e605980c303f13396030839e82d3016c072816900d918d631a8ce38d3a1732670c58509a6337e2ca86810d6a1b021cec06108360e7266ec41d07bd336e2b6857505ba336621280c699af074c253420181ca016c0b7806c83f7080405781fa99ab03040fe4cd380b6039c13d806e99a303ac1834ccf85ba155a666c22709b93306041836f1981332e20a84a980c20db41cf44a58952030c2524cc980b603a40374cc7882e12aa662c05b197d330e02d80e900d933061f6841307ad32fe20a839c845b08b4110802c997b16543348cbb8d961aea65cc20f052d19fe35f867e8c0f165430386ab0d8532de36586c8996b083c16f824a996710b4658c3990771) (ReplayFast.packedGroup 6 0x37360de8dcc9cfb0b14363400582aa001273dc29f068a0a6273cc167028539de1028e7585a608e2739c04500e10fc61f88d1986de0f5a323c1bd1a310f161e285470ce2191a738c26f05e539be1a380949cdb11f40bd4d7183960b546b84e6b838203e409e4e6980aa07242de4e67838e03d40a78dc69ccb0b2c11f4d69838203e40cc814d1ad1398e1c4804d09b539860d581309cbf1b0434b850a9cbb37441fb4e5b86f2131c2664e5983a2384a6f7c52509fa0de46f74df78a3237dc2894e5787a20fe272ac4f5098a14ac26683e50c9e1a126f8c4d709aa01446f8464d8d8219341f54e53892a11fa728c04b0139393e34086a69c9b020c04085189c97041c7024b158b0e0c441a98b149c93020c03f848a98a32eec1918c509c8f10c46a34e459c2a12da721cde31c09390665b859a9c7f0d4c70545838b06196c22d4e3d96c2066c56e4e3b966e0a9c61d466d8cda1652596c2a705462cb2590cb21054a30ca71cc08300fe123271bc6170cb938d601880668b4b1b042d285649c671b04718c6830999367e38683530e852c562c88d9e960f2c545834e2d804602d40a44b159c5a2d940ce8b14960f2c1c5ec4e2f889e0fda586c19f03322c325abcde308b52c1e5ab819f160d38b60cc819b15c91c6e24a871a9be70b6410582750489367e29182891b3d025e6f9834d012d38ae25680af089938a625f84ac9c4f03e43004e2581d607440634e2381d6074c0634e1f88460e8a156c2d7055a083414b4ab19c3e2ac412e8c4a9c4303940218d1c9c3f09bc12b826d154538762928e069c37131c268474786ea0de43a34e1981da037c5764bcd97962f342728ba69c2f0134096408b9aba022a70ac6790d85384e04082e1018d349607a80f915b1180602a8d2485170a94104828a85df0b0c17786010515384606280b3048a00640374e0f8ac20bca706c1d501fe0522185c0e101310c0e18580b10605382e144853518d9382665b85989c0f13142674e0588a61172701c4ed1c031a2433e4df988a637e26ffc4970b3a37f625b8dfb8cf21b4a6fcc59d08ba1b3e32b86ce826303f40c6412b8262005c0954df785c60ac21c9c5850d810e2e1c5801b072537d636085a50ad137ce07180989be30dbc1c64def8caa19fc2668ded8afe116a6f5c38308c937a61e8848c9bcf0e0c26d4de588ba378e32d86c29bc30f442434ddf8caa125c33a84b489071254241466d8bca069217ec4550cda195c22e42f785ee0bf219cc10d03490c3e18783389bbb083414c4ddb80f601d421883e68c6f105c22280c68c67015c31b86331a2616e46ecc0090471375e03d840b0cf5375600b822e8d5f1a3c3574dd38096025a1aec33306b937461ed83df06de0fea6e7c1d301da16d231ac05508ce1ab431a813c8b63171c2d84dcd858e0d626e5c2c70b7a18b41ac4dc9807e025a6e3c321026d180e0698259059608243014191890e0642146c2a3040e0a326cdc3251b35346e03c82cd0666346a6adc3251ab6173411b4dc5884633926e1c42119c937060ee81429b7f005c68e4dbd85ba0c026ddc24d00dd36e618f8d7e9b6f031422445d186660b342e885ff1b6a00341474db58666070c0bb4db385b6077c6c24cd983be33626d8c0e700d936be2a680c69b5b03ec0a44d9183b601746c84dab808601ba6d4c01700d9367e6cf83349b0f10946c34da7858a13942af854699b30ba466c4da588420e8a087c08b021e16ce2e285b29b470c8c68f85cd0479368620a84489b3f187c35d4d9d80560e3a673c2c509ca157c67382389b1b119c09e45e78cf6179a6c3c2e90aad35a609c8d6902f1180e15280310c05360621184a89a770ba421180c6851b0b0c69d828c836706cc04a4d7585d20d9a6b7c6670b0535b606e806e9a8706e40cc80331a8535ae07183f30131180e146860300cd34560338d151a3d354636485989a8f1b0c696c6790969348e07684488d97010c0364163809206cc0b1424380be090a2f9c0d70be51b1e02b8d6a8d53015c35446c5808201b235fc1bb1a45175e16685d68d7b0b1c17946b980f635ba35bc07b1b011ad61688d748d6701646a346ad881234b2355c1bb1b191a860308d868bf706ec2fd408f80ea023a34fc5911aa1019e02980668a1f1634287450d8b1a1432285c58d0a15120e2c7848288ff163c23f44d18b0a13420bbc07702ed08de02b8236851b01e4146417980ee05e20bdc07702f5022e03a808a878b01ec1e2439b80b20e6a11dc057047508fe02b823e8473015c11c423d80ae08f209ec055027904e602a81388277015409d413780aa04da046c07501190c662c4831888c3161c230445f8b0e117a22ec58708b90a3e03c828e878f01ec1e345998b16166219ac591066912062c784808673164419c43378b220cda22dc58708b5166e2c5859a8b3f162c2cf44d38b0a134a266c5850999133e2c284ce8d1b1ad434646638d6a198a340c6b50d011a6635f86bc8c971afc32545dd8d7e177230cc6b30c31171635985c48cf71adc6b646318d6e1a62312c6310c49185e31886168c1318c430445e58c62179233cc67b0cf1199e33d86668cb719ec32d464f8cf6193a31fc67b0c7d178e33d85e28d2f1aac34b468f8d561a3a326c6ab0c9918f6355863c8d071aac341469d8d961ab2348c6cb0d211a2636586888c5f18bc35046718ce2)) (q (ReplayFast.packedGroup 6 0xf9c15585311dd50f961a383e50cda20c2476c6c30d62196c3408ded09a119b61a2834707ca16342c383c1102e148c36086971066142c41743e591e60d141f2866d07823ce42c388ed12ee02244de858b0d86193c1f4837b135d23b679c810d0b0e22dc46488d106f6162c6f1466d8b0e0f0476b88f1113614bc79e43e591e623b41a28f3107820f9408685870b1a165430b86c30cb63c344ba80890cda05cc2444f0d842e3c3418c43e58b0e3cc445083e511553cc628f8f3687cb0dec1f248ed91da23ce78788ef9e6a0f62285c4c90a7a142a1f2c58d0d86397c327853107c923b61a28f310b1a0f044768f310b1a161c3618e5f0c9e14c4477837b07cb33f41f248ef91de23ca79fc0ef060123b62c383c111da226479ec0890d86193c1ba83e89dd70bac7754f3b861a0c6279ccf390a5a14ac45b4f39919214bc4e54f378a46148445a4f358826107c2b641a78b2a02242f281a69e67161c44d891111e214bc1bd80890d86193c1f446878d0a1a1c30b865b1e5b3cb418c4f318a42147c4764f2f8a7a238a796c58108bd23be47688ef1e5714f472f4f2983161222793c2fb0ae9378e6f184609e4b0dec6774f23883e1562790c58d098e147c267ccdf099d397e2c684c70a3e397a78fc413089d3c761ef841307f53b2e041802d024e3b2a770cee110593c6e06183669e33125c4f74f1780360dbc78ac46508ea03f40934f1380423c4a0f9c1f3018d3c4e05f83de89db09442764f118cb61a12787c36f09a93c362c0845c9c67131427985251c650bf617e8e529e1710cc70a4f09997a394a783c5370b313c0678089e89e0b092c1404f0381de0c22780c53713c53bfe168800493cb14d429e89e493ab125424b89d49dfb043408487689ca711547294efb88b611a41d284b49dd33ba44d34ef9821a04243ab4ef780a20e4277ac49918a137462208dd09de714cc4f34ef1873213aa283ccb70d3a1b0c28385989ddf04347024eed86f233ba775c4270ae53ba641889931d6a26f22cdc5370b353b9e2618477039a07da772c1cd018d3b8e3dc83990f813b860f387be9dbf0b8c2b74edd81fa04ba76dc1cd03f919b62c3810d0cd93b6617185549daf162c2c68914878b102c1e24ed583ba052268dc1c31a35363e12e8d8e9c0713cc701400584ba0012738c2c71ce12c865968b209cab0ddc72a4e0f81b6383a715c4171c5518d60e4863486bb0b341ae4d5b85a2356a673c25b19cd3b4e07486c49d6f109c75b4ac1875e2b02736c1c51cd9396e28f8e5a9c4b0b6c7124e2983a638a26e3c1c71b8d376e2938dda9a87055c6a146bd81ae1af235bc4070d6d1ace16786b28d5b01643564eab83b23aaa0c7c1d9031d023601c808c9c37147c70d4e1d89e63872768c2e7049535d60ef8d74812f038c04b46ab80aa1aaa047c0cb011d3a5e1708e969adb00fc6b64cb985be32e2767c04904613b361ec8ecb86de1192764c16503f10c3e03b8079061d3b1e21282e3018d3b162c586c08307060c2444ec382123812760c4f7042a14b470341b385b2092206fc0df03653afe10582469d7b14942664ebb840a094411b4e658412399275cc0e105720c1a75bc3ad192d3ad60868df881172cf45618031011507ae2e6813a819b054c07c819b019a07aa759c20505a208da6e4c0dd1b912f9602b805917c93ac60ec813099e7083c6794eaf85a20c7c354408b8196022c0334ead82ba034403341eb837607ac6e34eab883a12142554ea9879e144a753c03301a6019a752c1db06cd154e105824a8aa3154406285529c07131470e85371c053a8e02580949d4301140364e9f8036339274ec52b099939d62748e749d37115422d424f840a093a70ace1509753a6625e847b094d063e242818e9d2f0cec1584e9588e607da749c1c91d23119c09c4c97992e0ecc1da8ca4992f325c1db8c9a8bab071c585408d833e033404645c5822217142ea45b3807203342d94e8f95122a341d28a8a9d1b0e9453c4ac187562b02745c3250bf5168e32a845e8873168c21c4e27835207da6bbc347031d094e6ae82529a5f08243634749859634ba3a3c34d060d093e1278e7c8e8b1d1c3a283770e912b061d38ac0995f19042fa4bdd898a1332585c2d11aed29fe0188d088b67067c2d94a6994d22f740ce8b1894d3067c0cc8b0a94cf0f442894a5f8382389a52eca5d14d2296c0cd8a6694bb297452f819d14fd29760cf819914b916ce04685b302211c3e3878caf1d093a262298d029d0f053c53b4c6180ba016c630474f80ba1c443a74e8580c2016c7048ca9076e2b22704c3ad07562b4a657c0bf017612b2387c0bf017612b43874c618e2231840ac8a6582a62992630c05d0e22016c538ca71029e29a25a3c01d002604a41a5812c8e2305740ad8155168d04f611f85cd02791c3e387814b00ba1c443a7815502ba2e723a7c05d00b629ec0a98a8e8e9b1d2c62f8c5909c631823a5c74b19521394655474b89ce13a4657470f8e1e1b8a38ace090ce51c3e23a874b0e1e1c523a5c0bb017e12b47428739073202ec05f84ad00be1d3c3a5874d096a19cc65b859909d2138c62f4e8580c2017c02e8bc906463162741ccff1a5b34b43694cf59cfe33d2389c46b19ee116a388c0bb015a07fa374c6f107321ba2387c7130e223a043874d6f9ade340a740c4531a0612d473fc65f0ce5) (q (ReplayFast.packedGroup 6 0x232a38ac715096d27e624a849713e527d624a84970fc5213624a884c8ad3393c2b449e786561e5a4e4c4f51c0d26f605984ac92eb030c224491599ea12d2489c14d096d212633a86cd10912446176887a921b377c6774849892e2122485c37512ed242634486a2920f10741ec490386ea33ba47bc01900560e3230ac58d0c2923ce11484dc91df087c26d45f78bee0d6203ec07d010602ac05c8e2e91cb114c4bb450d899214cc28648cf919e242c2498902919f125c24a88fa919b2334194832d10d923363d083270ed9232678e83f89187230c49148c785ae0a62461c3290f7922fe1b783d890a70154695484d892e262a421c419089d206e2178ca68c2b162c2c78a0c8a17163c30a4507892e341a239c1e71c89060e0c185290a4a23220c1ca230a5a233a08fc0470129037e28580df023e12240c48f29030611cc28343e983ce068208fc0df068a210c0c1811f078223cc4728589091205cc79c83e9103620c2421c11f11ca037c2448183023e22fc4188489068a05cc4d3881b108626ba40dc589137a162c36185e3109a041440d484d8342079c40dc4750f850fa650d89c9109a231c2c583e88d2b104c78783d88cdb214c296881a823f037c238811e88ff115c23f411f823e142e28580de8c9f125478c450b9e260d1c79a83df005600a400d84751d95047e06f818309123c5c47780df030612241a288bf0c9e037c08f8183091222fc1e088e10b0a19b472f411f81be16242c686c10d2e1a6433a8183091222fc1e488c3119a0f042c4858d0d821a5c34c86751e2a1194023811f07f6109c34a84b511ee142c24b899091ef162434c86750976234641981e70f8d230e1e088c3119a3c54232804707f6109c25a89b30a16125c4fc48cd87da2d5a461ca150a16284234ac9a5131a1a544d548c185b215ba45fc38309ba0f9478a48bd808e038404a489b818a3c6a44cc42d0969211624c89f48d2b131c29e850b073213d434a868d09d5206610f84d688e71104261847319fa07da348c51f0a462062327c51f1e450fa636180890bc6193c1f445078a0e0f640158021003611cc76545078166104c74a84c287d30fa40d28373020611921f2c051009a119206fc0df130a0f947868691068a037c2c4858d0782211445e8506908b16244f088bf13ce085c27a8f208d23037c47a88f70b0a0f0479588f885fb14b434c40df87ca1a441f28f0d07ca037c17e83c1068a22641a3858b0b0e2134422881b10a6394c2968cbc91330d1c42e48498b320f9c25a48438a5a22ba1edc37908b5037e17e83e5068a3c3442183db01bd210e1e08347108620cc2c38e5f0a7a20ba421c58d0b0e212442b8843119a2062348c3db068a037a1edc41307b51a1e29e85988c2b11544bb42fd87ca3c3417e43db88820f6a17ec1970d0e0f041f283450d22043444c8f3507be0f6c015802900360dbc118812f0c2a11044d782fd042e0de45b746158b1604341e080df135e0bf42c3861485fb043446182fd118d037e79a80df07b522662c38a0d144a23442c78615842e14b435886150cae0de479646918b0e0f044848ed7122a244444d8efb0a5a1aec3348e5312262432343c3e51e1a241c1a2889907ca1a1c489869081bf130c79a83df01be3742348c10d0b1a161c348851f0d62195c4ba46918b1a161c1e088c10a461aec348850b140e0bf450848cd8a463c22343c345113204341f286871199244e79a89128d0f22cc10b83790d0d37962c3858d0a3e1ac43408e5a919b16342c38a09119a11542918de49e47148c45548c191820bf4462490787ca241a47fc1070f3922661f28345113123c66b08f22913316342c383c111321ac435d86570cd23c3447888fe92270f7c6e884410986037e00d80de920f3cd41ed48ff920e244c22a847f093223fa44cc8991e1b3c3c79a83de9df73b5c7994687821a1a1c70d4eeb8b020c626aac0191aa93ba624b85988d3b0c3434e4ee785fe15d244cc51f0a4622626b3c4c90a7a3bc21f2c3e5068a0f044c488d9130a228c2c58589117b148c36086970a16260a283c8bb1e5622f21f2c3e5068e141c2208d67098535866b085748a0f0d141a385070b0e20ac4188833102e163429186c3105237b633c86670cb6114c24b8efa8a0f0f9428384410986065c6b3ccfd1dce122267ec0eb0ae9225610984d68a0f0d142c383c1112a043467e858b0a0e22a44d385230d821a5c28589a48a0f0d1444a810d19fa141c1e0858b021a065c6b38ded1dd2264c22984971c0a194c32f8e43864211aa6f6c58b0b0e148c36186c10cb61a5c702850b1321359e2c38929123e148c7214507821a0d14457858b0b0e229422984971c0a2274329865b061a141a67ec587137a22cc2c685230d86196c7028996912b0d142c383c11dae23a444a88e50a461b0434b850b11c52d5e2b68d670ae9271e0758301138303040fb49778b0e2d5a4bac37908c123c61bc8cef11b523ae220856c912f0bfc17c80c68cdb3cbc47443e7884e14c42b643e5868e0f9441383e5130a23cc1f2834507cd1826024809c87cf0f0444b85890cda16241e08f310b1a1b0434b850b117a1b0c32785950c12260410b8e5f0a62270404483e71dd60aaa44bcf310b1a225c47588f50112161472f86c30a62193c67e83e68cdb163479886c30c9e165430489c7117e278404482171cbe) (ReplayFast.packedGroup 6 0x3442b6815d1a1635d45e385d51905004e02d805d00be01843878021002615b42388477168e02fc25f8d7518c21ba436e8f59179629dc1db8bc6817f018402d8e85195a02b656783af1945004e38784bd0e1e1104010806108e211dc2608013168e13543a787450dd23262010c4910e1e02ec05680210882378423b84c303ee1b8c1a587030e021264382402189221c3c05f805f00b600841e083d70a2611c423b82af098215ac5a38a990506318436c42af817e00841e083d70e1e15d405d80ad003e11dc289851909860abc0fb83471e110f06387848709120f0423884771be22d1c38c84c318c2109c37786f11caa1b9a38cc0bb015a389a055c0b5015607f21f5c08907d51c363a18b610e3202dc05a836501720094716870d06a638e412584af0e523bd43974b61816e02d4040807f06ce0d025adc3af192d2d4e71e8b5296232c445ea819d16c12b362738acc962706745894a6994d22d6a265cadd09962b9a7c7c0291c1f123470784869f1b0f2425084869abb0c8c6c14901896606fc0f8408f9aba023a41ec43312011fe6125827c8fef043441e45698ad215b23f2c7e50fee1fe2177c0db05dd3d9616883250bee08f27a6cf65036615ba758c48d1d62121a6cec0191b39377e11184d68ad310947a644d38a4a099c136856909a5341e27c8dde936b22b44da828912b933e6029805500b229da45bc4530b3a125c68340dd807e03721f1c3e3054e22da19accef08a633e2188c35306220cd27c5c0fd09112c0e0cf819916053e26168823c9f0f0a8419882969f0b26e44ae8353124d3e0e171829e9d3b10541d14c299d3a09bc134825f18513a7674e825104c6312a74ecc3504ae30b25edc3771d392c5e2c3869896132c240ce8199162d2c26584819f17b52d6e5ad8ae896ab2d5456f4b5b96d2066c5ad4b5596aa066c5b14b5f96da2bc40cd8b5e97c3067c0ce8be084cb00d41324f81857a35aa7bfc5ed0c213df62e58dc69ef706f45c7426584ca019a7bcc0af0186112a45fc413117d3dde1d68b4c9ee7005c7b94f7586220cda707c1d90319342e0ee814694cb05640f1871114c92c1603c807716090bbe1648d0b1c1d081e10382a305dd3dce014838e9b0706ec6c14f718376054c6c1cd83026d3dbe16182f29eb30c8c7ac4c3981d201ca3a9c7531871216e27e885a8f371e6c3cc84970f391d4e6058b7d0ea62cca7b6c0e9089e35b4223841307f1353e19388de998f077466341418282005c6a740fb841e0b7c122406b81f601ac0a14753862e05640cf87529ed701040964da9828e05140578da88023002c00886c69ed31ee40f3882891a323444d5454b8822152a7b3c0fb02893d9617382489ec7014411845a38cc20dcc2d14f61844e135a7a5c4d51e120fb478e46af8d5e13aa70ec4531e9534361fd844f07960fe2368c68f0da10d5e1ea84868397072c1ab8d0c9a6f166c69b8e1c9a1b036c2018d0c9ebf014478d4e67910a23a4193892c878b0dac27183c48b9309dc2e1c20b0489044e73380f50b92170c08945b581d2016c0ef85b49db3020416f80c69b1b144c14d46ab839236322d8c08d0b621aaa765c0e9097a3b2a39fc5111db11cce32a863a8dc71b8c19487088e1f1ccc387873f092e1c927aec1751ab13d6e22984689eb30c846274f57875232725d4c321063e2ea266fccdf1d393d5608684609ea738042774e0f8592383a1aec1c306b9024e04983f892df162c4b7461380aa184a6e5c1bd1b9517ce16285f29d670c7c7594e71858e16f42d08e7085fb161417e4f51809e33b409440ed81da35327a7c3c9090d3d3616e8e229e9725dc7a4c37309a93d1e24a8cfe9e8b030406185549e833d0405882f900da0a127a0c24b1e820bfc13f4f4385ce15ba479c38309a90e1e1c388f281bb037404c4381870213521c4c38911e53d060368280871b36541404013802600841c64f3d892e351a4b7c5910b1a25ba594cb2118c62ca41548c2e9e37020c78d4f39882e12b279bc18109113cb60628f2c9e6b0b5c16e85149e3b3c7426b4f3385ae0a5a4bac0af12e93cc6778856e9df7135c77d8f2f80a213526afc0c11abd36f67788dbc9e5b02cc1804f2b841a0a72791c1d51e4303fc0a14f1d9be23c526eac0271ba93c6e1b7802c9e33031414b4d73815e35ca78bc2e90ab1297e2338a5e9e2b144c28c820d1e1105f60be84889daf15d476b856e93b7276c4364f13853a3c3678485129bc7161c6f14cad995238246564f098a32153c14b4efb8a32358c26b4d6b809635aa778c0b10166156276bc41908913b2e20b844893eb29f42338aca93b70d4c43a49d585ce09123f7c9d50fdd275e24989a08fdf275c24c89da8fcb27d43f784990fc91fde3fb84930fd93a564aa835312392ac64358a99956209cc137825f153121ae466886a83ff02cc06181fe83eb074c25641f383ea07ca68dc2091a35397e46e849911b529d65e08a75075a2efa729c0b1015e0d9a21cc3ff087139061b683a0944b107c5124e2f85061b2c13f49f388aa114c4f94e1585b60d9a6fec45508a6262a6efc5331de1374668385989ae702cc2574d2b86fa1192683cd5308d533f62c0848099eb19544244cbd874e11a2653c21d044a00b2351ce410d452dbe195887c944b020c6b94a118c7e1a12506cdfd19fd281e2188e148307060c28e85230a3e)))) (q (q (ReplayFast.packedGroup 6 0xac67280b300dd1b1e20686c715dd1d0e3a18aec801b003411b4743875a0e9452d8d9515cd1cbe1d38ae68e5309e46aa806e86d30da41298ae68e3301e4697470f80f201ec5708aeb0826384a382c70305a613a4207804301d22bc439d83a700da2b9c6ca816715b62b5c06b81bb06461aa2381c25b15e11c061f688be8de3035c0df829a8d8f101c2008aeb15da020c2da45478d8e2b843a485fd0c5e151c282850915d6121467446c78842077c02d8e1301ca2b6c0dd8e0d15ad0a6e2af84e504b60b14363807900ee00245708ad919ce08e419f82e1054217f414d862f0a0a151a363c2c50d8e093c1048add1d2e2b82377c371197d1ba61d58af08dcf168417946e3875e2bc236ec70d0aba157c5768ae305b61a8236cc2b91ad51b3e17f857501d20a1235fc78b0baf14bc3e745d18a561e022e2c92506a6256a2e0c89d113e0d4c45943f187e209222ccc92306a6256221cc439054e0a8c57d443995ee0a945d143f18aa60a121e0c1110fc10c5e07a861285ef013c09742bb83ae040215ac13f0201094e022806e82af104435f414d829a30b41398a92829b099c1348aa282272ea462841119dfa23fc40f40dd8eda21f40f3880c811b004c25e808c819b3cd405fc54f0add023620b84a5095a25d40ec8de880a314ac2c28698807f1b3c74d40218e222994538401588a633d422d40138aea004c00a8e4d0042039c0228cdb00da0764088803a8043004c2b6854d1ac215d46d28021002a3934711803f011a0ebc1d58a8d00a2077c0ec8ab7150602fc238847508c612942468a6f08f614440a681991ad22aa41cc83330ec60d1c3da40bf8ada3694010803f011a0eac1d7805103b22a0c0ef8ab7002615346b08575002a39347118a8d07822a7c27382d104be054c6d140519ac215b42a680151c9a004c028403f817e3694010803f075e0eac53c403f817e3694010803f075a29f205fc56d002a39342a68d6100260774028c051018d0236009856d1b4a0084726803f075a023455d8e5319b1023619080130ada15346b085751b4a00847268e23007e0eb454881bb01b210040a9808d03b22a1403b80f90c260b341688aab196a2a8a046c4ad08ee1e8201fcad10ada0054726854d002600fc05780519ae60234256403f8ada15346b085751c4630840ae80d119b633640ee81d919222f445fb8051064203e46ab8d83032e12c46e98de9094900566d28021002a2b0401e8c9d07522b4201ec3ad074a2b0a00ac5750ada3694010854d0026039c00a8e4d1c5201b40378cdb19b200ec0b382fb03b233c404c803c802b15d40738d610ada005401f8e2319b633640ee81d9007b00f402883a51786320459e8c17019a2fba028cbf719222f4461080cd168900f61d383ab18fa2f0460a8bed019a2cea010c56d0a9a35842ba8021194a00f45658c9701aa01440a5847708ea0f042568c5b03ba077c0ec8bcb190e2fd41688d8e80a30084009856d0a9a35842ba803d1596325c7268e23183a14c42488051018e0bfc06e83c118b6057412e80be81bb11c42564051804200f456581dd03be074c5e58c1d02a2321c025c3210f4100f6010856d0a9a35842ba801301ce00f46c9806d1686005400b8d751c46031c6e08c87183a07645e580cd17e900f666984d7007a326c01d8477095a0764088403d829630fc01e816708ee05b45e584ad170e077c18b8c87063a044c190837911a900862b6854d1ac215d4009870d1c46008407380c719b207740ec804b0076044467880511ada0bec06e411199a6135c23a8de9071501460888051076231e459c8bbf019a304a028cc1900a2320a025c0e719a601b40208045063a364c088804b18320ec4609411197e20ec45f5404b836a1d4c02583b100a32f1c0668b3e80972ce40668bbe807711dc2524021802615b42a68d610aea1c34711855b00422b1c54583b101b22afc01d84a5096211c46b984af078233640db81dd03b22a7455a8cf914ee2a04168807700960334530404b85760fc40258099158a0f8421c403b8aea15b46b0854d0026388c545847b011a014454e8df307822a5422c8463095a29b40db81dd03b200ec53b8a8101f205340cc85c502f102362b6854d0aea004c23884a305ee336c17f80e1011a0f44019408d87ee0e2c26b8df706863bea028c5750ada35842a680131c462a2c02881d9095901462828a81091a0f442888aa7041200cc23184ad14da077c07b81990bae2ad2019cdf107150086009856d0a9a35842ba870d1c460edc60c8c970a0a0084028845908c612b42528b8503ba077c0ec815700662f1c641848d17e203d4288819918de04442e885c080a3004c2b6854d1ac215d43868e2318320f0462b82610b320e2c1f08051187a02341c8836f07ee00ac28c82b50db10236068804f00962e1459f815704a6023236cc38b07220dbc1fb8f0901c239ba028c051056e0e44015836f1ec60d0c78445998aea35842b683c118ae004c2a68e231832034426b8051056e166436c82ff018e05740ee8bc719b206dc5858c828db315d426b82b70ada08bc1a18d5f1e2a3c741e88d4a8b33135c10f822111ee3bec1e884a48043004c2b6854d1ac215d43868e23076e306464b84710042315c1e0cdf309ae092c157c01900560e42010c477076e098401040bf8eea1dbc3b8877908a616646a98d028043) (q (ReplayFast.packedGroup 6 0x2b9c5628dc306e20db41fc8eca8277000416082c914e22b8a07cc32503d63e22025c25504b62b746698ae28003000457480c30745007e1db8af0801b035406c801e80032ce40008adf15e2097c006402f803601b2006c02f001a2b8c0258a5b00022b7c0618cd315ba3acc57281db15ae0c8c11d85ce805f012c52d80e515b6000456f81b7018617e4671802f15ae054c121832315de04ec23385ce805f000456f81db15ca0b440ea8ad90096296c0068ae319a62b7410285f90c5617d42f88af1036e02bc0608167198601b418f8d2909960064017835915c23e1c10d400d8096296c0728adb01ae2bc40008adf04b606dc06180af001a113c25880f9029609ac57281f10bd6186418f832e84d7052c25880e515b6035c0008adf03b6075c56b8d251ab903e6057800d1ef2000456f82c515e2096c0258a5b0182330c03686cb0996137400c801b005e2b7410280f9047217d42f8821b05420a8c570829907f21444579855f143d03e627380f8801b156c00640f9998a2ba2006c00115be012c52d8af104b6003407c82eb04fd00360728adb01ae000456f82c5036e02bc365814b05e6183c2e58d4502ce2b5c191800d026d090e0ef8afb15c903e6578804b14b602bc1b180f900dd012e0258af0813f15ac227404b967a030c55540018002012c56d80e5039e027c52d41cd876a0ebc313404b80022cfc0db81e30096296c13c815315e22b8c56b80d703b607540ee8ae515b22bbc03b81cd15da100c25985631ce2130c39841cd8002012c52d8af1029602bc661806d01f3006c3978067997e2ba2025c15d00032cfc0db8a5f0b8e03e4571827914b60004025805300ce2b9457785ad0b5617b40e68adb01a207c4135874f09622b5c57681d515b201dc167856b15e6090c20885b8859f030c057844e839b073c58581cc81f303e409cc0d701a6007e56d80e514b5000652f85c7167e06dc0ed81d715ae3494000813915e6007c76840f994be171c59f81b701f2183c30885ab0bda019c52d80e504ee2b6c5788add03e22a4c1678ae8952712c40728adb036e030c0578a9315ca2bec57784b3154e2bb42ad844e95f707740ec8ad71a4a371a553c059081a39c4372861b0ea50b3e06180c1154e092a07cc2eb167e03e4167828504163b44578826515e51b8e3718a5a859f2cfc07c80e504ee0b3c56d4aa9996a2b82549c1b703b6075c0ef8ad71a4a3a445774a5f967e03e42d3860b00ce296c072827904ee2b6c57182cf95ba32d457082c3054634d2132c2c9059d019e5788b3f01f20994571827515ba00d403342658182034c132855315b9019e03380d5076a0ebc576862795ce332c57441cd839e073456b8d1f15b1173e1d18ae88b93055452d420f82a62b6a07cc0c101f2172457d8adc82af09bc57140f995e209cc52d404b83ba077c0e9804b15ad027e0aa8ad6806f103c2058a92800f0e745754001849a00040e881d703be2b6c56c8aef006e01dc0a886e714b5000612681b715ca0b5400080e504f22b6c5788ae302a6157c06b832105e6183c30585cb0c4e347c1ad8ad90b2e2cea000cae5049a296c07c80770002001c04f8ad9039a2b6c0a880670b4e171c6e340f994b6055452d8ae505aa09ac56d81cd03a62b64577841102ae00d456e827501f2034c571415783a62bbc2cb8411039a349456c82d5049a01540db80c3015e342406980d515c62bb41908dc70b9e18b41ae8d7115c20cc41078f3305f6345a01bc1d703be2b6457780770dce296c121803702ae2aa2373c41104f22bc457182c90abe035c3738e68806f077c577841103ae2b6403b81b70186030452d80d10486297c01b8ae88487090c5784b3f8182092259ec3af15d12cee0ec8aee9553082c56e4aa780563392167c55f05e509ae0f1804b82662b940b8804a81f303e403b81b70642184a121c0c3015e02ec52d80a3059e0b541648ae115ca2b8c72c81db03ae077c56d8ad71a4a2bbc0a88df315ba00d413580670b4e171c7498aab15d100de03b8243006e2aa2542c0610e1a031c70982c105ca0b6c5708adf15c6082455382390bfa18bc1db8da715da1bbe28486ef15d5055e0e881df15b6055c577402580de296a00fc20f15c200ac012801f1b8a2ba42338aef084a33640ef8a851c5223540784901875e296a3a7c0d502ba240211dc2050e9e08ea30dc61b16731ba45764afb84d22bc244ac007026d186e19080e515b6054c0dd861b15be081412882d1046e356c2fc8ad919c604ec2338aef03b212f479c461b81ca2b6c57d8ae706c609e45718af1049a0c840a98895124a13f435e832f0c361842585c32115ad03966ca8ae701ca2bec5744af795ee331257dc3a715e12bde00d806e959f0ec45734ac587622bb2555c3b5155333941b68ae681cb03940b78d9500da2b9c00d8cbf15da0ec45784aa78e1a139c2728ae91a762bca09ec33302f50026003800902792a7e11f85cd1cd52a1606480e714b603ac56d8a8515be02c45538ae9153e092a553c0e714b603bc1d68aec953f00ac0598ce4952b0ffc2008a9395d60e745744a8583760b2c0024a838a0a0a7a538c05b01ce031a532c1bd058e19ea4acc079059a16e247fc2c505962b8c6be8ae091ab106445fc4bd0959207e36382e915e51ed60db81bb03722b5c56c81671e411d4e0b38ad68e9f139c57847458032) (ReplayFast.packedGroup 6 0x9456b801d004600041fe8401018e2bb40748e1914b63a2c56d40678272073457980ed15be009456b81c1038a2ba4079800105d20b8c5728ae1064a0ccc033836502f61034200847b15de2bb425e8d4a839b03b456f802515ae070403b81c515d20954274840f08060734571813904360d7452d8325049e2b920e6c403018a071457480ed15be009456b81c101e6000416b82db15c22b941048333064a0734359835d15de17d400685d315da3a640bd4403838a2ba40768adf09d2009456b840306460e7a201c02515ae03b456f832306bb0714574840f004a2b5c0e0825500ee01542de8d1301da2b7c27480f30c261aa411f8703040a2b8c56e806506b90e7e0e28ae9004a2b5c079801d00460004064800d018e2bb420b841315de18d457540ed804e03b409c8ae301e30b6412540ed81da009456b826b05be0b9416c8ae115ca2b8c190836481db0714574801d004600041fe840f081a10045798aef15da0b9c0768d85018e03a40788a5a85370a6c5784177838a2ba40128ad700ee070407982551a82119c5778613029601542db85d31b9605dc56d81970c510d960e28ae9004a2b5c03b81c101e609546a0846715de184c0a580550b6e174c6da8333032e372c3148ada85370d94063428f804a0c8c56b424f85b60b845718ae10272096438c4207804a2b5c00e80230002081a0e2c029038a3392103cdb301de2b946bc832515bd07160e2802515ae009c062824b06462b7a0e2c39f08422bbc0128ad707fa072420a8aed001a03cc12a841b15d601ec309814b0166005c03685c8827b173473240a5804a2c2a033c5d90c5a366a012c029004a2bcc2a080a5004a2bcc16e8ae305ce2b7c12b82e915ca0b8c5708db9014a009457982e715be015c07f8ad905d22b941718ae10666082416e8ae3027204f4062807704aa03cc01485f51a8a34cc2e985b9051e05ec203850500cd009610385f5014a009457182d915be0b6c57282d715c20714574831f0d65081e07f8ad9014a009457182db15ca0b5c570833305b22b7c104813d018a095407980291a66174c147817b0a0a1424033c47b07be2baa012c025038a2ba2012c02514b609b402980ff15b204e409e807704aa103c2de85a102720994578402581fe2b64052802515be0b9457282df15c20ccc1a080b1002e36ec09c820715ba09dc43a4025814a02c400b8067049a0964012421b827213a41278add0dd21c1457641c5814a03141cf40678052019c09c813d038a2b9409e80ff15b201dc05280c50052339457484e91d5d071609c829b15e104f605280c5016203fc56c801d0046000405381c50372070c5778adb15ca33640728e2505ca2bcc52d8ae315be096409e8ae9075a086c576413d80022a1457840a5800202941b38ae481530ff407980270846109420f8ae915de2bac23e8e6d06d6100a052c26b15be015c07f8ad900ee095407980270386029414380a91a4204f41fe8423084a107c2df8ae915de2bac324847d1cda0dac199849f078d04f6011801d0002031c0548d21014a0a1c07f8ad9038609ac56f80f30052009c2d686110c322bac2e38e7b19ba2b8423d813c8c3300a405286111b8a2ba414380ff15b201dc12a81c304d62b7c02b8023003a000406385ad0b7e19241b58559000214141e3847b095d1846052828701fe2b6403b8255038609ac56f80570052008c00e8001018e16b42df864901523484079802715de1844575847d1cda0ccc5708e7b0a0a0f1c1b585408c232b642e385cf89120f7a2e3c0570a0a144468d8ae08b5b171c2d68aee8b8f00046e28ae908022bb42ab8445095902a6052828701fe2b640e1826b15be015c03b825501522a5401480a501fe2b640e1807704aa09ac56f8057050e02a4011801d00020ff406385ad15de18445768d8501d22b8c52d825905e6156c2ab45ad881a15066e28ae8850f0074011800101920034063841915d9029607f8ad9038609ac56f825501e60074011802700022bcc14380c9001a031c5768415082e104c5748aef15d613a42cb847d014a1a6c322854b0d6e127e2828e7b15c102960068aed082e2bbc2098aeb08fa0294690866f02f2127c0cb84b103d23b2456d428795e603fc56c807704aa070c1358adf00ae00dc2de867100521504577828709d20e8457442878b2e09542a58505050d15061358adf00ae03fc56c807704aa070c01b85bd1a2600a46e18ae909d20c7c7578ebb0e06097456e8ae306bb334c52d428781fe2b641358adf04aa009c73d8ae1063e0a1a033c405081e019c576428783860d4402b8077050e0ccc7328341122e17e46a2862b0b7215041ae44cb89c62bc2201c3c706622a0a1b2caed01d2240219dc6e915d10a86574841916710956160825504d7009c125425595be0b4457282c100020d941658ae105a20cec572424385a62bcc000841911fd0736169846709d22a7a078c06301e20734578401f803e296a007c42300020b743868a7080172b7c1028ae91cea17e42fe8d1319c618e4005800f15de119c3a9400f95be2ba41028e750bf2338c6a2840f05a6052c02b80e515b607ac576800d02ce1ed456b85b906462252005c40f05a613a402b80e515b60e6c005800f04862bbc0f58aed001a1ed42de424382963a4c3a9423b85ba353210dc1651a7907ae20b8001117d07565788dc306da))) (q (ReplayFast.packedGroup 6 0xff413c8adf00ae09ec56e824d01ca2b6c2728e771a8a00943da85b8804b2bc456f84e50e7500760038ae304f22b7c1268af101ca2b6c16082dd05b60b5c5798ae515c213940de80370e31001e1268af10e1a016c0008139000e2bb40748025082a031c160801d15e6029413b8adf00ae139403381d504ca2bbc30785a1082235146ec85bc814b2bc400e8af30abe1c3402d800715da03a40008025082a031c160813905d6093456e80a515be3b6457082bf00ce01e4151828d0df632ec29f88ac814b2bc42af82c10272039456d84e5040a08e46738d450546183c57086bd05c22b9200ec70d00b6001c57680e90002009420a80c705d60b9c13f80e515b61c3402d800715da03a40008025082a031c1748ae5037a0b9c56f82e315c20824160824d00121b2c0a5831f1a5208dc2f98ad90bf2065c315801d031900960038aed01d204e4126870d01ca2b6c02d800900022ba407c8025014a2bcc20c80c705ce0b8c1748adf15c22b9403c82090e9206f473e85f9080e10342f68aeb15de07bc0cb818f1a522b62052c02515d2001c576824d15e2039456d855f05921cbc661814b03d62bbc0df80ed1efe0292012c00715da2ba407c8af1096200940a58cc30e5d03e60748af10e1a016c00084e709c62b7c57982e71a990096574802515ae001c576824d027a1cec07c413d881a07ac57740f981ca2b6c07c8ae5058e0164074813915e2299430580ed04ca156c4218af281f30164074813915e21c340728adb00b600043878d9115e6157c164840f01da183430586410cf606fc0dc8aef15b2331c20b8eab08f6384c57586b715c1009609c802515ca03e413b861b15b903e6572832101ca2b6c0dd824d15e22b7c273870b1d5e0e5c07c402581ca2b6c0dd800715da03a409c82eb049a2bc402d80010e1e009456f827f0486139c1918705103e1aa2012c00100b603a4387824d0e1a039456d82e50b6a031c57784190dce2bca003c24d01ca2b6c0038adf004a2b5c0dd815306762bc42b1813901ca2b6c09e81f10bde16847b78aa8827b039456d84b303aa2bba012c1670049001e0048001000e39e456b40ed82720bca003caf1000e02a61d58ae8800f039456d81bb058a015c5788563027209340548d3f07fe001a054c07b000d029609c81f080cf03943da8ada804b00240008142803b0cc46e6401181de08ea004c1c515d2019c56c8009081a101c2008aef15d62bb425e8eaa8013029456f800915de07145748001003a003409c801115da2b8c06284bd040e0b7416b84a715e62b842748e65195e04f200ec1c515d2009456b800915de019c56c801d004602a40dd8adb01da373c3a140ed897e02c40628cd703023b6a054c02515ae029456f8323004a2b5c0048aef04aa03cc0bb817b15e603b4054820f0c2505ee0bb80a515be0024577806715b20714574802515ae015412a80f3003a13a40bd85b90c261aa46a2814b0e0608fc57182051b162b7457683ad19d6296a0bdc1c515d2029456f84e90e7505de0048aef00ce2b6400080c502ee01ec5758485095d05de0bb8ae30162029456f802515ae015412a80f3002e16e43098d45029605ec57982e315c235fc12682591a3a296a0bdc1c515d209542748703047905de0528adf038a2ba40128ad700aa095416e82d715e62b8427480791a223992052c00915de029416f8ae105ce2bcc03c825505b22b8c09c802515ae01541728ae5038e16fc324813d018a0004257413d80ce2b640e28ae908f6121435b8aea814b071457486e9014902a62128e28814b002457781c515d20074011800115da105c14d4011803a008c00080c9001a031c20b8aec8013002456f801105ca09aa008c00915be0714574801d0046000457280a500220324006813915da2b8c11d82d915e6132c1cf401195ca071457480f3004a2b5c05286ab0b96002456f81c900aa009c4ac8ae105be092a004c28f00222b8c0e28ae901522bcc274813d004a2b5c0e4846704aa03cc1cf80091a8104f60e28ae9004a2b5c07982d705b62b845728325027a1aaa054c01115c6009456b81c9038a2ba4233806715b20954079800105ba0a1c07686011a8202a40a5832515b62b94075835f02fe07da076c06715b200a4013807900f62b840768aea8153004457182dd050e009456b81c9038a2ba4233825501e605ea008c02515ae07240e28ae908ce095407981390152296c0728adb00222bcc0bb817b82a618020bbc02700f201ec5708aeb02ee14447c140118272009456b81c9038a2ba4233825509d21c0c008417780ce2b640e28ae9004a2b5c0798331067e2b9419286ab0c0a3732054c139015103b620f8511053e062c1ef40a9804a2b5c12a81c90009004631980110735019e03381cd15e603b456f802515ae070412a802300020b7414380a914e2001452d40a9839a2bcc0e282a080cf009456b80ed15be0c8c571806701da2b7c0e28ae9004a2b5c00e8023000202a4572817707fa100436380c71c32296c2fd8ada82ef2b8c0548ae502720734579802515ae070403b81c515d2095407980011a82119c5778d8711aa15d2054c0670272073457980ed15be009456b81c100ee0714574805504aa00740118027000205ec2db86b506ca05dc2e9864108ce2b841988aef01520a7c06385050a222bac1b583c708f635ca0bdc1c515d2) (q (ReplayFast.packedGroup 6 0x14364228a1489e3037c24341bf837e07245cf405780aa015c5d544db80de02c412244cb86462ef208ac1150369043e3c887930f1a1e1440d878081ef1d2c62f40398072033c15280f7033a043a25fc079058616e225dc0ef089d12be06880cb1631129e220849f8aea0fdc070843885230a4428a443987ee3a8c1fa442399de1ccc1dc441b8ce612d220ac4f5098a2f6a208c457092635ba205c3271239100e492852b123510061b18f6c843317c410c43ff97c22c7c0cc8b0e87833304289411182220f0441b810511f10f7e41283df10650ff667682f687bf0d4c410439f819638d21cdc0d10ba90e5e58b86750b0e0dd42168de30976067c3264385870a300c2af8c22870b158c2ae8c0686e3161c2c488d886db364c7398c3907f50da6220857486cb1f3c29287d285670acc4d3435f996a092c173851486bb38dc18c435b8b8a26ca1acc457093211a219fc3530b390cee1a98cfe866f12644d541bd89f206f2199c32713cd0a2e162828a807b0eac01e4325879a3e3a04fc0ef013d0bd6073872882bf05b4362400b81de002a035c15f00d50bce20f873e85c3094475942df80ea2c12169c5870b05028e0aa832304ba34540518da28593121466e42c785c614446ee42b38f86079c41842ab942232ca154c44714a90a8e24b8e82854314041cc84c5046a13ba14fc6bb0c3e3dd214dc379066908f629b823c851f149c72340a583a60292146c655029e117a13cc37904f23bb2143ccf708d909e678884cc81f303e4695426b898a13d4275426589f608d462d4255821a0682009c01316ad014e03a8053019629fa04fc419013d093e04486070555090e2978698847f146428982e30aad08f6351856480b714dc02d41cd8ad215d2042c08508722be20c7c1cd031d08ee442892d06561f1a11cc37906ee2712084c1050212209a11bc3991951086e17d856e803f009426d8e57041a0124159801e841f1b34310866b19fa0cda0c6c18d032607642434085810a10e45d082a91759082600c80270251081e05889c0840b00ac26b839083f3014c12c82c51a11012e144804a83e31ac42bd84cc83d7125438a41d5907a23f20e2c4f90389073612f814c838b13f444741bd89ea13ec448418f829a09741288a9682fb128c0be417b80560a5c14e82e31d5105de0b68ed282af010c038413d9e5e135a09dc54f1b5d04e61c2846481f300a400d8126801b00345978b2305462caa076c05500b22d32072c0e5169e056c53c40e5829e055453740e389262802054ca0513f2283a053c0a7173a055454740a782ba054c53d40a583f212b2050c39909e1019e03a82c3054a32ea02dc52509e613142b28e4f0999012e28e850c806f077c256402587a2146200fc0950162038c6788298803b0fd41fc801181c60252007c7a10f8e0d4c3d8400d801a31941538c34801b0aa41528c3080170b742b58306801315442ab841f0a31000600480011d3a2ba2004c00915d9000600086e28013000400f4007873a0fe2000c00115d2001c5788009001a2bb2004c33b00032bc40048af3000203a4576842319ca0db4567400180122bcc211870d00b6000406380e515b6002457982e915ca06f41718ae100f2003c5718af105ce2b7c12d8057058204e4003800b15da158c35e860b0cf60ffc57583711b890026578800909c62ba42728adf000e004405887450489004657880070012138c57484e515be01bc7088e9e801703a457b400980162bb4578800915d2001c006c3630e5d002e19d8009800e2bc400480b3082a2bb41298ace80132bc4004815700122bc4386800101ce35e40258ade80131c34000800915be002c57180e71af1002e003800915be1d140728adb00162bbc0068ae5037a07ac576840515e2157c1758531000e2bb42b886f90dee0bba006c0070019002e578855f0e1a04ec00380e515b6002c572800d85ca0912005c4110b2e1af42a486310c150026578870d0276039456d800b15de06fc0088ae5001a2b8c09c855f00121af2006c00b15de0044572859701ca2b6c0df84110e1a04ec02d800101ce35ec57087490e3217f4006862f15da1bbc2a5401188222bc438680e515b600043788ae305b629c2005caf10e1a04ec0728adb0002002c05381bd03722b9456c86dd0a8d002e578870d0276002c57181390abe03b4004c0570e1a016c004860f0c1635146eb82391cee2bac1018add06e2010c016400b8e1a04ec02d800101ce35ec5388ae105b62b9418f87490bf218ac2fa864101ce001c00480011a1e0d6456c8331032a11ec2428aeb08160da435c400795e21c3402d8001049a001c571827b01ce09e456e8adf003a028c050800d15da004457984e51cee17e4315800b082a1a8416d82f9089e2b9418f835b0b2e12f4577400b849a001c571827b15ba09e456f800115e21c3402d801d001a2bb40088af309ca39dc2fc862b0142028c0738009001635ec5388ae105b60bd4572831f1a1e0d641ad8ad90662165c0ca89b515de121428b400b95d209340038ae304f62b7413c8adf00022bc4386805b003a0034576801115e6139473b85fd0c720024209841715d62bbc3568ad70016050a00ec00715c609e456f8af100b6007412182d315da2bcc00780a8803b2bc43868001000e2b8c02d801d15e6004400780a915d90076578870d0002001c571801d14e2) (ReplayFast.packedGroup 6 0x1a0c268487586b621746704789801e21742f840a98f1202a443a488f8fca2ae463f83a9190921d65dd8153181d1b9e06286e682ab05540ae815314e505565cc8155150d21767c284f506b5133e2c284ce90a733946e2839d018a18da327c0290c9d213e25280a7015217c23abc0c1015e0c1a0c9c00f06c207ec0c98b070ead1fe618387f88f132ef40a98c108a370e8c78c851a8efb0f5475842b5918e33cc14140a9856a02a2386c2970f85193e1ea8e0e879f0f3c28c450d8a661c32279c4f30a52149c29288b489e713cc465852f139913ce295852d11710ad628686a309e6193c15a46a38d46282c24989fe8a1b1dec279850c8ef71a8c50c47518ef61d443be87890f0e05d43c9484597860e945e5484392be24bc4e588b5162a273a3d9c7b3119521064a089691426231471f8a148f67251c51389df14462c544b640bb8f6602ea41ec7ff06f21f7a41bc4631ea1110e61083ad18390aee2ba856f088610f41748d910576031a40fc837103e0ea41d98c82906f31f455983ad18f1209e5348a5d07522c24000882703362d62418cd19047d209e5b383a916d120961ce85bc812302442274693997e1a4a40fcab5074a2ada2fdc5fb0b7d146e1ce851a90370e7470f851281773a3c05d81531d1a29da404c5f1101217ce2f98a9d09c62a92404c5f102ba05545cd84e7172d146e70f851a90072b4c12e8c5e8f87002428a42e385c60a5a3dac04f072117ce2728acc8be317c42f946f9901214a43c741298052006c09445bd8df216f23d9c1550f6629d205dc0bb14e91ece1d983a9178d1d4e0ad81551eed038e059806c8153038c05446898d12194a025c7530f161fec02587b28c0b259414488ba8097181402547b19e8a109425640a993ee287424c80a881c727e407180a88f23200c4a5813513f91d264f18d3713d51aee4b786bb196e3c2c4a18a1712d61d2450d457f8b0e1b043418379099a15fc4bb47538ffe17d43fd474f8a6a14f44a6474986a6166a2aacdfd0aa91d161bf822d09ad1d0e66e80de82133be408487b68e7f278c20a89c28e77148c28e88b08e73228c4c38983009625522b2c4330ac91cbe0a38d0b039e130a394cee11345171629285c48ad300d42b441f18b0a07c2033c0cf00cd07e606981f889a709cc269420580320812392c0d714c91a762c4869c838f071c7b24719990e2aec1d48c808e2b0de41bb87c88e1f0d6c29685c08ae33a544c445558ae225ea226c44d0aa90c2e15c830a8e1b14d451045558832155204bc2e7057e092c00c80968e13193c286470583121232245c0df09151c0e1f882828df72d545818b1317ad1a4614282831e86154a336c6910cd916362c5858d10b91be65ad8ac1157e0ec456342b59412124c4fd4185830a0ad237bc8ab135e0a244ad46f1830e1232377c34306b51ba61a183608dcf02cc18346c98d923ba2371c9790a5e22c236ec8090a461e42363c819045200b235cc4990669113605880c5089907de0fb84c28d6f153468c4245848a2754460458188aa114c47d858108aa114c06d88388d6b241c06f46b392ea3412356c70d0d511aae0ab8e7309b91aa6016837f86fe1352351c84d13491a862498a188d37332c349cdc50ad919ee221843d018d19c605980c303f919be22285748c9b23ac22088f1094d191631680c7088615d2320c635087114362868a028c7300ac1eb46379b1a145a31ac0af13791176092845c8c6712b4318c1d90919093e297824e88bb046c016435d8a4e281a107c453021a0d7422e417586a63d1c24a8175041d04e60808139005918be0588cd48a83073c0a341f78166030c0fb427f850236c413f40e1850209fc0228db08137038404d405d80ba150226dc05d09b5073602e81cc8c5b017444b413b80ba04ea315c05d1a4d18a602e8f5e83e701740f9462780ba3c6a310c05d194d186e02e8d7a8c330174711461380ba18da308c05d1b65183602e8d8a8c0f017466d422d80ba08b2063c05d018d00b602e802c8c0b1a4c345409d87a2146419e8de8808f0274728804708c918066f8848686af01741ab802c8bfb04d451b45fb8c920f1a0bfc17f022917e607380728beb132468345f394fa05745cf45f182aa054c54845ef86f213147768f111d7917b664a8c5509ce32222ecc0970369172632c852509e617222e6c52b098a337a2e4c4c51c61132e5d88323188902f67ac8bb68177054c544406186420c7c5d5405f8996314a02ec0bd0176018402f805d0e4a0d9c39c87090732171e7ac8bb7063e2e9a2b2c51d0a6615922e2c4c509e613322dec03d15a23d5c65245b997c60c8c5c7403d9d6e00f45654509992a32342848c6a8b6f082c26b419f833e2d4a0cec5b7033a066c5b545b78002066458d45b5908220ec24c884e8a7f305c5f781991705136e03f8ee4833f2c440cf819916011016467853f12090bbe20282ee84ef010c105827709b5036e7aa810d06b9036606d80d88b5b01dc42940d981b230022c1c0d71ee115ee1908c86881315ec5e28409179115ee2068407179d15c622b897c8ad3099c7564563984e30742748bfc8abf3c0c06284ba8abb0e6453441c393ea2b4a0dcc1b9038206ec0e38bd8837315740dc81c3173115767bd8b8a8a9f12f4223454b82aa053c53545499696056c53945479aee0d022a0c0811d8d14fe487849911f9))))) (q (q (q (ReplayFast.packedGroup 6 0x2a438c854b0ff613e43ff42398dae051a108c239071502ee238807c80130c7403e80091ec20d2c23887b508ee04a2025c04b0ff9002618e800900fa0d0c1a4834b08e209e4698817702d202ec108427980fa0d2c238847701c708240784009863a01f47b0834306c20d241a58471032600240718177042305a402084c308ee01b47588d7281c705dc1ce86de8013064c1b080e30012084428b8cb91b1a0b5c13e4211883208fa004c3610326038c00484130a2a084465c844b01de09f2108c515197218e413e419386b63e1442e85710e1e1d3c098c4c504f1002645a82f30012090410841219e46342c24440bb87f6130c0b68129120d02a6260815480fb0d0c1b08349069602ec109831b043a089c11280a900fa0a740988121098e0b8c0c9818312de23b432742e386c215443d988950a1a26ba0c9c12103060de43274131853a34ac23283a106e604c423a836103f6060c0c987290dee2ffa0c9c3610de625bc360868309a2386c2628a2905661aea03ec0a901760894113821d06920d2c1a1807d032608e61e783908327084c090851b06c21b7c0088d0d016203bc074870282430d6c7c285710e1e27241bc88750d0a15f432d83da80fb0d0c1a480bb043a02a428d807d044a089c18d821306c20d2c69584650c420dcc098847502f607ec252851b05c61c341f680b1018204843658147109e1f920bdc3d11bc21bc479c864082630f7c1ad8f8510ba1c3c4e484750d0a1d3c0fd800f0c7e0e641de87111e46051c53480af012904866478c850756324a054c0bb044e0874109834306c20d241a5844709e604844b7829d0aa204c4054838b04721ecc42087490866210c1ba8c7c81530d0c1a583490176084c113812112de0c6c1128609026211941c78f7307a602a2098c60506b502a61b0847503f60514054819282430d2405d8227088e089410e831b06860d8409084650bfa13cc1ad8f8510ba0e4c2b884ab0b161644342896312ce196c79241219ee6189c44840bb863a3d84098834312de048408180bb06c20d241a5818308ba0df41b987b5064a05ec2cf84c70d62195c22f845508a627cc4f88e3313dd0df61be80bb06920d2c25d8d3100d20fec78f83f889770d0c090813112de0d240c1845d06c2038c1a5834906fa047405d801107f2104c25d828488bb0d6c42e857f0ae10df609084788263048405d807d06860d241a58479022e04740988d3100d234341e7802d10321ed2098c0bb06860d2c1a48121099a09f479a870d08ba00ac7b087b4824302ec1a18349069604846f381250efa0df43e1846303f63d9c1b0815501c60b3c74e8f3902621224447437d9a623b4c03684eb07ee02bc059863506fa04c42e747c39ece07ec3c4477d899a09fa31ccf3508b913ae6988ed307f5133665a851505ce1f0a22ec8bd060e03bc1fd40bb81760c72119c3df0e9e15747c240bb86863d8408180bb099a0e2c1a4844706c211e40b680e3903e0e8c1d080c5016600ac3fc40bb81760d2c090844706860d8441b80e3005613aa071c34b024220dc05d8125088e0d0c1b086df01e2038c1d140bb86923d841a1885d06b63e1405d896f024204943a783990b820bf434584c509de08cc13f40bb863a3d8422e838b06860d2c1a480bb088e0d8423c863900560e840b6881e8c733d8422e838b06960d0c1a480bb088e0d842fec51b0dbd11761a1834b06923d8405d8361088e11740158d9d09d70e8436f445d824a0484726851b0e1a117405880c50efa01b4418881e81770c743a78f8507320d6c262858510ba1704279844702061334090812503f63d9c00785fd05fa1ac4345868109d62f7429883730a260e7405d806d016202bc05986350e1a04c4244863891770ed41db8c7c91732e641918bf8915b22b4613454b89fa13d440245498a961522153cc67186e0a9c59848b590b21dec3fc82e704f922b60a98bd2912f325464483af1579225637b8c6c8e9325944f089dd1c1622ea2cfc361098e060c2cf87398e922794780464f92de193c36086970e711b8627284e3189d1b7e37086df18f20ec464146e1990e1b84648459f92de1a6436689890fde167a1e7c17b079d224611f80c50e19216605880b30aad1dee16e83068ea32aec0ae8c10898f1614263474f8e9e265a206c40d00cd1d3e48f835312ad1d264f68ef313d51cfe3a7894a8e3f162c6a846a38d461dea056c0ad076e3824564471d81de0c1a375cabb19220eb464344cd86b613342b88f8510ba16141bc8bdd0d0a1a0432d845f0afa1ac2327c74913d118163878f8510ba1baa263c587149218144ee42398b0a1ac434082391392131c42c8a170e7e0e5c4e840f1850a03c4140439386b63e141c9885d09550b8e28c82e30a250f4e695864f1c1e0f4c766471b80d23b5a2ebc52d0bad0a26007836103f612943f28751181e31a414482b28de707ec37940a9894a02a2379c5850e5228fa2fec1fb0b16164446889970bfa2462376cc6b18e60a9459b46eb898a133a0bac3611c7205d2370c3a519011b7e1d583a718f91b5e06087570e050d961b285270a561ffa266c5250a5624cc4e9835312c1012e3f3804b0ffd12ae26284cd082a0de44b843938d060e4a0bace2d017202d40fd84ab02ea05540538d9f0e3a1c6c38f41758dbe1bb437986e10dae05d437542398b0a133c27e86c10472) (ReplayFast.packedGroup 6 0x1a1c3688d66872f14bc1cb44518a5e10b41e740ad815a32b2223ca4d149637d2179c4f905e510d6219839286af125c6f683571d021b4c3308663086a10a4774859d0caa19dc2a28e05096e04343234439892e10e221dce4109a910e625a8dfb1e0d104629b8450881f1cec457852913750e4e27c8392881b13e44d644078b0e162447a43fb84ae31da174c13b0ad90a76292829c83e31a0c0f8429d89fe14dc14e86a70ace098c17443f986f237bc31d84d3077d0fd63e0832d11c50f6e1bc8876879702cc1e5843b08710f563f6880b0fc209e440341258b1604920bdc58502f50f4e27a8e5b1c02359a1bec39905350dde292837c85570ddc155841486f714b41bd41258a4a04921e7c58b1e790ece06a854500090dee10b84ce85e70dec2b240919cae0bcc0488cf0873f012400843938b1614dc2d2439188a60b4a1c7c399092e0cd21bec58b0a6e1b221bdc9090be90ae615c828086af114c14ac4971a05064e42c877a81c7038c09d82950326144a02ecde114ce00946f4863503b20172033cde107a2019a192c0c101861562185c0eb09b5019e033851284333cdc10c42f3818a0f2c31b83cb08320fd2174c2571c050b8e64384e918a50ace24b8838853b1314340868d09da381a144c6831d89060e262818284ff163c208427989fa17ba10cce4906ad07060e085ac8423086410842758d7e175c2e842398c4e121a113c5190d6e1452047c08f073d08963a783991f0908767968572843314ac29688608423219c297888684071b7428e86f883ef0e746e2851683270f2c063418d80920c2a0c1c23509ee3d4c760417b86f617320bac5b7048d057629485271141056e077844882730e64132412987a237da092c4fd0afd0476174856e82370bfc21c40e382761452054c2750add01f601683d50a31019e212823e80af015c294852d1361015e45885251155013e2cc89aa80832aec64083b3192100d6062824a800f010423b80068013387c74e856c800f0d0c0048035063a0d2408d8f2b044a0d2c7b080e30082064c2ad8361049a001c698807d19a609dc0b7816707c215bc2ba8e1f0832015c2ac805901823ce402783a7023a0e441b7832503222c1c0dc815b18d2322c59a8c71080e019a027cc93037e013a003c343001200d418e834902363cac112834b1ec2038c020819302960d8412680a90d220be417f82750ca204940038e4107220dbc19283f7007615ac33d8897036e04a409c86e10d4504e664283af157104a66438c6b15762cdc629840f0596014a003c007013d04961c5809f1b42387c2b6411b801200d418e8225043a0d0c1a583491ec2038c020819306c2046c0468f0d019a0844158824b0a2a156c12686df002215ac348806900fa05bc0b3862b07c206dc0278057074e04765bd8b31176a302462683230b61015e5be8c0b176e2ccc05e85b0809f321c6358b3718e6015c2068c92806b0d0c1a583491ec2038c020819300120d84189824d063604740b5816d0d9e03c414080950056080c1028cb50d26013c01a4121903203c208dc39d10a600ac78640e388ea0102054ce2d015605c203eccd30e3501160928a6b02ba2d92020c0e3008200241a4834b008a11e403e831c808b0024020811b0152038c1a1836106920d2c6958471008a1a6c0fd869102ea0c7417c82ff0ca209d4156821d0c4204a40c1836107c2116423881fb01e606340ba8d2b024204e40bd8eab0c1a0fda0bdc36102f60fb428c848705121f94089879e82f715b421c80ad083e1f940bd8b56831b2e0459b85b3182104867918d0b02422c1c3f287630ec213d4649418383f6012c3a88f231a160484583815b16fe0564607415b8d4613d4384885682530f7c7c287890e9e3c8c2ae412582b60564543411b844e0c72054c0e300120114054838b11ee089c07840a98012038c022869106920d2c728804106860d840548d9d1ee603c479986291c1e063428c8471028a07ec010878905122c1c3aa40a9844e0e2405440e380123334020834906960d0c232831d08f207dc0c980bb06c2027a05dc6cb19a619ba04fc719009f013c55983af18f1013e1da83a7156900d655d8c11187631ac2b480351c7608642d440418082013c18d8009069602a4231809e815320647a0409f82521ed2020c31b0012027c02086cf00d9027e18d834b01c611c404f800906361b3c1a581fb024a046c26e834306c201b414280f1005605141d085bd0f1215ac0aa8719112e02a415988d10a7a1f02054cc09076a2a1a04fc12500120c6c367827f00da32d414285150a32027c412407d844e08941c5839106de129a022c04519863b9c036404b809605640a98b4a80972d940a78b98801301f41a1836106920d2c0048213063608741138225017608e414e8193098e02a4720838b072200a41b7837303260d8423b8145009634c466183f68097060c2a8896f112e152439c88ed009502a61a1834b0692002411380bb00fa064c1b0847703ee1b7c13c80a883ef369474e81f7074502a61a18009044e08e403e847706960d2405d8193044a0d8436f8011097a0b8c054804b0a961c62171cf23028a051c244802911923de211cc34306c200241a4821d0a36089c11280bb042201f40c986df08ee08e413cc0e90d9508e61a1836100120d2410e851b044e089405d821100fa064c36f84770472)) (q (ReplayFast.packedGroup 6 0xd341a380c901de002c180830711d601fc24480c7021e03c46c986c51b52006a087c019004e04b42ec40c7831a06d47b38e1703c2008c063407f805e02bc1a580c9069a03bc1838301001623ac1a3847106de0e8c260807f1e4606ac0d680c702fa006c010800f021e3c7412d84d710323c4c2a987c1112e1b845de850905c61e42087c38b013d006e06480ef00160e8c365806d19860bd426e801900360a5c28a83dd09d6012c0878119054e0f0c63d41198e2a0e9c05e87a8821f30ec59b8c81191a14241f18c6a81930394074806d00e600641258e2e805f0324017843f018a02cc087830906960392087c02f019210fc05980c50e8e1c0a064c02f082e030c20980b31b2601b43628cc3002e094c0da8347090e0652017c347005d01067208040805f032444d80c3028e02cc062834b01ca00bc750811881cb0fc43818ab08193226c06181470166031406484c3069a06c4668800901ca365408c40e581ce1d3c0078f85021e039208cc5bd09461b2c0af84d9029d032606180b3018a02e43038746815f0dbc1a380af07461cbc064800f01cd032605783a3019203942a4874f1f0a043e1cc87531d0e29b2064c471074602bc0d880c881cf1bac27b8c83075e2ada064c4c30042055424881030e9e3e142b884531d12168c2de40af88e20e8c0cb84b11b2636a408781690d8a352426180b1015e03240738d73049a001c2ba855706ce11ec1a38f6b004e03cc0c0834d04961c3414c81b905be04dc0bc8385136e158c08c84e509c62fea0bcc15303de17a42e9817917ca2e545c682ef172504de0dc87c5070a07b42f585e90b96174c0bc8136821f36a46c9847107460d1c1b0818706e636541a684c31d4206d424880b101ce35cc2ba8557090a0fdc6c688f704960a343e2800f021e1bb427c87c0851b0d84025874f1f0a15c42298e89073219841468bcc830f36a41d184d50946053e0c386df029e3e141ad84f50749128e1b0800f0dbd0e965a88b89170e0e945c18d95068e2db41b08153001e2e02221c4f509fa26da206c40d136110960748574883f3d3454c436391e611e2138c36304e1101e7968d5f0c3508c6015801b04610f961a4830287b324ac29b892687af254c4a7853312a10dbe1a38360861723343cb40a98aa60b9c05442c7884a3c5a156c6bd0e4a182a148c633094909c62ba826199a6135a01dc03b0c623ce212cc56d011a10945ab42538982119423c422d8b6e275208ac11508f1069e29781a6807f00fc7a3421981a2179a0fbc7e70fd21f2c3eb87eb06f210bc02d4189892e34b47744187830e06244228bd083130e9c1d58bc0830f2f2c5e383b1177d025e65a80970435050e2c2840681ff03fc0a183af07562a320a1cc19076e2a2a08ccc230756307a02fc06100bd01f628982910a2a15b426b813d09aa02342b784131982358c3168189091100ce04180331e1e01f41ee83d70166030c174407d806601f42ba40eb8732096203ecdf109ae046412d8eab1e1e00cc04183e500fa3ca41a28189045a00b436384d501be083412981f71e6a33ec0758475028503ae23180eb015a11d4010879a81ff110c54840eb82e2233203ec4d71be6046412d8eab0066020c2b68d61083e156426a8d8119a6358415683e504c201f410c8f8b030e03fc063862d01d605c4010800f0dd6073427b80dd181909866698d61056e087c1108cfb1abe398423a8e0d004202b4466879a8233046424441cd84be09cc54d4119890a135c0198d610ada0adc163808304b613541b7827104c202bc1a081cd031a0c041a786c7036a04646f84137801e2e3c2dc813684e30adc00386350601098620e84ad04b700cc2ba856d1ac2107c26a8d1906de0f6412d808d0911096e242830b098503361a0834e8067135406684710065033634a84d7019a082c1af40cd8d2a13542098d1900660334244844901de03a469184d11c1a1c0c12d846308ea128a12dc4891c1a118c23a80211532134c3b9425984c20964565825b15390966138825918b5098663a8aaf04c2311a251c113153200843b540cd8106128c79c80cd0c25128e20984d51a32128c4ba451786960d244e344ff8296078c25f8d49009512fe0a38145015e36fa1dacc9f1902165c65040bf868e083414b82ad017e3caa067c4ff074e0ed45454093892e114c7748dd10d9a1b4c32a867912263812048c0cf097d007e1e8801f068e024c04842ed85da1dfa286c0c10a190bb617687c48a1b02bc1844041808222ec55b83b1156514064ed888489ff304c1d78a8889ef0edc1d58ab487871e1c3c083c30f1d13ce0ff8d2289d73e142b8874f06b60e641bc84f5193506f62758503037a140450f43db87b621fa276c5850b0e2222275c1bd038a224a269c779092e1dc2268c0b11b6d13362b68dbd0ae9131e436813510f1067652e819d075a29a2017c3a3074202cc01744bb8832155a24ac027002e08c21c2c3851842309c2b08c04843b3a741d18e1f043910de1cc86a2814313e429b8453073233bc19a84230cb2194c24e84370c7a1a3c65b865f077a02842cd8eff08d906760ce8bdf033a2c345ae42b3892a0aca22ac49708a905760ae86e2896f0d1c4ae44ab88a6242a1fac3f51101094e0738252873b36941ce848688bf34c404d86090509117629e85230e3d0e1e40c83870d51116633d83f688ab) (q (ReplayFast.packedGroup 6 0x2d5c1a2834700820f44032805105260f2404083ef07da19ec0288293004e006467980810b7601842b740658686037a030c1b7084e0cc424886190c220d0c030812f08ea049a030c46502860184583819f0df60b4418f85f705c10186336858d0d32351c330883510763a2442540518532231c76f4041867a1232017c001118600bc00088de805f00043de8007001a00045b7400d8002248c3d0800d125a162c4928585005e247c44e84970a5a01041a584731041010644e852d0b0a234c10b82fd1c8a1654330815302b2185c775846a805f247c496800d0f420004017855b109219ac24b85850b161a6402884030a3e0d3449481fb104201740f3850712421294506867708ae07ac23f8c2505aa198c1e28468805f24b42c2892b06ee249a006c92d001a246c01780410b120d2c469404180c2247c46988cd085a01040c44061869600ba020c04108a22272020c53104360f62017c00d000207ec3d0891b104224b448f81e70b16141c24b842d0cea19dc0c4864b0cc614c401788d306922274297824307d615e465e8a44805f20840f38589119a04141ae802f043624aa017c821034e2272006c8f30019006e493838f123d003623c80018036000423887af0f4a1e8c3d5839908a6003419a8cef0142124424c849d0cb2194c3d687a70c7a1a3c32f846d005e1ea427a84c504d6108c1de83b309dd00be24384d51be20fb47c68de116ad00361b9837909aa1ea2000c01b001a000423887690eba1d6c3b18399008200bc3b083d306f21d9419a8491093237843af402f80360034000804109aa0dcc01787630eba0e64238875b0ed2028419a87670932129c32683d10ebd010600d800d00021d8c3ae839908e21d6c3b4875912060dd432c83350d06124424c84150ebe18043b040018036000423880410fa21f543e587c900c201947a4801b07321f2419a8491093218043e640658f9e09d427a813080c3006c238800100821f243e587d1005e1f3c1c5827900e61f4a020c471003600340208349068a00bc3e0812b06c2003c03081090f7e13d45c0406180361e5a020c01b008211c43cb830d0efe1edc3dc820f0426085c032404188e2006c00680070f7208ec2c580610c9a080c1a18361001e01fc1b6804100cd01fe61c8e9d00cf154444b809f0e720dcc4724061800e006c00683cb06860db41d18361001e0184033823f013e33040734061800e0da4220808d138e130a000c00107c211c4017838b00c201ce00480730aea16f417d85f880e7002400d8445068a0d241b0800f0616027c17d80bb012e38ba030c001005e11c41f0801b013601fc2a7806107aa2002030c3e11ef2051c74e842706ca0e2c030844b0826121c039849901120e64208883d193102263ee87fb06ea152c64f4061884e02c407480ef0e060fc454c81bd0eea1ddc030823c80ff006c1f0809b071601fc04488050ffe20f43fa83990a960e7464d409b83ee1fb2044c07f0fbe201441e880b07321ae203fc3e1085e01fc3ed88010ff60dd4050407f8e2a152c64e40738fc61fcc3ec87f504f21fc2017c01b0692377c185400187c2006c00084710f261e143c1878d12060e641ba8659066a1a0c2488499082a1e1c300878a800300341f0802f08be006c23887b7001a001c238812b01120004088858b0a5e006c08684ab0f31014e186837501b500be11d858b0a5e006c0298073005e11c432d876f0b0e1b0a039c21300360854032c4d70f7d014e04483e100a6006c006858700ca11c43b7406580ca01cc04d8a351462097c1398df319d628aa039ca330c12291a032c26f04da28d46e48a2c80a714bc04483e10036003412786c305d6196c017826f04da095c02980651b92182454b4065964609dc53140539532365c593402f88e21dc4481876e80370034238801b000e00bc195880d10f2220443b84c71c960e642298286805f006c003886d00ca247c48e8821125a249c03f8e4b07321964329863d0d1e197c1de8d671eb60d641ba8929092224846f0891a8037006c469891f123a208449689271d86114c1cc86530cba197c2f28f5b06b211b4248892102a612240b9825480370ca440e88d911b6238c2298e4b026a0e64143400d803602c400686cb0182051c01780af097a130423880530042029c1a5807280ff21b427d892680e701cc70b8f371cbe23a2039c3130652385c48f892d1e6e126449040538962065c01780af098212f41d1801b058203040a380b1001a1b2c0398053119a1f0427c87c505f23d0c717405381621b2c06081470f721f0467c82c1032e12c427d807f01920e640638c1b15922f240dd80d100a600142a18c5905ce32aa064c79d000e1de2063c4fb0582127424d80531516179c06b8aaf05ba0b642f9405380a608640678f81163101fe1a586da80e717c467c87c70f721b943e08399038632a460e81bf09360862006c01b0182051c058802f015e13041a5800d119a21ac1fa8073066613ec2f88794801b006c0608147016200bc1d180af097a130403f8e2f050a32d417282e71b261b1466182bf068e13642b780c7001a17040258bbd190e324c233878480ff006c0608147005e0e8c05784bd09820b6c16b82f9199e0b64070851509b20d1c063805f00fe0f5c39f80f70b2e0b8a063c443081901fe64a88ad001d006e01780af097a1304238836f0696) (ReplayFast.packedGroup 6 0x2bc20f803b003609340d980d70dd209340d9803b00360d0c05b874f1f0a027474a40af803e11d44c084770076007c4d9898f1346125c6f686d30dde33fa04ec2a10d123bb201dc01b065602ec3cb801f11c2238c46d82a10d161954776847511b1007e00d80bb049a007c4718f4d11b610ec09c401f813a000400d824d09ae11d47a68349007608741a584d501ae007c05789a4803f162c248884d092e25ec4528829072e25cc0128129003d035e4dc8139132d0276000801b0656093419987bd1e9a0d243e384d50f7239cc24b841f1e5a357c0a38e15095a044a00dc00d08ee24b4491801b123d007e24387010999006e00d800d003e125c495803b849a3d3403d8259011a1354380803a8037003423a891d124a0de400d401f803e11d4006401f801a2474281801f123610bc1ba8079925a248c486891e803f007c23a8079128a2504092897e80f301e449d809d129101e649284330b0a149404e83cf1269007e23a891f003e25fc49d80dd126d007e49383991246156c21980dd08463a0406f83730926007c03c40bb864e02ec12688cd125a1c1c1968927123e029423a840a81770c4c12688cd08ee02a203dc0bb04be094403d8c408177317c134827304de30ac5508cd318910296023835680f3248403c832711ba267426b898b0692266c1cc8183114d0276219850307f101e619388dd049a262c75f899d06920e6403c800904c901e627d8235049a267c1818079189501ee4018c5f19a60fea03cc911114d01de5518acb09d22b5203ac0930615011e03b807b00ea029405d80eb0dfa01e4372809d0e461d042c580d7020a07ec39a81e7034617842ed85e50d2e19a42ca80e109062904517873d0e5a0f440234105813a041206bc09d0e4602ec37e852d0a5e1cdc4798720813b03ac03b807500f21b9408381a50bbe195c725872680f301e404e8475021d027603c86ff0b1202ec37e80770bc2176c2f285e30d2e19a430f810908ee1c9c39a87411ab2162c39686c301c214bc39e809d0e4101e603c84770e6901e63a0870b00f20d0c38b80d70622189436a859d0e4d043e052807700ea1bd437f83390e45042637f830f0e2d02ee0848349068a029403b80750dea1bfc38b830f0c46178c19c80bb0e4611d43724109814a01dc03a86f50e6a0d141a487170dfe0c3c31185e306720416238872281d71bd4052c0a501d503e604987e481d70d1c03b87170e821cd4385869f0c4a1b5419f872681c301ec03c85230a1e15dc2ca40d786a61c5a052c34b08ee1b94049c0a50652038447188db11d204d424b8093073203ac23788d70cca199c479868f0da6238467f84f5098a035a049c0e1014a0ca407c88e911b6125c46c845301260f9c48a40f981c2029419488e711d2238c06e88da81ef206c65240eb8732226473f846e81c3052c01740df92a624f44a282f312a102960a5800c813716d424b809a806b02c46b2402b87420e8c01580348137124c423402180421db2043c34b03f5016624b858b01360a3c04d83e10a4e10c40c4853b0a7212c424b80df0ab603842528e2b08f6021c0f381e903ca016401b84ad149e07640ee8353147a070451d4059883a10845298a5100f601641b585fa810f12c407084a508f6026c1f0855b1c5615e42938431031214ec29c849701be065c25c8a430cea19dc33981f5014a17743258663196e1074210814b1bb633fc19d8a5314a20d5402c836b078e190c32485cb0b7e021c68f846a81c3026c1f084310962125c2ad82a881bf156c28285350e3e037c71587b114ad037e52c844d14a9026e06f849701c20d4c21980dd0136062425a85310cea19ac7ae893f14ce252a070c4330545037e21980dd05460d4c4984097898a0dea043c08703d2068a00ec0f91bd60e0c04b8e63003903762198438819f220c06e8884813f033c04f40dd81ba037c23a886a81bb037c23a83490d5608741a581fb01ba03fc21382a30686140206fc8490caa21dc7a48cee81af0c7c2774097812e1ad2066c167097d032e27a82aa8193001c43c40c780460aea05dc10507d102de0e68abb04ba314a057c139131902a643e8d4f1245029e2c485290d85016e2e2867f0d4a19f465b85250a6e166c02d8f070396159a050c0a110b62142050c4f509f2215204fcc1d182e0ea4548409b8a6a062204bc0250e85022666186cb09b9020e0548244810312bc06880cb163a119c57a407f861a0e42039cf3f0ad901967c2874f01d61402030c3610e9e039a020c0b701721562000c477000100961a1809d09e200941a3804100c215d432883f680c30104030807e80830184012834506860d1c020809d19920f241648081006e0332030c345004a0d1c1a18041013a332425380610592037a030c3430882027424584a116ad010604e807300ca00941a28343008208c416483c900c20206106805080cb01cc1a284a700ca01fe21e829080e70d0c278404180823924794838680830d14012821f00a238e41c3818b091a0d041e481df0c5a0474322402589ae010401280730686037c1e682c91c7201fc1a08d750c2215ba03fc041004a01cc1a180df079a0b242b68d75068101ce382807308823ce42434073868a0d1c24f4067859a3112032c11b0ae9018606f80830682077c31682c70add010619e804107a20f2403085bb11d5018602083d10792)))) (q (q (ReplayFast.packedGroup 6 0x426d8b5702021ab4224402d800207fc23c8b5711e61122010c819003e0be41258021005a00fe1c684dc805b007c01082ff000200b424481a91db500b600f802100a609ec40c82f904960bfc0678001005a23cc23c803f02d608941a381fd015606141c3405383a23852016c01f04f6206417c824b019e00040168361044a00fa016c01f04f6084c0108007000200b41a381fb08ea0e54056805b086e10144b9882900a6247a016c001068e1aca010c021003e38540eb80b505f23a9444d839505fe2064000806307120e0423a802d00da040423188f302b616f2031c01f0042385405a836105f23a941a88395000e033c000847909ae1354109827b06e605c40818041068e0094031807d001601cc04280af08c2197430b839906320c3448f4073880a02b2031c01f0002226c1a8839510320be41258f1716ae01662138007010a02bc230874d0cba101430b8f3b00f101061a383fc807f0e540204021903204f402c803f0d5a000440c801f072a04f426a84d704f6016401f862705f2092c0678021090e0106073800b112e027435180408043007c17f813d019e0264000800709aa135c13d8059007e11e4112834707fa05c47068149091225d41ca819d015a10dc0104059800e11d40498ee280832ae41d78c92807f008c00f84d704f61354000847919da00fc3168f4f0046007c17c84d704f600fc33d856d05fe0ba45128023003e0be426b827b007e19ec09e839505fe033c00084591cde018421b80ac807f04fc0f080fd02e1007e06780010ade15d4213801f000e2064039806301d205dc0448ed711e605bc0b38041070e135c26a80c701060dcc6b583ed090e01ec01f834f030a04ec02c403f82fe00fa03dc0850aaa116c32c863d077500fe000807b007e044c03c403f8d460e644c6899713161d3c01f4059803e01cc2ba80e90112000476b84d507da121c30a816f02ee15bc0208387018e0dcc40c84d70106084c0b3810102e60dfc65f88f30296018c003824d084e156c198834700b201ea02dc6a30fde0e644ec40598b02116c32e85e500b2116c32986690cb218f41dd805b02261204490405b8d4610141df839909be043434e882280b303cc06f805916d22db40d08b6309ce016a06fcb7d17022dfc5b984e70d450166076805916922de45b88b7709ce071a02cc6bd00b2183c7be840880e7007c40c828301060a12032c09b004316d4159883e803f007c2ba8c390ade000411684d508f20e0c23184f312ea051c54c8020803f007c1a1801f019e15bc2ba8419000201940398f17064a3bc476b80250a8e035e6ea84d680e7033c2b785750832019428c84d519820f4423a8df080cb16ec2888efa803f032c067856f008208b42ba8419000211d426b834b09aa09c411084a9073e019454c8f4b06c20c94778870103fa007c08b8191160e01ca067c4d70456377c065c0010ab6006c05b80a8817302d405c84ac81773ca411c40b7819e21e2039c073102101067268040815f021447189b91322269475a882e813b1b8417140859312006c43b800701261edc03d898708ee25ec4bf80dd130501ee03d8007123a02744c0808512fe26244bd8497017620641af80b711b20c344c1843b011a0e6462c84e1015d02ee1b889830176262205bc983131202dc2648985013a2604042897f130625ec24b843b011a08da05dc9851bbe117445140b7813a260446c830d015f0dc44c18989010a25fc00d88771bbe25ec451849708a2117413f8971130a01744be409d810a25fc4c18585098a247400d8877000e2364186898912f6162c24b8d6f09ea11540658555130a01744b84085810a024c23b87b6810b001c03dc01b10ed01ce000855b019e204a038c0730add01ae6a18bf480b712dc4174047808e016a02cc0470559010e02383168077011c0fc401f8e8a0004224401b849a00ec12380430692093401d80fb068601ac00d820b063a01c400f83210b8201640b0808480b3010c1a4834b0076093402c401f8076082c021834906960934374806b00f6007c5908059823e02c4124401f808600ec105834900e20d2c1a1801f116622c444f8817114a016423b88a880f701ac126803b01f6318c1318c2e80e3093401d80fb00861ba41a1806b003e006c195800f0efe0bb46198c6304ce2cb46cb8aac80d7010c00f824d07c9010e05d801f11ce23a4126803b11c60a740ba88e08077007c00d803b04be095c128831f008601ac03880b719a631ca038c01f0076097c128801b063e010c035824d00e21ba46ea407180e200ec12f8a9904ae006c1918bb303b639e2038c01f00860934181406b849a30a40c78c3b05b60c12021c01b00760c8c18f832b01760d243cb847711d2236c46f8475116e236201dc03b00c6027201dc01b065602ec01d8aa300861e5c23b88e911b6237c24b8c5f006e059c02f4037913600da021c03b0036010c706803b154609345f38071028201ac5fe834316ea0d840cc8c5306960f7a038c03b0036010e374805e8077027400f80bb0076007c126804307ca30a2021c01f049a010c23b8dab0a0618d44ca89bf1352125c03d404380860934038409d829a2a6400f824d056e0c0a01dc50311cd007e01d801f00360cac04e87bf0f8e1f042c283490efe14b41448ec0813b00ec126809d02da0c7466984251b550276126800908ea) (q (ReplayFast.packedGroup 6 0x1c3b68f6700460162010c01b001e001c010876d006601c40b5831d0b860d2c31740338102012c03d8b99174a001c00d80210eda11d4007834b069219c43178cfb03ea2ec45dd816b169600cc445888d12fe204c24e849b021600ec0128a7280670094025807b16962e64007834b0c5e001c1a48cfb17620d0c51c8ba5003600841898a731a72011418e85a70562058c2ff8baf15fa0a2c01c8603054a00cc290808e8097003c003801b00421db403d805501020d2c1a183490106011419188b902de05ac338862f19f62a6c025831d1c52132c15881630226034c7538c43164a07242d785ab009a0a942d0809100f210ac1784083800e006c007887c8103078c038c00f000e006c010876d08ea01ec0128171020621f403880851bf200c2038c0071109012e0388b728043006c00384c7004101164378dff10e500860a5807b001e001c01084ff010e2e62010c07b001e052c2a4815503f6048c23c400f80f611dc3748021000e003c18d8023804612fc2a0804480471524710804a80430d0c003802108ee008c02ccf670639008e0038477004a0d0c1b0847100361db401185490696081c003820906c20d2402c81af052e2ca442f4079800e218c43482a310c900960038079004a30e423b840080f3001c03c81571a920c7203ec34306c2001c0278b070036204a03dc343000e008203cc16d08ee0d0c1b08007063a09dc6d58cd30aea02c40598635019a155c1d1807900361404004887080f30d0c1b0800700be044c02e89911f0a02f41d58467177101de5e583ad17a101ce62e83ad18b501c6191801b000e21b2009c01306be0a0a037c0c11a0101b6721859c80cf33bc399839909f20ee2032c99109321a82031ca5d075e29a2030ce531136113a02ec4f909f6220a00fc489003d016e247801e809b0b2c0264059800e145a029c0930f8900ce2c8829e804b016400180e9084e006c61c816d08ea11dc0378dab09da005c18e8e670152014c1a8850100660f3c0c482110a6200942b78d5f080e151a02cc345084e30e423b834900b1014e02980a880b3006c73380a90a02014e151803280a3006c440404d8586019a020cbe9192611f4646403f890e007a018c0310f7211dc019c991007e00cc27c8994807f26344c8803f131e006c43c89970066265400388db0b1210d42948ddf114900fe01887b9007e11d4042403f8066265429289970b1615fa019c0310f72006c43c8475010a000c4c78991098a247c00388db061a0de44cb858b05a6155427a847702f637944b9805d132500c600d80c9012500b62db835e80471db428081548043006c280401f804611dc00f802108ea1eea00fc085004626744d089990e56007c46e814b014a262a011c01f01261eea010c093003f001c00d887a803b17246774013843e090413e40038002033c0018013000e0234266801f1e71004e0018001002602e431a8f390c0d004e00181d303be076406180b5019620640678001011a014400e8013070e0d0425286f1069e0fbc4798114803f03041928070803b000c009808d000211240ad8f30801f006c3b6400b8be601da001c0030002156c00d80b710f9002604e85ec8007001c06780031c72002401283871e6e0d3a004c00909aa000c11488190176000c1b08033090d002600f826110320be478240038012008440c801f05f2092c17f80cf001e3854752836103ae007426b813d04f639bc00180ad16822b245e48c5917e6002c018874b0145007600f800f1c2a02d41b0889b05fe001c067800108f200fc1a3800b089201f400e4003800e0004067801f001e38540db81d700a60d8417c8ea50012008440c824b05fe09340a5847502e203c4081804d09aa39bc1b98041068e0194011805b01fe016403080d1005a0c8c001861d065d0186540819b14c1016657f819b172100b662d83b718ad008e00f800f00020d841a3821305f2226c1a880091032092c72e8f1700b1003e00480211032007c17c824b05fe001c12680cf000200b4007814b08ea04f426b84d504f60dcc036817100c6018402083471dba0bdc0f083410046038c15a4063959232145e48c1b07363162030c061084e002c03185710e9e013c48689d680db003c26a8373003e135c13d813d08ea00b4004802105fe033c00081611c1a01b4039834700c101ce04a8a6900ca02b2036ce0d001e007c0b084d509ae00b4004802110320be412580cf0002002c36c805b00c606d4534805106820f7a007c02d0012008440c801f05f2092c17f80cf000211e41c4806d007e002c031800f028e23cc4ba400f849a01cc3f2800f0f7a2b245e48c1b18b239bc1a38f6901021752039c07310121a8a039cac91792054460d403f803e0bfc0008479071201b4004800701f202b2016c819003e0be412580cf000200fc26a802d1c9a016c2b6854d00e602fc0f98363044d01ce0168e4d003e0bfc067881905f2092c01f84d500b60ba40e7837304f6084c0048021000e00040fd847502d602b420285c700e60c5403c80db0136208a03cc7ef127501ce5c28a6d076e2e1a02dc00b078100b600f82ff10320be4125803f09aa0dcc13d8229001200840678001005a11d40b2816b00b619c41a38061084e002c03185710e9e013c48689d70669018e6448c85013a1a8a030c06101ce15c47c2804f015a0e3c4eb405b9032) (ReplayFast.packedGroup 6 0x8cc640400b849a000c003828305020bec10982310ca2133c77b80450a5a022a004c001000600140038075001e051c0a2802301820bec38140018026004423b8009001600d400b80010506009438e40018036000402e8880800300140088477000e005c00582cf0292035c00280110026002423b801b110600340058061084e05940b08e0d00020d14280844718222e045f48abb1b32314a00bc00b002211dc01a84bb000a0b3c0a480611e7211d46c480170036220c02581c507b60ed200bc005002211dc00582cf029211d46c480611e7200d400e801302ca05847068009000e0a0c140802301de3ae41a683450c56209c119805b01420102005c00500220074009816502c211dc23a8009000e00bc07f801b00b201b41418281002e030406181dd0eae155c3a68223001612cc1db8046802f006c00e80211c1a05246c482230326002c1d683b700d62e1a009c005002211dc23a8e0d001200040158033002e0524013802904960314037803505b200bc01083731b12004c2e7805b0a16021200bc47708ea002406082cf049600bc01d82af0041005615c8282802300140a381450182009c00480110eae143415b80f08023001c0724009801e0012000c00100120d34002801508ea005c004813300220d140168525010a0d6c0328030805b005c04289b106f226a44df890d0061004600a8475002e00b404289b106f2019c4d48475010a00140998007002200dc3fb81d4806f114c24b871280231184018865308a60042016c5250866268a00ac005000e0052012c2230241005e00484d70446001c00b8477003602a4018805900a2220c21c8e66803b0e841d180290186052200bc4d70012088c012400d88ee01e2004c005001a11dc0078145028e009c060875700ae092c0044015828e0b3c029400f82ce36a2006c057000e00c40ae84d511e60dcc0428cef08a6194c32d800d001e26fc008c0491255003e2198529121a22ca006c59311be26a405388a88013005c0138007050608bc26b4005801a000c000843b000a00d4004802e800b015400e800500d2003400a82770062000c0008009005e0b3c0308f390c5612ec01f803d02261d344934009803a00140b68055001a0054114820104ee09ec0008475029600c4001806d00ce0e6400484f9076226a424b83350109002606c8bcb18ea316c60e8b8706460b140dd80f5008610a42c14005803a11d40a5800d00aa005410f82230062000c126800100be003c017802106e601b4033839900220edc06a8077000a092c381807303261d5c70a85d50011001606a858b000201540068015044600c400182c100de32a40e48497000a25fc62d8e1d005a103a008c031073200040068003159613e44d4849715920cd401b80111271003e02a800d002a088c0018001001d007602a800d002a088c0018001003a01ec007c035001d017e02a800d002a088c001802b07461b9c141401d800200540068003000e1b2c0748052802b135c006400f8e3a1c0a006c031000201f4007800d002a007403689ad06f2243200ec49701ba0e6414d89b0802b26944d1892309ea0072007c00d00fa00042c58031001e00544d289a3124613141bc807e802b125c00a8379135a0e644248f5b0caa199c77786d3105a16741a3835a801f001c46f88e311c2125c1be400d810a001c23a800f0f2e01f400088c30f7e01c400684f50062125c1cc808100560e8c44d805e810332a45e580370af501f60188007001e24b44dc88e913661f1c18684c508ea13d4042845306f2116c1c886590cae164c0f8401d88a6001c2628379003a33bc47386590ca61a0c34e859317b901ee003805380a600ba02ac00700aa11d403a4055803601ec0018001010a001c05480590062114c025805510d901ee00080070152021403d8379006233bc22986530cbe012c14a805080f7006c43f4079800e157c02c802e808f26ac46f897f0b1626a439889a312460de404b804680e3024c3e0406d936e10cc4d24067935610cc4df405980360162029c09300a61e5c21988c280b3220c21980a8807b124c19b403b843e00ea017c02f08ea0214018845300b200f4033892b00aa26fa033c03d005e00c40268475010a114c03689b91e92019a036c0550872249a01ec02f006211d40428453000e0dc423b80591356237c4d48923134a162c18684f9007a0e6407b89a680cb26cc45b89a280b300bc0018031009b11d423b808508a6013449289b313460156024849708350136229837919de1964329863d009a13d4658404d937226940248926805f003c00380750f2e162402680031e4e1efc017877f00621f1c29683ce809b003c003804d0f7e014c01780070f8e14943cb8589079e00c2026c00700a6003c3cb858900ea1f1c3e083930a52377c3bf404b800e399a024c65f196e125c036404587fe2d7a01ec53309920e64357403b840a23ba01cc4e700c9009600380748047009c24a80f0804300f41db83b107562afa008ca7706422ad2007c093000f1ba4011847500423834099801b001e073c0b0831d004a0d2c0038049057a0042012c02500f6003c06183a301cd003e012802308ea00847068133003601ec0a48dad002e00a41d0834906960594003801101cd001e03d800f000e2c1c03e8811102a22dc40740338492091c06080270291008e010801b00f6))) (q (ReplayFast.packedGroup 4 0x2b0a003c005001205840b28e0d036a000402a816708ea000c00382af01e20d34767400d8002015400280091c1a05940b0816708ea00740018007001a14fc157838b07e603c47938ece801b018c022400b86f2000402a8005001238340b2816102ce11dc23a801d0006001c0058011001a0a0c14082fb0ca208c477b882710550036008800100aa0014004816502c2059c23b8475003a000c003800f1c1a000c17d82ff05f2003412584f500320abc4258095104d00460008055000a0024706816502c2059c23b8475003a000c0da801300220be41258ea5055e0d1c0278c7915660ebc6404013800a00240b081651c1a06d4000805502ce11dc23a801d0006001c1418281002a0be401182311d4a0d1c76a8ef7009e007c63f8c79189a00e4640400b8b160de40008055000a0024706847502ca05840b380030266001c01b8991098a13d400581b5002e0a0c140801505f208c475283471dee004a00bc005001205840b28e0d036a000402a84750006004417c824b1d4a0abc1a380138e9e3202008c00100aa001400481670006001c381828504820b9c10d8ece8017000402a80050012383423a816502c2059c0a5801d0006001c005800d001f1c0c14280c105ce052410d8494801b32d4706800305f60bfc17c824b1d4a00641578341012a) (q (ReplayFast.packedGroup 1 0xc44d68453073211b4330865519de0dcc010804c800f01541268005001238340b2816102ce00741bc800b137213d40068833000e027c5c18bef1a86) (ReplayFast.packedGroup 0 0x48475010a0004004800502ce00740018133000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21475 : (runProg 6 (evenMask 217) (s21475,get4 s21475 0) p21475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h64 h94 h96 h100 h108 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u123 := (R (R u124 (R (R (R Z3119 u92 92) u116 116) u122 122) 124) u128 128)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u127 := (R u124 (R u123 (R u121 Z3045 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3047 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3048 121) 123) 124)
  have good : Claims4 f s21475 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4893 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u96 96),(R (R Z5815 u107 107) u127 127),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1984 7),Z7437,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3519⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6772,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2318 u46 46),(R Z7774 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3778⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5387 u107 107),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1229 u96 96),Z6918,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u36 Z2682 36),(R Z4278 u107 107)⟩,⟨⟨Z632,(R (R Z5611 u32 32) u96 96),Z632,Z632⟩,⟨Z1746,(R Z7143 u116 116),Z1746,Z1746⟩,(R u57 Z2947 57),Z4773⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,(R (R Z5856 u115 115) u127 127),Z899,Z899⟩,⟨(R u71 Z2021 71),(R Z7481 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3591⟩,⟨⟨(R u7 Z304 7),(R (R Z5236 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z6815,Z1076,Z1076⟩,⟨Z2429,(R Z7817 u116 116),Z2429,Z2429⟩,Z3825⟩,⟨⟨Z482,(R (R (R Z5435 u32 32) u91 91) u96 96),Z482,Z482⟩,⟨(R u28 Z1347 28),Z6950,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u62 Z2780 62),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5631 u32 32) u96 96) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7203,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z3326,(R (R (R Z4800 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5029,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z944,Z6325,Z944,Z944⟩,⟨Z2070,(R Z7564 u116 116),Z2070,Z2070⟩,Z3663⟩,⟨⟨(R u71 Z330 71),Z5286,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z6858,Z1129,Z1129⟩,(R u108 Z2498 108),Z3876⟩,⟨⟨(R Z540 u91 91),(R Z5488 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7019,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2839,(R (R (R Z4467 u32 32) u96 96) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5712 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z7267,Z1871,Z1871⟩,Z3412,(R (R (R Z4833 u32 32) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5062,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z6724,Z980,Z980⟩,⟨(R (R Z2162 u44 44) u46 46),Z7631,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3718⟩,⟨⟨(R u71 Z363 71),(R (R Z5346 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z6889,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2617,Z3996⟩,⟨⟨(R u108 Z576 108),Z5539,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z7068,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,Z2888,Z4745⟩,⟨⟨Z754,(R Z5778 u127 127),Z754,Z754⟩,⟨Z1924,(R Z7305 u116 116),Z1924,Z1924⟩,Z3455,(R Z4867 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4898,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5827 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z7453,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3534⟩,⟨⟨Z267,Z5151,Z267,Z267⟩,⟨Z1032,Z6785,Z1032,Z1032⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7781,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3784⟩,⟨⟨Z456,Z5393,Z456,Z456⟩,⟨(R Z1233 u96 96),Z6924,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2735,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z641,(R (R (R Z5616 u32 32) u96 96) u127 127),Z641,Z641⟩,⟨Z1758,(R Z7165 u116 116),Z1758,Z1758⟩,(R u62 (R u57 Z2972 57) 62),Z4777⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,(R Z5863 u115 115),Z906,Z906⟩,⟨(R u36 Z2035 36),Z7490,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3609⟩,⟨⟨(R u7 Z317 7),(R (R Z5240 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z6824,Z1088,Z1088⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7830 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3829⟩,⟨⟨Z488,(R (R (R Z5439 u32 32) u91 91) u96 96),Z488,Z488⟩,⟨(R u28 Z1397 28),Z6973,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u62 Z2787 62),(R (R (R Z4436 u32 32) u96 96) u107 107)⟩,⟨⟨(R u94 Z681 94),(R (R Z5635 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u36 Z1822 36),Z7224,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3352,(R Z4807 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5036,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u91 91) u115 115),Z6457,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R Z2078 u100 100),Z7585,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3670⟩,⟨⟨Z334,Z5299,Z334,Z334⟩,⟨(R u7 Z1139 7),Z6866,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2518 57),Z3880⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5498 u91 91) u127 127),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7042,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2850,Z4566⟩,⟨⟨(R u7 Z723 7),Z5734,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,Z7275,Z1899,Z1899⟩,Z3424,Z4849⟩⟩,⟨⟨⟨Z184,(R Z5072 u127 127),Z184,Z184⟩,⟨(R u28 Z985 28),Z6733,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z2210 u44 44) u59 59),Z7657,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3733⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z6894,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2632,(R Z4014 u107 107)⟩,⟨⟨Z583,Z5566,Z583,Z583⟩,⟨(R u1 Z1666 1),Z7075,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2904 u64 64),(R Z4750 u127 127)⟩,⟨⟨Z773,Z5783,Z773,Z773⟩,⟨(R Z1949 u46 46),(R Z7368 u116 116),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3470,(R (R Z4871 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4912 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z5838 u115 115),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1997 7),(R Z7459 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3548⟩,⟨⟨Z288,Z5180,Z288,Z288⟩,⟨Z1058,(R Z6791 u116 116),Z1058,Z1058⟩,⟨Z2401,(R Z7789 u116 116),Z2401,Z2401⟩,Z3801⟩,⟨⟨Z462,Z5404,Z462,Z462⟩,⟨(R u57 Z1248 57),Z6932,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2761,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z649,(R (R (R (R Z5620 u32 32) u96 96) u107 107) u115 115),Z649,Z649⟩,⟨(R Z1762 u100 100),Z7181,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u62 (R u57 Z3131 57) 62),Z4781⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4987 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,Z6045,Z915,Z915⟩,⟨Z2044,(R Z7510 u116 116),Z2044,Z2044⟩,Z3620⟩,⟨⟨(R u71 Z321 71),(R (R Z5244 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1107 94),(R Z6837 u116 116),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2454,Z3840⟩,⟨⟨Z492,(R (R Z5459 u91 91) u115 115),Z492,Z492⟩,⟨Z1447,Z7001,Z1447,Z1447⟩,Z2825,(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R u94 Z690 94),(R (R Z5640 u32 32) u96 96),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u36 Z1830 36),Z7239,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z3372,(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5042 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z972 28),Z6633,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2082 u100 100),Z7602,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3696⟩,⟨⟨(R u7 Z339 7),(R Z5309 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z6876 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2585,Z3884⟩,⟨⟨Z551,(R (R Z5505 u91 91) u127 127),Z551,Z551⟩,⟨Z1553,(R Z7051 u116 116),Z1553,Z1553⟩,(R (R Z2872 u115 115) u127 127),Z4734⟩,⟨⟨(R u71 Z739 71),(R Z5743 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1905,(R Z7285 u116 116),Z1905,Z1905⟩,Z3441,(R Z4854 u115 115)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z5097 u91 91) u115 115),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z989,Z6749,Z989,Z989⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7702,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3756⟩,⟨⟨Z386,Z5369,Z386,Z386⟩,⟨Z1205,(R Z6899 u116 116),Z1205,Z1205⟩,(R Z2638 u59 59),(R Z4030 u115 115)⟩,⟨⟨(R Z593 u92 92),(R (R Z5598 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1698 65),Z7096,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2927 u116 116) u118 118),(R Z4759 u107 107)⟩,⟨⟨(R Z783 u32 32),(R (R Z5791 u107 107) u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1957,Z7378,Z1957,Z1957⟩,Z3489,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4931,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,(R (R Z5846 u115 115) u127 127),Z885,Z885⟩,⟨(R u71 Z2013 71),Z7469,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3583⟩,⟨⟨Z296,Z5202,Z296,Z296⟩,⟨Z1072,Z6807,Z1072,Z1072⟩,⟨Z2413,Z7800,Z2413,Z2413⟩,Z3818⟩,⟨⟨Z473,(R (R Z5430 u91 91) u127 127),Z473,Z473⟩,⟨(R Z1313 u30 30),Z6939,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨Z653,(R (R Z5625 u32 32) u96 96),Z653,Z653⟩,⟨(R u36 Z1773 36),Z7193,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z3232 u59 59) u64 64),(R Z4790 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5021 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,Z6197,Z940,Z940⟩,⟨Z2054,Z7532,Z2054,Z2054⟩,Z3651⟩,⟨⟨(R u71 Z326 71),Z5265,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z6853,Z1114,Z1114⟩,(R (R Z2478 u46 46) u64 64),Z3868⟩,⟨⟨Z515,(R Z5470 u91 91),Z515,Z515⟩,⟨(R Z1472 u30 30),Z7009,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2833,(R (R (R Z4450 u32 32) u96 96) u115 115)⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u36 Z1839 36) u44 44),Z7260,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,Z3385,(R (R (R Z4829 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5047 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z6705,Z976,Z976⟩,⟨Z2136,Z7615,Z2136,Z2136⟩,Z3712⟩,⟨⟨(R u7 Z343 7),(R (R Z5342 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z6885,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),Z3978⟩,⟨⟨(R u28 Z558 28),(R (R Z5514 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1574 u32 32),Z7060,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2877 u115 115) u127 127),Z4740⟩,⟨⟨(R u71 Z746 71),(R (R Z5760 u107 107) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1920,Z7298,Z1920,Z1920⟩,Z3447,Z4860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1002,Z6759,Z1002,Z1002⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),Z7769,(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,Z3762⟩,⟨⟨(R u1 Z398 1),(R Z5381 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,Z6905,Z1215,Z1215⟩,(R u36 Z2672 36),Z4179⟩,⟨⟨Z621,(R (R Z5605 u32 32) u96 96),Z621,Z621⟩,⟨(R u36 Z1726 36),(R Z7126 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u57 Z2936 57),(R Z4767 u127 127)⟩,⟨⟨Z806,(R (R Z5802 u107 107) u115 115),Z806,Z806⟩,⟨(R (R Z1975 u110 110) u118 118),Z7414,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3503,(R Z4888 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4894 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5817,Z811,Z811⟩,⟨(R u7 Z1986 7),Z7439,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3521⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5124 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6774,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2319 u46 46),Z7777,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3780⟩,⟨⟨Z440,(R (R Z5389 u107 107) u127 127),Z440,Z440⟩,⟨(R Z1230 u96 96),Z6919,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u36 Z2685 36),Z4282⟩,⟨⟨Z635,(R (R (R Z5612 u32 32) u96 96) u115 115),Z635,Z635⟩,⟨Z1755,(R Z7150 u116 116),Z1755,Z1755⟩,(R (R u57 Z2948 57) u59 59),Z4774⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4957 u91 91) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z903,Z5857,Z903,Z903⟩,⟨(R u71 Z2022 71),Z7482,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3595⟩,⟨⟨(R u7 Z305 7),(R (R Z5237 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z6816 u116 116),Z1077,Z1077⟩,⟨Z2431,Z7824,Z2431,Z2431⟩,Z3826⟩,⟨⟨Z485,(R (R (R Z5436 u32 32) u91 91) u96 96),Z485,Z485⟩,⟨(R u28 Z1349 28),(R Z6957 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u62 Z2781 62),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5632 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7204,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,Z3328,(R Z4803 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5030,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u91 91),Z6329,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2072,Z7569,Z2072,Z2072⟩,Z3665⟩,⟨⟨(R u71 Z331 71),Z5288,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z6861 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2504 u110 110) u128 128),Z3877⟩,⟨⟨(R Z541 u107 107),(R Z5490 u91 91),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7020 u116 116),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2842,(R (R (R Z4468 u32 32) u96 96) u127 127)⟩,⟨⟨(R u7 Z719 7),Z5713,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z7270 u116 116),Z1879,Z1879⟩,Z3413,(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5064 u107 107),Z141,Z141⟩,⟨(R u28 Z981 28),(R Z6729 u116 116),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u108 Z2177 108),Z7634,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3719⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z6890,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2619,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨Z577,(R Z5541 u127 127),Z577,Z577⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z7069,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,Z2897,(R Z4746 u115 115)⟩,⟨⟨Z758,(R Z5779 u115 115),Z758,Z758⟩,⟨Z1931,Z7323,Z1931,Z1931⟩,Z3456,(R Z4868 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4902 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z5831 u115 115) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),Z7454,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3545⟩,⟨⟨Z268,(R Z5158 u107 107),Z268,Z268⟩,⟨Z1044,Z6786,Z1044,Z1044⟩,⟨(R (R Z2345 u110 110) u125 125),Z7784,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3786⟩,⟨⟨Z458,(R Z5396 u127 127),Z458,Z458⟩,⟨(R Z1234 u96 96),Z6925,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2740,(R (R (R Z4319 u32 32) u91 91) u96 96)⟩,⟨⟨Z644,(R (R (R Z5617 u32 32) u96 96) u107 107),Z644,Z644⟩,⟨(R Z1759 u100 100),Z7173,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u62 (R u57 Z3125 57) 62),Z4778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4984 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z5977,Z908,Z908⟩,⟨(R u36 Z2036 36),Z7498,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3610⟩,⟨⟨(R u71 Z318 71),(R (R Z5241 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),(R Z6827 u116 116),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2451 u127 127),Z7831,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3830⟩,⟨⟨Z489,(R (R (R Z5440 u32 32) u91 91) u96 96),Z489,Z489⟩,⟨(R u28 Z1402 28),(R Z6980 u116 116),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u62 Z2789 62),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨(R u94 Z684 94),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u36 Z1824 36),(R Z7225 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z3353,(R (R Z4808 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5037 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z6525 u116 116),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R Z2079 u100 100),(R Z7586 u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3672⟩,⟨⟨(R u7 Z335 7),Z5300,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z6867 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2576,Z3881⟩,⟨⟨Z546,(R (R Z5499 u91 91) u115 115),Z546,Z546⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7044,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2851,(R Z4594 u107 107)⟩,⟨⟨(R u7 Z725 7),Z5739,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1900,(R Z7276 u116 116),Z1900,Z1900⟩,Z3425,(R Z4850 u107 107)⟩⟩,⟨⟨⟨Z188,(R (R Z5075 u32 32) u96 96),Z188,Z188⟩,⟨Z986,Z6739,Z986,Z986⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z7658 u116 116),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3735⟩,⟨⟨(R u71 Z368 71),Z5363,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z6895,Z1182,Z1182⟩,(R Z2634 u59 59),Z4020⟩,⟨⟨(R u108 Z585 108),Z5568,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u1 Z1672 1),Z7077,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2914,(R Z4753 u91 91)⟩,⟨⟨(R Z779 u32 32),(R Z5785 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1950 u46 46),Z7370,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3471,(R Z4873 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4914,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z5839,Z864,Z864⟩,⟨(R u71 Z2007 71),Z7461,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3550⟩,⟨⟨Z293,(R Z5184 u115 115),Z293,Z293⟩,⟨Z1060,Z6793,Z1060,Z1060⟩,⟨Z2402,(R Z7794 u116 116),Z2402,Z2402⟩,Z3803⟩,⟨⟨Z464,(R Z5407 u127 127),Z464,Z464⟩,⟨Z1288,Z6933,Z1288,Z1288⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z4342 u91 91)⟩,⟨⟨Z650,(R (R (R Z5621 u32 32) u96 96) u107 107),Z650,Z650⟩,⟨(R Z1764 u100 100),Z7183,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 Z3181 62),(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z6057,Z917,Z917⟩,⟨(R u36 Z2047 36),Z7513,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3645⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,Z6848,Z1108,Z1108⟩,Z2463,Z3854⟩,⟨⟨Z493,(R Z5461 u91 91),Z493,Z493⟩,⟨Z1461,Z7002,Z1461,Z1461⟩,Z2826,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R u94 Z692 94),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u36 Z1831 36),(R Z7246 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3375,Z4820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z6653,Z973,Z973⟩,⟨(R u57 Z2086 57),(R Z7603 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3707⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z6881 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2586,Z3885⟩,⟨⟨(R u28 Z552 28),(R (R Z5507 u91 91) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1566,Z7054,Z1566,Z1566⟩,(R (R Z2873 u115 115) u127 127),Z4735⟩,⟨⟨(R u71 Z740 71),(R Z5751 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1908,(R Z7292 u116 116),Z1908,Z1908⟩,Z3443,Z4856⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z5101 u91 91) u127 127),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u28 Z990 28),Z6755,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u108 Z2281 108),(R Z7703 u116 116),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3758⟩,⟨⟨Z387,(R Z5372 u127 127),Z387,Z387⟩,⟨(R Z1207 u32 32),Z6900,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2667,(R Z4048 u127 127)⟩,⟨⟨Z599,(R (R (R Z5599 u32 32) u96 96) u107 107),Z599,Z599⟩,⟨Z1712,Z7098,Z1712,Z1712⟩,(R (R Z2928 u118 118) u128 128),Z4761⟩,⟨⟨Z785,(R Z5793 u107 107),Z785,Z785⟩,⟨Z1963,Z7380,Z1963,Z1963⟩,Z3498,(R Z4878 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4933,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R Z5849 u127 127),Z887,Z887⟩,⟨(R u71 Z2016 71),Z7471,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3585⟩,⟨⟨Z297,Z5204,Z297,Z297⟩,⟨Z1073,Z6809,Z1073,Z1073⟩,⟨Z2418,(R Z7801 u116 116),Z2418,Z2418⟩,Z3822⟩,⟨⟨Z476,(R (R (R Z5432 u32 32) u91 91) u96 96),Z476,Z476⟩,⟨(R u94 Z1331 94),Z6941,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R Z2771 u113 113) u125 125),Z4392⟩,⟨⟨Z654,(R (R Z5626 u32 32) u96 96),Z654,Z654⟩,⟨Z1791,Z7195,Z1791,Z1791⟩,(R (R Z3233 u59 59) u64 64),Z4792⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5022 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,Z6213,Z941,Z941⟩,⟨Z2058,(R Z7537 u116 116),Z2058,Z2058⟩,Z3653⟩,⟨⟨(R u71 Z327 71),Z5271,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1116 94),(R Z6854 u116 116),(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3873⟩,⟨⟨Z518,(R (R Z5472 u91 91) u127 127),Z518,Z518⟩,⟨(R u94 Z1475 94),Z7011,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2834,(R (R (R Z4451 u32 32) u96 96) u115 115)⟩,⟨⟨(R u7 Z710 7),(R (R Z5647 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u36 Z1840 36) u44 44),Z7262,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,Z3386,(R (R Z4830 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5048 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z6713,Z977,Z977⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7616 u116 116),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3713⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z6886,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z3987⟩,⟨⟨(R u28 Z560 28),(R (R Z5515 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1578 u32 32),Z7061,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2878,Z4741⟩,⟨⟨(R u71 Z748 71),Z5761,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1921,Z7299,Z1921,Z1921⟩,Z3451,Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5119 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1008,Z6761,Z1008,Z1008⟩,⟨Z2295,Z7770,Z2295,Z2295⟩,Z3763⟩,⟨⟨(R u65 Z415 65),(R Z5382 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,Z6906,Z1221,Z1221⟩,(R u36 Z2676 36),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨Z625,(R (R (R Z5608 u32 32) u96 96) u107 107),Z625,Z625⟩,⟨Z1729,Z7137,Z1729,Z1729⟩,(R u57 Z2942 57),(R Z4769 u91 91)⟩,⟨⟨(R Z807 u96 96),(R (R Z5806 u107 107) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7416,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3505,(R Z4889 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4895 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5820,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R Z7442 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3522⟩,⟨⟨Z247,(R (R (R Z5126 u32 32) u96 96) u127 127),Z247,Z247⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z6777 u116 116),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2336,Z7779,Z2336,Z2336⟩,Z3782⟩,⟨⟨Z452,Z5390,Z452,Z452⟩,⟨Z1231,Z6920,Z1231,Z1231⟩,Z2719,(R Z4310 u127 127)⟩,⟨⟨Z637,(R (R Z5613 u32 32) u96 96),Z637,Z637⟩,⟨Z1756,Z7153,Z1756,Z1756⟩,(R u62 (R u57 Z2970 57) 62),(R Z4775 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4966 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,(R Z5859 u127 127),Z904,Z904⟩,⟨(R u71 Z2023 71),(R Z7486 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3596⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z6817,Z1079,Z1079⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7825 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3827⟩,⟨⟨Z486,(R (R (R Z5437 u32 32) u91 91) u96 96),Z486,Z486⟩,⟨Z1358,Z6962,Z1358,Z1358⟩,(R u62 Z2783 62),(R (R (R Z4434 u32 32) u96 96) u107 107)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5633 u32 32) u96 96) u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u36 Z1819 36),Z7218,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z3335,(R (R Z4804 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5032,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u115 115),(R Z6341 u116 116),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2076,Z7579,Z2076,Z2076⟩,Z3666⟩,⟨⟨(R u71 Z332 71),Z5292,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z6863,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2509 57),Z3878⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5493 u91 91) u127 127),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z7029 u116 116),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2843,Z4514⟩,⟨⟨(R u7 Z720 7),Z5714,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1894,Z7272,Z1894,Z1894⟩,Z3415,(R (R Z4835 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5066,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z982,Z6731,Z982,Z982⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z7641 u116 116),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3721⟩,⟨⟨(R u71 Z365 71),(R (R Z5348 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z6892,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2620,(R (R Z3999 u32 32) u96 96)⟩,⟨⟨(R u108 Z579 108),Z5545,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7073,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R Z2899 u64 64),Z4747⟩,⟨⟨Z762,(R Z5780 u115 115),Z762,Z762⟩,⟨(R Z1945 u46 46),Z7325,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3458,(R Z4869 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4908 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5834 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1995 7),Z7456,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3546⟩,⟨⟨Z269,(R Z5177 u127 127),Z269,Z269⟩,⟨Z1046,Z6788,Z1046,Z1046⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7785 u116 116),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3787⟩,⟨⟨Z459,Z5399,Z459,Z459⟩,⟨(R u57 Z1239 57),Z6927,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2741,(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨Z646,(R (R (R Z5618 u32 32) u96 96) u107 107),Z646,Z646⟩,⟨(R Z1760 u100 100),Z7177,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4779 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4985 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z910,(R Z6021 u116 116),Z910,Z910⟩,⟨(R u36 Z2041 36),(R Z7499 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3611⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z6830,Z1103,Z1103⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7846 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3833⟩,⟨⟨Z490,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),Z490,Z490⟩,⟨(R u28 Z1408 28),Z6983,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u62 Z2790 62),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u94 Z686 94),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u36 Z1825 36),Z7227,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z3355,(R Z4810 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5038,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R Z6527 u116 116),Z970,Z970⟩,⟨Z2080,Z7597,Z2080,Z2080⟩,Z3675⟩,⟨⟨(R u7 Z336 7),(R Z5302 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z6868,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2581,Z3882⟩,⟨⟨Z547,(R (R Z5500 u91 91) u115 115),Z547,Z547⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7046,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2854,(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u71 Z733 71),Z5740,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1902,Z7277,Z1902,Z1902⟩,Z3427,Z4851⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z987 28),Z6741,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2213 u44 44) u59 59),Z7659,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3737⟩,⟨⟨(R u71 Z369 71),Z5367,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1195,Z6896,Z1195,Z1195⟩,(R Z2635 u59 59),Z4024⟩,⟨⟨(R u108 Z587 108),Z5574,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1689 65),(R Z7080 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4755 u32 32) u96 96)⟩,⟨⟨Z780,(R Z5787 u127 127),Z780,Z780⟩,⟨Z1951,Z7372,Z1951,Z1951⟩,Z3472,(R (R Z4875 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4920 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R Z5842 u127 127),Z877,Z877⟩,⟨(R u71 Z2010 71),Z7463,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3566⟩,⟨⟨Z294,(R (R Z5195 u32 32) u96 96),Z294,Z294⟩,⟨Z1064,Z6799,Z1064,Z1064⟩,⟨Z2404,(R Z7796 u116 116),Z2404,Z2404⟩,Z3805⟩,⟨⟨Z467,(R Z5414 u127 127),Z467,Z467⟩,⟨(R u28 Z1291 28),Z6937,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨Z651,(R (R (R Z5622 u32 32) u96 96) u107 107),Z651,Z651⟩,⟨Z1765,Z7187,Z1765,Z1765⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4784 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5014,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z6093 u116 116),Z926,Z926⟩,⟨(R u36 Z2048 36),(R Z7520 u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3647⟩,⟨⟨(R u71 Z324 71),Z5262,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 Z1110 94),Z6849,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3861⟩,⟨⟨Z503,(R (R Z5464 u91 91) u107 107),Z503,Z503⟩,⟨(R Z1469 u30 30),Z7006,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2827,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5643 u32 32) u96 96) u115 115),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u36 Z1834 36),Z7257,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3382,(R Z4821 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z6677,Z974,Z974⟩,⟨(R u57 Z2089 57),Z7604,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3708⟩,⟨⟨(R u7 Z341 7),(R Z5321 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z6883 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z3886⟩,⟨⟨(R u28 Z554 28),(R (R Z5511 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1569,Z7055,Z1569,Z1569⟩,(R Z2875 u127 127),Z4737⟩,⟨⟨(R u71 Z742 71),(R Z5753 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1914,Z7293,Z1914,Z1914⟩,Z3445,(R Z4858 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5102 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z997,Z6756,Z997,Z997⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7716 u116 116),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3759⟩,⟨⟨(R u1 Z389 1),Z5376,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1209,Z6902,Z1209,Z1209⟩,(R u36 Z2669 36),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z609,(R (R Z5602 u32 32) u96 96),Z609,Z609⟩,⟨(R u36 Z1723 36),(R Z7105 u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4763 u115 115)⟩,⟨⟨Z795,(R Z5796 u107 107),Z795,Z795⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7381 u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3500,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4939 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,(R Z5851 u127 127),Z892,Z892⟩,⟨(R u71 Z2018 71),(R Z7472 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3586⟩,⟨⟨Z298,(R (R (R Z5209 u32 32) u91 91) u96 96),Z298,Z298⟩,⟨Z1074,Z6811,Z1074,Z1074⟩,⟨Z2420,(R Z7810 u116 116),Z2420,Z2420⟩,Z3823⟩,⟨⟨Z480,(R (R (R Z5433 u32 32) u91 91) u96 96),Z480,Z480⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z6943,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,(R u62 Z2774 62),Z4396⟩,⟨⟨Z657,(R (R (R Z5627 u32 32) u96 96) u115 115),Z657,Z657⟩,⟨(R (R Z1813 u100 100) u107 107),Z7199,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z3234 u59 59) u64 64),(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5026 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,Z6273,Z942,Z942⟩,⟨Z2059,Z7547,Z2059,Z2059⟩,Z3656⟩,⟨⟨(R u71 Z328 71),(R Z5272 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1119 94),Z6855,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u108 Z2485 108),Z3874⟩,⟨⟨Z519,(R (R (R Z5480 u91 91) u107 107) u127 127),Z519,Z519⟩,⟨(R u94 Z1481 94),(R Z7014 u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2836,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z7263 u116 116),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,Z3388,(R (R Z4831 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5053 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),Z6715,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7625 u116 116),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3715⟩,⟨⟨(R u71 Z361 71),(R (R Z5344 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z6887,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z3990 u91 91)⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1579,Z7063,Z1579,Z1579⟩,Z2884,(R Z4742 u107 107)⟩,⟨⟨(R u71 Z749 71),Z5775,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1922,Z7300,Z1922,Z1922⟩,Z3452,(R Z4863 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5120 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1017 u92 92),(R Z6762 u116 116),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2310,Z7771,Z2310,Z2310⟩,Z3775⟩,⟨⟨(R u65 Z418 65),(R Z5383 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z6908,Z1224,Z1224⟩,(R u36 Z2678 36),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z629,(R (R Z5609 u32 32) u96 96),Z629,Z629⟩,⟨Z1743,Z7138,Z1743,Z1743⟩,(R u57 Z2943 57),Z4770⟩,⟨⟨(R Z808 u96 96),(R (R Z5807 u107 107) u115 115),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1977,(R Z7421 u116 116),Z1977,Z1977⟩,Z3506,Z4890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4897 u115 115) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5823 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z7443,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3531⟩,⟨⟨Z262,Z5142,Z262,Z262⟩,⟨Z1023,Z6784,Z1023,Z1023⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z7780 u116 116),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3783⟩,⟨⟨Z453,Z5391,Z453,Z453⟩,⟨(R Z1232 u96 96),Z6923,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2720,(R (R (R Z4317 u32 32) u91 91) u96 96)⟩,⟨⟨Z638,(R (R Z5614 u32 32) u96 96),Z638,Z638⟩,⟨Z1757,(R Z7156 u116 116),Z1757,Z1757⟩,(R u62 (R u57 Z2971 57) 62),Z4776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4981 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R Z5861 u127 127),Z905,Z905⟩,⟨Z2030,(R Z7488 u116 116),Z2030,Z2030⟩,Z3606⟩,⟨⟨(R u7 Z315 7),(R (R Z5239 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z6822,Z1082,Z1082⟩,⟨(R Z2449 u107 107),Z7826,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3828⟩,⟨⟨Z487,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z487,Z487⟩,⟨(R u28 Z1396 28),(R Z6969 u116 116),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u62 Z2786 62),(R (R (R Z4435 u32 32) u96 96) u107 107)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5634 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u36 Z1821 36),Z7220,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z3351,(R Z4805 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5035 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z967 u91 91) u115 115),Z6357,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R Z2077 u100 100),Z7581,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3668⟩,⟨⟨(R u71 Z333 71),Z5294,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z6864,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2512 57),Z3879⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z5496 u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7038,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2848,Z4530⟩,⟨⟨(R u7 Z722 7),(R Z5716 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,Z7273,Z1897,Z1897⟩,Z3422,(R (R (R Z4837 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨Z162,Z5067,Z162,Z162⟩,⟨(R u28 Z984 28),Z6732,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2207,Z7652,Z2207,Z2207⟩,Z3722⟩,⟨⟨(R u71 Z366 71),(R (R Z5349 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z6893,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2623,Z4006⟩,⟨⟨(R u108 Z581 108),(R (R Z5558 u107 107) u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z7074,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R Z2900 u64 64),Z4748⟩,⟨⟨Z771,(R (R Z5782 u115 115) u127 127),Z771,Z771⟩,⟨(R Z1948 u46 46),(R Z7330 u116 116),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3469,(R Z4870 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4911,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5836 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z7458,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3547⟩,⟨⟨Z270,(R Z5178 u115 115),Z270,Z270⟩,⟨Z1049,Z6790,Z1049,Z1049⟩,⟨(R (R Z2347 u105 105) u125 125),Z7788,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3789⟩,⟨⟨Z461,(R Z5402 u127 127),Z461,Z461⟩,⟨(R u57 Z1242 57),(R Z6930 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2744,(R Z4330 u91 91)⟩,⟨⟨Z647,(R (R (R Z5619 u32 32) u96 96) u107 107),Z647,Z647⟩,⟨(R Z1761 u100 100),Z7179,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u62 (R u57 Z3130 57) 62),Z4780⟩⟩,⟨⟨⟨Z35,(R (R (R Z4986 u32 32) u96 96) u115 115),Z35,Z35⟩,⟨Z911,Z6041,Z911,Z911⟩,⟨(R u36 Z2042 36),Z7503,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3613⟩,⟨⟨(R u71 Z320 71),(R (R Z5243 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1104 94),Z6832,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7852 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3839⟩,⟨⟨Z491,(R Z5458 u91 91),Z491,Z491⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z6990 u116 116),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,(R u62 Z2792 62),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z689,(R (R Z5639 u32 32) u96 96),Z689,Z689⟩,⟨(R u36 Z1828 36),Z7229,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3357,(R (R Z4812 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5041 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z6581,Z971,Z971⟩,⟨(R Z2081 u100 100),Z7598,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3677⟩,⟨⟨(R u7 Z337 7),Z5307,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z6875,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2582,Z3883⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5502 u91 91) u115 115) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u94 Z1547 94) u96 96),Z7048,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2855,(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u71 Z736 71),(R Z5742 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1903,Z7280,Z1903,Z1903⟩,Z3428,Z4853⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5093 u91 91) u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z988 28),Z6743,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z2214 u44 44) u59 59),Z7668,(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,Z3754⟩,⟨⟨(R u71 Z370 71),(R Z5368 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u32 32),Z6898,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2637 u59 59),Z4026⟩,⟨⟨(R u108 Z590 108),(R Z5583 u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1692 65),Z7087,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4758⟩,⟨⟨(R Z782 u32 32),(R Z5790 u107 107),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1954,(R Z7375 u116 116),Z1954,Z1954⟩,Z3473,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4924 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z5843 u115 115),Z882,Z882⟩,⟨(R u71 Z2012 71),(R Z7466 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3570⟩,⟨⟨Z295,Z5198,Z295,Z295⟩,⟨Z1070,(R Z6804 u116 116),Z1070,Z1070⟩,⟨Z2407,Z7798,Z2407,Z2407⟩,Z3806⟩,⟨⟨Z469,(R Z5427 u91 91),Z469,Z469⟩,⟨(R u28 Z1302 28),Z6938,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z652,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),Z652,Z652⟩,⟨(R u36 Z1770 36),Z7189,(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z3231,(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5020 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,Z6175,Z938,Z938⟩,⟨(R u36 Z2049 36),Z7531,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3649⟩,⟨⟨(R u71 Z325 71),Z5264,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1113 94),Z6851,(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3866⟩,⟨⟨Z514,(R (R Z5468 u91 91) u115 115),Z514,Z514⟩,⟨(R Z1470 u30 30),(R Z7007 u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2830,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z705,(R (R (R Z5644 u32 32) u96 96) u115 115),Z705,Z705⟩,⟨(R u36 Z1837 36),Z7258,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z3384,(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5046 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z975 28),Z6685,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2095 57),Z7613,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3710⟩,⟨⟨(R u7 Z342 7),(R (R Z5341 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z6884,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z3976⟩,⟨⟨Z557,(R (R (R Z5512 u32 32) u96 96) u107 107),Z557,Z557⟩,⟨Z1571,Z7059,Z1571,Z1571⟩,(R (R Z2876 u115 115) u127 127),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5754 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1919,Z7294,Z1919,Z1919⟩,Z3446,(R Z4859 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5117 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z999,Z6757,Z999,Z999⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7730 u116 116),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3760⟩,⟨⟨(R u1 Z392 1),(R Z5377 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,Z6903,Z1212,Z1212⟩,Z2670,Z4177⟩,⟨⟨Z620,(R (R Z5604 u32 32) u96 96),Z620,Z620⟩,⟨(R u36 Z1724 36),Z7121,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u57 Z2935 57),Z4765⟩,⟨⟨(R Z805 u96 96),(R Z5799 u107 107),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7390 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3501,(R Z4882 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4951 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R Z5854 u115 115),Z894,Z894⟩,⟨(R u71 Z2019 71),Z7473,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3589⟩,⟨⟨(R u7 Z302 7),(R (R Z5222 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1075,Z6813,Z1075,Z1075⟩,⟨Z2425,(R Z7815 u116 116),Z2425,Z2425⟩,Z3824⟩,⟨⟨Z481,(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),Z481,Z481⟩,⟨(R u28 Z1346 28),(R Z6944 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u62 Z2777 62),(R Z4420 u127 127)⟩,⟨⟨Z663,(R (R Z5629 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7200 u116 116),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R Z3235 u64 64),(R Z4799 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5028 u107 107) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,Z6313,Z943,Z943⟩,⟨Z2064,(R Z7550 u116 116),Z2064,Z2064⟩,Z3658⟩,⟨⟨(R u71 Z329 71),(R Z5276 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),Z6856,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u108 Z2487 108),Z3875⟩,⟨⟨Z520,(R (R Z5483 u91 91) u115 115),Z520,Z520⟩,⟨Z1487,Z7017,Z1487,Z1487⟩,Z2837,(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u36 Z1844 36) u44 44),Z7265,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,Z3390,(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5060 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z979 28),Z6716,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2161 u46 46),(R Z7630 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3716⟩,⟨⟨(R u71 Z362 71),(R (R Z5345 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z6888,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2616,(R Z3992 u91 91)⟩,⟨⟨Z574,Z5536,Z574,Z574⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7066 u116 116),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2885,Z4743⟩,⟨⟨(R u71 Z751 71),Z5776,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1923,Z7302,Z1923,Z1923⟩,Z3454,Z4865⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5121 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6764,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z2316 u46 46),Z7773,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3776⟩,⟨⟨(R u65 Z424 65),(R Z5384 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1227,Z6910,Z1227,Z1227⟩,Z2679,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z631,(R (R Z5610 u32 32) u96 96),Z631,Z631⟩,⟨Z1744,Z7142,Z1744,Z1744⟩,(R u57 Z2945 57),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R Z809 u96 96),(R (R (R Z5810 u107 107) u115 115) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1981 7),Z7425,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3517,Z4891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21475 ok21475)
