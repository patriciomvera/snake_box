import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s39439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 7231862355198526914592) (lf 90117)) (node (lf 12819112095) (lf 6845923339) (lf 12819112095) (lf 12819112095)) (node (lf 17114325151) (lf 100063612108854) (lf 17114325151) (lf 17114325151)) (node (lf 1810651) (lf 134702925856830) (lf 1810651) (lf 1810651))) (node (node (lf 106507) (lf 3482023) (lf 972878685722574886) (lf 106507)) (node (lf 819750800901554310) (lf 9371900836136794882072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430101703) (lf 112158240014412) (lf 14430101703) (lf 14430101703)) (node (lf 13208400242012121219142) (lf 828759097586614280) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10403094675) (lf 981879282806915079) (lf 909835988728627270) (lf 10403094675)) (node (lf 7449468971) (lf 8043735273822407524396) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1144037459111051360) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 972878683977744396) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573011789929414664) (lf 981886982408585274) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957927) (lf 8043735278220454035508) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 134700509937690) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 7969732112650693017622) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3342673) (lf 7453340377673756033056) (lf 1204359)) (node (lf 10805780625) (lf 6641602569237720039448) (lf 10805780625) (lf 10805780625)) (node (lf 17248428193) (lf 954865383100809274) (lf 17248428193) (lf 17248428193)) (node (lf 52232909938767) (lf 134706147213406) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 385041) (lf 3416479) (lf 1071947978162028582) (lf 385041)) (node (lf 1351817) (lf 83569729634328) (lf 1351817) (lf 1351817)) (node (lf 14564237449) (lf 1008922872817385556) (lf 14564237449) (lf 14564237449)) (node (lf 1941677) (lf 7969903241739952013320) (lf 1941677) (lf 1941677))) (node (node (lf 10182981059645083369476) (lf 819754097288069172) (lf 7969876249829001691198) (lf 10182981059645083369476)) (node (lf 62125695672337) (lf 981879284283686956) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071971074416656582) (lf 1103478674856214536) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007261) (lf 7969669061156398088212) (lf 2007261) (lf 2007261))) (node (node (lf 101715094446217) (lf 112159246549068) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 981883681659109428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 134702523777060) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277083) (lf 909828289865531414) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 7453250307880231714852) (lf 4630683653)) (node (lf 11476967587) (lf 7896017195049270280216) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1008908579166224442) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 5682272789415183171592) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433759) (lf 810731499300257799) (lf 8781623050071129653290) (lf 1433759)) (node (lf 12550791339) (lf 810742497772208172) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1008923970986836054) (lf 13758980291) (lf 13758980291)) (node (lf 202317723713616) (lf 7453151215494289850380) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47830433718291) (lf 1008905279020367883) (lf 936857580453101638) (lf 47830433718291)) (node (lf 3959873587) (lf 1144008871808794668) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1103478675124649996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105599) (lf 855785094202769428) (lf 2105599) (lf 2105599))) (node (node (lf 14698143899) (lf 1144030862041055239) (lf 14698143899) (lf 14698143899)) (node (lf 34638576050203) (lf 1144013269855240244) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 1103496269055787046) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 7969903249436533407766) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3391845) (lf 8781541981979301953572) (lf 581639)) (node (lf 99517413499043) (lf 837753101091291160) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931077) (lf 9371900864724097204300) (lf 13758931077) (lf 13758931077)) (node (lf 6913024067) (lf 7453205256490795139080) (lf 6913024067) (lf 6913024067))) (node (node (lf 10805715085) (lf 83571944325144) (lf 909823888060923952) (lf 10805715085)) (node (lf 130303739125901) (lf 8264979109117012951084) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 119853613351002) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 828753600296828940) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 963870384875814966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 8264979113515059462196) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 1103472078725873686) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 7969930269934786052116) (lf 3178761) (lf 3178761))) (node (node (lf 120957017735308) (lf 119855827959898) (lf 120957017735308) (lf 120957017735308)) (node (lf 69823216705591) (lf 954863184614424630) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909905947) (lf 1103500667773452336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391803) (lf 7453277323980437848090) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 7969741125347505913888) (lf 155655)) (node (lf 855771900802187414) (lf 8053882891) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 140200551866543) (lf 8043699252721969889338) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832804045) (lf 134703328510020) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3424627) (lf 7674701309857208188966) (lf 1155085)) (node (lf 1368229) (lf 963853889986805784) (lf 1368229) (lf 1368229)) (node (lf 1630405) (lf 963886875201421396) (lf 1630405) (lf 1630405)) (node (lf 16040960171) (lf 882806691161735176) (lf 16040960171) (lf 16040960171))) (node (node (lf 12013723795) (lf 1008900880973791243) (lf 1071965575314260038) (lf 12013723795)) (node (lf 11879702699) (lf 954857686519414828) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 139646433427556) (lf 5302214727) (lf 5302214727)) (node (lf 17114783959) (lf 7969849200743446724620) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122774184073) (lf 102263641899066) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 954862084565925940) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 1103478676466827296) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 7453232285785140805654) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3473749) (lf 7674737335355692335136) (lf 1597587)) (node (lf 15100813457) (lf 7895981166252251250712) (lf 15100813457) (lf 15100813457)) (node (lf 140750240481440) (lf 8265105217603160948794) (lf 140750240481440) (lf 140750240481440)) (node (lf 105785658228184424664186958) (lf 6272523563778688778248) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 647179) (lf 3441023) (lf 936849888971980842) (lf 647179)) (node (lf 1515657) (lf 83570937610264) (lf 1515657) (lf 1515657)) (node (lf 1712265) (lf 116556286427220) (lf 1712265) (lf 1712265)) (node (lf 62129856897103) (lf 1071931485487611912) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295408787) (lf 918833285130780679) (lf 7674755366246876266558) (lf 14295408787)) (node (lf 1369155862660497424) (lf 1008900881376870444) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 62128917192781) (lf 1103490769484300296) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438225983) (lf 828750302298767380) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6789122479188201341064) (lf 112159246712908) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 1008905279289163828) (lf 12416639157) (lf 12416639157)) (node (lf 972895731106496662) (lf 1103492970386636836) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211553) (lf 1071957876451164182) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 855785095276511268) (lf 13221568645)) (node (lf 12013854883) (lf 810731502655930392) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 102262635266106) (lf 15235375299) (lf 15235375299)) (node (lf 141302345441489) (lf 828744803935240200) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1187857) (lf 837753102634795032) (lf 936849889374634032) (lf 1187857)) (node (lf 26941055131685) (lf 6863008545114027376684) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 9371954913417183887446) (lf 14698537163) (lf 14698537163)) (node (lf 202317723467824) (lf 8781316788803793485836) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84022336846697872777953286) (lf 98962892029963) (lf 1071965570348073030) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 7896026217641687826484) (lf 12148170915) (lf 12148170915)) (node (lf 5704933443) (lf 134699570413580) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 981886983952621714) (lf 1008923973335646294) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911276699) (lf 8043618185729653817398) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210438565912) (lf 1103478677137915946) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178801) (lf 972859989193064470) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3539301) (lf 972867685774458916) (lf 1630343)) (node (lf 99517413499013) (lf 8043699234030272217112) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 981896875664425036) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 6493992579054663139336) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11879456905) (lf 1143997877296545816) (lf 882809992917844030) (lf 11879456905)) (node (lf 792728653582860428) (lf 837764096744439852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871749) (lf 119854284456026) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 7305676342096147333132) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 100062269456395) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319124) (lf 837768494790950964) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 46734814781461) (lf 1103486372377247766) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293449) (lf 828747003898052630) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 119855828107354) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 9371909859828724056118) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275482) (lf 134703329247300) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309887) (lf 972878684917268506) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 7453277327278972731424) (lf 286739)) (node (lf 1297054836638023696) (lf 7517028363) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819308705) (lf 918836586081779770) (lf 12819308705) (lf 12819308705)) (node (lf 53332690034767) (lf 1103500669249847366) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 9887797121270329483274) (lf 3408249) (lf 7674737338654227218470) (lf 9887797121270329483274)) (node (lf 12416508041) (lf 8265123213309972791320) (lf 12416508041) (lf 12416508041)) (node (lf 14027382921) (lf 8265123246295321624660) (lf 14027382921) (lf 14027382921)) (node (lf 16040681643) (lf 972878683709308936) (lf 16040681643) (lf 16040681643))) (node (node (lf 7748434236364146507923) (lf 94564845453323) (lf 1071967774337515594) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8265105209906579554348) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 139646433427568) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 7969903243938975268876) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715631349911) (lf 102263641997370) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841239) (lf 8265105214304626065460) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470487) (lf 1103490771094913056) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277079) (lf 7453250300183650320406) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3424599) (lf 7674755349754201849888) (lf 872488965)) (node (lf 15100813457) (lf 774702705636900888) (lf 15100813457) (lf 15100813457)) (node (lf 5033730115) (lf 8265123232001670463546) (lf 5033730115) (lf 5033730115)) (node (lf 105785658223678075989245982) (lf 7969624018563054534664) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 81605370723245044590002182) (lf 98965106622475) (lf 7453367404769078444074) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 1143997876692516888) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 50033081278531) (lf 116556286525524) (lf 50033081278531) (lf 50033081278531)) (node (lf 69826438291535) (lf 6051198665889813790732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516071190661) (lf 954862086109429812) (lf 936853182406590526) (lf 99516071190661)) (node (lf 1450157) (lf 94565517000748) (lf 1450157) (lf 1450157)) (node (lf 12396716465226540220432) (lf 134699301978120) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141304358887615) (lf 828752501322055700) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7969822190145161576584) (lf 981901276059746388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 9371954894725486215220) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 1103512761596231716) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195173) (lf 7453367393773962166294) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 972878685588357156) (lf 11074183301)) (node (lf 1351717) (lf 819738703118647320) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 102262635364410) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013430876934635680) (lf 7453160220494521352200) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5435957261) (lf 963853892201398296) (lf 7453340386469849055280) (lf 5435957261)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 1144031961552830550) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 7969669056758351577100) (lf 811091) (lf 811091))) (node (node (lf 100615582834835) (lf 98964099989511) (lf 8781623067663315697738) (lf 100615582834835)) (node (lf 12282388627) (lf 819754095073476660) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1103472078591655956) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 7453376399873705295892) (lf 3260675) (lf 3260675))) (node (node (lf 10403094669) (lf 117654589980683) (lf 10403094669) (lf 10403094669)) (node (lf 104466155454618) (lf 837769594302578742) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311441764505) (lf 1103492970789290026) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375413) (lf 7453205266386399789082) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188959098322862084) (lf 3260783) (lf 828759099599880230) (lf 1188959098322862084)) (node (lf 56628540203047) (lf 918817894920978456) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 1008918473562914892) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603336999258325028) (lf 7969732104954111623176) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14027202705) (lf 837764092583575559) (lf 972881985465417790) (lf 14027202705)) (node (lf 1062946280693858444) (lf 8043699245025388494892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 1144034160576168026) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007221) (lf 828759097855049740) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 100063611633675) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680295) (lf 8043699249423435006004) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531270608053633044) (lf 1103500666028621846) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 828750302432985110) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 123152013983755) (lf 2080595991) (lf 2080595991)) (node (lf 12819325111) (lf 1008906380142968886) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 134704671424600) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178821) (lf 7453376403172240179226) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 936849888300892192) (lf 1106053)) (node (lf 10805829785) (lf 9060679792) (lf 10805829785) (lf 10805829785)) (node (lf 17248542881) (lf 8043735281518988918842) (lf 17248542881) (lf 17248542881)) (node (lf 69825498701911) (lf 134703731163210) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13758472325) (lf 3506553) (lf 7969903258232626429990) (lf 13758472325)) (node (lf 11879620745) (lf 1008889886260592664) (lf 11879620745) (lf 11879620745)) (node (lf 14564335813) (lf 9371927890719907987540) (lf 14564335813) (lf 14564335813)) (node (lf 130857723052202) (lf 7969849198544423469064) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 46732801155093) (lf 94567060668460) (lf 1071975470918910040) (lf 46732801155093)) (node (lf 16040452263) (lf 9371909854331165917228) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 1103469878763061256) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 8781623033578455236620) (lf 2105589) (lf 2105589))) (node (node (lf 119309428007063) (lf 102262634921995) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505322647) (lf 963869284357554228) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 1103512761327796256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490073) (lf 7305703369191469744150) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 8781623044573571514400) (lf 1409392645)) (node (lf 2886000675) (lf 6715425574329711493144) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 9371927876426256826426) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7453151213295266594824) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695889) (lf 123154362793995) (lf 7674755355251759988778) (lf 1695889)) (node (lf 11745468587) (lf 7822230229749414133804) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500754599946) (lf 981902373356781654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718415) (lf 828743704692031500) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408773) (lf 981883683873701940) (lf 7969903275824812474438) (lf 14295408773)) (node (lf 1466419) (lf 94566053888044) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 1103469879031496716) (lf 15101206735) (lf 15101206735)) (node (lf 140754603131070) (lf 747678908312502292) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 10404368998033136959498) (lf 116555078336523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1515673) (lf 98963563528244) (lf 1515673) (lf 1515673)) (node (lf 48934106603545) (lf 1103486373450989606) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260711) (lf 7969885235038023893014) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3440993) (lf 7674701308757696561188) (lf 1105927)) (node (lf 10773132750418740527108) (lf 8043618169236979400728) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758931139) (lf 8265096220299510841420) (lf 13758931139) (lf 13758931139)) (node (lf 9445746396616225063072) (lf 5903651732698609958920) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 3288604689) (lf 83571944226840) (lf 7969885249331675054128) (lf 3288604689)) (node (lf 3288702989) (lf 7527109346167288709164) (lf 3288702989) (lf 3288702989)) (node (lf 1495239061920104516) (lf 1008926170010091610) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023669) (lf 7453205258689818394636) (lf 2023669) (lf 2023669))) (node (node (lf 118209782161559) (lf 1144013270459334708) (lf 1071975465952723032) (lf 118209782161559)) (node (lf 1482805) (lf 7527109350565335220276) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1103486372243030036) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 7674755343157132083220) (lf 3482023) (lf 3482023))) (node (node (lf 14832377997) (lf 1144031962157006934) (lf 14832377997) (lf 14832377997)) (node (lf 483373) (lf 8043735279319965663286) (lf 483373) (lf 483373)) (node (lf 14564368537) (lf 1103489672657010736) (lf 14564368537) (lf 14564368537)) (node (lf 3359031) (lf 828753601236353050) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10268844169) (lf 3375473) (lf 882806693175001126) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 954846690597830680) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504854511622) (lf 112158239916108) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 56631493189671) (lf 747672311242735624) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812111379) (lf 918828887084204043) (lf 936856486981271620) (lf 1812111379)) (node (lf 4228259887) (lf 918828889500385324) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 123152819339360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 882806691430170636) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233365) (lf 954865384644313146) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503578662) (lf 918833287546896436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237781) (lf 1103478676064174106) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162383) (lf 828752501456273430) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 123154362990688) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 100063612010550) (lf 12819292335) (lf 12819292335)) (node (lf 990912328639266970) (lf 1103490773108179006) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162439) (lf 7969903251635556663322) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 7453223284083444187168) (lf 155653)) (node (lf 10671579287) (lf 9060614244) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 1144014369366933558) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305045) (lf 1103512763341062206) (lf 15101305045) (lf 15101305045))) (node (node (lf 221195) (lf 3506545) (lf 101166210596902) (lf 221195)) (node (lf 11879637157) (lf 8043744270026546003992) (lf 11879637157) (lf 11879637157)) (node (lf 963883583311200390) (lf 1144026463994839116) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400242012121219110) (lf 7453277314084833198088) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 12013707411) (lf 981879285827190828) (lf 936857586492899398) (lf 12013707411)) (node (lf 4228243495) (lf 8265096202707324796972) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1144037459111116896) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 101164465766412) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454856) (lf 981886979388424203) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 101717107957911) (lf 8265096207105371308084) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1103472079396962336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326223) (lf 738672808569372694) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3375445) (lf 7674701306558673305632) (lf 1335431)) (node (lf 1319065) (lf 6862963498122637312024) (lf 1319065) (lf 1319065)) (node (lf 104465954111648) (lf 954865383637680186) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451415) (lf 5460866824533992112136) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 647185) (lf 3359103) (lf 7453277332776530870314) (lf 647185)) (node (lf 12416589961) (lf 83570400722968) (lf 12416589961) (lf 12416589961)) (node (lf 1613961) (lf 9371954912317672259668) (lf 1613961) (lf 1613961)) (node (lf 15906480301) (lf 909801897828368392) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268876947) (lf 837768490630152199) (lf 7453376422963449479230) (lf 10268876947)) (node (lf 1369121227842879504) (lf 981879284820557868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1712209) (lf 134702523547656) (lf 1712209) (lf 1712209)) (node (lf 1941725) (lf 675621314274443284) (lf 1941725) (lf 1941725))) (node (node (lf 119307280490633) (lf 112156897542155) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 981883682330198068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1103486373316771876) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293467) (lf 936849887629803542) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 7969759141945038684196) (lf 4630814725)) (node (lf 12013838499) (lf 8043591147639215128600) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 9371954898024021098554) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738332016672) (lf 5903633718300100444168) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1695903) (lf 810731504870522904) (lf 855785096081817648) (lf 1695903)) (node (lf 12550758563) (lf 810742498443296812) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 1008923971121053782) (lf 14698520779) (lf 14698520779)) (node (lf 202317723713584) (lf 7674512144379207122956) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 30238650343447) (lf 98965107015732) (lf 8781587036667273412678) (lf 30238650343447)) (node (lf 3691405331) (lf 6863008549512073887796) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 134702523580428) (lf 1728595) (lf 1728595)) (node (lf 2105569) (lf 882806691967041556) (lf 2105569) (lf 2105569))) (node (node (lf 12550627475) (lf 1144030862645379156) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 1144013269855305780) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287332377) (lf 1103500667102363686) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244331) (lf 909809594409762838) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3424613) (lf 7674755351953225105444) (lf 1122439)) (node (lf 12148121765) (lf 837753101628162072) (lf 12148121765) (lf 12148121765)) (node (lf 14295801989) (lf 8265105227498765598796) (lf 14295801989) (lf 14295801989)) (node (lf 6913024035) (lf 7969714090555602108424) (lf 6913024035) (lf 6913024035))) (node (node (lf 11879456909) (lf 83570936971271) (lf 8781560002974881234992) (lf 11879456909)) (node (lf 97318390243469) (lf 837764095402262572) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 119854284439642) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023635) (lf 7453232280287582666764) (lf 2023635) (lf 2023635))) (node (node (lf 7896026202252887867526) (lf 981884783385329718) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 837768493448773684) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1103473178237517846) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 936830092662407188) (lf 3211529) (lf 3211529))) (node (node (lf 120956615032972) (lf 119853613269003) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216705583) (lf 9371900852629469298742) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909840411) (lf 134701986332720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 891813891624452122) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 747685505382268960) (lf 155659)) (node (lf 1318945) (lf 139646433263623) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 8265060181606887161914) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810645) (lf 1103512763743715396) (lf 1810645) (lf 1810645))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 7969849215037097885734) (lf 9887652990688889487364)) (node (lf 12416589991) (lf 963853890657894424) (lf 12416589991) (lf 12416589991)) (node (lf 13356277897) (lf 963886876006727764) (lf 13356277897) (lf 13356277897)) (node (lf 15906463915) (lf 891813890416492552) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161207443) (lf 94567060504620) (lf 936859785516154954) (lf 14161207443)) (node (lf 11879702695) (lf 954857687056285740) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 8053981286) (lf 6375989323) (lf 6375989323)) (node (lf 17114783927) (lf 7453376395475658784780) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462613) (lf 102261292744715) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 954862085102796852) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 134702523744288) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326229) (lf 7969741119849947774998) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3490133) (lf 7969885240535582031904) (lf 1597603)) (node (lf 1843361) (lf 8043555118842196099096) (lf 1843361) (lf 1843361)) (node (lf 140749837828256) (lf 963872581550260282) (lf 140749837828256) (lf 140749837828256)) (node (lf 105784551419033653416149022) (lf 6493884492663606050824) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385055) (lf 3473791) (lf 972878685991010346) (lf 385055)) (node (lf 828759099600830600) (lf 1143997876692369432) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1777801) (lf 1144030862041186388) (lf 1777801) (lf 1777801)) (node (lf 62129856897071) (lf 5534689831825006821388) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268876933) (lf 918833289090400308) (lf 7969903271426765963326) (lf 10268876933)) (node (lf 1369155862660481040) (lf 1008900882047959084) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 53331750395921) (lf 1103492968507588616) (lf 53331750395921) (lf 53331750395921)) (node (lf 1720444884563640414) (lf 7453205263087864905748) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7969714099905612644488) (lf 112158239719435) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107974297) (lf 1008905279423381556) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108004270019068054) (lf 1103496268921569316) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244321) (lf 7453340372176197894166) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3211615) (lf 891813892295540772) (lf 10000375941)) (node (lf 12013887651) (lf 810731503327019032) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1144016568390025274) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 7010438362724686807048) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1140957193) (lf 918817895927611416) (lf 972878686393663536) (lf 1140957193)) (node (lf 3288703019) (lf 7527091331768779194412) (lf 3288703019) (lf 3288703019)) (node (lf 14698504387) (lf 117655261184086) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 828744804203675660) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 98963563118599) (lf 7969930299621600002122) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 8043600170231632674868) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1103512759985618956) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 972878684514615316) (lf 3219847) (lf 3219847))) (node (node (lf 10805797013) (lf 117656804687958) (lf 10805797013) (lf 10805797013)) (node (lf 105015911211163) (lf 8264979114614571089974) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987498008) (lf 134702523826218) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3211569) (lf 8781623039076013375510) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3359079) (lf 8781623046772594769956) (lf 1122313)) (node (lf 810742502000967812) (lf 8265060162915189489688) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834057990211) (lf 981896875798642764) (lf 47834057990211) (lf 47834057990211)) (node (lf 195719848542276) (lf 828752500516749320) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 14026940553) (lf 810742494416699399) (lf 891817192172601406) (lf 14026940553)) (node (lf 1062946280693907620) (lf 9371783753541599313964) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 119854821326938) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7453250294686092181516) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 100064618659894) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098977826827436180) (lf 9371783757939645825076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 1103490770423824406) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 7010456384819777716246) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 119854821228555) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832476190) (lf 981884782378696758) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1558297154224209946) (lf 134703463465030) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326271) (lf 101165405290522) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 7969786161343779700768) (lf 548883)) (node (lf 10625756950164884619280) (lf 9060679782) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17248542905) (lf 918836586618650682) (lf 17248542905) (lf 17248542905)) (node (lf 69825498701915) (lf 134703462727750) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 11611021453) (lf 3424633) (lf 7969885243834116915238) (lf 11611021453)) (node (lf 1515687) (lf 981868289704280088) (lf 1515687) (lf 1515687)) (node (lf 1777863) (lf 981901273845153876) (lf 1777863) (lf 1777863)) (node (lf 15235375275) (lf 101164197330952) (lf 15235375275) (lf 15235375275))) (node (node (lf 1220629) (lf 94567060602924) (lf 972891881070067792) (lf 1220629)) (node (lf 12819226795) (lf 963864884968865836) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1103458883646619656) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 909804096851623948) (lf 25233924214) (lf 25233924214))) (node (node (lf 119307817394327) (lf 102262098051083) (lf 119307817394327) (lf 119307817394327)) (node (lf 100617327796375) (lf 963869283015376948) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 1103492970118201376) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 7969759134248457289750) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 909815091967901728) (lf 1409359877)) (node (lf 1335331) (lf 774702706307989528) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 981886980059775034) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297))) (node (node (lf 1187975) (lf 102263641554955) (lf 7453376411968333201450) (lf 1187975)) (node (lf 10994520702001000833034) (lf 6715425585324827770924) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 99739700883462732043010058) (lf 1144030862041284692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 6124985642184786214924) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235077) (lf 954862082686615563) (lf 972881979425620030) (lf 117108257235077)) (node (lf 11879686289) (lf 94566053871660) (lf 11879686289) (lf 11879686289)) (node (lf 12396716473473078771728) (lf 1103512759717183496) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140204310388927) (lf 7453223277486374420500) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7969822190145161560200) (lf 1008922873824018516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515701) (lf 98963563511860) (lf 1515701) (lf 1515701)) (node (lf 1777753) (lf 1103475378334548006) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 882787996645490710) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3342687) (lf 101166076379172) (lf 13221666949)) (node (lf 55528357404707) (lf 7527109335172172431384) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953868503918561476612) (lf 1144016568390123578) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1153045214430691488) (lf 7969669054559328321544) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 2214731785) (lf 981868290710913048) (lf 7969849220534656024624) (lf 2214731785)) (node (lf 3020251149) (lf 819749697698054188) (lf 3020251149) (lf 3020251149)) (node (lf 44535388921869) (lf 117655798153302) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 98965107179572) (lf 1071967769371328586) (lf 118207768879251)) (node (lf 12550824099) (lf 819754095744565300) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1103473178103300116) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163))) (node (node (lf 14832328845) (lf 117656804786262) (lf 14832328845) (lf 14832328845)) (node (lf 104466155389082) (lf 9371783759039157452854) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272279) (lf 134701583679530) (lf 15101272279) (lf 15101272279)) (node (lf 3391797) (lf 720660609083113498) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188963496369373188) (lf 3285391) (lf 7453277330577507614758) (lf 1188963496369373188)) (node (lf 10846928735012479320070) (lf 9371864807339775852568) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664488512300269574) (lf 1008918474234003532) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 195719848296484) (lf 828753600028393480) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7674638256168252833928) (lf 837764097751072812) (lf 104465953439806) (lf 7674638256168252833928)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1144034160576233562) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 7453277316283856453644) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 1144014369970962486) (lf 48930482233367) (lf 48930482233367)) (node (lf 30239992635415) (lf 8265060178308352278580) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522401300) (lf 134700241502230) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260685) (lf 7453205264187376533526) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 123154362843232) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 9371954895824997842998) (lf 12819325103) (lf 12819325103)) (node (lf 120960977617098) (lf 16443179102) (lf 120960977617098) (lf 120960977617098)) (node (lf 3195205) (lf 7674737332057157451802) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 972878685319921696) (lf 1204357)) (node (lf 1319071) (lf 8053981195) (lf 1319071) (lf 1319071)) (node (lf 12416589985) (lf 8265096210403906191418) (lf 12416589985) (lf 12416589985)) (node (lf 53332690001951) (lf 1103500669920936016) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 13758734477) (lf 3539321) (lf 909818390502785062) (lf 13758734477)) (node (lf 1450149) (lf 1008889886931681304) (lf 1450149) (lf 1450149)) (node (lf 1712325) (lf 1008922871475208276) (lf 1712325) (lf 1712325)) (node (lf 129757540335786) (lf 7453376393276635529224) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 46732801122309) (lf 94566053412875) (lf 130854232637534) (lf 46732801122309)) (node (lf 16040583343) (lf 8265123224305089069100) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1103472077786349576) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 5903633724897170210836) (lf 2105581) (lf 2105581))) (node (node (lf 88520954912905) (lf 1144016568389681159) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010591510958326464662) (lf 9371909858729212428340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 1103473179177041956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162395) (lf 7453277321781414592534) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3293529) (lf 828753601907441700) (lf 2483134469)) (node (lf 3422871587) (lf 6862999526919656341528) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 1008908577824047162) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7674512142180183867400) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1302663) (lf 9060532235) (lf 7969903260431649685546) (lf 1302663)) (node (lf 11611234467) (lf 8043591158634331406380) (lf 11611234467) (lf 11611234467)) (node (lf 113813212455107) (lf 981902374027870294) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718383) (lf 7010429357724455305228) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295670933) (lf 981883680853491723) (lf 909835982688829510) (lf 14295670933)) (node (lf 3691421747) (lf 1144008871808647212) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 1103472078054785036) (lf 15101206733) (lf 15101206733)) (node (lf 140754603065534) (lf 828755799856988180) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10404369013426501148682) (lf 116557293158484) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1531963) (lf 98964100399156) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 1103489671985922086) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 891795195900248086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3490145) (lf 7969849213937586257956) (lf 73735)) (node (lf 10773348923200854310916) (lf 8264979098121896673304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295802051) (lf 954875277900152908) (lf 14295802051) (lf 14295802051)) (node (lf 1859683) (lf 828747002958528520) (lf 1859683) (lf 1859683))) (node (node (lf 5436088337) (lf 83569594793995) (lf 8781541988576371720240) (lf 5436088337)) (node (lf 97318390292645) (lf 7822257251347178405932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104460) (lf 1008926170144309338) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007267) (lf 7969714092754625363980) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 1144013269854748683) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187621) (lf 7822257255745224917044) (lf 3557187621) (lf 3557187621)) (node (lf 14430134467) (lf 1103496267847827476) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 7969903248337021779988) (lf 3514795) (lf 3514795))) (node (node (lf 14832279693) (lf 1144031961552699403) (lf 14832279693) (lf 14832279693)) (node (lf 434221) (lf 8265096208204882935862) (lf 434221) (lf 434221)) (node (lf 15101272217) (lf 1103490772168654896) (lf 15101272217) (lf 15101272217)) (node (lf 3408183) (lf 7453232287984164061210) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10268844169) (lf 3408241) (lf 891813892429758502) (lf 10268844169)) (node (lf 11745419427) (lf 954846690732048408) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 1144026463994675276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65428391780423) (lf 6494019600652427411464) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1812127763) (lf 954857684640038919) (lf 972885284000301124) (lf 1812127763)) (node (lf 7449485359) (lf 918828890037256236) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 123153356210272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 891813890684928012) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 954865381221548043) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578646) (lf 918833288083767348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 134702523695130) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 7231862349700968775702) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 123153356161035) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 1144014369366769718) (lf 12819292319) (lf 12819292319)) (node (lf 15101305051) (lf 1103492972131467326) (lf 15101305051) (lf 15101305051)) (node (lf 3211591) (lf 909811793433018394) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 828753601639006240) (lf 286725)) (node (lf 12819095707) (lf 7517011979) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 7822338323837052616762) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 1103490773510832196) (lf 15101305037) (lf 15101305037))) (node (node (lf 352267) (lf 3359091) (lf 1071957877524906022) (lf 352267)) (node (lf 12416508069) (lf 8265105198911463276568) (lf 12416508069) (lf 12416508069)) (node (lf 14027382981) (lf 8043744303011894837332) (lf 14027382981) (lf 14027382981)) (node (lf 13208400238163494748198) (lf 7969786148149640167432) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161191059) (lf 981879282806915083) (lf 972886383511928902) (lf 14161191059)) (node (lf 7449468967) (lf 954857685714108460) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 8053981284) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 1071957875780075532) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421438472) (lf 1008908580172857402) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091751) (lf 954862083760619572) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 1103473178908606496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178773) (lf 828753600967917590) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3391829) (lf 7969849211738563002400) (lf 1597575)) (node (lf 15100813465) (lf 7527046284777389129752) (lf 15100813465) (lf 15100813465)) (node (lf 140750240546992) (lf 9371900854828492554298) (lf 140750240546992) (lf 140750240546992)) (node (lf 69825364451407) (lf 5903588682303826657288) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 253963) (lf 3383707) (lf 7969786166841337839658) (lf 253963)) (node (lf 1515697) (lf 83570937593880) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 116555078467668) (lf 1777873) (lf 1777873)) (node (lf 1957999) (lf 8781559980984648679432) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 837768495797583924) (lf 7674737351848366751806) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 9371927868729675431980) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434573) (lf 1103486371437723656) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753864851676) (lf 828747003763834900) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 119309428007061) (lf 112159246565452) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 981883682867068980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1103489671851704356) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326235) (lf 972878684648833046) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 7453277329477995986980) (lf 9463472261)) (node (lf 15235063971) (lf 8264952076524132401176) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 102261427306554) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401054597152) (lf 6051207670890045292552) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1695919) (lf 810731499300257803) (lf 891813893100847152) (lf 1695919)) (node (lf 837765199746654370) (lf 810742498980167724) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 120410416439491) (lf 1008923971792142422) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792661942320) (lf 7969660049559096819724) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447000599) (lf 98962757812235) (lf 972886377472131142) (lf 47832447000599)) (node (lf 12282405043) (lf 7527091336166825705524) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1103486371706159116) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 891813891221798932) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 1144030862041055243) (lf 14698111123) (lf 14698111123)) (node (lf 11584834533905444192282) (lf 7527109351664846848054) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426865689) (lf 134701315244070) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260715) (lf 7969930271034297679894) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1237127) (lf 3457381) (lf 7969903257133114802212) (lf 1237127)) (node (lf 11611185285) (lf 9371783742546483036184) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 963882477960216652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859779) (lf 720650713478463496) (lf 1859779) (lf 1859779))) (node (node (lf 14026940557) (lf 83571944390680) (lf 972874282844225584) (lf 14026940557)) (node (lf 130304007577741) (lf 837764095536480300) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 119854821310554) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 7969741114352389636108) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551489900678) (lf 1008906381149601846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 837768493582991412) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 1103478675795738646) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227913) (lf 972858889681436692) (lf 3227913) (lf 3227913))) (node (node (lf 120957017686156) (lf 119855828041818) (lf 120957017686156) (lf 120957017686156)) (node (lf 69823216672815) (lf 963870382661222454) (lf 69823216672815) (lf 69823216672815)) (node (lf 50033349713947) (lf 1103512762401538096) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244351) (lf 909828290133966874) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286731) (lf 3375437) (lf 828755800662294560) (lf 286731)) (node (lf 53328528793625) (lf 139647037456484) (lf 53328528793625) (lf 53328528793625)) (node (lf 9371806279240076607646) (lf 918836585276473402) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810637) (lf 1103492972668338246) (lf 1810637) (lf 1810637))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 7453367402570055188518) (lf 9887797105876965343236)) (node (lf 11879637129) (lf 963853891194765336) (lf 11879637129) (lf 11879637129)) (node (lf 14564335815) (lf 963886876543598676) (lf 14564335815) (lf 14564335815)) (node (lf 16040878283) (lf 909828288926007304) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013756563) (lf 94564711235595) (lf 972888582535184458) (lf 12013756563)) (node (lf 12819243183) (lf 9371900847131911159852) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 139646433362022) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 7969885229540465754124) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507029) (lf 102263641915450) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669463) (lf 9371900851529957670964) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1103486373048336416) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 747680007824130070) (lf 3162391) (lf 3162391)))) (node (node (node (lf 873787397950718084) (lf 3359063) (lf 891800693458386976) (lf 873787397950718084)) (node (lf 10805780625) (lf 8264916047727113371672) (lf 10805780625) (lf 10805780625)) (node (lf 1597507) (lf 963872581684478010) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 828739306377019400) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 647199) (lf 3506559) (lf 101166479032362) (lf 647199)) (node (lf 1400875) (lf 83570937692184) (lf 1400875) (lf 1400875)) (node (lf 972891882010476680) (lf 116556286443604) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69826572574799) (lf 5682263784414951669772) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147957909) (lf 918833285130780683) (lf 909831584642318398) (lf 12147957909)) (node (lf 11879702701) (lf 1008900882584829996) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192721) (lf 1103496267042521096) (lf 62128917192721) (lf 62128917192721)) (node (lf 1720444884563640382) (lf 7969714097152671875092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7969822190145161576596) (lf 963886877550231636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515703) (lf 1008905280094470196) (lf 1515703) (lf 1515703)) (node (lf 9076770979996205891734) (lf 1103500666968145956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277089) (lf 7969849206241004863510) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3244383) (lf 909828290805055524) (lf 11074117765)) (node (lf 15235113123) (lf 810731503863889944) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 102262098411578) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 7231799291609604079624) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 2214731789) (lf 954846692946640920) (lf 101166881685552) (lf 2214731789)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300482) (lf 117655798054998) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974931) (lf 7305586270103599759372) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279848181766) (lf 98965107114036) (lf 936859779476357194) (lf 84023517546408279848181766)) (node (lf 12550856883) (lf 8264961099116549947444) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 1103464382010146836) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 101165002637332) (lf 3227907) (lf 3227907))) (node (node (lf 10805797005) (lf 117654455762955) (lf 10805797005) (lf 10805797005)) (node (lf 102816351084699) (lf 837769592960401462) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509781) (lf 1103489672254357546) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244337) (lf 1071939182069006358) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3424615) (lf 828755801064947750) (lf 9739988966106397196292)) (node (lf 1368103) (lf 918817893578801176) (lf 1368103) (lf 1368103)) (node (lf 56630151012419) (lf 981896876469731404) (lf 56630151012419) (lf 56630151012419)) (node (lf 195719848542244) (lf 7231862342004387381256) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 11879587985) (lf 810742494416699403) (lf 909831590682116158) (lf 11879587985)) (node (lf 1062946280693907596) (lf 7822338316140471222316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 1144034160576086106) (lf 130306155323589) (lf 130306155323589)) (node (lf 1108019663920054450) (lf 7969759128750899150860) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 13745439023113) (lf 100064618741814) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296204436) (lf 7822338320538517733428) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1531272257522516036) (lf 1103492969447112726) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 7453178242589612261398) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1144034161180262490) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 1008906378800791606) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1558295504352788506) (lf 134703731900490) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3490125) (lf 891813892027105312) (lf 548899)) (node (lf 1297089471455674384) (lf 8053899275) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12819243169) (lf 9371864826031473524794) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034719) (lf 1103512763877933126) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 13758505101) (lf 3449251) (lf 891803991993270310) (lf 13758505101)) (node (lf 1368201) (lf 9371927857734559154200) (lf 1368201) (lf 1368201)) (node (lf 14564253833) (lf 981901274516242516) (lf 14564253833) (lf 14564253833)) (node (lf 130857723248842) (lf 1071957875511640072) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 46730922074131) (lf 94565516541963) (lf 1071971072872398928) (lf 46730922074131)) (node (lf 16040452267) (lf 963864885774172204) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1103463281693196296) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 7969930265536739541004) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715094462601) (lf 102262634921991) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 963869283149594676) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 1103496268653133856) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 765694406333644822) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 7969930276531855818784) (lf 2483101701)) (node (lf 2617548835) (lf 774702706844860440) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 981886980865081402) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 5903624711100845686792) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1302673) (lf 117656804573195) (lf 7674737340853250474026) (lf 1302673)) (node (lf 10994520702000933650442) (lf 6862999537914772619308) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 1144030862041350228) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584177088541343790) (lf 6272559594774731063308) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 117110136316053) (lf 963869285364187188) (lf 8781623061066245931070) (lf 117110136316053)) (node (lf 11879686289) (lf 1144008871808630828) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 1103463281961631756) (lf 14027448525) (lf 14027448525)) (node (lf 140754603131118) (lf 828753600833699860) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1269787) (lf 116557293060180) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 98964100382772) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1103478676869480486) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211559) (lf 7453376400973216923670) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 1071957877390688292) (lf 13221798021)) (node (lf 55528894275619) (lf 7822257240352062128152) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940561512599404548) (lf 1144016568390189114) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214430625952) (lf 675614717204676616) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 3288473609) (lf 1008889888475185176) (lf 7453367408067613327408) (lf 3288473609)) (node (lf 3288703013) (lf 819749698234925100) (lf 3288703013) (lf 3288703013)) (node (lf 42336231399437) (lf 1144031961552912470) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 100615985504407) (lf 98964099989515) (lf 972891875030270032) (lf 100615985504407)) (node (lf 12550824083) (lf 819754096281436212) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1103478675661520916) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 891794096388620308) (lf 3350935) (lf 3350935))) (node (node (lf 10805747853) (lf 117656804851798) (lf 10805747853) (lf 10805747853)) (node (lf 102816283967642) (lf 918834386253217846) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564384921) (lf 134702523875376) (lf 14564384921) (lf 14564384921)) (node (lf 3473717) (lf 828752501724708890) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1188963496839159814) (lf 3309935) (lf 7969786164642314584102) (lf 1188963496839159814)) (node (lf 10847144907794593103878) (lf 7896161310237346398232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 1008918474770874444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365639) (lf 7453232278088559411208) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1204243) (lf 837764092583575563) (lf 1071961177267748926) (lf 1204243)) (node (lf 3288719403) (lf 918828888695078956) (lf 3288719403) (lf 3288719403)) (node (lf 130305886822541) (lf 123153356193888) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523817079) (lf 7969786150348663422988) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346057) (lf 918836587625283642) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 918833286741590068) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 1103472078994309146) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293453) (lf 7969714098252183502870) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 123152148201483) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 100062404050998) (lf 12819325087) (lf 12819325087)) (node (lf 120960977617050) (lf 134706147819630) (lf 120960977617050) (lf 120960977617050)) (node (lf 3227973) (lf 8781541976481743814682) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 101165807943712) (lf 1335429)) (node (lf 15100813471) (lf 139647037456504) (lf 15100813471) (lf 15100813471)) (node (lf 17248493745) (lf 954865382295502906) (lf 17248493745) (lf 17248493745)) (node (lf 69825498701903) (lf 134704670687320) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 918828891648401540) (lf 3187075) (lf 936839988267057190) (lf 918828891648401540)) (node (lf 12416491657) (lf 1008889887468552216) (lf 12416491657) (lf 12416491657)) (node (lf 14027366537) (lf 1008922871609426004) (lf 14027366537) (lf 14027366537)) (node (lf 130857051963562) (lf 891787499318853640) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10182836929063844724740) (lf 1144008871808172039) (lf 7453367415764194721854) (lf 10182836929063844724740)) (node (lf 1450033) (lf 981879283478380588) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1103473177297993736) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 828744804740546580) (lf 2105565) (lf 2105565))) (node (node (lf 101715631349909) (lf 1144016568994218042) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925158) (lf 8265123228703135580212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 1103475378200330276) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195163) (lf 7969786155846221561878) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 7453232293481722200100) (lf 4630618117)) (node (lf 6644097059) (lf 7527082313574408159256) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1008908577958264890) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 7969660047360073564168) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1433735) (lf 9060679691) (lf 909820589526040618) (lf 1433735)) (node (lf 12550774955) (lf 8264952087519248678956) (lf 12550774955) (lf 12550774955)) (node (lf 120410416455883) (lf 981902374564741206) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654017433774) (lf 7231790286609372577804) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7822230218758660702340) (lf 1008905279020367879) (lf 8781560015069509140550) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 94566053969964) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 1103473177566429196) (lf 14027432081) (lf 14027432081)) (node (lf 140204243271870) (lf 7453250299084138692628) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590957989897410068490) (lf 116557293224020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341787) (lf 1144013269855158324) (lf 4228341787) (lf 4228341787)) (node (lf 53332287348761) (lf 1103490771497566246) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326247) (lf 8781541974282720559126) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3514795) (lf 7453376408669798318116) (lf 188423)) (node (lf 11611185315) (lf 837753100285984792) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 954875278705459276) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 7453178234893030866952) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436219409) (lf 83571944243224) (lf 7674755358550294872112) (lf 5436219409)) (node (lf 97318390292621) (lf 7896044227642150830124) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495237412451287052) (lf 1008926170815397978) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 828752500785184780) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 837769595309211702) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557072917) (lf 7896044232040197341236) (lf 3557072917) (lf 3557072917)) (node (lf 14430134419) (lf 134700107284500) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 909808494898135060) (lf 3547567) (lf 3547567))) (node (node (lf 87971266199692) (lf 1008926172358901850) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564735) (lf 954863183406465078) (lf 1564735) (lf 1564735)) (node (lf 1008925627905638552) (lf 1103492971191943216) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3424567) (lf 828755800259641370) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187977) (lf 3441009) (lf 909828290939273254) (lf 1187977)) (node (lf 12282290339) (lf 954846691403137048) (lf 12282290339) (lf 12282290339)) (node (lf 13893165251) (lf 112158239932492) (lf 13893165251) (lf 13893165251)) (node (lf 61029808136231) (lf 828755799051681800) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5570224147) (lf 954857688062918700) (lf 107764488323140) (lf 5570224147)) (node (lf 3154468903) (lf 9371864818334892130348) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 1144037459110969440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800679) (lf 909828289194442764) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233353) (lf 963872583899070522) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512780695877238806) (lf 9371864822732938641460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 1103492969715548186) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1144037459715145824) (lf 10805829787) (lf 10805829787)) (node (lf 17114325175) (lf 100063612026934) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 1103496270666399806) (lf 14832853205) (lf 14832853205)) (node (lf 3227975) (lf 8781559990880253329434) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 7453232291282698944544) (lf 548869)) (node (lf 12819095703) (lf 9060679780) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866551) (lf 7896125300132025040954) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843421) (lf 1103500669115629636) (lf 1843421) (lf 1843421))) (node (node (lf 614411) (lf 3391859) (lf 7453340380972290916390) (lf 614411)) (node (lf 11208532105) (lf 963853889852588056) (lf 11208532105) (lf 11208532105)) (node (lf 14564253893) (lf 8265105231896812109908) (lf 14564253893) (lf 14564253893)) (node (lf 16040960203) (lf 855785093397463048) (lf 16040960203) (lf 16040960203))) (node (node (lf 10403111059) (lf 1008900883591462956) (lf 108863999950918) (lf 10403111059)) (node (lf 7449600047) (lf 954857685848326188) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 139646433362020) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 7453340366678639755276) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929301) (lf 102261292744711) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 954862083894837300) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 1103475377931894816) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3424597) (lf 855771896439357472) (lf 1335443)) (node (lf 1319057) (lf 7822194189957278826520) (lf 1319057) (lf 1319057)) (node (lf 140750240546976) (lf 8043744288718243676218) (lf 140750240546976) (lf 140750240546976)) (node (lf 69825364418639) (lf 6051162634893771505672) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 385035) (lf 3408255) (lf 909828291207708714) (lf 385035)) (node (lf 1450121) (lf 1143997876692353048) (lf 1450121) (lf 1450121)) (node (lf 14564335753) (lf 116555749556308) (lf 14564335753) (lf 14564335753)) (node (lf 69826572574823) (lf 972852292611670024) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12147925139) (lf 837768490630152203) (lf 7969885257028256448574) (lf 12147925139)) (node (lf 11216124826914795126800) (lf 1008900881242652716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 1103489669972656136) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089087) (lf 7453178241490100633620) (lf 2089087) (lf 2089087))) (node (node (lf 119309428072601) (lf 112157031759883) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639157) (lf 9371927873127721943092) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270019068102) (lf 1103490771363348516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178785) (lf 101165136855062) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 7969786163542802956324) (lf 10000343173)) (node (lf 11476983971) (lf 810731502521712664) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 102262098395194) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 6493929528659879837704) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 927837191354318982) (lf 819738704125280280) (lf 909828291610361904) (lf 927837191354318982)) (node (lf 1417261) (lf 9371756731943835041836) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1008923972329013334) (lf 13893198019) (lf 13893198019)) (node (lf 1657386792661942320) (lf 666609716973174796) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447049751) (lf 98965107032116) (lf 8781623065464292442182) (lf 47832447049751)) (node (lf 12550840499) (lf 7822239241346715402292) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 1103496267310956556) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 909828289731313684) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 981902375571374166) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276715) (lf 7822257256844736544822) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769369) (lf 1103512761730449446) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309867) (lf 936831192174034966) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1368199) (lf 3506533) (lf 7969930278730879074340) (lf 1368199)) (node (lf 12148056197) (lf 7822338305145354944536) (lf 12148056197) (lf 12148056197)) (node (lf 954875284410613892) (lf 963882478497087564) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859747) (lf 6272631650169745866760) (lf 1859747) (lf 1859747))) (node (node (lf 10805715081) (lf 83570936971275) (lf 8781623053369664536624) (lf 10805715081)) (node (lf 130303739076749) (lf 837764096207568940) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1144034160576069722) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 828755799320117260) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551422750854) (lf 100064618643510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098979476296319140) (lf 837768494254080052) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972369429) (lf 134702523662358) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260681) (lf 8781623037976501747732) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 119854821228551) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 963870383869182006) (lf 69823216672799) (lf 69823216672799)) (node (lf 1558297154224275530) (lf 134702926594110) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 936849887898239002) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 7453250305681208459296) (lf 548875)) (node (lf 53328528744465) (lf 139646433263627) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819308721) (lf 918836585410691130) (lf 12819308721) (lf 12819308721)) (node (lf 53332690034775) (lf 1103496271203270726) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 7453376409769309945894) (lf 81000834017446539126980612)) (node (lf 1450151) (lf 9371909843336049639448) (lf 1450151) (lf 1450151)) (node (lf 1712327) (lf 9371909876321398472788) (lf 1712327) (lf 1712327)) (node (lf 16040878251) (lf 936849886690279432) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161240211) (lf 94567060521004) (lf 111063023206474) (lf 14161240211)) (node (lf 16040468655) (lf 8043744281021662281772) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 139646433427558) (lf 6375989319) (lf 6375989319)) (node (lf 139654554370230) (lf 8781541968785162420236) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 88520954929289) (lf 102261426962443) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 8043744285419708792884) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470535) (lf 1103489671583268896) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 7305676347593705472022) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3408215) (lf 8781541979780278698016) (lf 1089541)) (node (lf 15100813465) (lf 774702705502683160) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 963872582892437562) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424395685918) (lf 7453115184498247565320) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 647215) (lf 83571943604235) (lf 7453340383171314171946) (lf 647215)) (node (lf 90067113590792198824411146) (lf 1143997876692451352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1144030862041202772) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 5903624713299868942348) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295441557) (lf 954862082686615559) (lf 7969930293024530235454) (lf 14295441557)) (node (lf 1450159) (lf 9371954890327439704108) (lf 1450159) (lf 1450159)) (node (lf 12396644407632502292496) (lf 1103500665089097736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884563509310) (lf 720657310548230164) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7969822186296669536392) (lf 981901273039798279) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639129) (lf 1008905280631341108) (lf 12416639129) (lf 12416639129)) (node (lf 1108004270018969750) (lf 134701181026340) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326241) (lf 855766398881218582) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221601413) (lf 3277151) (lf 936849888569327652) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 9371756720948718764056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 102262635282490) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214430691536) (lf 7305586267904576503816) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 3288473613) (lf 954846689523597323) (lf 1071957878195994672) (lf 3288473613)) (node (lf 3020251173) (lf 8043600165833586163756) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 1144031961552814166) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 7453160222693544607756) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 98963563118603) (lf 972888576495386698) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 819754094939258932) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 1103469879568367636) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 7453340371076686266388) (lf 3252619) (lf 3252619))) (node (node (lf 14832378011) (lf 117656804704342) (lf 14832378011) (lf 14832378011)) (node (lf 104466155454634) (lf 837769593765707830) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564384981) (lf 1103490771766001706) (lf 14564384981) (lf 14564384981)) (node (lf 3309873) (lf 828750302701420570) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9739988966106397196292) (lf 3457383) (lf 7453250308979743342630) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 918817894384107544) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 981896877006602316) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603336999258325028) (lf 7453223270889304653832) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14027071633) (lf 819749699241558060) (lf 936853188446388286) (lf 14027071633)) (node (lf 1062944631225090188) (lf 7896125292435443646508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 119854821408858) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 765688908775505932) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346069) (lf 100064618807350) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 7896125296833490157620) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 1103496267982045206) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 693636812295585814) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 123154362826848) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 1008906379606097974) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12765570287405265141786) (lf 134704134553680) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 855768597904474138) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 909828290536620064) (lf 77978150488493595035746308)) (node (lf 10625756950164884619280) (lf 139646433280011) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17248542897) (lf 7896161328929044070458) (lf 17248542897) (lf 17248542897)) (node (lf 53332690001999) (lf 1103496271471706186) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11610988677) (lf 3473785) (lf 7674755353052736733222) (lf 11610988677)) (node (lf 12416589989) (lf 1008889886126374936) (lf 12416589989) (lf 12416589989)) (node (lf 1630345) (lf 981901275053113428) (lf 1630345) (lf 1630345)) (node (lf 130857723248810) (lf 7453340364479616499720) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 46730922074117) (lf 94566053412871) (lf 118759604600920) (lf 46730922074117)) (node (lf 12819226791) (lf 963864886311043116) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1103464381204840456) (lf 14027448519) (lf 14027448519)) (node (lf 25233924184) (lf 972854491634925580) (lf 25233924184) (lf 25233924184))) (node (node (lf 119307280507017) (lf 102263642062906) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322663) (lf 963869283820683316) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 134700912590880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408153) (lf 828759098526138390) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3227993) (lf 972865486751203360) (lf 4630585349)) (node (lf 2885984291) (lf 9371720692151699734552) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 981886981401952314) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018337) (lf 828743704423596040) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433745) (lf 119855827861515) (lf 7969885246033140170794) (lf 1433745)) (node (lf 102816082665643) (lf 7527082324569524437036) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175256455500821782538) (lf 981902373222563926) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13503584176538181550126) (lf 6493920523659648335884) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12147925125) (lf 963869282075574283) (lf 7674755370644922777670) (lf 12147925125)) (node (lf 1450129) (lf 94565517017132) (lf 1450129) (lf 1450129)) (node (lf 123709085573325) (lf 1103464381473275916) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153061708850118846) (lf 7453232284685629177876) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10404224882845061103626) (lf 116557293076564) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416622745) (lf 1144013269855141940) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882133) (lf 134702523793446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7453340379872779288612) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 7896044216647034552344) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910645915652) (lf 8043735291414593568844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153045214162190496) (lf 8781325793804024987656) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 5435957257) (lf 83569594793991) (lf 7453376415266868084784) (lf 5435957257)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1144031961552978006) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 828750301761896460) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118208171548823) (lf 1144013269854748679) (lf 8781623070961850581072) (lf 118208171548823)) (node (lf 6863008549520194945170) (lf 9371765743541136310324) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 8781541973183208931348) (lf 3449251) (lf 3449251))) (node (node (lf 14832378005) (lf 117655797940235) (lf 14832378005) (lf 14832378005)) (node (lf 483381) (lf 918834387595395126) (lf 483381) (lf 483381)) (node (lf 15101272277) (lf 1103486374122078256) (lf 15101272277) (lf 15101272277)) (node (lf 3522869) (lf 7453223280784909303834) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122437) (lf 3342703) (lf 855785095410728998) (lf 1122437)) (node (lf 10847144912193109417990) (lf 8265096191712208519192) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504384708614) (lf 9371954907919625748556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808365607) (lf 7969741112153366380552) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1543675923) (lf 918828891043889196) (lf 909834889216999492) (lf 1543675923)) (node (lf 3288719399) (lf 918828888829296684) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132676) (lf 1144037459110953056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147495) (lf 855785093665898508) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 918836583665713163) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437260579116744491030) (lf 918833286875807796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 117112149942421) (lf 1103473178505953306) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 720658410059857942) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 123154362925152) (lf 4228112407) (lf 4228112407)) (node (lf 17114325179) (lf 100063075139638) (lf 17114325179) (lf 17114325179)) (node (lf 120960977551514) (lf 1103489673596534846) (lf 120960977551514) (lf 120960977551514)) (node (lf 3342661) (lf 7674755346455666966554) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1071957877122252832) (lf 1597573)) (node (lf 10805829785) (lf 139646433427467) (lf 10805829785) (lf 10805829785)) (node (lf 17248493729) (lf 954865382429720634) (lf 17248493729) (lf 17248493729)) (node (lf 69825498701855) (lf 1103512765085892696) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 139275) (lf 3219847) (lf 972868785286086694) (lf 139275)) (node (lf 1515685) (lf 9371954879332323426328) (lf 1515685) (lf 1515685)) (node (lf 1777861) (lf 1008922872280514644) (lf 1777861) (lf 1777861)) (node (lf 1941709) (lf 7674755336560062316552) (lf 1941709) (lf 1941709))) (node (node (lf 10182981044251920580612) (lf 1144008871808172043) (lf 7674728344649111994430) (lf 10182981044251920580612)) (node (lf 62125695688749) (lf 981879283612598316) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 1103475376321282056) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 7453160227091591118868) (lf 2007277) (lf 2007277))) (node (node (lf 119307817394325) (lf 1144016568389681163) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925142) (lf 981883681524891700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1103478676735262756) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244315) (lf 891813891356016662) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 828755800930730020) (lf 2483200005)) (node (lf 11208532131) (lf 7822230218754297856024) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1008908578629353530) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 666607517949919240) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1695879) (lf 774702707851493400) (lf 7969930282029413957674) (lf 1695879)) (node (lf 11745452195) (lf 810742497637990444) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 9371927891819419615318) (lf 13893214411) (lf 13893214411)) (node (lf 62129856716849) (lf 7305577262904345001996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 1008905281637974068) (lf 7969930297422576746566) (lf 1237015)) (node (lf 3557187619) (lf 1144008871808729132) (lf 3557187619) (lf 3557187619)) (node (lf 15101206673) (lf 1103475376589717516) (lf 15101206673) (lf 15101206673)) (node (lf 17249067233) (lf 7453277320681902964756) (lf 17249067233) (lf 17249067233))) (node (node (lf 12550660251) (lf 116556286296075) (lf 12550660251) (lf 12550660251)) (node (lf 3959775259) (lf 98964100481076) (lf 3959775259) (lf 3959775259)) (node (lf 66526426882073) (lf 1103492970520854566) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162411) (lf 7674755344256643710998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3375461) (lf 7969885242734605287460) (lf 319495)) (node (lf 12148056227) (lf 837753100420202520) (lf 12148056227) (lf 12148056227)) (node (lf 14295867589) (lf 954875279242330188) (lf 14295867589) (lf 14295867589)) (node (lf 6778806307) (lf 828750301493461000) (lf 6778806307) (lf 6778806307))) (node (node (lf 9731940489) (lf 83569729011723) (lf 7969903263730184568880) (lf 9731940489)) (node (lf 95119232770189) (lf 8043618180232095678508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920055308) (lf 1008926171352268890) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007219) (lf 7969732107153134878732) (lf 2007219) (lf 2007219))) (node (node (lf 6715326495144419672198) (lf 954863185621057590) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387137825643986964) (lf 8043618184630142189620) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569923) (lf 1103469879702585366) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 8781559987581718446100) (lf 3383707) (lf 3383707))) (node (node (lf 120957017735316) (lf 119855827943514) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638576148511) (lf 954863184077553718) (lf 34638576148511) (lf 34638576148511)) (node (lf 1794139) (lf 1103496269726875696) (lf 1794139) (lf 1794139)) (node (lf 3522871) (lf 7453250302382673575962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253513) (lf 3457393) (lf 936849888703545382) (lf 1253513)) (node (lf 12282355879) (lf 954846691940007960) (lf 12282355879) (lf 12282355879)) (node (lf 14430036163) (lf 1144026463994691660) (lf 14430036163) (lf 14430036163)) (node (lf 65427854647335) (lf 7453250292487068925960) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10134659219) (lf 954857684640038923) (lf 1071964475802632260) (lf 10134659219)) (node (lf 4228243499) (lf 7896161321232462676012) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 123153356292192) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 936849886958714892) (lf 8523800663) (lf 8523800663))) (node (node (lf 10330573015638421454868) (lf 963872580610506763) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512784544503480342) (lf 7896161325630509187124) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406036) (lf 1103496268250480666) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260687) (lf 7453223278585886048278) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 9060532324) (lf 10805829783) (lf 10805829783)) (node (lf 17114325167) (lf 1144014369366786102) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1103500668712976446) (lf 14832853197) (lf 14832853197)) (node (lf 3260743) (lf 828752502127362080) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p39439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec41ce52f58d7e0ca2979d283042d4bc621984b884ef09dc05852ef85fa4782976c0f125d5201e44f8806a5d70c2406352e981060c0c95ec05b01621de444e876100e200148f1521b8e5218c23fec0b12436052a3bec0b10ef21df444e888d0ec21ff495e8472a5cf0e5420652e580ea4b8e9298216a5bf07cc04192dea5c30dd48f952df81f60dd492652dd856a00440db52db8a7a031a96cc031011d4b5e03892d5a4a21f0a916c50100b648b2969c50f257d4b460588779113a205c29852cf80b6001c03747838f0602c2966c05b257d4b2e39483eea59305b403752c780b605c40a552958c724a52962d25110354a160b89284a5871de405852c18eca22343e68328a57f02c43bc889d0ec201c28f1d1e304e94aa695480b0a57b001c03848879142221c36b52af80b64aba95dc3c107d14ae692887cca56f476c03a52b582e24ace06992b180b601d2957c03500d94ab60b880d305ee47ca955c05b2421489e02d803700dd486631c8532a3e7016c90c88510f7609cc008800523e5486602d87690f26489a13bd21904ed4aa63bf87e790e61f9a3a7c74f042d4a9e07d81f1010a0f041ba81b7251a4a9690e879ea403005c05892010e914a8e42887c6a53b07cc041929c8feb22343fa52a184820bb294fc0ff24bd200e3f68802a53b0fa40db929b8fd24a6642887a2a46f48dc05852978ef602c2901c3c10162480c0db5181816246042975295816214cc8c0d1810ef14a4e9298210a523016c065808b00de4a3e9288770a51b03ec0a442af87820aba945c54b0c1e17a2944c60f19ed4a1e04282ae8fc322843f0528580b6034c0f5821102924a0e90e87aaa50321cc3e2527f90421fb43bb527d811649ee3e388510ee947e68fc8214a4f3151c2e291d08eb71d6c41552778dea1c4a93ac8a7108322844204893912a224a939c781016149c6419885d115920964508824a48308e492091e0a4df08ac214526d8dfe1864397526b840a1032934c03700e1499e277809c9147229445191c48f0f1e1c44f8762a43f487c206526581de498e28c80c6a4c31d94038525f80ca081c1c3815ea4bb02c490087c08f7f22743df525b82e201b292cc2390cfa09e292bc0b12432478292ac88d0f6d494e3d59251911a1d92923c05f248d493e0b88210a49b0174058921b029d492e061840ca4170ac43a3c7bf0e8e482a924c7c124460c92923c03300d91dbe44f876ea48b459c42f52438cda47ae36b91eb10bd4906158923f8f6a48f644f87c0a43348643db523b845610aa91cc05f245d48de3bc889d0ed94856027809c8f67011402381e28eab200c05887550f051d4e3d987bb0e8e1d4c3b08801242948d63be80b0a42b48540385233911a1ff2918c7bb10a22002917c23904e948b62198474a45710cc2ca847aa45303ec90b522780da000c0a44327864e02c2912c08b06461dbc911c89f0f95488628a80c6a43f08042155217a42e02c290ec88d0f1d486e3c79219911a1df290bc77f231a0522193c781064e1f3e3a987cea42b001c23a478d913a1e323a5c05d0e95484e02e803501a605c4908c06d23b702c48ed8760a41f21cc3d05193a3260c8a8f7d1ef0f6548360f88148a4171f241915209913a1eca903c89f0f391fe644e87f8a40b02c4901c79d2403227c3bd51ff81b247ea8fec0c709fe47ee10891f981621d3e8ed87a68e9703ec05887790ef61df43a3874b0e9e1e9c3ce878f042606e4307814aa3ef03fc0af51f58f561d3c3b280748f231e4443987b8a3e7052403691f18f1a47be44e8760a3db227c3c351eb914a22128f4c0d923b9479e3a987baa3cb036c10851e38f7602c43a98780a3c308e413951df820e07228eec32301621f248edc89d0ef1476605a80b70819475e2bd813ca3ab22ac43fc6c30eb31d6443f51d38dea1d7c39651698dea45a23efc6ef08be18242be475d8eba1f7a8d6c60d235947462b791cf90561c543adc75b113147368dc875f8ebe228a8e5c20b085501ee03d822d036147260ac83a0a38f025427e51c58dea1cba8e1c8910fa722843e951c18de247023afc75f111e1c528e0c34506d146fe37a8714a37b462401651bb904e15ba8dcc7010e5d1f6645287d8a36f18f441288a110ad174637785510ba2182c097857ea36b05141bd488991121b5a413c895104d06160c287998eb61e628d9c823107f229441f51b1907e229444747dd845619623abc7570fba0dea8d7c823105b229441651ad844e02540f051ab8e0e16f48d4c1450b31469e36d9172a34b0c4c16251a388a6005c3f8889d0e89468634f85ff098613da8cfc72b0d82467645188a510f1466e31e8893112a21628ccc5450ad9465e1fb83d08b5f11042d751958de20ecc1b351938f6622743e451918e821c928c7c7ff231b21cc3c8518b868e0d9a8c4c243048a1bb28c3cf651e4616347aa4849913a21228c2c60509f9460e29787f92303227440b517f861e1af22d7c51b099916a62d786e30b5145f624285a8a2f710ec27091798a2a13328bbc6a322eb1b748b9c60d0e49091e12382c4a2e31c4c336916f912221864508860a2db1bac3718203040a0e7a8b5c5390a7e031a8b4c7130e5a223c8b3c8a51145459637c85bf0e29458e8b18c9f0b6e33128b1c5bb0b82322a8b0c6fb0e29457e2aa85570059457612383110501456e307854b0bcd) (ReplayFast.packedGroup 6 0x3a8c06c80b107d6189631281baa5370be411c80f90f1d1f2e17c808504720f0415a87c1113e1f8c3e5877b0f8622343db81f300be019471c80d5016248bc19483eb09fe1aa43938f5f0d7a030494d815e8f3b021417c80651cea3f6c80380d503e60f049828f3701fe058c84d9349113e1e743e092dca693016c3bd87a90fc602c41f5850f0c3a423c10b859f02fa4262982c17724460842930c08505f21d1c310926104724c140b48191030e4d1c44687c3056a0f047f253478eca3a347a3934581aa491a982c23903fe0be4032815f004e006c07a80ff0f1e3c9c7f28e5d0066035411c808505f24b5c15882c705923f5c1d9826aa5af017c96b52618e8e188473a8fdb24c2064483e526183fe01940af80ff1e6e00cc07a83c103e6035402d808524c206da94dc0f526091d1e3a3929aa68701940ff818f02bd4d0604180f5036d4a6e15490c6a4fb4ccc0af47478c421d1c93e929a8f0314142878780a67f0b1c99ec09d267718340ef529b8552429a93ed29b24f94ce615887c1113e1f2c9955337819e4cd61669330a66703d43c75331810a0f0415a87c710a21dd43c7800301154cae17c932aa4fb49f411c808500be0be40f983c1056a1f043e3889f10a21dec3d487a303760aa417c901701b208540588611221d4cae06c8322a60b0be43c7529b80ca063c0ff815f01ea08e417c878f24fb0aa47f2478f810a07cc1e0929b036d1d1e17c906f1fb607cc1e0878f200e03641e082f90e8e41f2911c0850f5a1ea4439889f0f8a1e7496e4747810a0a7481e823705921d1c15a51e1a4461f023c7c06503fe063c0af8027003603d408480ff0f1d1e8693e82b28f1f02146df81b70f4221cc3e282b5056608dc163903d053a0da413546218f1e18843f247e985920a7482b47e5855243b2310c6211fc241cc8518f9b010607cc1e0830304720dd43f482b48f77410414e90a68f0342cc24890b88c430be43f291e11fbe3e440f9837501f6017c85392990c421eec06e885121721e4c2538491029e42ec2c690b28c4303ec041805f25321eec42887810f261e8c058814f0372188485e529980be0a749829040a3c30be494c8f6d06ea08e4042805f23c21edc44687c305620b24994cfd7053a3f9297fc7ab04214a6611c808500be0be41e082b50f8622343db92ff05523e82946c1f300be0dd494647e59fb63e2407d81f320de0f0404282f9036e1e8443987c5056a08dc81e829d20f91e3e3c787e5210e43447f690af1d2e3eac994817102da4a64810532981aa017c03a92c981f607c404192bb8ec222743cd83bf036d4aa606a80748e9f4c3431c874ea53307547a7525b8f960c8a91fc08326611f963c787e520e641bc73a8fdb1f1202141e081f301f648fc0db52418e4e0faa91fc0d500b60f0404282f90f3e1e8444688730eca1f1415a8005247e496c803523f80b607549648f36a3e73ec4926814f0c4a1e4c99383ee9f63188c31092a907dd1f963c7805f06061f941ba8f6d1f3639447c8808303e60f0411c82b50f861f04446889f0eca1dec7e180d501624c342878fbf1f6a12149348fb08fcb0c0c3f28e5d1fc23db406a81f7255a47cc7e8816d1697075479347e58606017c041932b03e60c0c8518f911cfe4ab406a900f23e6429c0b687e516951e3e94c923f0f1e4904839906f1cea3f6c77182f9010a0f040f982cd05661f0444f877b0fc6426c06a805b05f202c431283eaa4830dd49948f6c8f1f4a649209299247e020c0f9878f20e641bc77182f907820b3415987e98f82227c3f192ba8f1f07cc041805f06061fa474190a31f363bcc1e0823901f6032c01882b50f861f04446889f0e9a1e3c3db877b002e053c13c80b108db10b4236858709fe4cb686b848380d2120a3f4c30300be020c3f4932b878208e415a87c3111a1edc8f047e99f2239fc06a87e5a17a03ec181805f03e6020c99583ed0fca1fa444688510f1e1e040a7862101614cae18186250c464b7a94cd08721a23fb48578e971e0e017c17b80830472035401882cd25ae0ac291fd32d247e49067ed8fe11daa3f7c02f830301020b34920523fa65a4a6404181f3265607cc0418303247e428c7cd83c1047203ec998c1bd25374a0415a523f860607cc94d80d5264648fc95691f3201e05b45a5c3d31e7a4cc45e483b307ae2d2a998c1d70bed4a6e0f980831cfe39441e092bb01f64a6c0de5261a4c21e7a91fc30300be020c7c88ecf07824784166923f05654cbe35082eca65b4cb47ed83751ed94cb604181f326524cae839906f1f123b8c17c83c101f60b340de82b325034a043d053298106017c18183751f3639447c88ecf01aa0f0411c803125ae0ad2930c88d24c14a667f290ed26424a6483e532790a21fa2991c30300be07cc95d932323c14a66181805f03e6020c8538fa1078203ec8f081bd25321eea992c71d08494c8e3db888d0fc94c8683e83751f414c7e0fb91f2a63b1864587480b8fda202a98dc89d0f354c6604080cf05ae00ec045531781ee05ac0a453158052119a989c06703fe0e240af531183fe031a987c02b08cd497692e82b484eb017c13a530d81ba1414058530b8ba6194a3bfc77f01614c2640b852ea54f017c953530781e2145c0635305846a09ca981c0e9018d4c0635f8530a5ff0dd48f052fd8ff21d8297dc19107494be619780c6a5ef)) (q (ReplayFast.packedGroup 6 0x4494e518ba4a201c28aec05b25511d3e06e874ea23b07ec8f9474b83ea1d2a870c05b23ad437e17a920a9e270bfc9984f1181024892785c05f23c509de02f8276914b0374980475380c21d4a450c1eb24251e3e17f878e855f0214157489f81ae14ba44ec5052431225604392f0911b144c90d488b86064b7a444c06124b12216285922a91030204948487783d64c5a43ac069260d21ce0f592c690df07ac956486d81024b62038c05b00e101ce02d807280df016c03741b7810606da139c05f04e5023e040808e8563021415841b9810606e20dec083037911de030847688eb018423a408b8102022a25ac087096911ce030847288f7018423d447980c211e20ddc083037509e602f8278829f01740a7414b80ba052a0a6c05d0299052602e81488967021c25944b7810e12da046c08101190246040809089b314a426c42b5810a0ad225cc087097121ae0c8931290cb22544444863912a21b2418c8951061217644a8862901f2284407474d911a1d3241bc88d106d1e264468788900b22749614745913a1d123f7c89d10091f5e3f787d690b7217442d484790ba211a419c85d106520ae42e882a902b217440a4853910221ba409c8811025214644088648ea322943a8484f914a21aa3f6c7ed10ed20f63f6885290731fb441e48218fda20823fbc7ed0fed1fce42888748fd321cc42747cb90e620e23d6c8730f591d2644f87488f8f227c3f947b1913e1ec236bc88b0dad1d4644286d6802f1d4400b474d8e9a005a3a4c749002d1d163a2801680db034c02d806c8f830f040f982ff07d11e7602f92ee8ef703ec02e920c8ef307a43ce436b8de20daa140c067050115fe377857e82bf01940af416580ca05920b3c06502cd058e032816282c301940b045858dde16122c0c6ef0b0115f6377857c8b071bbc2c143698de20da21b6c6f106d90d9e37883668ecb062c94f47478de2462a312c06722b9188639f872481630c6c93140758c4201d484390d10c4a40847f681e9215e020c3a38e970f6e3d3c058818b21d902c607f80d905ee017c6fd806502c644b43bd82c70592415c058817d21da44ac1b287ca8163036495487610eca227444687790f5602c4109850f0c6e1f1a3bdc23905ee017c15887c30f82223444f87650ef602c4986850f2252448c242926922391ede0f487b68e8f1894868902101b23fb40f490af0472020c17b805f225a1d1c3bd889f0f820ac43f490ec8f8f44ac2cf91228e8f02c4986850f2252124489146258c4a064487646258f363d3c7f687e51d2e43440ff90af00ca059431281f52259189601980d501060bdc02f862502f644ac2cf912325a644b2312c0d501f2020c95d924680eb18843a3862500ea3f847418ddd20e6428c779808303e6016c18183c10472032c15a87c10f8e227c428877b0f521e8c0589341218e0acc808879d266206ec79f82c705a2062c82283650f96438486f8611077b05f410942b380ca07fc0c8815e80eb0be415980751fb63b547ef8fd101020b3411c933880eb0be404181f3077a017c03a8e7f1ba23bac80780d500621edc9128f3d058e0b5c820806d02fa429c85d836502d21f2e02880ff00ca058c2ce85a10f434624135406da52601b203ac05f03e6020c17c8065078208e403a9333056a058c3e187c1111a227c3b2877b0f420354058878f000601b499a8ed91e2605f42878f110b3e3c2a3d0c2f9266e38ba1dec08305f241bc73a8ee30782035401882cd0f410ace1598fdf0f9641bc1de8e7e85671e6c17c808505663c9c7ed8e5d1daa00cc11c80d5059a4b5c15842b3810a1e6c0ff82f900ca07cc1e082b304720ad43e1888d23ea057c0b48191268d47d617c823926650ace0428ee31e6e0b3407c82b3250206da3cdc1ff00ca061c8fb46258e8e18843128fe11d0641cc851808303e60f0402d830304720ad43e087c7113e21443bd87a90f46431c3cd901101a602c43ce8f3f03161e7479f80ff01a6020c032816321c2143c0dd90d70c22167c109817d21bd1e7604180f9036d1e6e03281ff032249f2312c7470c4218947ef906f1cfe020c0f9805f0f3a403c3db8f3d0f36062c85351d78c764b926bec66500591e6e07f804b05f201940b18d7d02fa429c85d879b006a00dc82090b106ca475a6bec0d5042203548fa479d8f3a1f2e0c890a68f3b41bc1dec1ff00ca057c07f8f3d006603d40b2805f03e6020c17c879b217605ec1de479b81aa167c85992d321790ef606a81f30106491c3b0889d0f360ef40db46258e8e188493086250f3a01d472e8fd10f963c9c0c58fe480eb08e402f8169010a0be41e0929b056a1f0c44687651afa062c80b8e8d01a601d26bec05f02d24aa471c479d85f239d47ed900701aa07cc1e093051e6e062c83e462580ca1e7402f82390c4a39747e887cb1e4e03fc0af81631fca3fec05a80ff009607b406a808505f2076c917889f0f820ac416382c9013a3f5c1b2813d1afa02c43bc889d0f4e08440be85cf1ff135f62a88d7d0a0a143c7fb8ff109de167c2be522f8ef61ea405882110a1e05f47f8859f1ff11f2e0f687b781aa05dc94992468c4b08e402f808505f201940f983c1056a1f0c3e087c7111a227c42887b70ef61f8c3d1929b0f9603fc0af92dd01aa02c491780c3018207cc17c83eb0e4e1ac435e862522a54b760f982f91cc2) (q (ReplayFast.packedGroup 6 0x364105816904724cfc96a53618f6e3d629a2c16926a608e417a82a924d239747e8819d03223c9c7b68033268a03dc90550d1a6a60aa403a935921a24d6e72e93571e4e1d947b6817103d64d6a9abc23905ea05dc9a287610f7e4d5a868d35926a601d472880d904724d843b292c91eff05c4868829f1efd434617a82c9006a4342964c29f26620364964536183d2036402f82f5010a4d7c0bb817d02e23d6c78f8387040e059499a85870b3e20143c18f510ec2200c038800708e54d7e14f930ca6bb14147e152c9a5923dfa9adc0d925620364949535980ea49a49aac4111fa14a0e31b858b04264a0c0a55353a45e3f6a9a6c595029d417628290bc9d3f07a411c805f09523a7a799c31b0d793a7e022806304163a6c16382c920ba3a7c799505d83b6027482e84f723f31c6c215505d88b2117c750813d1d4b009c1354ea1824e097c0164e9fa0c6140c24b905c9d37036417a8085056248f494b910b0a06125c8804e6f8ad6047a293c4a9008a49a406c81e9041648bc11c805f05ea0214293927325464d52293d269266a149c0bc910b221a140c24a91008a4f49a4022922f0472082c0f4933f01b20bd415892490f8a1eb4885852704253946934922f1ca2037c0728e9f01b207a402f82f5010a4d6c40287a7042a18e47514e5180ea48bc9348ea50eca0aa47288d2b009603640f4823900be0bd404291f902e63a847378e9f1d3649cc95182b1058e02740ed934c9d3739bc74f8ea30a1e123474d4e6f8472017c17a808526b649cc95182b105920a7c73751f980ea48bc9348ea5055234ac02580d903d208e402f82f51e664d6c74f81db26a60ac4163934d01393cce06c82f5010a47ea752d1f902d23a9406f80e51e663a7a9aad33f05614cf63f986b4a66b3d642828f5ca3f303640f4805f05ea021475280b501be039471c8e9f1e6605ac0bc8e511d420e1c0b2859f1d363a8c287863923f13cce06c81e900be0bd404282110f4e4d6c4024ea5841608e417a93551d4a0ac416382c91e6639bc026933c9e67082c022933c9d4b03640f4805f05ea021491e92a3252e4d747998e3902d639440328207266a3a8c2898ea49e670a74253935920ca05e4799535d85ea017c06c808503d248f494b82a91d3e4d6e2828ea2a6b3036493e535584720bd49aa935785960ac29aac0d926a707a43e287ad04214d4621c8482a5530b3401892a8a69f08e496ac2f525a94bbe11c82f505621f0c928915ca5af479c96b5269a45e4bbc06a82cb24d14d362799346a697161c2415281836e4a0415a42e785ce4d1a9a4c3bb036d4d1e2098724a57f141495f5341806a01c299cc2c725a94cde8f3876925614cc606a931785ea0b24956530d84720bd498682c91e6603e49a2803324171d843b187bf23da482c15a530d81aa08e417a92ad05623ccc3e1925126894bbe98b8075261a01d499892eea66b0c6c06384ff24e607d4751533180ea48bc1509330a667009c0b05331882249a4164904ca65310bc23a53179cc20aa480b530da5de4c3403a531389e60272986c0dd082212a488553078d420baa982c207260303fc0af52f18072022a0d0c1a1202d437e16390dea4930bd492482b0a5df104474652e58d3e1c9296bc50f24e549a611c808521bd20ce41986d6a45f48bc803807524d239d496b907ca5bf085c2938328a5bb07a494d52d7a53e3cdc3b292d71f114b663b092b0a5af05c406c92c9a5924ac2933c0e524cd4b5615892c78f864b0e92892b0a57705c403652ad846e00d4954c2b125aa01ba94fc1e902ee4a6e019806ca53300ec11b9291811649ec158527d810a0b2411b90dea4d30aa483e5261a3e201ba92cc43f087a1bb2923c04d05ce13d404e523183ea2012917d07d082201d2915c73f0e121cd28ebc0d505ea00d4164823721a30ac48c587c287471064392407580ea475c1d18fe12146434411c82ff07820dbc3f2521b90b618f23ddc2f707db033c01d82d71e210e8e03a91d707460fb4775836f0f76486c73f5225a41a058290dc031019e0bdc16c8f108f771eec06782f7046a0b5c8c98272a3e7022c8c587708747475c11c82f707da01d41b783a31daa0b3415887c324aa1e721d1c23905ee0e8c15a82b107820b3478343eda3ae01d41b783ed23e5484e0b8877a87db01d41f683ad214d482e1eb811c8f03479c3b4807087db475c17b878100be01d41b780850472482c1f68e971fda408406a886f03d21edc3ce8fab1e9e1ed48f3923d0ed249cc15882c920ae484c90cc1692561484e0258dfb22ba05f4895912d0a1e448c87680ff00ca0e341c18365027a15d43769189088a00b23dcd23d0fc50fb611c808505ee017c1b7879d0f6a1ee48f3923d0f5a1f9c15a83c11cba3f4406a81ed07da49cc10a861d1ff54836386839ca4170dbc9058e9701aa1e748f3876903aa47dc7a7520b86de08e417b879d0f6a479c91e8769056a0f0472e81d501aa3c9c8fbc03300e147d607c878e8f03475c03a836f0f0247ce8688fe12646428a3f2c2b507471f0c92a827287370e6c37283a28f03475c03a836f0fca3f7c857878101ba12a485c51e3a46211d23c0d0a703e6020c17b805f2532479c939878121791f968eb82f700ea0dbc11c879d0f6a48f415a82b105921f941e09328a3af3f6c84381f320de0bfc1e0807506de0fa43f1923d056a) (ReplayFast.packedGroup 6 0x397417e808500be1d2c7b98f1323f51d2e151874a9c5f0bf4042805f23f91d2e17e8085202e443c3a585050a1e38ba789cfc30a1e14147da8491221539760f481f11ee50b4e03a82d31c7338e472e4e9788363f9271cc2a31fc90b4e74f823900ea38e47518e9705a63c4a751c2fd1efe0a64151904c9cc30f0415a8f3f0f8938e674f82fd0472021402f8e391dc641cc74b8e610782488c15a82130f8a48f49079297037618447515073854e01d282ec4ab035938e674f82fd047201d482e8e9707821e3c15a80f90f8a38e479fc7e71e7d417674f82fd0472417478383c10f1e4a9c15a80f51d9e1f0c9a1925508d5417603a82a31d3e0754822d0ed047240f63c780f91e8d40461518efc9fc301949884ee383e607a48104e9fa0de0b9c73a8e9f1dc6032c018806f0ec61dbc7cdc2d301153d7e065803100dd0c0618092349e7f106c3e0836f0f364c8274fc07501c60b9c73a8fdb20de36fc74d900701a63a7c84390b1006a00dc019903d211a3cdc92381db1e3f105c3924ef38c121c9274fce9f0ec201bc00180050f1d3a7e1e082ff26361efc3db801105693a6e83e841b00e91ede1e081f3036d1d3e3e1925100e50b9e173907c8a930fd406345278b9e15443ef4525885e11ca173c2a300eb0b9c03a90c688db03fc0b340b1840e0194058446b86de1e7203ac2e700ea429a048c39907221bb203ac2e71fca152411c82f700ea0b3415892a30eea033c042805f05ce49a40f4905d24e63d7c048803d1d1a43dc24e910b0a4a492203ac2e71fca0b9c77e926903d20364042854905ee017c173807508d63a34236816902ee05f40b8910d1e8e3e8410380ff02be05841b7859f221e13be3ce92d7220111b60f4846d01b2149c02580d905ee017c3a7910b0f6e027427790f71ca300dc03647b78472021486f474f810a1d3c887452781ca442c95880d9010a0bdc02f92c888db1edc7a3446ba4d207a406c854905ee0b9c03a80df08d605a4293846d1ca13a0e8a88513229d3946031808500be3e8410380ff02be0dbc3ce91e724e613fc063831b2222141c2888e2fa2161244880446d82e612ac886446b88d638bc00180df24d215241738e9f034611b40f4910d059608e417b82b10f8648740a5858b221d11ae934854905ce38bc23682e70a9249a4165846a9c5f037c173852688db037c74f81891f4111ae02f80d9010a07a417b8239056248f494b87c3243a03ec0a5874d08d644042488e9a85cf01d41738e2f20e63f848518ef30106104480881e9019a41147418f1f0062394479f876508da3e6a728cf1f1ca14116779907305fa40440668f7f053a41127bfc2d125313d7e01880cb2521394607c8031019608e417e920b00dd38be17380750a920bdc7af80d91c5e3f7c76a8239059a0ac43e192511ca23c9c3b28f6d05523974018817100dd394606c80391efd38be7178e511dd643440bb81711e7a1d947c850d1806242c60f4806c9ca30bdc11c8e5100624172728c7b71d821d947288ece9c5f38bc1548e7ea0c7135c0464e2f9c5e000c11c81e905ee0efc9404e2f84720bdc82e82a91c5d417606c8f7f859a4a427afc07526aa01d49348411201d22863b080708a933f6c917906e85cf01d415482e720e63f848518e830822404478f88a121ba039478f80d303d2020c17e823900be0f747af806f0ec21d8c98d92090f7e20148f6879d24720ad427f83410e0a3dfc7cd837b00ca081c3b287db018e3cfc420831b01f2047c87187450372152428985e69eff020c236c0fb08d93d7e07282fd047200bc01b90d509de4ce404e446d85fa08e402f806f0ec21e3490488050e8a052c23692389e3f05dc0b88f3f0eca3e6a450c0d303d222847cd876525ba3cfa6e8c63b0425228607d8083114200dc86a92d905fa017c3c68805029613fc281858726a2435a450c2fd0472017c03787610f1a20143a2814b09fe140c2168587265913c63c88278802f463400b42e7855201d4278906f1fbe39fc02f82f70106035478f8f3d0eca3e440f880fb03aa403c0b88f5f2172228482083650096076c3b28f9101aa0bdc02f8dd125621d843c6880502963dfc11982e704d53dfe2c384ff2412017c13a84712166120c242842d216200dc3a248a182e2017c11a92af006a22843b087630e9213fc3c69209085a052c13a858708de120c8594f5f8eca3e447ef81f1010641740b892b69e3f3f7c208929f201d13c69a982a900ea4d64278935a9ca305c478f44f19efe4d649a980751ca213c43b28f1f02fa05c42528fc09e3f0b2c99f44f183d20364072823905ea0214278816902ee05f40b88f5b1e3e01941c3820702ca167c7ae8f510a1e3c2c33e80b11ebd13c6986804d0416039497782c7013a13c40ef4f7fa1a203849a982a900ea4b549ad90d101c24b54064935300be0bd404280751ca207a47bf816920c64ac4964c7610ece1da440287ad0f9e4b7a831d331053e418a7bfc0c904724d3c3b28f7f25914b069608070a5934b249a7c1e9019202d402f82f5010a4d849af817702fa05c47ad8f1f070e05942cf85871ea2140c3be5345a5824ac296ad2691fa14346868816926a60aa403a934501b24b5472e8ff726ae3c9c3b281a51eda3fe40f590e0a5ab43449a2816926a601d472892d50096013498652d582d24b54964c76525914cfe06c934ea5ab)))) (q (q (ReplayFast.packedGroup 6 0x19fe2ac85f28caf1a8c27d46518cae1c7432845e18316057a277c1ed00d911ae1d88166878707dc1ba8148877f035417e823925510b9e2ac85fb0be50b3e17e823925210686068803d09ae023a03ac07503420b9c83782cf1cfe3b3c807817702fa05c48538f3d21763e4485e8765215e0c0c0698fdf03d2020c02f83bf1dd600c41e190b9091a4b4c85943c3a57e42f21dfd0bd0eca42bc18180d31fbe07a4041805f078642e424690b30a1e20143b08071006a0efa1e1c04b01c642f406985050c721e0c40288210ec201c42978035099e4104171809c877f0a5c82042e780ea0b9c1df80c91d1a034c06b80cb078640c476c90171b2608e4235804b2146076c82b446b9fa23cac8fa840f20410f0e20d8fe508363e240ea8efc877f0b9c17e823900be02140d0816900ea3a3473083bf1fa205dc0be81711fca3c9c7fc8f6d01fe1d947f68ffb03da11ac7fb83c3091a3fc4287927323ce4a8c3f982b50f3a0dbc1f081630b4213bc7fe867d0d6d13be6be841d0e710f0e07f8ffb05fa017c04281610b3e3fc4287927323ce0f0a235cfe502ee3c9c0b88f6d0eca3fb40f6816901fe3fec17e823900be0214282863924e61dfc8f392a30fd20ad43ce836f07c2058c2c3862e878703fc235815e877f398474682e705fa017c04281a102d201d474b83bf078603fc3b2820702be058488790170cfe0dbc2cf81ef09dd0f0e1e18171054a3e821e1c2a5202d0efe03a81a105ce3a3473083bf054a43b21dfc169077e3a5c2f0820901fe0f0c0be8ee305fa08e402f83c10f1e4c8c15a836f0f8a058c3f388890b3e39d479b85130a1e44f279bd13b0a22454a73ad2411afb030c8bf488984720bf415a87c324a219fc14b934120c90f0e17e823920420f0415a901707861f0a2f0cee305fa017c0428169111203fc0af816106de17840be9257264644ac896859f0a1e448a444cee30472017c7a3878f111205f40b887e59f823f0c28787e491130f0417e823900be02147b98e7520651f962468fb48fb7199c6be45e185fa08e43f290208787494414b934120050efe1e18e9705fa08e402f80850bc21d948879017221607bc282927325460efa33fd01702fa44322f0d0b102e2103c7d043c39d2e0bf411c805f010a05a4771867f027e03fc4449129204244b40be85050c7244ac939877f23ce4a8c3f482b507861e7491c836f0e0a0dec0b187db0b0e167c31591230bc219e444348898472017c0b4878f26463d3c1b7817d02c622242cf8dfb9bf6141428791369bf74534281913a9113452c282914e8cff3a5c1048ee305fa08e402f808502d20c7479b80ff02be05841b785870e1a4c8c89490211bf644b40be85050c7243b48959273100a1dfc1c1859d0b3e479c95188170fd21bb48918279056a18ac32d88890cfe0f0c2f088650a6621f436147e587821f9279bcee305fa08e402f80851e8e0f043c78f3701f605c41ba923f223a40ca7a3d02102e23eaa74bcf471eba103c17e82391d2e0f0415a87c324a247dc11c805f1e5605f47ad848d1ea13d7602f82391e8e103c7718e970f1e4cd40bb8f4fa06214148194f479e8e05dc80b4e979e9e05dc8104e6180ea3a5c03a82e71f12105417e8239083639848764f519e9e3d747a881f30a1e1e3a7c4c4150836411279bd35d1f7d3a6e30587249ceb03ec1ba911d247d0b9e0d08fdb05ce39d402d8e9b200e034c0bb817d02e241f479b90991f121d94843909b21aa14142879097091a423a222c383071a110e22284430dd9435680381e90f1e00447835073810a0bfc3c78783002a40f640184729e0f021417f92028f1f021417f83c124b91d3e91e82b4834301d40d0874f0f1e39fc069900f1d9f106c8534e9fa3c609d23c7c075059e1d3e0d080751d1a034c3a78e971fa11d3e0d08e8d0196034c0508e9f00ea1d3c76c878f1e0e08e41e082b50f86487492a928d20e63b3a3c7c78f1e0f1054783478f8472106c81e474f83423a34069807521aa1d3c0d08e8d01a63a7c11c80a103aa40841e082b50f8649443c7800300e51d3e0d08e8d00ea1d3c06990d5882a42c620790168e9f068474680d31d3e08e405090b120423cac1e080330e9d42c60d08e8d01423a7c03a841b1e8e00cc85890eca1a3108439250b184720f043a7c74f0569428e1729312a11b219442185e69d1b01d415382a51d1941ce3ce836f0f35415e20e8724a023183c10941a18342429c15280749faf08d49578f7fa3de09ca5a5c34506cd0b3e15190a683433a7c03a81a1059e2d2c2078fe49dab14144024b4b84720bf496383bf877e0ad21efc065040e031a167c1a1059e01d474f83df1daa0bf411c92c705620b447eb82971fc90f7e7f68f7f03da3f441ef876100de00cc5a543df85fa08e490487bf0f3a0f7c15a4f7f9d2e3f447f29293255e0a5c7eb4f3f8e123c4e39f87389d4700c426b8e5d80de38be947808c85a71dac4108532859f01d474f81a11c5e43b471782cf05a538e634f869a859f0bf416792ac9c5f0bf411c83c1258e0ad2169c29720ad068674f807505a6068471c474b8d721cd20d0c1a101d21d2a0d0c1a10e97103c74641a19d4610543a58415202206840f481f5206506860318207061a031c27f804505fa08e4042805f246a49cc92a92a31c5e1e74158836f058e027430681df01fe06840af474b8546) (q (ReplayFast.packedGroup 6 0xb4c03751238e921d8a88ec03300dd1ff602e87fca2230154016510f8e7e1cd2876c2f50646478494350e385ea08dc16482b0a1bf167c86ec203020e059a86bc3cb23490b9617290d581c6027285ec42703ae1c9285dc3f1069a0f3a85cc3e1239942ce306809b03c942c62ed8652a15f0c3420650a796d60f6c57550a38cba19b2810c5450b6a15ba7f6c683109e217a50bc545142d3efe32e92429dd7216c4564a178b6a49b42b7882711512856198842a9423098c1b349f5825a27d2500c13513eb0ed41b449e38c0615f24e8c5590be908961128a149373154c3ef49a78aa615f24a4c0e50a8117ae115865285cf039404e4225940217ac11289b905ce16cc46f89e31dd6285c04180870c12180c4d389f50b76405c4e888450aa2204c4a44a018bd608944dc82e70b66021c04085850afe113422f8fed134e211440984dc931f184c31f48df8bfa154c2bf422585ce16cc2e085c513ea089446f42e79dd6285c1738891237d252604380810b02113426e49118c12117c2c142e790823bac50b8083010e0b9c7df89f50c024082173ca111082203c2f5808705ce27d448889b91fda160c22684d908be269a488ca011082203c2f58eeb142e1bd404180870b823cf47c8871113c625244d3889912221a7c42d909b089a263a84dc82510c219ac368856c85cf280440785eb010e020417389a7213626e422884dca13721047f685d70afd0b9e500884110c217ac7758a170106021c17389b91fda160c2bf844d0b9a19ac4e886d120663f944f150338c4617ba173c8410106021c79e89e309860b9c226903285cf021c42080831e7a278c17389d10b6e1514412856c9edf154c2c1498f81363dba4a4c3db07b225244c78347038e0da40ef841107a1426638685b0a11f1c341cf42258bd6089484750978e86193a847c3b9210f01fc0d9506f8aa215fa819c53b234120563868159073d17ae40a903313c617ac4fa81130106021c303874304561c9437789b914023cf42a39007108616cc41386590ae214ec22889a6a067205481985eb13ea41bc4c785fb117541be2fd83d712921d0c3788724a0830af41ea4815a082205404380810d3e1a844d38a01122213741ed8451129204ec4dc50419dd6285c37a88990e2540ce0898eeb142e1bd42a185530ab226e44e885b723a13fe611584268bd7044c2f58ff913721704819900713c6021c04090411122203c26d89a720cb17fc7f250458c0222ea820ceeb142e3fe44dc85c1237d40ce80389e31dd6285c2a185590ade274441286191ff53fe62f58eeb142e3fe42a985511fda278c4e888410c2616ec7fdc8570c793fe62f58eeb142e1bd4305813b025e252446f85c70e2a226442d83d70c7a263c30989e31177071c2fa45eb9ff626e42f585bb0b8e27442e888de8bd73fec4dc8eeb142e1bd445d8083010e1c44448888f1082459c7f690330bd61cbc4f183dd0bfa04a409d813912920f5c4c781c70bf23fe41e850339ff626e44208fed1dd6285c30989e30bfa17d409d81c712920f5c4c750318c1615f2810c9e3202f184c2f54fed8106021c2a185531fd9403e7a788589ff7044c2e090071ff6278a803c083010e3cf4801c5471ffb46ec4214ffb8b82148c0898eeb142e1bd43888891104a15cc22691a1134e14a45084ff986a6132c0164ff78f8e20627f8c8910e293bae3a08eea9f8704e42c14f898a4618f27b7c1e509fa082c29186449ea3154c2f94eeb9ea23e24775884311263f0c7b74f519ea2181c4fa4fef8db21c927f6c5ed13c508a6114821d018d3f7e09d836a9fb704bc2bf4fc38de61c4c50a4eeb9ea227d47df8fc313c63f6c2fb85f30dc61ce439a820506363d444fa88bb010e020404286b9018e3e243448eeb01ca3c9c32a4fdb9fbe269c7ed89b91fda1cd43438f889fdb021c04086f30e12274450a85b70e2a224440784dd08a228027efcfdf1fcb130c2f94fdf8dba4b927edcf5113ea154c2f98fdb0de628543898891101e3f7c26189a69fbf021c04084db0a46175c3274fdb8aa617cc37787351fa31a1c3924fc39ea227d47df8083010e3cf42f689b90a86152c4e887090b9a169c3278fc1890a15f27dfc083010e17ec30189e31e7a26e27dac2bd0d2d3ebe35287349f4306940ef4f519f423d447c4cf890e4a1bc436f894907ae0f6c4c789111f570af41e74f898e4a1bc44a483d71f113e8604180870c16180430689b913c6269c79e884510263e445084f519ea23dba7c8c08701023db27c4c3f7131d3dbe350891107b20f6c4c78949068e0fdc39b8689079d3dae1fb87389ea33d4438489d1142a16ec379808701023dac4c787151122203c1ec8f6f14213dce19884249ed71c244e88a150de61b9404191971ed6071c4f14f6f92221a8c4d38f6d8a52136a7b5c5bb1eb93d4638489d1142a16ec37986d901063d444f18f5da5163d6e7a788429ea318043924f4f91261c527a3c7430e490f161a083e107893cf62a385ec9e6f0c4c1e5926a8e7b1c2439e4f2b80be200491991e7246a003413a4f2781c2031a771c5ff0bf10fbe1e083ee9db33b8c0f88ed89dc73b8c7b581f91fdd3b8e0fb81f303f63dba76cc1f503e63eba767c76f0ff53a5e23a8e8da5fa01c2442c05d0b2a22148c7814e9cff00dc73ac0d500e1398630381e49afb00dc23a8889a5fa01ba3e2c1072685) (ReplayFast.packedGroup 6 0x21c04089e3108a204c26d85230fb9278e49d943f1282510c49985d70e461c6c04180870bda150c2a589e3284e24dc327865322fb12148be9449a6c61e6aa23d43f128224eca2189330bae1c8c38d94458a76193aa21d4410106021c79e88451026020426e8451128950fe49d8083010e510c422943f1e7a24caa1fc93b0106021ca218845202e256c8ad89370e1217b42a18723287e15f424485a6a887253c4098f9128831a7c496543f810e16cc2e78955126e1be47ad915aa87b173c2be543b8bae154c4f1543987ee1cda3d1c3fd0f4550de2ea85a8a3fb47f434b54358d92488c38b543382ee00cc2775431868e0f42a17c42f08ed50b60b2846d036550ae164932a8ea73a5c3a9537984724de2a14c5b70a8a166aa13c6030afd509638186f90dfe343a440c0311101508e11a830304e550862a985f4a83f0f5c624475f8dea1d7aa0ec43109a212caa0dc3d508195066083925ea7171a7c33284c10d2944de0199136a6fb007c21d937d068a4e2a2f0c0ff07061782a0bc23f0501505615e82ea9fdb197485186a71fd9504e1118741084d3fde26b803d01a2140c2178ff70a4a1fec91987c71036114c2e1852e9fef135c01e80d10b7216f42298ff70a5d50462dc85bd0b7e32829bac6f70cba4dd4389540fa81e26cc2dd89aca81f17042db89c8a81b02fc059806900c6009400c846728171504256538d8cfa4e32a04c60d03c9501e3028620a80b151c2b6475f8ebe1caa324c7b504e5191e32486470e49500e0fc8595029550060fb93d0a7ff1dbc04553fd819a02329fdd1f713a94fe6305906ea7ef135404653f58c1215442c153f38c1a160a9f8c37510dd4fbe971806ea7db0b5c04753eb846a09ca9f4c6a70d014f9e03480650dce1b842d853e58dd61b942d853e38df21c529f0c2391e1548e617e9238a7bf228c93b53dd83d6085a9edc02100321bc4377813ca7b30f5c4cb539f8e164e7a9ebc3d707ee25f29eac1a5033e407211dc23d04761d429e9c7110ea2223a9e8c30325c14f3e0468efaa79b1bd439553cb89861a529e4c6a3013613f29c9c23527254f1e21984b2a78b1c249db53c39232254c12b8a06a7832264105885b0c7d4efe891806e9d2f00540028e96a77b197433553af80ca018c9d753bb8ec21fe423953b99d9e02326bec42f1af90c9695c8324a76f01a403285510b594ed63e38452a76701a403280631d4e39542c68e9ca7633a440b98e48a75f4ebc9d88e3700ca018c0b58e48a76301949d780631cbd4ebe9d7817102ee3c729d7cf2902da3dc29d6c2790f22053a732c171203938fe03280631caa39940b58e3ea75701a4883521b8e5e486c45653a98032008c351826aa74f18040e381dea7334e648d553a587ee10a29d1c8c327430f5c464539f80ce0194203834d07494e760b89014a737019c032834507414e664168854a72f019c03283fd073546be2a29395235e46aa9cac11920414b3e3b387ff259e11ca9c9c2f71e151d4e3a98274a723080c2cf819702c14e3e11a938d860a09d29c5d03102794e2623a80af04e9462e297918b10354b9e18b92e6a70f13ac8a9c43b09991e8e38587368ee70bec0679234836f0f041668773036e000c00891528ee71e8c90792a30ee60abc002808aa70b45cc04e41bd8bc606f2965c1fb060e4b2a8a9c2f522a54e0e0f880fb029d4e0602e81f924e54dfe20883cea6fb156c224c4490dd94dee0c38160a6f30bf413c530b9e7e48ac18d873f261608047e0c5d30c9e47dc8b54e6183c2398408081c88b9b1cfc2e6864f0aa23f042d35377875a109a9bac89110c219aa9b9c6f70e214dc62a8936f8e1a1bb29b6c6d306bd470e303865490a30eac8e047d58e160ff496e46cf8d9e214433686cb0da61c4c8e1835e8d9f1f5444b835f0d9e1c4a9b5c201229d19c636885690ce14da6391936783c2077c025809ca6cb130c27d53638e1a169a27cc71d0e3612fc27c53618c26179a9afc6a301360bb298ac01b26294d7642e887ca6b71f4c1af4f979f2e41c41ba90c2a6b320b42cc5357828a3e9a9aac22f08554d4e352873aa69f1b5c9a1c82b0ad94cfe30684f8a6731a9439653358baa16aa998c5d70af94cb61f09168a643170c989c5470add46d638391b4a62315142dc856ea61b154c2fc52ef8e46078296fc13f06f54b763a087388ebb0dec3ae8712a5ab1bec96a47578eae22a296bc75d06f54b561bd889b8e2a1d763ae889aa5a7184c2f452c98446109a3aac75508e54b1e8f88148a57f1c6495bc24b049a1bb2956c0f10a814aa602f82350e894a9e043850b10094a6618181fb2469389606780d91c4904c61da813106d94a460259280a50f18d4317528181c60b7404e526b8dfa1cb2934c0ed24bb080406342db86120b6c92bc2410589228e451888ea493151c2f452438ce649068b78712a3ef01948fb48bb8ab222ea91fc4d309a23af2917c6c324471d6444b4889911211ca905cec502ea3aaa901d2750bd147f634e869f099947de03485a886ff03bc0708ec286ef0ddc367837ea3eb0b2494351ef8062134c04651e18cfa11e28e6c5e30965454e1669152a377014409e5153811649ec943515183e203ec0db4e6f808239ba8a7c313018d453634f8696a26f0354037512d8ece01ba895c56b0b911e1e2b5878700dd44a607b80fb1d591e1e3c3811e85a7))) (q (ReplayFast.packedGroup 6 0x4f2a9dc6f91eb954e63a0873aaa6f042c0b15399a73218f2a9ad4c122b554ce2ad847f089554c62ad86ecaa5f47b43fd552da36e5012a95c843104e5012a94c61928e1220e42d8882aa4f013c0f155258a96183c8d54fa1834e3e82a91d4eb24464dcaa90c89710a61a0aa72c1b529c9547e11383370851547608c9320aa1b0ebc40a45edaa1a17b2a8dc3b9282520a64098828a337466c38a55198e46545e0ef81e301c20272969c54725a5545665185c71501544e19d86fb06f15446a8283cea63f3e948408e9121963d2c878830306ea05b406a931e97ff1bd437d86f717fd3fee945860f1ff5543e2a591aaaa1b06d4a814b498df61be45a4550b971e2e9c3078b9a971f18643098b8eaa13290452285bf172129062e385bb1481541e04e81e4a26354141e8512f946a16f458b5027952616f465e5023a04644c431d9026a04718dc31a9022a04b40948978639226554161a983550059540e9888f6aaa030fdc21354ff889600b2a7ec7091ed553ee3718f6b8e823daaa1ec5510c1650f2a7cc3db165953de3078ffb22b548a602e9228a9eb1544a1e54f38c1604bc2ec8584a99f04bca6754f187e20d341d289e3075e0582a77c623279953b69179276a9d71a9c36054e98c3216ec3af54e7836a17b2a72c20b03bd538e4218831235553064188842a8a7514c3a094c0996f184c65b54e18c46184c66354df8c12026423284fca9bb188c66054db8dd20f3aa6cd16f0e21535e2ec857ea8e717f42a9805500a2160a8e2d473238953562a58afea687466c8df4867a686219aa69c5451979471e30691c6a9a30f6c51754cf84460792a66c1190add532e1ed8b22a9930f6c59954c786764f4aa62c45121352c761ed8b1ca987165476354c187ee19c2a53d4a710cd52fe30c872aa97b213c44754bb8cba1bdc8b854b986761c143a854b78b822eaaa5ac6f70e2523e630088f88893111c22454b38b6e170466054b187b62c12a57c601038e1c9436e85f4a95b147406354ab869a0fc41e854a98a8615baa53c82b0ae5101e203870b0e71529667a85b51999528e2289198a9431bac1e846718ce21ce2a24d4490b51527e38486eca01f403c31f51b1a36217b265bc619196d3f0e30484651f853d3e37a8f4ea93b0eb41cd42dd85be0b74155549b84563982a4cc743045614ec8e14ffb90823feaa4bc029003e04f2a4ac0270391524e19d835ea923156c016548f8f3616c293cc11924f152360ac9436a91708640635489893e193aa43c6d90e6952163a08734a90720ac4334f5b8dea17047ad946ca90351c4a2ed45d115151fe37386e10b4d51f635391d2a8f71b542b751b3a2b646cc810547991221c4aa3bd46d0a8e17047fe54538e82514aa3ac8910e2d514e1fb9452a8e70f740da83d0a007400ca3654718dfa1a9c3954c858c2618646424ce98c2633a2a37c84126c151b62a39360a8d715743764cc38c46330a84cc55d02b64262a34d09b1121519e30993dea5a303749684f1185f23c42a16d42d0361228e4518714a8cb186431f546386620bc2a30c46109f9517e29e80f2a8bb224c93b545b86ba45c2a2cc6a724d5515e0fe80c6a8ab0ebc1cd53fb8b6617042da93fa835b06b425081a8a8a71a4439d545187ae30ba53ac5bb14e90cce19982f0a89f1bd437d8b56a89b17042da8b98a89717042e18a4ca317035c8c54e618c0e39820dbc2f9036d42e638090b89d43099c750528383de4a0a783c1f31e0d1e3e0f9878ea1c3035c8704f11819e3c429f4c6fd27d14b3e06b92ce8ee702043b952f581ba4bd294cc05f25310ef606983bca50f1414943488583f222121f7c2ff07dd229628388a4a8531be4a1454158d4250529f6c03b27d906f60fa81bca6cb17fc9b253718dde4dc28f0c51123c1418e0689062a4d30c3493454478e7e194a819c54b20653a8e0688ea2855f0bfc157489d81b62272446c1fb11194cc630193309213180448454278bfa509aa0ec50128394ff601c93fca79318349e4537b83fe4dea2e6c7090b994b9e10392e6a723041c9c84e2581aa389248ac319050122ee30088ba90ef017443b486d819621b23d1c7410f4521460968850848f0c4412344dd89b613743508914a88701341355441844e10a2504c67d0ea5273636885ec9213071c2fb48f9838e17d437583d4907f0c54063480d8a5218f226ec4db11f21c6c26e89091f2220444068893107e2734350944314120fdc39c83db2881510e39181c70bea17dc375868b07a928261ed8083010e247c80b8904939b1a8446dc3d707b623d2338c6e5079d137626d87230e3617ac2eb944309ba19c23adc7dd0eb64592338c5b30bb6174c50488db139a1be48e787dc89bb16cc47c80870102114426e881110ba209c2b9856d06ba19c2a21c6a107b623fa484c6a107b62422a20c6f30e26246aa1fc22b2385509e0e39420a6231b948cb491587b6245247cc3db0d421a7c47c49e3869a0e723eec1192621136ea2087dd0e46021c04084db1022224c4f18941284e16cc4aa85bb0b8e170449b88c5126604bc83754278e2e25524f1c08701021f7426d88111126278c391871b0bd51f764a287dd129e021c040869f125a14a44a09427102613742268451287624caa13c8970a461c8c38d864f13c716cc2e9895527c624da3eed43f128224eca2189330bae1c6c3919447125a) (q (ReplayFast.packedGroup 6 0x3b443cb83ed26b559864fc80652cc223542df8fa4acc327e42c380652cc2503c7d2566180ca018c09781ae9137019c032889b1f09597e228918a91370ee4032806713f21be446a85bf1f0a226c1d9893e913727e444d83ad12c9448e891807091370cec44d837c920f241c4c2965d9f6a0af4a6d4fb58d423ed2b2dc587281e26f42da89f89fdb1bf47f652cf8a064b3a97ac2fb25e90fbe0f983eeacaf05acb2b55018e825402aebc09b2bad56ce30095b2a87f1d0ca1f53ed819e4fb29b2c69f26c94bc606692f0acb317ec4e855d18c0257424d3c5fd134d4dee07f937a8b9b180c2e6537d888e4df290bc05d242d478e33e91e32719595e0f59614acab001413a488982e24b3c8c688730026000c4445653866a0cb406356518e7e17ec32a564f8bae194ab26c6a50d81592e1a58368897b12f42f9564988020ffc06356479e963a440b68fa4ac8b184c8dc433381260ccab21c15b074159062ca9104a78f142c2f193c6ac7f57b4a35563d82a20e82088c6e30dca04420a9d505005a048c0e1855d02a558ee06f809c836f033c0db563983ba43740d456378dd21b841cf5635a40e1d8ab19c5470ae158ae82d962b20d558c62a98557039158be1ba8fa8ac5b07f40e455cf83ca078408091baaa63014c09e4c91a9c2324466f552b805a070c89854958ab6112a0a9c153022150960e480bb005944be3869530a1cb5094ae750a5aa5651b2834c5c718b1411e8978b2ca08752541624eeda156432c1668f009dbf3b7c8528ef505a2411a76fcedf05920b5c7764edf9dbe0b348214f17a0d23c5c16b90e4ac571ca4834536fabda4dbaae8c1c52ba14dbe2ac936eac530c241878696ac4f0c24162562587ba45a2b11d0511e020b5c865562184060582861d0c31dee0b5c8245063807a418ab0fc34706d15876101810702bd586e2139619840a07224fac34713e9584621d802c9e5b0f6c1eb8ae09c7b0f641eb8ac68fdb0f5c61b47ebac223cb471e81711e411ad635a87ed0fd5585e18387290c7e18f40f680db04221eac3d387ad243a585c02e814b00162012b0bcfbb259e3952b0ac0f70295584e2e08a54ac23583c72981771ee9583e0b5816d1cc537ee2858dfaac1b111c266560b87420e741038160ab0f0bfc1e09586ac1321441a29224ab270d149b75225a44a0e6aa69d0f1222e1ca488c4c97ab26534c64b5607838217d2437cfa51d22432c840886f20354b5e37a92d7237d58166208619185d580e07c8f06ac033e047c982c91f3957fe1d095fd82161bb2a35c70d28d557ee093802cabf30d241a5802cabdb0d3caf65267809e499aafbc3830dd957d62d0859d0dd957ce2ac95d4abe32cb43098b22abdf2cbc592860f163157b61a8802ca1c3420c74990cd1f4e21bc80e4cbd82fa4382648c619197932166428c90abd7183c64755e993fa27b430789d8abcf270c2da89d8abcb182c8af802d025215fa8e4c70d2391309661283d71719578e04d933eabc305641cd55df825a0db2aeed3630e1a576e375839c9923321c3118c90aa97552c548862315092a5654a860f151d576630081c10bf1565e08181050dd9522e37a959684430884a4555d78c1a195aaeac6010be5574e4c2861912f91e3e11c878e9cc3024c0f042298452031c0498e60aba315842fa55cf8dee3342ae6c6790ea15176a2e93ccab971efc3d3454987e61522ae4c6a12b8f181c7a355c581260cd417655c380320094031806908ce12b2ae0cb9b0ba2293aadfd5bf0b6e171451455bf95fe16fc51344e589ca1c92adecb0b162e16e451a55bb8c0e1d0c2f555b9a1ba077aadbc60708be14ec2c295b50e3613f40ea8650ab6b181c32755b3838e17e2ad8c2d7110156be12882aaab5b13448c555a38c46568aad5cbff0e2156a61ed8b8cab4f0f6c5a953778e8608ac1f89376ab4b05147d25579aaf20d9aad1c54b235156862269374ab3f0fdc79f559d8e7e193aacdd56d1615566637f92710e55565e37f870117cd56564038818a4071bfc311854b24061caa8f5d1eb2145102e20581bf07a153562a394d4ab27151c2a58c8cab23182c2bf558f952e16fc660558b8b76562aabbd5770add56361ed8b12ab17171c54355898b763222ac3c0f92539561604e81e0ab0716dc66455818b7e2a7aabfd375175555f622e8582a4e349c42cc51c58a8e2244447884122ce47142f44f5d8df2465c0da8f5c91471bd44514f4fa4da3d3c454557b8b76170457f5359a6b2223aab8d571164554ee2dd953a950716ec2e38a82a0df173c837557984be099c016486586761c04432557782260ecc1b452758c264b4c93a91b8aaeb0f6c5da5573a4fe14baab8c3db174955be3f7876caadb0f6c5c5556b87b62e0aa63c6fb298d55a61ed8b16aacf17142db8a8494a317042e18a508daf1c1c19d86d6aacb510406355639052137aa60c54b298217a2ab0c3db1751557e3bf87e90c55557659783db1761556e04c9408aab30cec3838864aaaf06d40ef55558686221a58ecb1d173d554e59a83db176d3a960288ea4aaa316d4a51554fa63a0f6c5c74cbb8c26186465d554d99e24a2c66a531d8c264c72aa5c6130c322a0aaa4c47d0895551e22f94f2a98353042cc52db8a6a4b6aaa2d52b24914c3630581c72619550e307863ea9c7152c30794e3251555062218482aa7f077c0f0953d8096) (ReplayFast.packedGroup 6 0x11c47c1860f13d227dc3718fd10bba0ee44f794129fa34194a064f83939227dc385896f142623544ea89bd0a8a596c379847100ce3e0c41785990b2e3f4484f83750cfa44cc39991589fa323544e489d52cb611c44fb870b12de26f42a286f314263e0c417859710ae46bc472833b0c7e082c84e88231fa257343a086f300ce3ce40d28751084e19d439990a09fa3082c472806500c63f4284ec20b235e2394032806320423f4608989fc9f0746bc472806500c620948108113044627f61dc81a893ef23544e489d5137a1514238965b117a1bcc033806300b228744d989f713d239340b48f83094a3f44397872b060e27e442b8859104a2104418902125a64d842cc8597023607c428489fd1cf2427406b92109fa315140328063114e22b4412884110b615b481092d326c218f431f8113036a134410589a9035218347d04f838a8a01a40338063213e45144fe88a7115a209442d856d0c7a3dd622685230959393623889b313aa596c4de80210032239409e85dd02323d924fec6f30e5619f450949f78dc627da4fcc3070c7a18fc28380db03da47ea4fbd04527b127ce23895e90c32184c4e349dd91d2186446849c991aa27544e483ad08e21c3c4ee87410e7627be1fb93d893bb1d0450c83ad12de0ee447281450b7a1b6437189dd0c1e27a42fe8fd10be527760328fc9094a127c14f8fc71f0614a49e193c91351272646a8471017e02f450c89c9143a26cc50986bd0d4e446a4e4c8d513aa1b6437180650e161d044b789c90fbe18242ec88e50e4a05149d486a327863de24e4c70b12de284c50c8471017e02cc034806700ca26a42a08529220641fc7d183750cfa43bc3999114937714a450c49b3943a18644ea499192c218644b948d591aa173c8fb48d591aa47da4b2c5c1201d24fe1118907877206c246ac7090e1a1bcc46a8a1312a625bc19d8471143a26f40348067004200642ea88e5027a4f6448388bb13d1241e08c86132a3a151c79c8f552b9a208a46ac5b30e121c3437986e508e223544988959128e1c5448388bb1272184c8e249078e2a223c8b38959124224941f094591299235638686f311aa257c2ea88c724f2258c1eb88bb12b9235637985b308e21c5448388d5127e27942ea8891104a26eca8e88e0927f22ec1eb8990920f26dc2ea88dd24f227841eb88bb1319235637985b308e21c5444791670e1223544e186a728e24cb43098979117626c246ac6f308e21c241eb83db0baa23544ce88e9117649e44f648d58e1202fc05e86bd0de616cc38a888f22ce1b8437194712a46184c29488d511765754261897491ab02fc012898112060af48fe4471817e02f44fc8471139227cc4fb89ef127e2354386870912ca27f435e86a722d24cb41ee83db120d23564fc8471139239342a889b313e61bdc4f7893f0ab2277493c88d51e43019403183b90baa088c0d849ef93de1b944f786eb1c9b11c44e4806900ca16c24f7c9f913e61bdc389889110c246544f7825121450ea638683a89c97488c38943a987524e6a238c47113e539160348067130b41ec45cc595210519a637486e1074111c6238896513f21be4389889110c227bc8518251113619a449f489b868a4652334c66907ae2612334c06700ca0fc4a4e447188e2051446a83b90cd211c40a288d513f21be4033806305560c744fc806900ce018c3898891112e21843ac89f713de428c36193750d921aa422680430a4612b42ec89b308a2462c363ce730cfa3a2a334c9f90df20944389889110c2428c4f7447188e216cc44d89f90df21c444488897111e21843ac882d0d8e17644d9854528521664287866913ee27cc4f786790cfa428c33586c1006a597a334c5b313f201940318e4907620edc14f849f12ca24fc7228e4d13de19a4a6346c793f2226c79089f31eea19f472586c706e20d048b489851ed627f2363c9f31eea11bc44d867d0cf23c8413784710b0e177446a89f90b661be438888990f32225c3ac889110c2221c2a1854d0a9627742fe939f2c4a22e406a86c713ed22e645c80592aa9589645c80591cae55564509123006e19bc4f748a1806a4aa4450539f8b660604089935b893e160a72bc0d701b6060a725c9f31eea11bc44d867d0cf23c84137836f13f211c42d986f90e22225c3ac889110c2223c2c388b900ca018c02c870f13ee27bc85193750d861b0402180dd0686395c03887610e8a1534aaa43438fb2019403180590e664d6c9cf837b1c960d0c891539f86e21d429adc06500c615342c792a911423952790c9f312ca11c44fc85b30df21c44447889b1e423dd433c935b075a019c03283a106721d429adcf7500ca163c7d384710b66226c7ba867d13f2163c3af89fd273e26141d483d7127d3dd64fc84710b661be4388888f105a225c429806900ca3e7c2cd82a5094a1b447cc8fb713ee1afc3404f2192ca27e444d870b13fa0eb4034806700ca3e7c1cd867d2c4911c64fc806900ca11c47dc85bf11aa0194034879787723e7a238d661077259841d989f911aa16fc0318065113659843cb893f1ca63dd406988b900b20eb44b28f2103da0c0c10a87ab0f4e494492a880500e211c4b2a4f2186764b544fc479780ca018c72988d5117210441d983ad08363eb449f89651f3a0dc418180d50f2e3c84019807124a23f2428792988f2f082c08981d502fe))))) (q (q (q (ReplayFast.packedGroup 6 0x22d4468871511461d7c44c830710b618fc31e820d041e141c3bf87e70e1e0dbc1eb83e882833f34451875f060e1bcc387836f0282278435389e482834594447882d0a9654ec2cc814107ae4a727e6c8dd0ebe1a9c4704f87895e1a52369c33d11aa0b3c07e89c91f8e1c3c7c386f3075e1b4c1ee88a313b2473c2c74fc78772445a7c3c6e311650cf646a833d13913d763058fda93df11c44e488d513de16cc2dd85c7281e237c754c12f11a127be16783430dc627bc30b4e9f8bb204bc46f4e9d80ce019484f83751f9127be4f782cf11aa1c3a4f7c0fd1392019c032949d07ba228a4d8c223025e06a24c0d04512f923ce30085f48da7019c03294548b230f6c47742cf939211c41a188d5067a1d0407e86d9059e1644300872507ae1a841ed88f28b231bcc38587151132216c44786d307ba1ccc31e863f01b627f43ec833b06f20dec2c8879702e2258e0f588b7a5264ac23cbc06900c63a7433e8ea88da71d04379870b0e2a226442d888f105a18fc105842707720f5c4be88c912ba543c4c0433d88e216ec4f789ce859f1d0407e83431392235437986d90dca11c4a8183f70ce206d439d861b059e0cf4305940f13623d744d6433d8d121c92167c5c10e2a224444c88251082216c924863f138e082c3ee95010772234a07ec34308e2272446a82cf067a1b4c3cb860f01fa278430d859187ae263207ec6f30e1616ec38a88910b22165430786d301fa22dc4b1897987ae25e24b1c06500c6088c09785d9035522de371861b136222ce305812f29ad09bea2985f281fb20942dd86e3204203f44b1826f116e0f5c82288b292c71b8c4b1904513fb0f5c4ae426f82361bcc19d816900d2018c02c83b91c8a3a2c1378073110e1d8433087448f2f05a438584710de6019c03188b5139e25844f7871511222264412885b0f2e26b41dc89d301fa27f4322820b2a0219da4fec1f9029646343b385050a5a1ff413892b11ce503f607e80f70add1e5e3cb94f293df1b8c05f80b300d2018c2d9940f0fbe502c3cbc44d26ea272a369c70b0da61e5c4b0860f12c51e5e3a086f30da61b643cb88d1138e0f5c93c897d135a0fdc338860b0e4a22c6344873a8f2f183c0a288d28da71c2c37190450cee0f5c464814512b919de1eb897c867b0d0c46a86d313b219dc19e46d388e218641a183730cef23544f9861b8dc641121b9c3d713390b3e1b9847111aa0b3c30c89f306861b8c30bc3d7208a26722c7c47100ca018c2ee89c313de40821b9c8d506860b3c4ec89f30dc6411419ec3d72ba50b3e1a184711392235437182cf067a16cc2e3940f0c6a1f7c46880bf016601941dc85411f450cf638589610676273c3a087270de61c5496a8897111e0f7442987d90e760df4352827106e6186c19e865d13950dce0fd86d1067a143c21a84730ffe1f9c1eb83ea867b1bcc34042cf8e160d0c23889c90de616ec3078617067a25ac4f0833b27c64b5444787d906fa0dcc2a2858f059e26da1b9c303105a166c11d8751086e3a7a19ec4710c1e27242dd83430de60dcc38a888f0fb220b42cd833d06760df430dc679298d0cf637985bb0e161c544478963067a1d4432e8966867b1c2c371833d208a25721b9c4710c1e27242dd88d500d2019436886d50b1e3ee41b982cf0f2e17721b9c4710b761c2c379896327c64b5444b83dd10a654e43528680859f1d0436c86e30bfa17cc392806900ca018c72780671f0e02fc05980190046130c34586a10a823e3c04e826b1f6e3b347be80d700620b44167434388e2235437180bf016601a403289350686183c49c83730a8a16442c789310bfa17cc4a684c3125615042948fb686e7235449a8471068644cc4e487410b761bcc38a8891112e223c42987590fb20dcc30d870b1242251c379837d06ee1b4c1ee873b0d4a1a0a30dc82d0de616ec2cd88610c2e186c3858921128e22c402c82710cfa19e44a1894d0cda1b0c36080dd05aa47721b9c6f30b76251c38589210e2a223c0348595028a230c4fe83730772471439987510cee44224fec14511860ee47224343a2661c2c49089c908e2235449a85bb0de601a40338065068627f48498f87028a230c9f185d9111e24c441685450b2d27f623888d5139244cc1a1870b124224d42dd86f30e2a223c3ec89fd0daa164c1be49fd8de6272423888d5126a16ec899870b12421c5444c885b111e20b4448882500ca018c8d588c31f8e24c4810863f0226082c4fe4fc791aa24d437989c908e216ec899870b12421c54447882d2356230c1a180670bb2427a1a1c70b1242251c49a85bb11621bcc032806304de46bc237867d0cf21c44448888f10c247ec72a8fc91f9a129424f8943129a3f1c7d9866d0a5a00dc1a151fb8b260dcc3a851af8e1646bc49051c580d205141ba88c3077243aa8d7c06900ca3eec9d581450772230a899c9c908e2235449a85bb00d201944ac861922663eec8d788c3028a4eac1d68920a35f019c034909500ca3eec451910706ea0ebc490513388e2235449a89590c3227242dd9133237e226442d91af00ce01947c689351c8a0ebc38751af88e224d44ac861900ce01947c680631cf2230c8acc1710c7d44ce84e8946a1431a943af509d8cfa1d7a7e8c8a306ea4d649f14f8380ca0dd47d349c99392254a4fbc06500c627be0898223035127264e488d513aa) (ReplayFast.packedGroup 6 0x13c42d9847127c6223c8b3854d0c3251c41d2896c8a9b0eb44b944f1875a25aa1d2c5b327c6226442d888f105a459c37c806900ce019430c926d0ebe0f7435283070d620e9419c84f10cfa1e5c7dd8597094a07dc2a6914101ae4564457921686e74284033806500c618643af858f1f1a402c73c83731e71163e03480650cfa1e5c8168fbb1eaa0dce0698877006649821a1c0fd002e08ec11e833d06760d0c1dc837289e301a40338065212a3e3433a85930ea10dce00b85b3047611c411e861927c6223c8b3806900ca018c1b988dd28e223821b9d3e3111e459c93683e50c321d7c44c885b0f321f6437c814506fa39547dd909d0a221d4c72b820f0c850d0e07e8017047608f419e8343077223a21a1c5b308e24f8c447882d0df205a40a285dd0686185c4f9950f13d90d0e2a1855313e6166219ec5b308e24f8c4479167112220940328343067a163c2ec88e9028a271c7d343438b6611c405d806700420d0c4b994f106e50d0e9f1888f22ce01a403380650c3249b4883908307ba42741cd896a867b019c30c89c924d908f611d80170b6624d411e811313b246fc1eb8891111e20948b3833d13e6274ca3889ce867b25f4a138981295226b211ec017047624d445a89d908e216cc02c823d067a05a48df875f1146226442d89f8867b11c42d988d10c824f048df423d93e608f42ee85530da508f6300822303be071c33b423b93aa254c11d833d02d2005c2d98471143a26cc726849f04790cf6278823b01fa11c44d9896f0c82019c032834308220cf41d2464180ca38fc3208f2f02e23c8a320c16d02ee3dda278c4711366005c0108019047605a409e857b0b6603f42388a1d12a608f44b793d90176019c01094f0847b1bfc4a9806900ce019419d81451f1a3eec7d9842f09be0f844cb942713d2152cad19599105e14448f1823d110d137e37f875724d90d0e032834326ae25ba1a1c95300ce019426f423b802e03f4238806700ca23941a181a509e2254c11d896f09bf0e8419ec34d27b108ee0d281130b660cf450e823b142e137c1ba8e4489e326cc238434391ca0ee41a144df8a8a1bfc034806700ca018c2cc95991caa3e347dd882f0a2219f406988251afa46621a1c8e5002e16cc238806500c606a410589b304760cf62ec89bc847718fc42b882513ee408200bc33d08e201a403380650686005c37a8641237e223c8b384df0c3249b49d99145213e3f248c38e9d0606164c84e80f703ee05b40a4823b09e1137e00b83430c8246fc4488825067a24d442a89f311be26b426f88d102320f5c2b785431301137e032806309bd2156034806700ca018c8a2909f1f923a9c7b2875f11464274288847901ee07dc0b687ff231a052a320c01708e20cf403280630b76171c46884df844606aa00bc47106860cf40328063002e275430c85bd0b6a4ecc47289bd12a606ac105885529e6190442b880f089a117c4d484df07b6220242ac5b5137a01a40318523095a117c4dd89a8802f0d0c19e89d508e201a4033806500c6016430c86ff2766451484f8fc9230e22f4019859302da03dc47281ab0416234c4de88df13d218fc42b88551082459c11d915b251649b421980172519234e2c986ff0c3218fc42b8855104a459c11d919924da10bc00b83c286870cf4032806312b2234c0d5820b143a2764238806900c616ec9f188911132209442d863f13e6237c1a189c291a72764238806500c623a42de87eb041628749f188911132209442d93951386237c4f9863e867b0cf44ac89d911a6235409788e9133a28724e3c9f3284e0dca4cec9d908e201941eb93e3133a2264a13885b13e64ecc8ac8fc891ab11c42dd8a1c91a70cf44ec811308e2579c4e19021105622644ec93e314391f9e82283e9838e528219ec11308e2019c032802100320cf409e816907d218649d9965b213e3f2488b819d206e034c0f593d10c32228c50b89bc87d3008400c833d027a05a42388113126a26b41f487e71366170437a871511221b4c41294a88fcf11c49fd8fc687d311c4034806500c627cc4e3854727f627548a2856f0dea51dc41188250a12459c42b872f2c2e4f3219ec0fd08e2019c1f489f3067a24d44ea87e712c2235446989c99f06420a46ac8a30b8e3aa2469c7e712c23a742e383b911a11f9e03380650fce234c1ee83a5069a19da469c8a30b8e0ebc46847e780ce01941cd83dd27bd0cf61f489f3067a11c403287e7025e23942de8fc9028a0eb44b747e780d201947d391170b1a441a19ec6ff08e216ec033909f00ca3f2403491450b263f449d9812f0fce05c406981eb11a616ec37f88a306060cf23f3c4710b761bfc80743e988e2154c2fe85f511aa1f9c9d983e912a616ec0328fc91eba072c4f088c287d34ecc2a985fd0bea11c403289c907d23d740e58fc911ca27860b8903693934ecc2dd85530bfa17d47ae80651f9241140e5903702e24e823f3c5530fcd23562a984710c321f9e49a86d387ae26021f4c5b308e2596c2de8f5d11c90d0e8cc8f750c890cf638a889910b6223c41688911082152ca9d915b0c7a1664041850124510b3e07b854d0b3105067d38e651d2503f623888d513920d0c07e82cf13de1b4c0a089d913da23a42a591652a76223c0da882d235625cca55837282831b4c19e89ef11aa0b3c07e834308e2272437980590282)) (q (ReplayFast.packedGroup 6 0x577a9e0c223025e42ca843c5d5210d4ece18d8696a69b14747995245953a14a4538484f909e2e2a8e7c6ef0de22efc8e78cb0a457428c8b7c68304a209b41554a99897e1a52528d16f2145257e07b81f90295231e37786f112be231c08c8920909f11445bd483b81ae03546ef468190c219ca2f5c7f91069159e0e394aa880f594cab2421d8b661c8436c87190dba49142f5856b0ace1a0408c84070b8208745438a970b4e123c327421d8bd649142b585670d02046420385c10b661c8436c87191076213c54288d1151e194c3278f130e6a087418d916a909f16cc39086d90e321b742d3848f0c9e48ac54c483b8bd649142b585670d02046420386f511aa51e2203c681151a20ec5548aad07ae298c552865d0cd6217c42785b30db21c6436e85a708d24fa4a5c8ab1080e2942932c0731e7f4bf4369483b954a1a0455688d510f616cc54688e5153a3cfc5588fc10b962aa4179883b0d4e1f3c36086c307b626b606e83228d0316cc36c86f10dba512c4d6895317322ed45d78f3f177e2eec5e1865d0dfa1a9c335885f109e4f5c34049ad8de217149e08a468bd749142d986ef0de226b42f58a3f16fe2e2c5c285c717063cfc5c68b8924ca2e1a2f5d2450dde17ac53c8a7f245629ea2f5c5eb0dde16cc36c86dd02f6171c64693b305520a7c1ae8d1a8bd717ac3778c9d0dde326c32e8ca10dee516a4d6c6ef0b5a26b2932c65d27f649da915c35d29753cfe3908f3f24565674a23831b269a49922f5c5b30e421c642f5540b857a42ea9fdc89710a61b6436e93e927af11a42d353c18de229349ba8a48a767348c24b85a6a76308d49d5c2f704e94ea614f8d22a7474bf403953a18c6615029cfc4eb08cd4e5632e94b8a70b034436984d327714d6606b9226a6af134c8c5534d8db21b740ff85aa9f831c8438c934d043a3f029a6c7210e32194a979cc9d0b8e29ea95dc5c10b8a2a62949c5c10b8a2a6a946c15f24e3009c1404c1f983e0f5c5c3524580fe044c2d992298772088c0d949c3938633da2d6c6d90dba019403485aca4471b6436e85a6a3f7171454351e38902169a8e7c11915594716554811917752a56aa58a95153d47060fe95028d6f1fcc35b4e9b8dde3a6a8dcd59700593dce3a083fd1ee546be1fb8424a357426c7f8519fac7e00b28c3c4c31211456e3848738a2b31564b06514580624b327bbc1f103d207d47bb4e4f80b601740308e4ea28307c40f48e42842b18e410a513380b6035417a877ea1db0be41f650a18c264f3284fc6ff24e21cba4ddc60b13754276022963aa12b014c2be509389ce012c1735037820204142fa502d8c16160a812c6a70dfa467a811c31524c9403e39081dea01726445584fdb8dc6576a504c51114113f4606580709f9b1d04b2487389f9318242c246d58daa166a7e3c511046a10bc8f14e4b9c961b227ddd3b102fa05c47d24e479c8e05f40b88f9c9c8f391c0b98e849f6703ec0a54f8d81f606e27c5d2b705893e0e0f592ba9eeb180cb27425987ae09627b2d2b723493d76219850908e93d5608581669e9f2b0c79cc3d715cd3b4e04280831da53cbe11b82c921d93c2e0f58ee325e60522771c16b1d713aa604282f5059247723fbd07b06ea43aa3bbc7f70eed374606d8dd09d4f408c8124e9d820e588273cc0470279399628d8441090539760078e57802a3c2a72ac5130a0e18f2729c5130d6d393602e805f06f939162618ee29c7f17ec2fa46ad8d5a18743954d7d831627f607f816293f3081c0b249f7904a1f724f9c15903610c9606a832500e127be1eb8ad893db015413549e98b763d3a092d5f9005a04941b449e5826a17642c049e18dd61b942d549d393a628b42e08a2693ab2c2c59685c31469274e2e385c51605273eadf95bc909718ac0dc920710952726353932c938f1b049ae866a938730ec1f08bec9377457c2be46278c4e1dfa4d9c3fb084522ae42988aa9363132c2f949a9857a0f4a4cec55d0b592646a2c9245214526061d78223084525f61d391c092e7037428291dc92930154b08482989ce252226cc5b509b220a48cc496d8bc63f6246ac861104a19cc1ae85708eaf1c043ab91b891a70f4436f88bd8d3e45ca45ac5170b4d22be0fe80ef2441215601980f901a606e4b1a806e905f07e42c596148f2f143c29247878622031a369c509086611ca358c4d51cb9190e162824d0d29190631b81ef0779185e01987868b2707c40a5458f83f24d322a6c56b08a513c61d7939686e717f4a10434380ca018c4d8433d882a1ce211ec0170e8203f411e873927ae24d211ec47106e608f400b80fd067a05141a143a5a1020dd487843738b7616f4472433d867a005c059806900ce019403180191ae23ee47298f8b1f4a1d0414f82a51f023e7401a823505ee035403887610ed248243e7938d06463f2c163960105ae3b443449384867b0cf400b80fd06873dac9d1433d847a1c1c00b80fd028a0cf44a99165111e1f643a087391ed60f74492834106f50cf600b80fd067a0f5c7b58996867b08f419d80170e8205142d980fd25aa0f7439c423d802e03f47b587d513fa248211dc2c70115005e23880170b6608ec11e93e3111e459c19e89590c32251ca38894c867b08f411d80170b6603f4238833d068613c41d28169034a069c1d8899106e625ca1d2c017047608f407e833d0686) (q (ReplayFast.packedGroup 6 0x3abc4458ebf2b7a3acc02f81e706061dfc3d68ec70c72085c24a968a80231dec761942311163afcade8eb30106029c7568203040a3aac75d8ec70022162c13c43c3a5d23abc3bd8ec3284656f47599011010600040058ead040608147558ebb02e249841e15011a5d23abc3bd8ec3284609c4ade8eb303ce4af476383031d76081c10296931d563ab489492b120221d9a974c77b1d86508c13895bd1d66079caa581fd0402388c75692e91d75508e06b968884e3222c75f82712427125c71151e18a5e20642c9c807096909c62c995bd1d660c0c1388ebb2d265a549094593a3c23b14b43859300025a428f0c88b2d053f5e04280872d1e3ad2445d5bd1d66222c75582071d760c0c3bd8ec303fe3abc06d8fd71c46140c3a9867d1d921dec761888b1d5607fc75780db0a06080c756808303ce56f4759805f040e3aec1818805102e3b1c31c8fd71c4614bc267877f0fd2030c06086bd0e4e18b42ef85e31d824b348a980371d793f5e3bd8ec30a06222c75582031d5a020c0f395bd1d66017c0ff8eaf01b6081c75d83030efe1fa491a92331d8e030c06084ab1d8a162494391e10e4e1af4764488ba9861dec761888b1d5e140c06d88892d11222e3bd8ec30a0656f4759954b03fa08047118ead1d8e3aec06b859511151ea61ba94228ef75a243bd8ebb0402081c10296931d5e3aac8948ec701a6126c2478ebd1d7e00dc93094028ef73f5c3bd8eab03fe3abc0698ec703ce1ea410b8637094a3b123d4c77b1d5607fc75780d304063ab40418ec72b7a3acc181805f03ce1ea43d3923d100a581c2878ec929423afa3bdc77b1faf1294b43477bab7a3acc1ba83032d361dec75780d327e23f5cb4c569b8f26479cade8eb306ea079c9e8942301aa5a66758829b1d6d5a5e3b38072ad2b47c495856938402081c75781711d55164eade8eb31d8e4ac43b092510f1a4a6475d8207040a3aac756858b2252164ab48d6872b7a3acc02f81e72422020c7568203040a4b8475d568f8d223b02a50c0a3015e56f475981e70a163b0424692e104063ab43488eb504725282b46c0d52d111dee0ff81fd1d561dec75652138402081c1028eaf24263aaab1dd63b1d755a2eb439689aa96388ab43cec5241605f40ff8eaead0b0a4c759568389263afab40c48d1d8559fe2ca8478a427484c756567d85163ae2b3dc0d7259959e628f8482acef081c0b3567581da3f82b39c501086212d2b38c28f1d6d59be24a8ebea75b0a9475c4279892a3b12008c1f700ba0dd49d69235249a49540088278a75b002c00693aca70709e43c89382a5a31afc96855fd821257f2b36ceb92cd7103c75d56618b0e1654b3052958a0a4a52b34c0c91d860dfc075848d1d5e388c762817d2561599e75c82851d6157a6af48eb0a607018c98156659d8e59942c493371d89599676387f902a205a40648473001e001c75c806f07120e1c9288eb325323aeab2dc1ed05f220120d5c08505fe48d20a8c1ab266e0544a3cc1911d714cde0cc8eb8a5db0bdc17e8eb725da3ad20d5d2c11d8612440cad65f1d7d05460ac84ff1a6a06cc1c6838302a23b0c281963e82a305640a88155032a03ac0d5419582b20554032816906de13fc69a81951c4606cc1c4838d07063accb1f80a3015e13fc2888ec9018e0c5475a8239266e09ca960c5051d8d444692c91108f8b08d417b850300c2037428e8ec71d82021c3e28eaf03de18e440288170a0614bc251923e8f8b021c28180612cb6200491991e7246a09cc0fc81f506de3aac3e28eaca51b018475b80dd006a01c43b087f924124a3475982f7046a585c1398ec906de14747638ec1254e1b4c0fc81f50b0e3aac86e8eaca51b3adc06e803500e21d843fc84ff25823b2428e8ec71d82021c36985870b2a16247558ec503264a3474e83951d5a3aec0f99478acc700d4b2a566182ce3aaab2fc50f1d8d54e6a9c867d1002479c9c7565b8da63b1c2c484ab1d89595606b8070ac9f0e2475c563faa823afab1dc3851d714f8604293e0ac6b585cb0056258cfa1444919925508ea588600a938cac2f0374b0ac3051411581e2898ec6ac03388caf4c29d1d71579e75695db83ea3b1aae9d4191d7157369588e22a5c33aac90592e0ab7f559475c52c19d6e0bec06e8a091d664b041428eb8a5833adc17d86bf01ba3ac401a92c0ab7b0a4c75c5565aaca3abc15981071d5a07ccacec4111d7555960f48ead07725872aaad38d1d7d552e1548eb8832b065475c55398cfa10bc288847aa54b0b8c9335151a7064a948a8550f812607928b0c5c50b8e326a342d4b5297a1a127b8d01b1cbe05d47b84bfba2c22fea342c65d0d09540e5a08b2f0b822c3278dc17502f605f478d524f81a6493a4eac9d313a953c62d286eca9af183427e54c78c02581aa54c60d09ed3d66a548f5909aa3b0aa54c4d709a23b02a50c3c1056951e617c92cca8b701542335455809e1bbc9cfc43b273d4c3e377801d261d40460f8918d241e1eb40a5901103710b4e06b82d2a8a716342c48d72a88f087468a527fa4fe14c2a14c01308e53ff6374868f283511ae2a38ffd0bcd06ae0d9846b03554fee29486449cf715142db856e8c43181c3104e698d4645ca733c03125fa3f42715c54b297138a61fe84249c4f38a47338e27059238aa733c2cd05a239a2714ce291cce0b5c73d53d784c6) (ReplayFast.packedGroup 6 0x53c8c687672a96388c3c98eb302923adc185920b090e39fc75e430bad1a4ac20a4c0111a6a05241858875202212dc7614793aa96388c0a7918d0ece1e4c8f380af0f6a1fcc75b80a302911fce057878f8f1e01c23dace750f1f0014139414f837a3aac0a7874f83f23b1a0a7c1bd1d5603d4014814e829306f4755805d015e03d40148149061a0c2475d8eb503ee02143a7878f24691e463c89378829306f475580af01ea008400880c7260603240768e231d5e05c40f58149242e1d4e8c68001225912de2808ec9096e3b023a7d21d029f4d2c0a744b986ea09ca0dec1bd09723b2418a8eb5061e3adc18d8ebb1d72041c75683c12d1a0a7c7978eb089731d3c3da81bd0ea63adc1858eb306123ad411c9555037a1d4c75b830b1d66017c25c81071d5a020c057874f2c0e4a5c3c7d423091e3b0a3a7c1071d5a06f43a98eb7061a3aec1848eb507820c2c7598239015e1d3a3a9c7531d66041c75681bd062e3aec1888eb507825a3479796668ea75a3425c81071d5a020c76385130ea6388c3bf84971d7d1dfeb46867d272657a23a9c4b900be041c7568083015e48d4919927323ce00443a98ebf0cfa4e3413b8015000a0dbc23d92110b0e05a40b247538972041c7568083015e4b3401b84891d7912e608395e6837b041c75695db09723afc0de8ec1020e3ab404180af1cca167c244848f092e3b147638ebd1d86498c71144b989723b2401080110fe6031c48a8eb3015e1d4a0dec4b91d92008400887f3018e245475980af037a3afc3a9c0c92a96282471141bd8fe600a424181bd0e4e12e4764850d004200443f980c701922454759805f020e3ab404180af0b0e3b1c0fa85e30efe1fa431841bd89723b24286802100221fcc06380c90f1e3aec48a8eb300be041c7568083015e03d43a9815b081a3b1c1dd81f5240a06f23a9c7531d7e1fcc01484828ea712e476489151d6619f43a944b989721fcc35e4753804200443f980c70192245475980af0a12552c3a98e228973008400887f3018e03243c78ebb122a3acc02f81071d5a020c0858109015e00a469a87270e661bb476381f50d1a3b0428585e30efe1e0c3f4880b0c62161c25c967908663afa3f9c7f30f1e3aecaa58e2301aa034c75b84151d5d1fce3c78ebb0fe63ae41c395648fe713fc48a8eb300be041c7568083015e49cc91a878323ce48cc40587f31d92223428d8ebf0cfa588427f8474911b041c75689151d661e3c75d8ec109fe020c057805f0f06202c91a9251111a178c763488d89fe12e421984311d7e3af424584871c464ba495847f389fe147c28e8ebf1d8e3b042f188948f1f1fcc43881071d5a020c05781f3122a3acc02f80290212042c72987831016223490780f51a6a3b1c3c78ec10bc606f41e08eb50d1e1bb425c84331d7e1694b3c478f9d5a017c348878f1d69394e69a8ec70a1e142c75f8ec12cf21a34a78488d8fe621c40838ead03e62454759805f010602bc01080110ece1dfc27f80c71d8e141428796691d7d21c601080110192508c06385191d851fce0838ead03e6245475980af01ea00840088ec90fe60324a1180c71d86145c75f8ec70cfa1ca444688711ca52236a118ec31d8e145476085e3241e06e23f9cec9020e3ab40f989151d66017c04180af2c0e1dfc91a87e924661fcc2c3888d1d7e19f472b847a911b161c0838ead03e60084008859f1d8e3b14394888d250e177c2f18ec31d824b6c2d747f3820e3ab404180af03e62454759805f2c0e1e0c40592730fe63b1c785867d1d7e39942478ec109123b0c2f1941d1d793c2e39480af1ca52456b2792708f4b201c25c40af804e0bcc0578281015e59f475b82f92c7512de0148027122a1a341a8946b2cf10cd60de8ec0815f3b1c75982fd1d6a0c1476486911d820c0c75d833507963ab41dd82f71d6e00441798f0b2606388c01092691d5e4bb476180af01ea178c0de879f0f4a494440584b9096e001c219923f1d7e121c13c8ec4866b3acc17b8eb700220bcc78583031d76008406382fd1d6a009c19a91a49e17008475992ed1d860bf475a82f71d6e0c0c75d83051d92028417980f5002234d476393832942103420a836f06a23abc207868f0c7257fc1cc8f0b1d5552861828ec90a3a3b0428f8ebf08663b1c17e8eb506063aec05780f507760f2c75685e3037a1e9440584b8a7070c1435c8ec8a5db0c1476480110a324bb2974cec502fa3ae495ec4111d5d4a560fd9565070e3aea3bdc6350a0a508c410883d0a5e133c2d784890bbe3af431580690c6a508c0fc81f503de07ec7558ead1d5e3aec08392e9244e1dac410877b0a3649a475b92950b0e4af2974c1692ba54af628d80370c6a1414a11922705a61d843b586bf10922084764889f1e66133c39385af0bbe18a294ac01128f20582931c05b0c6a1414a118805102e227c3bd84cf0882146c2d785df2696557a930c1ef252944a618285950cfa4e0a808c5070a223b0c43a8ebe9eb305c40f5800300d9222e283830724691deea1185231d823d64280852e87870c3c931427981a609c60be806e814f1ef490488030ec211d4003807280231dec76192c10ef63b0ca1192e91d5e0f0c71180111d76081c1028eab22523b1c053827125063b12138c3c31c46222cb3740a791163afc0b9827880231dec761942304e20f0c711801125d2)))) (q (q (ReplayFast.packedGroup 6 0x4ac4003816902c2161c81e463183ee3aac1b795be8b1f3ae494a81f91d550f0e9d68eb6871700d43c0438585f648d21c0cf3708450a5e281932885233afc75982971d620a4476496172d110a5e17b8061284613fc05780112c6a3b2428e8ec11d8e021c219829724e6201491a91e70ec248cc239966106de1e3cb004297815e00440f781f91d5e3aacaa582971c461b4c400880323ce1dac958878f02d20f0a148c2f7063a14747608ec7010e508c27f80c500221f147118035251a4b340f78eae829b0a1475887690f9e02bc1c28ebb029a3aac1c4886b052207b4757414d8ec20e1475d82851d621da43e7878d017234d40fb829106de0e2c1c0814d0b0e1634b1f4291819202dc148862525823ad41bf942b1d5d0e161428eb101920e1431293171d6912de0648070872709241c9828088f70bdcb4680af0022494492a92b10f6a05a490583c386de057a19ac76b1cca161c3bd8ec686233aac0fb92e0861706640b0815f0b3a1684afb42a39d725a149d68eb71d720a8c757968d00be0bdc154829f1c463ac42528ec502fa4abc3b093171d8e3ad4145968e854703bcb46851906160cd475a87610f7e0c441518eb2866b552c7118071006e126c75e4311815e48243ce836f056612dc755430baa96388c077851900220c548118fe100d23aac75f84a51d8a482c2c692b125fa1b4cb4742a38022019c3c382891d6a438c7584297815e00442c3858902c2064c762429180b61894a0b8eb51d62021417f803524210a2e0f792a6837b18dc10b419581e20f0a0a4d3d11d65043e3d5925104f102be0a48ebf2cbe3b1c14580af06de009c14b8eb3021b0c5c14040af852e3acc1458317037a3aac0fc81491d7e16540ca8ead021e043405780f5004e34d43e0924d010a021c75a8ec105021a4c1cb86ec85170a5c75987c11d760a2c0a48ebf01ea06f475582910b1e487414b8eb303f216540ca8ead021a01740578027249a06ac75a83111fae0a04764839f211e1c2c39489da85170a440a48ebf01ea06f4755858f0f2a200c14b8eb303f21654057828b1d6e11ccb46800f24990a4614b8eb3037a3aac0fc836f2cfa3adc75c968d05220a147118eb1006a0c2a14bc2971d6e052475f82a31d9219f419a81491d7e06f475580f506120c3475a8ebb06ea1e442c74335837a3aac19a877f0fe50cd60a48ebf05463b2433e81bd1d5607e42ca80af04ed0a8e14b8eb7037a3aac0fc81491d7e165405780f5061e21c47eb924d05460dd475784151d750a8e14b8eb7061e21c40de8eab03f2052475f8595015e03d43fe81711dc60a8c7114297ad125a340de8eab03f2052475f8595015e09dc33e8ec91fae06f475580af03f23ae40a48ebf0b2a03d43fe924d02e20dd4ace8eae84ef3cac72e847a832b065413b8ec92b7a3acc0de8eab03e2020c0a48ebf015e03d40108011061e21c414b80c7260603b40788e231d5e3b0c0b885031d72485c1ba966a852f09dc76481bd1d5607c404181491d7e017405784ff0a3a1e0c7608ec710060cd20cac2771d9206f475581f10106052475f805d015e3adcb4681950f06200c14b851d1d823b1c19ac4330b2a11ca14bceb72d1a06f475581f1015e020c02e81950f0620f4ade8eb30ea63ae41ba8ebb06de0a5c0da8029003600840088ec7066a1e4c0a48ebf037a3aac2ca82771d9207c40148d350e4e1cc4318862f0bbe178c76084cd0d0e104475787250c72138c761433582923afc0de8eab04ee3b2475b82970ea60dbcade8eb306ea3aec76385952d1a07c4057808300ba06543c1883d252e481c07a83350e4e18c42f1968e866b0044206869107760cd23c9c40d2a0a506a3a9c1491d7e597c75b968d037a3aac0f8808302923afc05780f52986493214bd68d04ee3b24ade8eb3037a3aac0a48ebf06360c5475d8eb506ea597c3c94277ab7a3acc0de8eab03e2052475f80af0cfa144414b880b1d6e5a3413b83750ea63aea405c29702923afcade8eb3037a3aac184830d1d6a3aec11c837522523b1a14bc1491d7e56f4759867d037a3aac14b968d0fe63adc3bfc3752cd90a5e0a48ebf0a2256f4759867d037a3aac0f8808300ba02bc939878323ce200c13b82971d6e1dfc9c68e23002a001423d814524210a5e0de8eab2b7a3acc75c81491d7e14440f880af0106017493991e70cfa0a5c9c78eb084ef052475f8511037a3aac0f880af010656f4759867d04ed1fce0a48ebf037a3aac07a802100220324a1180c71d86145476388851d811f06b469670832b05240ca4793837a3aac04181f1015e017493993270f81103e2078eb68ea70c341898eb71d6a5a349f0414fa5823b0a0a4c029029e052476184911c46121475e8037091a06f490584830b0e3aac07a8ec703f2052c8c6969682933b1ca1181bd1d5607e428292130052053c2418587037a3aac05780f50292052c3a987fc829305241b781bd1d56482c0b884871d723abc75e803706163acc25bc3752b390c2e05786251d6a0214966414f837a3aac05780f509fe146c28b8ec71d823b0c0fc80872846053c3fe954b1c46124c905414f8a2e3b0ca1181bd1d56017427f8ec703f202bc28d8ec1010e20143b08149028a162c7628487092a3af49138e22829306f475580af01ea052427f851b0a2e3b1c7608ec303f2021ca11924d0b16124c7624149837a) (q (ReplayFast.packedGroup 6 0x29d674686d294e30414a484a6b876209fc1fc95e093b7293c5ab8bb11736538c5d349c787ae0f6c5758adf24062b72177c69b05de14749c349159922340a44ac69f2795223601582c5062a4e2a442c6a1057a0bba43ac5290d8121c643087d326da19b2435c4510cd5202e44d805112f905fe38b817f0f3222621d5c34507564722400c6cd0add1ff635182f08fe72cf4596852915f51e46a0887910b8a171c64347c580ce0c64a5647c1a5764bca3dac71b08491e46a088791198d1e7629d91848f2350442e18c8c8f1f3e8c7a4816d1d1d1e0e3078cd48eff32e430c8cda8ef7337465d8cf0873f1e3c54e8a7f0b6a2a320fec77b073e1c2c3bf839b00ce58dc0fe827f04fa0a3c14a8289211e1d3c11381cd039625f406384250a3a1c6ca3187830386131c0168057093e118c3c88793ac8e1e4c78e817b1c911e4e0ba816f1c6d1e4654a911713aa1e443c7c78f2ace29da3c8c3db14991e3e2e08a748f0f299c53585c114e11e0e12386968ef70e6c1a683510ef607223c0c6e30dd60e7a3bdc1fd0ef51dfe1cd877b851e108a3a7c7431ff10fb617d83ec8e63199489746318cba271a317cfbb1ee1163e22f8fc889df1a8434a447b87ae542223bd23d04720bf4158440f87c20d040a285bf25ad0f0e2db94a2871b0f645b04385ab7206a21bfc3d718850cd635082bd0d350c462618e38854707f482181cb2c3d0a4635195e2850b1ba4370839c84ef14140fd880484eb0c6c92e427380c61284af2423f81b20e120a8c71d03c9053e06d8ed4829b1af428e869a82930264a95401189d64852006c2731d7200341818ebb05ee103a006c151001a0044960837e80230034aa5801102a203ccb2f8630802300340a880f1029d0036006954b1c46004475581491d7205c495e4149801a0044755954b1c4605243b3814d0f5a3abc0dec1eb249d05362088eb882930544064954b2b9900360088eab02a20324aa58e231d7607dc0a68eb701da3abc0b8800d029105360a880c92a96388c02d80111d563aec0fb814d246a49544028761001a3acc1ba87b4801b0034aa58e23037a00d4758823f02a202dc14041bd80223aac75d81f72a96388c02d8151019205344028761037905360088eab1d7607dc0a880c92a96388c13a8eaf06fe56f475983750622053424f8ebc84eb552c711800100223aac0b884ee801b0034139d5bd1d6506f6aa58e23096e0542006c0111d563aec0fb81510192552c71193d106de00447558ebb03ee0544064954b1c46482c0b88eaf06fe03b475b814d1d7a121c75f8731000200347bf8e74829b00dc3a992cd0ec2003490482728023054419b8010815f18e431740118522004475f8ec70b3e3b14aa58e231d6e05347598151019211ec3d5881b015e3b0c28286350a5e122491f8ebd1d820cd43a940af8522004475f8ec70b3e3b14aa58e2302a203240778eaf02fa07bc0de40119d6e053475982f70522161c00887610ff2482405782a304ea005423b40af8522161c00887610ff23adc0a68eb305ee552c0a89209015e3b0c079850308e60054139836f05663ae2008d54b1c46054406480af002209dc90c815e84ef3adc0a68eb30522161c1b78ec705ee552c71181510a1e09dc0f78eaf06fe59543da8007207a1ef213bc1510192552c711805b04ee0a8c1428ec2829b02bc008814d2c9e057a142c77d000259520a6c1691d6e0544064954b1c463ae40cc82851d8a3ac40a692ae85230a4475f80af0022059c0b0816902a20324aa58e23256259943b04291815e00440b09337015e00440b3816102a202e4aa58d3505220dfc1c64291815e00440b3816102a202e4aa58d3505223adc076838d83660e341c195408523552c29180af002205840a8831d28f203ca0a8c1510b1e3b1a0a8c74f1d8605441488ebf00d20f0cade8eb305ee552c711968d00221dec75a877f1d7a00dc3a992cd0ed2021c3e78ec10a36031c18a92f51d911dfe14884891d7d1dee0a883c32b7a3acc17b954b1c465a3402d8085246a552c71183c32b7a3acc3a78ec324a21d4c75e82911d7e121c23d4753806e59523a7c2910c63123c75f41519d8e0f0cade8eb305ee5a34aa58e2302a218c41888ebb05223afc03480110a0a144c2858ec31d923b0418d92208c630a4475f8ec70a0a5a020a8c2911d7e01a4aa58e23078656f475980af002205440af836f1d8e1414289850b1d863b247609221062a3ad43ce92090ec239fc2428ebc82a302b41488ebf2a96388c1e195bd1d665a34057801102d205440b3859f1d8a3b1c23d87ab1d7206440de8eae88d3064c0b042a38cfa0a8a148c2911d860f0cade8eb305ee552c711968d14120a8e1518ec8852311a41e195bd1d660bdcaa58e232d1a0044b0b82910a063b243188eb5062a031c0328eab0e9e1cc4043968e8e63016c4029235259a1df43b09255000a4ac40a282728c6356f4759954b1c460f0cb0b8ec908d20a443188ebb06361cc43a783df1d551cc6ade8eb304720214281954b1c460f0c17b968d00b602bc0088805246a1df43b092550b0e4ac41398169028a1cc2318d5bd1d6608e404285032a96388c1e182f72d1a016c05780110c62201491a877d0ec249542c392b104e605a41ba873182c23aaa318c5032a96388c1e195bd1d660bdcb4680af002207dc755863104e61ef490487611cea) (ReplayFast.packedGroup 6 0x1be4915519fa2be160a897d12f233d0e7e3c8839e8fc715ac2f543ef83e60fbc1e087e3240e06ea22bc56b0082115a4f2d15f13c915862b0855f00593f4e88c86bf21953dde09f81eb1eee07e47e9537983d637429b6d3ff0ff5458e28386bf0a65450639f8f130ca609d43274801904a200272cc3350a3a3ed2669d16319fe334c2da8cb09c83450472c81eb1c814d2e350866705761a5a99cc2bd265d4cde2d991f7281d3b3e8ef8ecf034148c60419230a613162c7d9428b8a02036c14593089413032c50453359762188c5c85329a9ba33da779c6ef1de54c9e1fb83cea373018c02391b8a62f048c0ee5303872a043297fc66509961a72968c50725a14bf665a85c31a054bd626485f6a5e707740f286012c31463e8c78fb2a5db00cc069817700dd4ba604282f5246939de88c90512226441473b9080a5c3149401b93a2a5af1d049d252c988a2529c43552c180f20aaa95ec667049d4aee37e86130e5d4a5672a91dca51b14a436452878b824c4a941c42f190d49c6af6802d0cce4dc2934c51d099938ce0b98e32a4c7020c2f1850b2abd497612e8265005941a62e29068a49f0c0c17f906ca49b03f49db523f821259da2cbc54b0c46165a917c3e124d948ae37d86f517d1486ea458707180548666488cf284eb03bc13a485583d2215203dc3b900f5485e01b810e89730c0c25c52138a1e59fa905c6ff297d44ce0429132a40b175cadb41b783e606da8f3c4d12ce504ce2ec8132a3bf140c292446983fe11a28e6c6092af93f461db93d69ee70eb47b9482f80623f42414c515105105be0b7882e8f2f16243cb4f518bfa3d42769c0811da5472610191dea37b1c349be51af86a257fa813c6ff2b452a0e5419026a35705bcb07519d8de2564a872c6f521c920fe34a869b0a3e20fa8ccc05123793ece0f88fb2a327087c21150fb8a16134431c941d2b2a227a742c05104d51cc6032824101fe014401691a5040e0f1c980873102c139de11a938d24121d843de88030cfa144414b90fb08ea001cb2a84a31d2139c673b8e711c621eec7425043879602d405b961920860404a87518582e64a0a896c4510b8246aa2f3c63d0bce148c25794a8a25351a438b503d8cba5544a41886aa03f186490d4faf8e823ebc43a5011863a3f5a7fcc33712cb089c215459987c251f226fc14509bd16062a286f90b821c544b28891111e2264412882d10b639ec8cc8599059e18f402081eb02d6047406d878925fd137e1f0834109bd04ce09984630b013f961a091b4881310241e94fd7a45e1c4a7e4c547262617a408995569ee31a9c8b446c58e5a467436242758a3209d2797c5bf2b493cae32e8f1d88a2528ca41866a9e17043431283ce9dc7407c7d481711d293b5616b80cf23253b260f781ed11453b1e7e68ec58d725212761d5d50992531c0634ec18c02071ca8b4ebf991e17145474ebd8d361a5475dc3150d793ae635386309d6f18242be48ab8d4e516445586829d6b0b0c1274eb3a00a3e140b88e72960b1a9c43a46a98cba21aa342d09d03510eae3428633075617043549503160e2ba635394ec902b0fc41a688148d5318cc4ea86a9075e0ff4a0946a98756170456686332af627543428ae90d522ae2574c6fb0e26225c3ac83d70d862b6c35283f70e791aa61da8223025a421a1d5c3ab158a2c2c2da8b170c661a1459c86a90d4a1b0c43c916707ae2ba4582950328e222ecaf84b05958a2c5c38483d71ed62ba2354c3ab158a2c2c2da8b170c661aa4a81873d07ee1e8e1eb8ae88d530eac5628b0b0d0a1aa458585b5162e18cc4ea85b316091aa659c86a70dfa2b5419d8b330cba1b0c43d8861110e159433543ab961616d458b863313aa1a141da83ab15aa2ce438287a31d62540c35386a89d631c24a42422d845a3aaa3d1c63313aa2c2c2da8b1707562b5459c8705076a1a1435286a980fe2ccc36186a90536577a1d5c89b05120eaa342c5b30d0a170431989d50b6a2c5c3d18ad5160b056403f893e8f471a1431985c10b6a2c5c4ea831d07722ccc59c8705160a1e8ca8187411c77088c21549178e8246ba43ec341110d1aa632e887b0d5221f23d1c5c116722ccc1dc807f0b6a2c5c48b891b063a16cc31986a70f4651c4356872d0c3e57c431a83dd05f21564318842323ba4cd42d3856b01aa061c2478e3a8f4719743d14b058c6627542d987092a061b9437183b900fe24645828ac506760f5c5748223084606c41ee813f208a57c43ab4b0587720d9c1b4825104ce097c4c8812507ba11fc454d4490845218e2ac90648d0b18cc58589d5160a2c1c2dd85c700fe1a123d1c8a711521aa6430886324551a164ea83b90cba1bdc18e94bb26ea52d41288043112e0aac429826d0d061a1435286a90d4e1494a8187fb10061e8c91e876b0c4a438c0398e7c8a63140c2984777807a114c3bb808c9d5f196c36593390d2d3ab681d904906ea3de2755c337085539765df83d718a1395e09c857b29fd394e2a286f923a1222628188889c9305e4737485582ee2152711c5531fc934d6018803b007a39b2678c365237533761d792c899b70ed4b0f48358b9220d441b87f90f5611cc05680a3042517ae28786370b1211cc2f585c8821f043c320461781f2185a66ac50b239932e606180b50a81321eb2a8503277529fe0f0804b03bd29de028804d03c5))) (q (ReplayFast.packedGroup 6 0x22fc1ed88c2876b006400b83a9004204f405d8331063a01a40328063095a1e4c29188e1117e236446188dd0d92095c9ae90a28753005c30583a929ea0ed4a0b88692b7608f21dac2a501750ea600b83a9076621a4add8a0c8753182c00b83a910d2126c84b8a0c875302ec09d834385360db219ec305141108b62178452802f08b405d82a528923c84a1582230686005c498950112f108b605d82a5289211c4790833d00ca018c2e0822d11222094a158223002e06a4a8081130ced08b611691bf0e2213c437c89d8867b02ec198891907520f6c4a941338e820cf205fc6ef0c061a847a340bb817612940328063127e04cc05d95bb017e02cc4cb823d0a821d042d688bc826704cc1d980bb076a126ca0b43b581764c9c23880630766019c15582510a46019425283b50ae64cdc31e864504163eec8fb890708561d044ee457390ae216443088930e2217044da90a3136d02ee05d859102670ecc91d40bb8b221f5c034806700c611c405d84ad089a0ecc1558251076a15cc22f81330bda171c2dd88e111b2234446e88cb0a524f1475c88e88bdb0194031871111222264430885b0ce6280c46c89a11f764fea2b9c3b308e20ea42b988cd136a171ca6c86728ae7019403185c10e22224443088250ada15cc36881130cde1e4c46c43b58de64e6c34040bb893e164405d83a9876a50aa05dc0bb0b220ecca0b40bb80c616cc2c887d700ce177405d83b3055626d44db8251297502ee3eb85910bda150c368854707521a041d980ba90fb48cca5340bb8de24f9c96a949f075202f405d836706d2094443e8601208a274420681cb084521f68b889de8bdb0ea434085ed0e211a0637d86f712d517b6448882525aa55da2c8c7d70b221a041d689210df61c4c4488825108223941dc85b310d224c4a1f847101fa17744ba844d1286251c228865d1256257443e89250d3e4684a548939095e51b42f6895892bb01a4032895c92eb01a4032856d12bb150c2d848e580d2018c256844d12864dd44a3468180ce018c1558251128652ec4a345918fae1a04033806500c616441d6949d05560fc412883d7131916462c8806700c623941558251121f259ca5d896a91cb0a7c1eb941512b9164647283ad0b21239603380630032008c13582aa8d031f5c472806300d212b422686fb0e2622444ba890f08be18344c487fd0d46094414f89a50d0248ec2d694b31369262603380630032008c13582ab07720f6c47e85c5117d243e4ba806300d212b422680670032008cae1860b131209ac48782ab140627fc1dc89cb11b25284a3c49898dde26f24bac06300d212b422689752b861bbc3058989137b1a844d2d1911e8e265e8fb80169313242c487c3db26ea243a4bac06300d212b422686fb0e262244430897512160f6c9de890e92eb01a403387fd05224d7c128829f0d2251ac88290810cfa4462472c7d70df61c4c44885b310d2218424f88e5136a26dc1ed90a311fa0944a0a897891cb1bec389889110c2019c0318019004623944ba93c904d60aac1dc890292170f6c48549038df60f6c45f92792342240a4bac9a51342428c1ed825111ee0f5ca0a897491cb1f4c37d94c511ca094414f83d7292648ec4c68119122e50dc46c48e5899e019c031802100320aac1dc88d9027a49e41eb89df1312505476048698bb250723ebd327140e1f5c12893c3264e254ca0a93d88faf4c9c4cb83ad12de0ee4509870512a60cec47290a31f7e21a42a187d72926044c08c89bd283a56424cbd32712a602fc05e806700ca018c15582511432281c50990a310be459c9cb896f07ae265c48b8a1d0d7a5374a2c539780ce01949cb532780ce019403183b30556094450c8a0714264c9c4b79397a93a4e5c1ee899114394c9e5098a1900c6019c1d982ab04a202fc05e8065264e0f742128741143a1af4a6ec6a72c5e3fb2993c3b3264e24640338063055609444c88a1d122e0f644cb524d8e3a10aa91dc74324750dae926836aa98704ec7ef86eb205908b61168710a97f397c74986391d1d4b56034806527c924d60a181fb25a919de8108677126952b63098fc8a94f477ca4184350ad905ae0b8816b1a2951260328063045e176c483542b80ca018c111942aa64f019c031833128913dbe1a393268bfb17f47b7498d931252ec4c654a18b9e4f12a48d2090ec239d2a41c50308e54f5e2ef84cca49b1bac2c14a0da49a08f24e5c0bf017a283435e86a727ae47dc4e554798b7e272a9ebc06900ca51749eb85890b163ef2a35d24313fd51a622685231d711ff604d87fca86f01a40329437002d47c68f88fb2a893098c155542b825a06a2a11c1ef042550762e785d704790e961d28fa4a82f04ec81686eb06d1503e32e9520a7a715149e953ff912a4f863739064a7af01a403291470b2a3f2a730c2271cc14f4637585611f170b0c1ea4a0180a6549a1e6c6ed079a3e2a4b0c5d9026508b637c86fb12c104d61dc822c826704d41da813300c601940d7413394021bac1da93d10265279634a869b062a3e2a342d0dd0d0904ce099812508b627929e8c34914014f2e3058584a77755ec58885b716054ede269886ca66b542c99a8b9c8c9f1c64390864e9de34edc77f80dd1de14ede06780d121914eb638c842aa7270f5c56d538f99ca184c67a5383a90a1032145c63905154df62888478a457) (q (ReplayFast.packedGroup 6 0x118c22d88dca14f04bc2ec88b30aae06ba71ece3d214d3f4e7e983d907ae2aca845d09504ce097c84550bd8dd6169a84bcbf30b822f8a84ac36706da04dc46e508b804623741b4505b840e16a282bc21b0851277e57189dea09330a42df8a5a97cb1be437d8be4a07f0f5c1ed8ae4a0472b041ec8b649fff0ee43424ff1ab4e2b4a342c60b0ba204bc11181e50d0a077a5abcb5707b62b5a5e7cad307b22f3a7ead40517453f4e5a183db15912b8e1eb83db15c53f36026805103c933e611081e499d30cc491d4a7da526327c2e38a7c8fa733e46748d0c86bf1c5444888250fa651ec1af4fbb87f20e6a7bcc1052a613dbe05b80c50a81318e2e085b718c505561d783fb02aa0e6a793cc170b76306a790cca30b76323a77cce911e9605dc80d4abf957e47ec6444a79952e170453c4ef388b62382763c01b01393b0e9948cd89d834dec1cd4ebf8b9e1544a7a917d20dd3ab610d860103824d9a755c559298d3a8610d84269caf190c34c4e478be61c843764405ab12326a201c403080a031a1c3c345070e058407f83689b1b42542bf4d6d8dea184c8cd4cc99d7e16dc2df8a80951f35b466485c7151d35b62dd958094d70dcc61849f3875a05642ea807f14d601ec4f9821f018e1204a464a9b8c321602545ca8b198a16fc54d4a8b8b8e16ec5454d698ba656ea55fc5bf0b6e29e2538c3d7189528761a8963c9433176cadd430d875a1d3c91d830d14270fec506c883287d282626485f2940f01fc09785d92451280e094802c93ff04a44a949df96c60f6455f49dda35e582a4ecc6eb1f85265e2a38996846308c475549cb9fa6444a4dec93523d126ee2a488fc936f0ee44d049b5813618340f04757828a188c3ab49b1866226963a1926e93431d0c9aa49978c26179a337c60d0cdd263689a91212116416c7e39126931304d4485436b8d3e3bca134c54b272909862c1836b0aae15541348261005925e60ff816492eb06fc47c496f80724e124b5c96b12de134c2688ef892df43dc26b8efc92d73bfc88584d521f1018e03181e292cf00d4036496585f608344aec20f23b908667239012835f06cc0d7821902cd256609d897c921f0cdc48742a387ee50c47b783470766245ca808a11065e0a8a00bc01727a1254e00b919e929b005ca2b4561802e15824a4c017225d251e00b92709287005c8cc493f802e497241fc017107d24e600b8ec284eb005c13a4931802e3b1a495c0171cad249600b8a708293005c0a44921802e488248cc0172221244e00b8948832b005c0ca4407802e101a487c01725f1242e00b8fcc9213005c4dd4903802e408a47ec0172a2123e600b965291ef005cb2448af802e22ba092c017024923be00b952a82a7005c0a94221802e0882474c0172c21239600b936e8a93005c2a448e1802e579246ec0172bf1236600b95ec8453005c11448d1802e4b6a466c0172a09232e00b91309193005c9b548c7802e4baa461c017229d22fe00b8f269127005c75040c7802e031a441c01722d500b600b802c90d3005c8af4867855e3ed23edc65d0e0647aa3ebc38713f11e3e35191908d9b1b4443546cb88a244b436586cd10ce19aa340d4c51fe119de2e285ac8cdf026caeb81e3095e539a317c01725ba10047e6965312c9180e084925e8b5b5314a3a4573857a536c19a44f1802e071c98684cb22610fa61f495b288e3114431843b5802e15844d8802c87532424a57868b11f10d0e37682af802e1f6a137c0172282443a11ec5fb0ca505ae00b957881fb3dac37185fb04dd02f61dc84228177220c43a40b38d3e45d483240698d421c92033c03701a64efa032c1c3262d018eb1681e480b3117475b402580760b4411b808b24f60aba011c017026e57ea010c0ff02c10066afe8160802f02ec14d80bd00320ea401284670c1a005c0108023027a0ecc9ed80bb00ca018c1da849f00b218ba011c0bd0752009400c846700d2019c01180bd01761834a0484f520ad01a603393af0ae602ec1d9834280cf008c05d80bd0752009400c866f08cd016634f90d0804702f400b86f1004608ac11e849f0b59008e05d8331004602f439086db0e3e02cc80781e50022016486b869a80b302cc05d8331017a1c840f280110de2005c033806500c6527402c806901fa05ac27840fd9a9e36341ba88c680d3006437880bb0662008c135806700c601a205ec0bb054a02f2034cd851a3a366c01a8f8280b301a4033806500c601646b68d5f1a9a35ac68b8d69010e1424069803302ee07b490883031ac502f605d80fd08e2180c14d80bc8cdf108445e40bd81760cc405e806700ca018c011836d0e8e3de481d8e6b058a05c481f8fff082a072c8248ead26463f52301c0fd01760a6c1da45ed85a23b3a238c0fd04a246541d48471002e17b496a85dc8bdb11c42c8c4a5287d11c607e8251076a018c1b686f1075202ec032862f082a108411590bd0d3e50321dac74701760cc400b88bf07b2232207ec573076a129405d829b0b66006400b83a9004204f4198831d00ce019403193af0f1e1054115839b08e203f42c893c30d021c4444b87590bda180c4a689470d861a9c09989588c070ea405d8331002e242c12b891311fa14a448188f68bdb24844b3825711dd164603280670176006400b83a9004204f49d7841507363ab4487896e8ae702ec198801709e3) (ReplayFast.packedGroup 6 0x86c11385a90de611fc2c384230f36072c2d981d504164c94216811304a212ac144849f094a56ac727844b21a6224444b8899095e131c43088250eb2216c06382f3059621f45e48fa3261a1fdc35f8f9697932f745e483d90c8a2f2a3fbc6c10a0a2f247d487f708e61fec3b78f0520c643fa5e4cbdd07b249c45e98bcb28ee2f2243ecbcf17ca332c98642cbab56226442d888f22ce225c3ac8891104a218476c82510d4a1a447698cd10d861b04165930d0c7e4f345f942cb81ba25cc28283d905960b6491a927110fa3ba2668ca2717ca1cac665d0a30fa532be1b691169923332c2114bfda5fa2ac25f2cca72626338a5edc4c90cfd24565ff8914964732046828d0b259232c2587d0a30cda49ec6574a279a1a428c6834915a8fa24548e893130da219b4670491597b63274b228c9290ff0a6c09b44bb837e12ea262ceab098a57ca3a3cceb262632b225dc3f528610e963bf8ced0c1e33421a4c77f19f904de1d983670dca04dc03e93e706910db664889152432183c66b4349874a21fc37883b306da0d9c37286e9069204dc8dc80770dd612ac14a84a90946125c85e844b21f20e7c35082eb0d2239da1d2d0f907660d9c3728b0f113647dc43f86f106da1ba41a48137237201dc03e86eb0e8e0a5425484a3092e112c265839f0bba044c25d91a5111a108c1d2809d0416289c56a8be717d62fc43078f16944f56ac4488899104a216c5ee8f170ef60f645e293fb179512ee257839f0bba044c513860d21a612ec7998e76944f0e7c2ee809d1dbe289c5914b0f87660d9c09b8077095642f243fc2a7026f0ecc1b3889b06920d2c1b6887f0556043431282810f6a04dc18c9326944f2f9451391d10a8a5354587487f87660d9c37283490dd21d1c197833706620b1484a93d910fe399423e890b22fe1a7243fd0f907660d9c37293d9113647dc1b6834b0e8e0d2484a8137066e4f9c1cf85dd065e0cc419b811305020b1418e86e9266e1a7ca0b88e90d3a1a948bf924b074a21fc5eb8bfd17c24b245fc487fab56225c43f8bcea82f1ba437584ad089632e449053d98766226c197836d06ce0d2c3a3834906620b1484a8137066e1b9437486eb08fe42f424f941725ba4c149ec5417889624e499b84c709821c6c39180c7013a086cb0d81e0a81b2cfc5958b0920062c82591cb41165a2c8c8018b0aa7cf242c3728ec4a7b716ac24985b0a7b3242c24085b0a7a32ffc38953c5855e4cda9e1c69f266d434e21187b503aa13f27d1cfa321de0dd483f50758b6206342d34219a1a63e7483a821928014efe8a98ebca75f0b044a6539b82a24bcc2145397885609d42124ccb839650c2207cc471a0e2a8c5fb840f19951d5e1f083410ead487e92b869b0e36487c3da5393a9560fc49b7ce9d0735441634f8eca898b13140634ecb8c1213ea0bad36b220a05d47cf8ecb067a3ea2882cf01220a0cf488c536ba10205d47c2535d8d42518a9aad67b259a032c77f5337829a1a5a994c31505894c9e15786969daf032c0698ed6a62f40ec77082d120d94c368798fa706ea420a662cbef084d32ee0198031001908c63a182308f0708d476a93aa8ef71e0c6628d010c461dea3c1ccbb0f061dea925c0c524954c2e07785408cd7114433552c98cba4b2297cd4bd0e254bae37c86f52b814b6e22f85fca5ab2f1c5e58bcd0d962f1246acb47169a1b2c5a2466b90c2209433586d10ae11b3636688d4a3ff14a443a93fb101a1b2472a82fb03de47fa968c5b70d0119be9899405022619ba95dc547297144d689a8b7f0b762e0a949ca3f0b82291293dc6d123a149c66028529183549be5c1868116e52f765669313159d2f6e5ed8bdd17c64aec5ec525d889a426a91fc2fb12b94886303930aa17b1b9485e847f11b9486e31282aa8d63032c35846cb8b821b2a8b1c0dd22c5484637c921a8b2f1bfc2cb40af8a0a02ba10ac0db042922260698888a3f71d0cada4f798aee3de28e6c391247d46f62aa91cc925715d4495477d80c21df276ac2f71da90bbe1778696a247016c8914ffd805246f2139c31b1ff9012602482729f830bec96846b1807a1ac2425c1f5109524e62ac89388c2f05ec30b4e238bfe388a797c0d92cb5053e0f7814e815f07bc0574aff8ba63f0210ac1ef0429289e57f8acd1e5e289a8fbc9fd2c96058a8f5d25921ef014c2334fdfa98643dc7ef46d58b6619641cf43b7828a1b548da4125876e237409251c397120f5c61051af87b20f6c5b3519fa33e2ae41ec8b5aa33f0f6c9c951999106470a8bec5d72b75453e1c2860d229d19be226866ea2eb22ec64a4779a626263c3bc92d2a2d7082c96b515fab16563a1c2c3b904460e12756c0b51d59453e11196390352027486e81350e3a545a0b5c5c116550496092802702d526263a087091311435617190d497df50b410389068263099c0984bdf97de17045ef5141969a17045a351358b8216dc5c849b7866226da898c74111ee456a897c519270544b65d685c11711449e0d980ff03613b0e17b8324997f4c4c73d8cbe996f32dc7614bf58df61bdc5fa4f219e421704ac15121891a112a661d561164d1016a59840497cb1bdc5f2477f8efe184c6614a319462171c59450f9876643e259acb3507b2312a888ccfd0b8e2aaa887ccaf0b8233f2885d4b7170d29e68b08a78a1f304eca0b836921ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21727eac6732146442c887927711220f6c438856b160d2cde32e92ba8abb1c340ad855d0b550c5618a8b369fa313247a84f878d4a3e1a7d4c6a522d13e8e8d78b148ac31c342b04f978c16533a763cec729353c9e115860726cd26861d789a09e2f086c4d94f09a13a0e1277ad5011ed6073c9884ee98e823a6a772c12303bd3b6e2d995ba9db30f645af4ec18456181c0ef874307ee4b5c0df890f192250fa755c3ff1105398e24d948898ef170463b4bdb9d560ccc3008bdb127223e415c82ea9c9f0f5c56f4e31961250145904e259faa2e22686cab707b22d621c6c38d157934061ee92de99fb0bec06c81ef23b933b65c49313174516665be8b4516b216645bb4cd182ae241a0c2c5c1030916462c895ba9997171434042ef85760bba65fc8d109f916fe2df90469923146439d4c8f897e031a35dc6bb0d72031a419c7071065321e43d8fae9903013486a4c6f8b8e584a533cc9d0d0231c2467c8cf23fe299a626caf115de54945124c2fa6a621d2610c5c514b51d7637d83410eb92f9661f8c11188e1b2c6104bd3982e16b46034bcb979641225e8cb0b162e16d45964bcfa94a32a2419c8332a492f2e2e385bb14ad2f263a084110e7528a658d9313160516fe2df85c70b7628a22dfca2d0b7e2c4259acaf10d022c0205dc0bb27f52c8e29d9178961f1564a4f4aa987562cb254fc27d04fe049a513c07d01e5110e221802c942332a42e18cf491bf17f424f88de941b118c2fe4915891a16c2458c4c70d721a52454cedb1dea38c47728ed127e23c222b0d36f07a1110e2b0844285970abc165802c91274b04063488d8dc621fe251857c90fb3c9c2db85c11851217637d868090a322c41e748278d3e501a408ce550c3a1d7a3fbce63202640e4804902b1c4a58523e9c44d27791dfe5398a810d962a7a13dd4c7018d093e348814d04f6093a3a5c5610be91d1ea8b8063013a02d40e4472f98aa0f645a044f3838e18042af84cb0bf113beaa68d008977161c643447f8cca0b2e44682ca874b02dc05c86bc83031c4444c879903010d261d2834888fb328c64794f71931110e265844a86d311041b443b388960da623e8ebc85471a7c71c93290d29098e61783d9162d097e5568aa920162a92092d61d260a0f42011c023076604943a783ff0802283209bcbd107b22b52098c6b90e7504960118741076604dc09889f5026a049412f86e514224654131802b06d1098e3a0847e84bf1994015890b08861ae426384ee826f008c3a083b3026e097c131908b1ff20a8c221cf6b25ba242c8d28442854712ec30d82a289771d047fc847f06d31ccc8d2836911ed11fe14d842488871ae41b4c4c70d390d2e384874a862b0eac594412da512339a011c12d10a2008a096c023026201fc1d98fd1044604b4843914e824f0b1499b40238766008c3a181270e9e08ac1fd83f92331049e01183b324760cbc11587430de2049c25d919884cf07e47f54127846248ec19887430e9e48ec11586072b8e42bc10281e126d213cc32a40238766008c1b4834b026e098c4be826711ba1ba4b0f825f062a46949258f33024d0c561d9802312fa0da41a5813704c6099c46e961f0536108c3da9325044e0c5426584c1013a018a093c2cb25fe4c9cb0c95188047008c09b83b3024e110c1f884bb19220a0cb044443826e044c01181270276110c2ee839f08fe099c157826304be46941fc83dd04ce09441d993370e460ed465790e50e22223c8b38891104a21843978747197e2c3c6554747914651f43bf447f87660a6c1448ec10845110e09b825f04ce008c0938363055e1bc44a442cb898238e20c2c5c5153d008e09b826704be11fc01185612089008e09b826304be008c23f84bb06c63c2c1d982cb23ee04ec43f82670de232441f986650e1e110c92c8449030a1a7c46894a8830b0e7c2ee81130e8e082c0eb81cb03aa0e8c1ea8689222e0e7c2ee8a9502ea06123a3c42b0e361c7434d8ebd079602e4ac2418586da56ac0c2889888ff1bc41d9813704be0d8c43f826300460b2c387844908fe46949258f330d3b199434e447f80461ed418ac66506290b2e09b825f0046099c49282cb08fe132cad9447f859604dc43f836304be008c33286f104ce249437686f3024e12ec0af847f0276044c12883b3192216a4332847f0b66127ca4a84af0982131c3e9854900fa089c2528b2301e61fdc044887d1eda204442e88270e8d1f4e1ee95ab1122223c430882522ce1cbc48a8b0f19ce33dc6559321154d1cbe5f28a2721461f4c39742cb859604dc300812704ce097c1da42cb826e099c12f8925004611fc43f83b3059622a498285a8859704dc133826304be008c09d887f022609441d985b305962cd48d2924b1e66199434b869d0e36472c4494b358b66249423f81130f6a108c105879b0b621b841288893062b1a5434d8315243d224e25784c1112633fc6588d05190233bc68884512149224e3fb887d27f6215c43088250e8d21f66418c6f2006317a3fbcca118ea33d49648cfa8e8f1d1c3fb90a315491fde3a390a319ca33d49908ca885971bc409b826704be24941b18127055e1bb4379889308fe43e443f811304c609441d982cb07ba4c1492591a51e661a7425785a90b6656ac448888f10c220948b387f7122a2c3c59a47f7a81a2f941ec90a318990b2e23f84230f36) (ReplayFast.packedGroup 6 0x21d49fd831f06420b5472a820d24e6428c35b4ad7855a16441e184f114522b5c51685bf07b6290256bc4f124ee226442d888f105a2b5c1ed8a2d263a2c444068c4d15952c465198ad31642409c58a4ad789e249dc44c885b111e20b444b8759145a553c56b8b71168a28f48138b6e95af23144068ff11746409c5cb4a2d8c161544a1e85cf1b1a116c3a6c74d11dd28a63058a290b6627241ed85bf0aa22b5c2be49c98b66182ca848551139215f2514d277111e20b451483db163628b45689027162250f456bc44d26ea2ca2514d277111e20b45a68a45173a409c5c8943d13931134abf44f18c16071c2788139140217f21e1c3c3071a171c4e4838d24ee225c3ac92611a1927261ed83d714450f0e1e1838d13920f6c1eb8adf15b2400c57349c9871a34347e989c9156a2aec30990b893930f648d7900316bd0f0e93b889910b6225c3ac838d07860f6c1eb88db10222b6457388f1251a203443a93fb01b2187c35791dc878749dc7e98d0d07862ad4561885d93922b021e1c8970eb2224440791af251a0b648158f50855b1644156885d0772088c21384230e3a4b4418e807f0b221bd493b8891112e1d641e185b32452044c33585c114520f6c63b8e4b161128a6824928d16d919ae33583db16061b34579466b970619ac5b943c3a4ee2244412833700fe088c1dc81690b222b5c2ea8385022604ac0c6809d03c2071c1e1954f27aa3a4c7818fa7093e0a6c69a8f8287870f0c1ed8a2887872e445c183c316e52b5e80d8e9105363b24036803520a1217642e86f524ee226442d8ea7124e332c105863f15ae1f9caa74ad79d4e22ec56b4ccb90ba3a9c6658e989d4f1bd44ea83db24213a6656b885c9997071c30092fc95af1bd449392771122209456b83db166a35b463b909b08a254745124c77961214a45764ad7a0922a246b686130a5252045bb4a8994862e0433b8b70924f19fc1ed8c770b5a2c0a33fcccb16e50ab62c882ad02d20ee4111842708461c7418e8337065e19fc4938a8915ad19fe03f85d5210e06c40958157013a078406391c9090219fc262851521ee12b2544c6f502d2249c1ed83d71e9e2b848448e4a855b164442e859125be0ab410592df223e49da156c2ad0b224c4475693110c0249dc44c885b112e1d64ae8815f208e45547e9838d1d4e148c96e93430c324c847d18fad1d3251f40b88a889d4f3f4c753838ca2ab16a47e9838d091e3a9e93b88970eb23a9c1f0908926424552156c5910b660ab41058717223f226442d932925b90ab62c885b310ba4c4475685dd094a447c49c83372882108c38d85dd0b66217498885590c020ab242ec85d07b62e3288fc5910b66447c988d31126530e3484483d907ae47da88fc32f08521c7438d8423018212942c885dd0ab20ab6ae889d102be06d41565059aa6200440a85047a13a39e40f242ad8b661c5c1c68fd3112e1d642ee858705260a7c9ed849f09261b8488f82ad20b21a5c8239088a23f16cc38b88970eb222443f085dd0b0e3f4c1c69059078a42265f2852915b20f6c5ac5059a6864c848b49089224a447ca9c9058a6430f8439486c117c94c4637a838d1ada2cd41ed8ed8a5ff58740af835507a14bf61e883552a7d1d963b2941903bd4bae2a9827a9d8f3c9c76381c8a5bf27541ed83d9159d4b76322838ca5a32b5c5c64a5194a24dca5f9c65b1cb12a6634f86bb15312fa65f990970b76149c5f44acf96c217045ad477995a24d84567474d858623f232fc74106d509a65948ad1162209a458d411b8dea17042a392d3250e51b43bc94050ea203e408d84310f3e197c3a6521b877201fc198921b05d53e1e8508f8726c10c6e18d9326a583186440652bb8b8e28e2338c3f70ce126263a0834b13114a262579360a4f71d8c0394eb586a63ad2938c6f925a115c62288570a4c71a9434a52618b8e008c525852929d629228f4c2fb23d131de1ed8af298c331dc6304c718dea170403f82ab18e209b432e86a70d052e365d88b8d0d962df2908d293235341a42e38cca8bb708bc1dc874300fe176c6625129970e40248944f2d972e2d4c8d48a4a871b3cb41c64eb58cce3ad23a5c6010e950e1e103838691631994458514f8b0e484202cc55500b11c1e1dc914e876f1c1c1db406780b6019a495c12912551e8601187a0a4b307d493149f981b649821c3c38713f1407e37f901e8093116c02451938772464a90fc1e103ca0404b0c49318c021a8419991910db224c290cc6e32ba92d262ee8df0924f2d24389889711321d6442d904923ee0f64493892310fa2d848ff8b58a09341245bc4671857a19c28fbcabd156e1b2c55c51d18b6e4f4a8e5c5bb101946e63509415110a0ccc04b89750a92396437482af0386410213dc607141209ea8ccc3d71815465693b88910d9a0f5c60d50f9866a396426646cd90c21b3286ac95712b605a42e892eb17361c4c2dd889711321d6442d91ff1781434e62e8e7b18c925d615e857307a6597428e8974a17b49dc44b875910ea45a45b083e11699332e5c18ccb148942561ee908b8d4a5972824cbad0d962e22823c6a5265940ae2578f6ca0271a845ed4ad787b62b5a805c5c72005231646288c1149647fc522500996ee11445c350038a5235b2597c6cb0d021bec5f94ad7965e2bf43658b0c8d9b1144366485d946e2b5c57e8b0d0b8a)) (q (ReplayFast.packedGroup 6 0xb1c1f28b5906822db437d814316de474432e912882870d0449689290df60cc416387410e1226241a5862f147a0dfc214840d07ba23dc291875d06f203243608e4b02860bdc94a437f8436089c1bf440d86621d0421488f70126289a1f2c80f298a20347c8928d10ea4fec497851319f90c7e198822b136e269496b83dd063e2d145ac8a3d1fca48845b7431fa98a2d1c5ad8a3f1fca48845bf42ad802e1c5c44c885b112e1d644488741055a47dc46a904907b21bec937831f16b20fdc1d4831d26a63f5a1d4c3f70e82510496b891704360dfe35d8bc8863f531494693fb16b60c748b542ad802e0ab45b68ab707b22d64acf8b6f1d82044c72942ad8456005c38b8891298a2ae41ec8b5b25ae0a94a8040178b220ab400b831f06fe0f941d48c6087cb281c547943d089a4dd488843a98b66425c37d8713112210343bf85c70cee328a1bfcb7d171a2ec486a85c7149d0c7e00b82ad0e2e224443083a906fe2df41eb831f18290dfe1d482ad06fe1c5c4488861063d0dfe2c882ad002e0ea41f285ad0e2e226442d88970eb2224440782c706fe20349fd928d1f2221d41eb851303de0bec06c899b23b90dfe2c882ad002e0ea41bf83e48b5b1c5c448886107ae314c18fc6a123720af418f82512b8a15245f9866c87cb1c5c44c885b112e1d64163895b12ae2ec45e090d5101a4fec9468875149e144c4b243a98b221c5c4488017055a0b1c5c683a907ae305443091b9078709448518c7e87531c5c44c885b112e1d645978cb3138227146518be3101a4fec946887523fe0cec289893523d10d6e93b888f22ce1bd435694810d4e548ca3e81fb1fae14b41f291dc86af281c4e44017855a005c1ab927711222184447916706b50d5e37a83a904a2099412e9243089a0d5a1d4c6a106624d74175809705760d5c22d849f11c10d5e434860b0dde160ca1e8129055e0d5c38786ec86b71a848dc82bd0b5a0c7e305833123720af499c8fab0ae6099412e83d306aa244c0e88952802f49dc44787d9112e1d6444886f5055a0cc42c8835b0786005c2d9831f0b8e17041d4840d0f0e14a4a758a7a881b0cc41dc822300fe10ac914871b0226486c1288870875316cc53e8bdf0772088c03f833b08463404483431fa4ee225c429889106620c7c1d490690f0e31641dc822318e2318c1289087022621c21d4d2771122218436691b904a2428c64e431f98e61b3464f401787860d6c93b889110c20ab41988591002e0ee4111842b08461c6c1ee91690d4a486c128866d0cb63ed200bd277111e459c163840d0d02005c18f83dd27be516430983a918d50c7e93b888f22ce1f9c18f8c572116428218fd277112246e415e857304a20f4c2578871038e3d6c08c8a68802f49dc44791670dea1ab444c885b112e1d64448880f298a14a49fd831f1ada082c00b89ae8d0349dc44791670dea1adc1ee93df24da184c462868110223192462d17519151ade93b8891104a1adc62e8a6f023254748698811917631b235bd277111e459c44894c5057a59741e986a5038e428464a45ad84a20f74757866c881b49dc44888610dea46e412890a314cd0f0e1ad82ad066216442d683b90446108c1ee93df0d6e16cc1e186350c6e406403f8f6f091e2fbc82d840c8d6f0f742d68169078649dc44791670fb21bd41eb8be525aa516419d8e4d181e19ae44c885b112e1d64448880f1f2247fa2d6c5ad0786171c2e083d714a916b616383c324ee226442d888f0fb2225c3ac88911082209440786f510220f5c5f292d50676393418f8c0514a625dc08d811913ee30244388bd30b330944809431f8b5a4a347c88875101a4fec18f88ce878746548cc435ba4ee224443086f5055a0b1c2c883c306b646e41289243214640221e1c591209249dc4479167055a0cc41dc822308460f74a2c910b07ba412493b888f22ce5164894435b8dea19fc1ad85c725250d6e82486f50cfe166493b888f22ce1bd4356889910b6225c3ac8891101e16b494688c51f2242f440693fb125e0c7e17d861f12b90ab62c882ad07ba0d6c5ab955d0df61c4c4488897111e22643ac87d910b64b447ff831f07b60ceca89891d167e247c57e8a3706f621d4294928d0b8e050c72a830512ba19121adc2ad07ba164493b93df22d2225c44788990a261d648b3885b06b63ffc1e194271452184c30f866b07b628ac5908af1120a24042e386af251a25749fd466b8c262e8ca2c8ba086b749dc44787d9055a0f749ef88910dea164435b83b90446236c00b89bd07b6249c2d993bb00fe421c0d88113027e21c4335835b0b82184c1bd8bd8924f1bd44938613166926f693b888f22ce4124a2c910b2251005e0e38601208a29fc00b48db82d249dc448832107b6236c2d993bb00fe421c0d88113040e4b9c43890af2b5d236e1ed92771132216c44b87590dea249c1eb88db17ca2b6447891fe924f2c0c3408af2864347dc1ec8acf06411ade1ee93df0dea3a9c49386130d6e0ea459a83db15110ea60e386012ba20ea420c953e8d6f0c841ed83d714462b6433b8ada864347dc68683d90b5a2d6a156c2ad0c160c8409785d11e123e5a190c59115ae2d5c37d87131122225c44c875910b6557418f83db0676247459f891f15fa28dc43a8529251a171c17d8e550c7a26f4322431f90c22df44ad8957158e293c5e0928d0b8e) (q (ReplayFast.packedGroup 6 0xb044dd80992ab6014427e84a51dbd02f611f8017017a082c111810d17fe1c4c44c885b27c213c408d815107ae06b6563815795822af456188ed11d60d6c559415195c22b9c4788ac911ea2bac1ad8ae4821b088c10d820b047e005c306810d09e21c5c44c885b02a238f41c6898f1c9e2aea0a8c7171132216c08dc3db07b22d845b5898f16bd043634f84c3112a0c444818ebd016617dc0e684f8817b08fc00b869f0c1a02f40a883b923b2046c32d86db0cce3c7c5ff810d0e262244430866d00fe56ba08dd24b0d3e046c15185b300fe449c0d881b3040e0f7c09588c30635054600b869f047e05440ab91a682a318342be84c306223cdc2fb411b8d3e130c75e40bd802e0de408d80b5012a0cdc05e815082af08fc5ff87131122005c306840d0dce130c72295d9038a054404c82ae8237005c1bc823f0c1a046c1dc842302ae1b9c8328bff0e2622441a085b300fe449c0d9812b055d055e19783b9047e005c0d682a30b6601fc0d8831502ae136e9dd83db22690c5611f832f063a005c34f890f11a212fca548695089a2ffc35293751fae46bc18a41ad8d3e1834261889520ca24e418885ad0bee3d54463819509f252a40e881ac823708fc00b84db023616b42bec4f10547183438b8891104a2104151871711222104412860d0afa0f642df457d96c215f45b545ad8c1a130c0e085f689b71834373906517fe1c4c448840d89e20d061a085ad158e2b0c559885d15690d06420882505470f6c1a0411b802e0de40a88719047e18341f2840d03be54fc0898027206e565c15184f1047e1bcc389889910b622444208825111e005c30685cd07b6136c1eb8bdd01062b844788adb15d62b7c19d811a8b9b210441285ad0b7f2af45638ab9295a2aea2d6c841104a0f6471e838d0afb2d6ca568b5e881b1034278c2ad07b22752206c69f081a12fca54844d09e20f6c1eb937515c913c69ba9022881b1c5c44881b50d3e3af425784c3081a136e26184af10820f6c1eb8ae115d6405c56f440d908238f41c690171db22aea1f2c69f105238e41518695057e0ede28c86bc82a318340a883a983c20404a98936503910de621482a5084d0dde07f953e86830f5c56f8ae115d652b456d423fa932005a106c6a121f2018c16f869b0d2e1474b064143ab8a152200bc0170286083411f834b06810d5e226943c86831d04198837f0b6656ec1eb8341055b31bc15643418e820cc41bf85b32b760e7c1fb915a855b308460d423f841a005c0a185b32b760f6c11f860b1ffe16fc2a8857d089a4dd4518423f8b6656ec9dd898913a908360a185b32b7608345b985c10b8e2db45038a3c841b050c2d980170e820834198837f2b76542411f860b06ae15442e3857d2b42292211fd14125261bec8d4420d828616ccadd820d0df61c4c4488143002e16ccadd820d0df61c4c44b875910c208fc3058fff06ae54242e3855114921f4c2be423f8b6656ec10686fb226a47dc82483d9159e0fdc39e89890d4a21d433f420da2822d347ff92ba8287005c106834b002e1d04106833106fe1c5c44787d9028608fc1bb83410e2e224415686fb104a0f5c6058c0506f2294a1bfc3b91c750de6a8e811918120d7c128893086ef0cc411589b7134a4b5c1ee83d714a62f1419d91b52442301a11fc20d002e08fc1a5c6a11dd108fe00b8143041a0cc43a0823f06830fdc96b944104360c7e35d965c847f1c5c44888970eb2223c3ec94c5047e0f6c44c885b055a1bec19d8e4d06820f5c60d897b063d0d061eb8be4855b0f5c96a423f866208ac4db89a525ae0f741eb82ad178e295419d91b52442305a106c0170e2e050c1ed888f105a1d041068acb15f21bec19d823f15e60d047ff89ef07ee13c48ad8c4c86830f6c57683d715b20fdc1d48af7063a19747eb86a50e7a4744577423f95960cec37d8af90e2e223c41687d9047e2bb47ff85cd144a2bbc8da814507ba0df44d2831d066e0cbc57b8fd725d619f4578854b0b3508fe11583d715b2567ca808aef07721d6c512420d802e1c5c0a183db111e20b444b87590e8208347ff8341047e0d2c1fb84f106ee30bc13483f714590dde5198b2b16425494a7e8b1486970cec38b83db111e1f6444b87590e823ce41a583dd07ae288c8da8ae115ba1c247d7434b985e0e3211fcad315a208fc1eb8ac88683005c0a182ad041b1c5c44894c507b6226442d88970eb2223c5848acd11f623fc19d820d16060c7e406928d10ea4fec1bb91fe841b53141ed83d715b6567c07e8b01160e53549ca4143802e050c77486a1002e050c38b888f105a3ffc1068b45147a0ab45b98d0d07ee13c45b8952529fa2dba106c01702863ba43a0820d07ee3dac3728850847f4a3418e83a8841b005c38b888f105a226442d81431ffe3ba418f834b09b61f6444b875906f21bec10683411c9a08fc55e8a21101a4a3443a93fb06ef144c49a923e847f005c38b831f06f2225c3ac888f0fb220b444c885b02863ba426d8fff06960f64106c74116c228ec491880d251a21d49fd8faf0a260c74105820d047e1c242148b5d07ba05141db962506ed0de655983d916850d2e5618bad14962d4c1ec8b6707ee13c45d1952529fa2e5a18fc01702860ab611587411ee9050e00b82ad06620ea400b87171122225c3ac888f0fb20ab418f88d50df649bc824889910b6) (ReplayFast.packedGroup 6 0x117c0a882270436005c08b95d72792145449088f905724d7a0a8c01700ca117c0328017022e42cc09482092bae130401682bb04a5045e0d680650dde005c30681510d3e22f41d1841f022e1b9c3328fc30e99045e377860d0d3e0e8c86882270436045c0b5869109820f3c4ec88fc82a3019400b845f002e06b4115840d0622223c4488841044e086c032860d03664fd42c1858525b6150c37385570b66018c04c89530d3e0f9427b84af097e031c15f93270d4a38f4a2e815107b64cd20d9c017035a08ac20682270446086c03286ef0c1a04a409c81d50d3e4b9415782cb220a4d9486884fd083e248471e82bf0a4e4c9c22783790d4a15d486590ab036645a40db8f00835b019400b9205002e0194293801700ca08242068313035a1a7c0ab874d0aaa117410cc4c10765082609c955a836751744e39334835b005c032845f002e183410481df036a556c20680650622223c41691671122210434f89530682160c2c285fd0cce030c2a185b32a8e3af42578219035a0f6c13483d71f0e2b7a0d6d22b266a3cb4a4085ef174105460a881ad0ef206cc85c42198826276a104c01708fe019409c8129005a0abc09789fd0dde1834972869f0626103422785751c7a0de42bb824f0182030c10493370d7a120c0e8824724ae534cb1582a5055222a4738898d0fee03348768218849f103400b80650dde1834972812902720abc23f802d089e154c71e86eb06222244430869f2c6207848d683e509ee12fc06382bf264e1a94127945d04a2428c1a4444f8e1e0c44447869f13ca4afc26193271c7a1a94a2e933507b606ca209c3db07ae0542189c065081a005c306870f06261a7c1f984132ab6077c79b81c32789104e377812902720abc9e182c3078e0f7e434834286271034387841307ba019437780170c1a492c34f847f268e3ccc241831127fe0f7c2278247234a3cdc7b283130482077c0f085750c86139c73b8a8f1ee22a2a227c6ef23fa1b9c3748fc3068604a448843418c1a0d040ef441380ca551c00b440d80ca197c00b43df911e1f6481f8a4916a22e547f28b6487530f5c572437988f62f2a1a0d63127e502f6198837e80cb005c30680bd044e086c03287410682469c7f786bb153223dc39b435b8a3e1cea1a0c69f002d099e1a082671ed10d060f881f51f4d0c6e06e80d51d1d0c560809530817b019405e8017062a1a7c200890f066e1d048d38a98862b01943a0801706fe1a7c00b8065017a1d048d383f708020c5404a8a9911ed0c5630683a9281102f6032874106f1019600b8065054602f2188d2770e2e1c4c37d8be88547089c10d833126be0ae406384bf0a6a0a4205ec01700ca026c30681e1017a3cdc129c33126bd02f600b80650136183435180bc847f25d499c40bd8662518c21183b92b9d01e6095955a80cb08fc00b869f0c1a02f403282230236094c36d86650cce0e8c477846100f1094e113821b022e094c2088415269a05aa129c21b044e045c34f82a306221084487819511a612fc12943118446086c97f82270d3e18340b584c1097e1f1434889bb07a602640e5807708c24c7c25284fc82d71a7c3068e390586240c31294a913da05aa151c21b0d3e183420f92e50dbe4dfc1e889030d22094e0e6933e80cb02f400b869f0c1a019437486db234e199c785815708263c7c12982a31f9a09aa151c07f0555094e34f860d0db6055c78f91a70826199c12982ab094601f408684bf0a91094ea2195ce82d70aac251810c82af199c332814911de01e40299408821b12a427b40798cce1994374869f0c1a0f3c0a4869309f5019605e80170c1a043403280c307ea06fc8c98a7f119645fc9c54065821a0ee405e823f002e019403f8157022e1a945ff87132482225c3ac807907b6540c8b483dd08460c74361816b161101e6389889710a601e48964157812a0cdca2f4079822e1a947eb910b1faa0c7432e916e80cb043400b8065012a0cdc03c945e80cb02f40868065047e1c5c44b87591122209444783b9002e461c08b86a5035a055c21183dd22d22d5c5928b3b166e2c320abc6a50d3e0c748bf81950d8612fca54844d1c61019638b88970eb2224441283b9002e461c34f860d07b6513c0ab80b7017202548d6833700f233e4032842301e6044c0958f370a4633b4b26932682af0f6c38b8891104a461c34f81170d4a055c21183dd0a924d348b485192b524974a5441578d4a1a7c18e917f032a3f5c25f94a9089a3892086c0bd047e005c306811b021a0fd40df92fc823727541ed92930b8a171c5c1410d802e183405e869f021a02dc04a91ad2812070ca988cbe821b08fc38b8891104a005c05e9187021a046caae8b25158e2c34a8e8a368237005c11f80bd022e04343528717111e461c34f815728ba45a41ee837925fe06cc129811b1c71094e30692fd03861a7c26084bf0d2241641e789bb0dd61b944f08099122a535a0d9d31d04d1045e34f914d0d2a0b04647410d847e0f6ca278017017a461c306810d07b61c5c44b87591122210441288612aba2e9c5de8a4f2b522f044ad8957277a428c9438fc9022e113c16a8253022a185430886c91fae14b43559200821b1a7c08683dd0a9245a425f9262821b183434f92fd06f2070c0868e390d2a046e75e82c30a3213e4a54845902910436306869f098212fc82c890f018e)))) (q (q (ReplayFast.packedGroup 6 0x4cd408c8c85193257ac65141819be213e4992842307360a14105813f1d3a07fc2fa8019195e1bcc88b8711152a22643cc818282ff0a5408540498faa1bbc08583ad0c1605fc0248331051a4e4c27c818107360fec4878fd10635060614c811300d604fc74e937b004213c40f080c3213a45fc22f87df0b661254143836d152a43940c04287a106414c88d91071f8e43f2024c3ad0216182c02486ef09f20716255887e80930eb4085860b02fe1bbc03b827d10d201241c7839702520d0a024c28704fa0eb43da842326f658dc02481cb29561b220bfc6ef00ee05fc13e84f90c2105fe4348953094215fa085c7d5075a0dbc0858331038a05fc1cf85dd1d220dac1ef83fb082a008480d877f1f490f7e1cd86ad1d3a4dec07f871d2a7d0dae1cf85dd1d224e4c7a5803306d6105480d8ef90fa601b21b5d08106de0e6c8788e9d1fd24c8c94f90ab2036589c0ff933282ff042c0e283ad0dde13e49c9885d02fe0fec487831b0992575218dc41706d617320bfc113075a4e4c19b8331063a0e6c09f8e9d26f6008427880c322fe04e430581e1013a1f7c2d9849304ce0db454a8349266a1dec872817f07ae50d47eb86390d4e310a133ce93203a420c88d910701a658520e2c28f02170eb41b7810b07f20fec18d81c5073e17748658e9104ce008443787811f49099e1d68e9121960fc41fc83df1e960e64019840d1cea4ae43e241c5875a0c6c155825102160fc41fd83f907ba1bbc27c885d0226008402886690252182c13391f910a2071412e8413088624fa0e2c3ad038921461b7885121c243943899335112221c444a42678042072c11381d506e6031c27f8267111a0db41a493352976225665b8a70911b3a4c84190cd1e060bdc06a808122892176305883e89f31b8c27c431b82160fc41fd83f9075a0dbc973831b073e17748658e911f4a0f7c3c0877f20351e0606a8df10396075411381d71fd23c0406383a3010607c401884ff259a0bec17a91190d1242aa1efd0cb1f4a1e040fc91168637042c1cb838f04fa1bbc1ef831a90a30db40a0825e8637042c1d6831b07e2182c0ef847d8d0220fa18dc10b072e0e3c13e831b0dde0f7e09c812907bd0c6e085841907e20f7474d86a1048e182c13e83ad0512237c41f868110d228042c284a50b6612f418d83490ef651f471e410b875a108c992810b1fb60e6c1558e9d26f60944a5585f5107e0e7c2ee91171e960db454a8349266a04641eb8a511839042e1d6842304fe042c23e839f0bba43c48658e911f4a035417c81f70f02089c0e58fe91e2e031c0ea808309fe451478047819f4a3a441b787931e9644dc07b92c688fb11f41d6810b0f024c943da8423051220fc0ea946288fb0eb4211932502161e0441f96370f6a072ca558a9e82170eb499284231d3a4dec0ff8161021617d4428839f0bba445c87890cb1d223fa47a581fb152a4cd406a82f9010600cc08c92cd190a142c282847c90a30eb4992842303fe0584085937b107f4d6c2bf4811804e006c13547f7a0f6143c84147e786de39cc7438e5b264639f23e9c1eb03d23e9474e8fe88f8b420486582f71d220aac06a8323058e495ca218eec8637433418d90cd215a49f482947a38b6656ec1cf444386d2110a3c3d24515591dfe7ac92848ef341740d4475d8c2646dc98943518e1a0d4239ec6fd11551cde28c8ebc81771a9c05d46c9953e3eec09345e7889a179a31ec63d1dd651c235ec51b107d1ade00e8027013a04f497946ad87364dec2134681a2da58c233fd3c90522113425790a488f7117c9e495d70a4611ea106d547041902462ce80908c874754935462f8cca070c157893f012e221230ad0a30d4e26447f6885f10c20c0c8b3887b28e21b04361861f12e50d461a896428c2315fc25085828827116c24f893f082600b22f7c5cf08c60f922e6c60b0dde0cc419b84150b7e58c4b0c810108c6541a2e2c60b0272280481645bf86620cdc20a93691e3d155625f94a885df118c177874c88c704e4231902c85df131c22d9548838b155430587d507f650840e282af07f23d4426484cb018e00b413e80231ff201f438d82ee8b5b0fec750457d869e09f48c492b72579086634f821885df4cdc17782aa8aab04e450644fb8c1e2e8a27cc6e70dd62772278ce9d06e511962a5908c80b3016447084650272161225ec4bd158a0f645b444bd87b61e8a03cc22300f111fe1a68faa88f712bca7b4461975e51345c5445d9906114465a43138e3a109a177d47306250bae15d825280930bc404b886907ca0124816849502520bac016420d8d42182c09794f31d3e22cc231845b0dce155c434820d05dd113e3a185d30c0a5112225c3f113c50bae19886a1055e4d7419982eb0896075426389b31186108a209c27d081a2234155440d804e0d3c13e960a87cb3bcc48443b58d3e130422c94a887671a7c22e84c129510c5604d860d21660c540f043798c1a0264a30434183860f52189c24104d50c46260802c857f097413289ff127d0a8e947882e84d3008c00b42538c0257441da424f898211643329532830b0614a8a42098a7a471a0d9c09b0d3e518c30682a32b9d06b6111860d01361d04a099501080245dc2158117097a23e20b5c69f018a12fc0328e5682a3070c77241178c1a50240f081232c31019634f84bf0a3252a200bc01700ca) (q (ReplayFast.packedGroup 6 0xa0e1438283189e0a1416d82b7065a0f4c18081cd265d0c066858287050a0b6c19689a519f60a0c62782b726be31f429483d3038e33ac06280b70a820f3c37486eb00464b5c21184291a1e1c6c38e861305da07449df85831ec60ee48e28cac85b70a1c1418c4f050a0b6c1438283189e0a143a08301080e02e418f4301837e26a216dc6a11f560af43749336850f0a0c62783f707e60a1435082bd266e1ba431783d485070f5c141428596720f6c141c023177507f638286fd1805077621884d519aa55bc0464181834605ae2bd9530814f1bdca0794b4802b144433e80a7271a005400293a308e9042e042830080eb034c45b40579802005c5fb403fa9922ed201dc90f112500763ea83ad13e60cc419b870d0046003449c81570076243c24081fd003a015c84c813d055e00fa02bc023058a091c24f834f02d60e7420a86b6807f4cdc9e18180803b07f401d890f0902055c006833712721c344f983310b0e007400d96270392042c39193370dce16c424f8331001a0074b138723266e183438e807700360eb4011803f084e0e5402b8c8103b9015e03b802f09fe129402b804b00ea39ac7458e2d1cfa3a3c2f68e8880eb13fc76b80710ec61dbc141851d00ea25ac53a93ce85071d9c3d687610ff20a1c1339103042a4052133c52508f243fc33e907880af0e3c02b81ef04ce01d4346828300da05dc7a28f4925063d0a141ce6b1d1639cc74a8fc71d11099e02b81ef04ce396c71b94bf01f2178c425426780da034c0bb8a751e89015e7f58f4d253e3a4a01fc723082a07640eb803f00ad042e006801b03920cc400e962700ee00bc48783ad004654fc53b8a010842042c39286db266d042e20a84ff004613741338195051e1f9c16d924f0506042c0ea935503f607cc7f5428386de0a147f595872159099e01184dd082a13fc1338515051e1f9c143828303aa042c14282dba1d643a494190ee850b0dbc92781fb2cf63f9cac390a885070cf492781fb26a9099e252852083fb00ec487848102ae0cdc49c89f3001a15740e481fd0662003400e9627075a4d8ca3f86dd024e4f0c39185bf051e57720fec03b066e24e4006855d03920cc41d68023027a0abc9b186dd0dd6252413e9225082a4cec35b41818e461d1a01dc331075a0fec2d6815d0e3600ea0abc70d0dde15442e784630afa0f920a4c1950ca9046e011817e807f0a0c16d8285266d00ee1d6800d293a58dc54f400d87e20eb43a781fd0faa008c85d82c1058652ac1f881bf001a1a7c01d869f11a2093c0a4933e807705fc111807902ae23bc34a83b707690036a5585670faa07f41d681b507e2003421384230e360c7401f803b21ca1c4c448889710821d6414782850d2a1a94361877b28ba13ba01dc34d075a0fc4006803b084500fe1f887d5075a159c0068423004600fc0bf836d02d243cc80e829b054e07b482989671d2500fe1f883ad08460d3401dd50d0efd0036a5581fd075a1f5401190bb0582502c1f88223044e072c0e6817f0ac2253408d8349051e0a247788295001a43bc0c08efe801b161c3f9848100763b7477e8efb001a38b401f8a748077109416b803b04cd1096826904b12de3cc208dd0bb058252ac113894d075a088c2b0802302fe1f540fe83f102360d261db8517051e1ed434a84a528fd046e1d682230ac252ac0e683f1023643bc77f8289051e060682790ed2191046e1a683ad07e2008c111817f211e161c85d82c12956089c4a681cd039607f41a4868f0a3e046cafa8ded1a8637ac4b78d568237008c1a6822302fe502c85d83f105860eb40fe94ab039a15841608227129a0d2434793710a3e1a240e7936305121b748688949005e046c8788f010302432a1a4c4810a41099e74090c514ea431a0fec78129560d343ea84250e861c6485d86910d260eb401182c128160fc41dd856704ce2604211817f03fa22bc0e693712bea0d240c289d52186112c3949053219a0b5c781444ba0aa433c16b8f0486930dbc88c89cb222e1ad48784267a95606fc2b3834d0faa10943a190bb0d220eb4011940b07e20c74210890f0a360a3c15385610896543437982670ef60db499a83491fae0f6c35395ee8f030a6c1d683f113020a242b04425875a0fc42128cdd0eff0a3c2b046b5860e144c96587290d691b2611380c68ac30fc41a6856108951ab609c88688cd3152c311908c8c2332ec0374185830a2ff22e6c16111ca057a0eed1bb03b915fe03080870a1248d2278c2f727d5139606c84e385ae0c8a221cb4b2a61105e2cf8162825b0db4134812d196e333a19ed0771d0e43ac77b833d21e909ae120802304d5104e3a08670881b4104374833487bf0ee450a439b84ae008c5aa439789ae460c14b438f9e5240748028e5f202a40347e790190066143c04282fd03ea59ea1b5c0cf25d10c6e28084d1113d0a663c687f90b2a143ca149402825b32dc096428d89c613920c1c7eb1e36060c8d581791c85060e78d8e331c690606b118f1082ff01240bf83f9142505fe1d6874f0091042e1b78f351e823c949918f3a80930eb41b7810b00920e7c2ee817f1cf2041407f81010faa3e947f488f3222e4cd41eb84972c8245420bfc7d502160a9c1d680490bba0e7c7a58df1021601ac0bf84f903020e7c1d685dd07f6060c03e83f9018e18041d6839f0bba28240c1d117152a) (ReplayFast.packedGroup 6 0x7e47ec81071f0900860408061012241fc28280c903de03a40a79235102e00842978e7309ae085e251907881d302bc048907f0a0a085c73980e920e20be417a907720da099c40d88192466201c348907d0866134c3698cd5096616547ec85df1f0a0f2c8e44267812241fc064852f09a6093210bc0af012241fc28280c9006200843b8881b0a5e134c83e86911f3641b2010c03100d6082c048907f016a36dc91992511ebe09e40b48eb302ee0b6c8408f3501fe00842c3870d0b3a477ca419079085a15ec4a18442815f024483f8505019202bc83e843309a64782057d085042e41c40748e7301da4014030809120fe02d41338397113a206c40b9251073221247af86b3015e05a475981770b0e0c7a1cbc21720e203b480281ef01d239cc048907f0a0a032405c86ab0d5e0e5c83c839910362134297862d099e177c8a94399816a48cc928937d24263d7c2c38f8502d205dc18f42679ce600c480281ef0102024483f8505019202d40a792350ec248cc13c9081093e099a10bc08100c2024483f8505019202e405a8db705f61afc8b189f91036206440b900524a21dbc40282772462039c13881f920ee3f6473980e51f0a00c47af907d020e02340b484cf09ae057c74e9079073245648c48912800303ac83d80612106024483f80e301c241c4802800120fa021c10b908505f61afc4fc4217a0fa037c739809120fe420c1d2821720f10e9628280372b59085e83e843301c240140f780e320e20184048907f0a0a032410b906d25d248cc239858906c5085e027907d01c24014071907101be024483f821704e20d2616f826a84e339ccb31903a842f10cc04381ef00c2024483f8505019202d46db87610ece1fe479787ad08e641dc2c38595074a3e1410b87330d1e05a400c400181c240140f780e320e20184048907f0a0a0324000876b24a2208497491630691001e34890848003038480281ef01c641c4030809120fe1414064800122c64214348906d25d2001c9198270800f038480280df1ce6001c217827920f20d8e24f908084e3024483f80e320e2458c8428505019214bc267868d01c240140f780df1ce602e405a8db708e6161c2ca8f850d220e94836872722661fa431685df2c1a133437680290e16059a000c0e1200a037c7398061012241fc28280c91036205c91983f3029e0004918800f02d23acc7ec84730b0e3a72075d08306c603ac83e82711dc20fce07183f284e3420c1b180eb20fa09c473980e907e741c417d82f506930d24842427181d641f4055809120fe1414064827120e203b480283f31e6a05dc210d2e31ebd09c6138881b080f494441743f3812241fc28280c9200a0fcc3b3876b0f5a208429784d720f2121c320908087e74014018806b016a101c7af40eb812241fc28280b501d6206c40c92510ede0fcc83880e301da03a477090051ce6134c9fe80311ebe3cd4203c27902d23acc840859f00410fce048907f05f20bd483b83f31dc2418c83c882f07f7122c73943f3a0da024483f8db701be0384739900522ba598c97681691d6640ec79a82df0e6103ae048907f019214bc26880ea86c7024483f90830a0a01f477080df01c60384739907106c609c483e8489063641e21b1ce7300b64014048907f0a0a032440b8001246205a40be8eb31fb242042cf8e9c84e3024483f80c90a5e133c138400180b6206c40b9251029e000403742718b5e024483f8db722c642143468e65161e0e920adc487210101f6048907f2106141403e900501ce39cc018918b09ae03ae244907881cb39cc018809120fe14149ab407d8102024483f90830a0a039403e814e81cb024483f80c90ec2205c29784d720f2121c840848b1ce600c4138407d80b601f4739409181ca03ac7708e730122056c7af42d984d641b20adc0ef200a0bac0ad908501d603c483880c905b2123c1b1438f8f2e420a1b1d2511ce6016c348906d0fee4ba21a4c69120d90b6683e82d9067b123c83d42d985b242043b087f90da60c062c4908285b303bc80280e51dc203c483882eb05b23cd4246830085b31d8c3b782d925e10c0683d809102b642140758e7300b6039477080f120e202d43fb87610ff249441b5906d0602161c84182991f0a0cb60c6802086031b4c126c69120f902460758e7300b603947708031010203bc80280f120e202d46db816902fa3acc0bb82db21023cd401080ff0b0e167c83d87f7210607bc25b876124a21fe4797836b0a4a11cc83b906d20f210b4048824d00a600b20add08302b641e4078907101d639cc02d80e51dc203bc802851303de1dcc9288e7e84cf39cc8028f5f02d23acc0bb8f350042161c2cf826720f5056e078907105f603ac739805b01ca3b84018808101de4014064848520f614440ad908104f21d84175880482b7121483d851101e241c417d80eb1ce6016c0728ee1006202040779005019202d40ad83010ee6494495592ed02d23acc18fc0211e690c0607782eb2009056e077900502b60bae0f7908282b7121483d851101e241c417d80eb1ce6016c0728ee1006202040779005019202d46db8773100a49443e492ab25da05a475982db09ca3cd42ce85a102b640ec2bd918912320d8ca9842dba00a39cc759817726023cd2059c74101650ade0118b84850f1a841789307012e0baa142c8d924190986305813b04c1))) (q (ReplayFast.packedGroup 6 0x16840108ee100960d0a057c06b041605f484087f720f605dc79a8eb301fe034c0b481610b0e008c0b59079006e023e7468524803301ac105817d21021fdc003908303de05dc79a8eb301a605a40e88ee11d3a16742c3961d20f603fc018801920fa023c0b590790da613549dc408f8b0e1c3483d8db706ce462402889190f4241e4163936d0a49006674e859d2c3a1c3407f8db70892250c1b380811d3a161c10180ff00b600040b590790a4a1fec919876f246a418c179892120fd001e035820b02fa420484181ef02ee3cd475980ff01a6016c0b480011b6e1bac37286e9000e3b840408031015e0dbc1c8834d069e0d1483b816b20f2038483d87f70032023c7ec91c904063a74af984c51242161c072894320fe4c5c767408f8062420c0f780d303ba023c83e401981820bcc00c92350b0e48cc292408f836a41dc018908300b6023c072807da0da493c03e40e581020b1434882c7210a022c183923681c3167c74e8fd903ba0326732907c815f001c770806b041605f484081771e6a3acc07f81692c3a27f420b858720f61fdc0474091804604f2047cfd92106008483c80530af604f446e842d087611cc83e87fb0bc61e92010c42f1cce11ca003c06b041605f4840908303de05dc79a8eb301fe034c02d8169000e081c1018fd9004227f420b87f720f6161c04190770096023c125802d085a11cc919923505f241c41279290811f41ec839906c8043080c7ec8083040e41dc060804b210607bc1b7834d069e23640ae842d0e960084836924f078201f461385e320fa110483d87f70ea901f61e080831f620f0404181bb07de483c313402185ba0b12003c04b0dd21b9475980ff02d236dc16d801907220d3c1a282850b0e167c83b81d1027a10b483d87f71fb224ac0418473246606ac91a906d060e001a000c07d1dc2038c83880df1ce6420c010900503de024483f85050192023c3d587ad24a244cc8368001255e01bc81d802f06910006000807d1dc2037c73980e320e2024483f90830a0a008480281ef011e1eb4899906d049602d405b816905b60d3404982c4811f420c01090050122085483f407da1060084802809120fe18e428280c900fa14bc40e87ad042901f6048907f09ae41e403e809120fe02e426784d322a641f2010d083000202e405a80b7117e03b4770907101c23cd4010879f011e0b1c16682a320da3f640fa824b058a03e49a4408f80421dc405a80b7017222fc77080e71ce600c403e809120fe03240d093b7011e41e483e84cf22a500860708f35016a02dc05c88bf1dc2039c7399083000248cc9288f5f02da05ec7c29081021211a4081858720f6008436980ae81c3420c0e58fd903ea00040708243016a02dc05c88bf1dc202040738e73006203b4838809120fe420c282882f26aa1d8c17c82fb05ea1dbc83b908520da0f1c1628691058e4edc83e40e1816a02dc05c88bf1dc202040738e73006203b4838809120fe420c282903b105e4d5416b876305f60bd43b7908520da4edc126407d8bbe024483f90830002038477080eb200a039c739807d0c6a0084840907b01ca040c7c283991f1a056c7ec4399880e1e7a0adc0ed20e2039c73982a3039622040b68f34820704242cf846881cb008483d9083012241fc31a9081000207d40fc81fb1fb23e1483b839121bd01f6075900501ce03847709083020602ac03e80e520f602be057907c82070324048907f210614140708ee101d640140738e7301da41c41cc83cd20f20004315858702b63e148e6907705f2040a1ccc407109903ae0708ee1012241fc84185050002032405a820b0c7207bc1d2907707323e141e6907902b618ac426883d243a1ebcb2b82131e6a3acc0b980eb2101056e84185950b16056c83d43cd89ae55cc83143a5a106024483f80e11dc2085484181ef012241fc31c80810a0a03243d387af10922084316852f0e52134c842907d0d22493c03e8805072f018483d40e1812241fc84185050002032405a80e301c2401431c839708460e6608481ef239a0e442c3815f0c5605a441e87af04250e5e048907f21060384802863901be03247c28eb327ba1eac928826686d7125483d432581f63e1218fc8551fb106060c090808547000437486e50dd602dc6db82c7059a0f348364267a56639ca0c0c17b03963cd2081ce730062020406492cc81d7008c081818081d3161c8ef4001812241fc84180010c6a4204010849320f5008605a80b70172024483f90830c72401445f8ee101ce39cc01880ed20e2008483e80eb0a5203a484282fb064a41fc26b907920e20b1c16b82cd207641b402a826a81d7008483e80b5016e02e4048907f0c72401445f8ee10102039c739805b01da41c428280eb059a41b4348908505f61afc7e088a50c3e4cf440f40eb816a02dc05c809120fe18e480288bf1dc2039c73982a310d90086048907f0c72401405a80b7017222fc77080e71ce61414219809120fe134c25a84071011000684180eb20f600047708021200a039c05780e520f902be0738e73006202bc048907f0a0a462c074c0ed20e2039c739808100c2024483f8505019202e405a8db7099e135c348868d20f241b421d915305ea03a43e1923d2546494494b93811ebe09c40fa8f8502d201547ec81070b9903a616682f500c20ac487182332076244c203836b03ea) (q (ReplayFast.packedGroup 6 0x58c18d80c882d7039c0bc90792102006483f8563000e05ac83d84971ce605cc9ac416b82f241e40739081003241fc2b1800723be05ac3ff417982fa039c840801920fe158c003857709461224739907b02f23b840ea9005116618ec1808a8482f30c04003817882fb039c840801920fe158c003858702fa41eca1e84a31ce605ac967417d891250f20bccf5f02e71d9c0b5c7cb0b92058e31a908281cf15ec83c801920fe158c003849320f610bc0b1816b1ce600dc073935882d715e42ba81c482c715ec83c85790aea135c77081d5200a07447ec8163038a39ca0b1c1e9000e3942073d3b50ec5006600c84a50ac6420483e84a9091e39cc073907a80330064090c0010a2a1502073d0830866001c2c485eb01ce40140ea8ee0820b3ecc7ec40e79e7e3d7a00cc12f099e006480280e708be36dc83c8eb70aa2041427c81631f0a023c84084cf0ac600dc13c87610ec61e343e38453002621cc08dc58b2105039e2b184a70af639cc83c80d3006e001c246806f20f61d8c3e3822c8033133c2b1800708be149c83c937b1f0a0064253848d1ce641ec01b822d0fe2009614c90828033149c29a800700021f7c4dc86e32106242c54a4007800e40140738e73023642040bd8f35039600948388007200a039c739811b26d607fc00c907f02e614e4000816b118641b417a90830c6642040bd8f3526f6161c3cd81211dc2032c02d81691b6e3f64b2c925920fa3ff4591416b803241fc003900502e6420c29d8633004a41c40738e7302364dac840817b1e6a4dec2c3879b02423b84065805b20ee3f6caee82f902d505ce0b48007200a006483f81211dc2039c739811b26d607fc840817b1e6a0094838937b0f361c3407f81cb1fb205cc83b8fdb2c1206dc45a906d2616240c293908523760fb481d4173800e40140738e73023642040bd8f3500024dac0ff81cb1fb2075c9bd879b0e1a048477080310196006483f8db707f20e441d1892120fa420c75f81dd20f213b48f54025800e40140738e7302364dac0ff801920fe0004012853b0a72231c20a8007200a420c31980e71ce6046c9b5908102f63cd49bd85870f36048477080cb00b641dc7ed95dd249e05ae0c08e3f0b5e3f6492c907c804b001c80280e71ce6046c9b5908102f63cd49bd879b0e1a03fc0ff81211dc2032c00c907f02d2000420a81cb20ee3f6cb048fd9116a231c985906d0a4e00948dd903a8243001c80281d51e6a039c739817b2102046e00c84a520fd039e00c84a920fd023e2548e728033023c83d850300c20064003900502d236dc0ea81cd03b23cd47ec80f901ce39cc06b816d02f600cc7c2908103fe046c0ad812120f210bc841816b20ee05cc239858702ca13e42c185dc82e7020c3fd9233240e48d444581b905e642142f188bf0a3a41f20b5c1ff006612ec0b48165070e05fa0adc1f52105048673980d7010636dc09083a321a241dc83882f92cf504860278001248e13d481d921505ca0b848388ea920d9046e00c8007200a075479a80e71ce605ec84080d7039a3f640ec808f20f6140c03080011b6e1934841872503ea046c83c804f248e13d4172809d04e241c4170925125d241b208dc019000e40140e68fd903aa3cd40738e73210607d4319816d1f0a07fc019808f01f2020c83d842f01ae140c03892cd2316448c3b582f309a23a5c41088bf20fa14cc28e86ab2109039e003900504560064003900503aa3cd40e68fd901f2020c047907b094612ac9e590812822018425182a120f240ec21780410ad6477c3fd87c723da1d2422b82550241023e24b8019000e401404781d51e69023e739817b0926420200cc08f003241e4073936b094639ca047c08f02d2001c80280eb83fe039608d8164811f001c80281ff003241e40b4815b26023cd4047859f210205ec1fd408f9dc2001c80281ff02d2056c9808f35007203ac047858701a241ec03080e5270a41f2072c007200a07fc0b493011e6a00e4b0e8fd902be03d4014801b004e105483b81f31e0e41b418488cb01c90586187851d1fc1056e00c907902b63cd42518e7302f60d8a0aece730062161c21d843920fa4e1483d415b803241e4029835101d6001c802816902b600ac21e843f233a040c1f2953082b7014c20a8284820703fc0b540eb803241e425180ea81db034493f808c81d7006483c80231dc20344003900502d236dc73982ab0062595402a87630ede039c840936b02f63cd49bd879b1ef21c3411d87a081cf0064057c49f20f1006677080af1ce61d4c00c876281c311a47c240af9dc212ac24b90811fee41ea047c505210500663b79062800f001c73980191f0a05cc010407d89ae1dda00cc0071ce6006479a8179004312ac8404019800e39cc25180ff02d2001c73980231cf250f40bf8162800f082c0b4806b02ee05f47598f35210203fc84180070b3e058474e80c31fb24d44732907920fa12342f190fb20fd001e003806b041605f484081771e6a3acc0b48019015e008c10380c31fb2420c07f80d3041605ac83c80370042058c1b78fdb298e01f4a4b953d0bba3b84977879d03ba133483e407d9fb21fdc841820b0af207842b1820720ee41ec0f780d300b6023c03e8037040e034c070876300e1038610587c7045a133c9488422811f41ec01b80d3011d008683c87f720f603fc6db85870b3a) (ReplayFast.packedGroup 6 0x3cd47398033000e01bc3b087f9093641e43cb833c80270074838815d1ce601f40098055000e220416382cd05b100760ae8e7300fa004c02a80031e6a03a407b8f85001203d483f80d10072001c000811b1ebe134c928907d11d20904841906d0a0a023c8028161082a421483b81fb0215004e0018f3501d203dc7c280f91fb2080c07a80892076058c009931705ae41c4184807f1d3a00740af401382c6000c79a80e901f23f6407b8f85002601f483f80d10072022c3b89233091601fc83d8e9d0b0e520a0b1c1631ce6001c4404163830e39cc0018f3501d203dc7c280f91fb2080c00980f520fe034401c8089000e000498b88c700de1d843b187f90ede47bc83e851b20f6420ca41808f0b0e16248028469210103a60018f350072001c0ae8e7301d23d7a0aec4a300f904760b1852e81d30574440407da0fe41e483187710f1248cc0038ea31ce6000c79a8039031a420403e856901d204741b590630ee21fd4919876d09ae0204030842f23be0a5c22a87450e06095419f8fbe81d3000c79a80f701f23e147ec819727223a74074907a80fb418c3b8878901a200e403e8013023d063683187710f1203442b58e6f002601f20c4c0031e6a001c2c3859f12be3e120c3ce732076001cad890708303127c00193f9009e4e7a047c639011d05f68c68179a806420a0b9c0031e6a3f6473980cb000e000483c8ea30c2e41fc840851502d7192c2a0415d8ec647b41ed811c8297052c2538e728297034c09f87670f5a14540008541000e18cc1758212827f000c9768f3482431fe43fb8524821f001c187907101b20842082c0031e6a03e428780070b12212c2ef917b20f2028e3cb952f1cdd014e2f181b880974d64962831a804b021c28084d12301006601b82788007000c3198007004a3b840ea81d1200a3f640f4805320f2012c83f80db04261eac92893591ce60064010404b80a641e40128ee103aa40140e88fd903d2000c3198007009639cc01b80d327dd012e248800320f614ec0299079085e129c8408061004a3b840ea900503a23f640f480830096000c0038001013a028c1719281207641b48418043046e1e5c2f587fb0ac61d240238324814718cc003907101b2084c3d59233071d014e0128ee103aa40140e88fd903d2000c02984850146033624e8e72814718cc00380d304261eac3d6925101464abc81d40a3a4ce4a9416f907120da1fdc8994053804a3b840ea900503a23f640f480030c66001c83f80db04261eac9288267004a3b840ea800309421942012c0030c6600947398053200a023e06580071ebe1d9c84187ad284501ae24c908080a708ac0014025842e009406880cb011e41fa012c0030c66006484080251f0a014c253849520fe41ec28183cc80a718cc0038e731d4641fc325900500a64f72012c0192102000c3198007210600947398ea320fe192c80281ef0841014e3d592511ebd00962eb804680333b6c001c0070032000c029907900d6043c26784e71dc200f408d8e730922011c83d8f8501460234012876c8147000c003810f099e01ac2738ee100a641e401e811b1ce6124483d84a7210200640238f850b1a028c0668525200a1ffc0e5918d0209046e7af80cb1c5d043e001812100d5040e89a846081cf01fc1cf406b80a641e400c806b008e39cc01b907d000e039c7708f5f0196135471740e780d6039c84080ff031a0064011953c81cf040c0738ee082070064035804700a639cc83c907d000e1ac2073c05320f2006403580471ce6075480292172105032617980c680d73e1483e80c900d64202064c05320f2000c00384a7091a39cc83d850925c2000c246898480d73e1408d8f8520fa014c83c8003000e01ac248907b0da61fec3ff876f231a3ecc7ec81cb03a24014770803d019a4fda035cf8520fa01ac73940919ce6001c039406b80a641e401b80070d623b840ea81d1200a3f648f8827880a7126c001d08300d6420483f801900063e140238e7300a6032480240538032000c7c2804701fe01ac840907f0c6a024483c8053000e36dc0ea81cb03ae061c3cd81ff26f63b847ec89d1027a0d140ae92251522119c1d185e309d241f2064c1ef1979000e83f806b2102001c0fc858b019239cc081878d01ce052c8028003021d032603590810b1604fc83f8635012241e4003848b20f616a40648a8503364012081c0070205039e003878d2612039a081c0d725b10246035908120fe00648418091200a040c7c28047242e39ca081c0db0a0a18d40818fd901f64612081c1d1079a3b82048c09101cf072c7ec4091a10601ac840907f01223e142c580072612040c8c6907b0ece4d6424b8e728123006402380e71ce5011e07f804703120242035d07f00d6067c0d1818d200a39cc7c2816b20f6121c83c9083000e4d643b387ad01b618e49ee416b80d6067c802818d1f0a068c739907f11722222057ce73000e4b0a035d07f0032001c057900500d639cc24a907b004639e407f8f850192420a081d18f23bd032606d863905321e9c9ee406b800e040c83c806b200a3a8c77081d11fb207a40644103a00a05ac7c28023020505ae2508e7301b6001c4b140afa0fe02bc07384ab1ce5039e00381d51d463b82064c0071ca239ca00cc0e72102006483f817d02f241e4064907b060205aa064c007092e39cc9ac876b1042))))) (q (q (q (ReplayFast.packedGroup 6 0x6473980d7003a178c03e4003800e006473980031e6a00cc009800b20f2121483f80d700de1dac410800920fa140400e811d2101002e0018f35003239cc019800724f6000c79a801d210215ac00380191ce6002483e84310066000480287c723da114c26a8ee1039a002c737401d803239cc009800920fa001c246848720fe41e49ac80210ec10066009848b003a420400c907f001241f40018f3520f2010421884d10ad6114c3f880218fde479a00ec495002500662488013802612a473980031e6a00cc00c800920fa41ec0039264802741fc00980d701ba39cc15390708027002483e801920f61b4c401876b20fe000c79a8007223a39cc00984d1042d004e0009005001241f400c907b0da6004c77087fb100e07347ec93c72105006683d801d0b0e0004802801903fe064c072401d8602420200cd07b1f0a22e47c2800920fa41ec36980031e6a03dc003817d0ffd0006841800120fe18e406d800920fa142c0018f35000e006483d801d20f2010421884d1009614bc739881b092a1fd42a69080803b006483d8001210641fc31c81ef00063cd4243848b2102007473940198002420c83f81ef001241f40038433004241e400c90810b12520c3ff87ad1ba10086004907d0866420c000907f0c72036c285800709a2012c2978e7310360084919948280330004841907f0c72036c0f78007094202bc3d582128003420c0f7800920fa000c79a8007008a41e402080010032129c2468e7320f6034c03792510afd0066840800920fa021c02290792106142c0f78001003239cc0018f350ad610c400384910bd641ea000d08300d600040278e728043420c2c48020809f1244253907b0b124202000c06b05e6420c027800120f6162425290808003000c79a8001091a145c840816f1f0a031c004907d040625b402a406b814201ac73980031e6a011483c8041001241f4841850b000e01bc3b087670ff21f2c292907b091a420431b912a80d7002483e804520f210c484180031e6a001c24884a720f61f8c840404fa31a1d9c09f404580d6420c0f780031e6a18dc066801d806609e492983bc8033016c06991db0031002e07c8fd880130114770801d200a000c79a8013001641e40208009000e052c26784a7023639ca022c04509ce41fc00e804f2009011600e9005008a41fc027c0db000e420c0f786390426001c00590790f5649440484045803a40140a58008803b0024000801d1dc2011428a84e702d5011683f808f008a399483d4045800e002c83c804f1ce64d643b588210ec21fe492880d700b6023c00e8ee100120a5c0518f8508d201140ff801b1fb2020c0ad8503000248d417980c70a3a421408586ab05f641b42989071099e4a02051c009011e028c003800b20f2013c73993590ec21e340bc40a380063cd407a80f701c1023e0059079000e023c3b08091a6b2013c739408f8b0e002c83c80090ff21e348ef907b0312420a027c4ab00110076004801d094e004a00ec01d0112002c83c8009000e39cc065804f210606248c68767244d013e7398587001641e4001800720f618440908760803b000c004800b1e6a007400984a71ce641e402080070236133c0b9401d801641e400480031e6a001c0228f8501ee420c027808f20f61fdc00e408f891a0022027c009008a3e1484181f900063cd407b805d0102002c83c8041000e000483f80d1009e141483d851b129a125417991db0121013e281801da80616543ca88030a49002e0058ee1003a004a022c10708d1007624c8008801710ec00480031e6a001c0c084eb009e002c7398033093241fc06b806f0ec647b423385630bb2047c07b80f91f0a3a747ec400b89420026005801d0012122c83c4009803a110428d80091fb2420c0fa80031e6a03e40478ee12102001c2b58e6f0f0a1e2c98d88390372177c26684e720fe18d40ae85c8803b420c840907b0016000c79a80091fb203e400380a3042d002e84180091fb2023c7709081095e000400e907f0a2a139c247907b27420412004d083021e41fc0478ee1210212bc0018f35000e18d400e81cd200a07bc0b180db04261eac3d387af243a20dc410816f1f0a080c083800920f213ac44e800b0a360e5c074400b80020114063400981b618d400381ef04261ebc41087ab106e1e243d384af00063cd40008e49113a002400580e90192053a00ece7301ae0072087c1610be2531c000892102c2023c770908309ce420425781cd2ba240140f78163008a39cc069801c808b0bcc022909d005a0b1c15c8233269641b415895cb021d058e31b80031e6a001c216843b088241e483d856b0b1220d20b0c08f1dc2420c27385152102000c79a8007270e16bc26681cd20f241ec21687e32009023e2578161011e420a0b0c4a90025023e73980cb003b420483e80031e6a39cc019805b000e007483f86350a0a01bc16987610ece1fe43e580e9011e41e42b587970b9241ec0aec5871cc903a642487f90a0a18d483e80070a36147483d90850b124df433d86a72906172c35587130c5210d491891b0811f420400e907f0c6a39cc282800700063cd4019806f0ed6208429784cf22a6177c03ece73210241fc0018f35000e00cc037876110921fe431a850505a6122483d8589290611e43158629086e07ec39e405580063cd40ff8203063e401200ed0810006) (q (ReplayFast.packedGroup 6 0x12844ce41e98e82547a0c4c189226107766ab872483af522c8a78cd6838b2c5c1348b12838315241e841bb90d61b442b841b787ae042a0d6c3d50c060f4a0d5c4590431068e1118cc48343008c0b9419f87ae2e4a0cbc02302b5043ea71810f0bca20ca0c9c5bd27310156228844d07ae0f6402a8c931742098458f405587ae11440c9844d07ae17f44d38553027616cca1e9331172a056c14181730df214a48cd80550c322ef20c9c023170d063610f8cd083131ae4758418785ea08dc8fa418186ba0112085ca610302299408586a714bd042e0c38a5d14c6060453286f524860634085418794c2298c0c488970eb229743608523030229944479167030e295ca778a5929d2048422691a114a649c4a1d8a54831b298c5308189030229944479167030e295ca778a59112e1d64361831d04a20a1a085c10b1445061e0c38a5c83130604532927714c5061e0118a630302299402283db144649dc448818714a61b3452a8a630302299493b88970eb202fc0908a610a5253ac52f4187808a0f6c511852703650606531806f14b9046e018811a81a303448f740598c1601620bec5fb1411031606180c482f30ebc40a4173809e2efa0b7d161142105ae3328368818b03148974163806a5244278416187ae04820adcba9175e09a45d7815d28162eac0ae86f702b500764128841003905760ac8ba882b70484389888f22ce225c3ac8bad058e24f44a08bab0faa2ec4a3894590d4e07ec1f18fd712e653aa0accbaf01c20e320a5c5510bdd04fe19982e90e46410c977412fab8a1c8c730412180fa30ec1348c4081fb09a403ecc4100fa30fc1d687d518861bd407e8139025204bc09f812122d2072c1ee9011084504bea1e845b128d048693b888f22ce30a409f94ef14d503f63ea8c4324ee223c41691670dea03f4305836f20de30a45e5812106e630c4a7786230d5e228c7a682cf253a3faa090c60b08f903f630583af116604bc111868103bd01f661f802316c2002403e80fd0232296c3ea8c43024204fe3538c3c82431bd48b483dd2022260207ec3ad01fa0484156815904461de2090c0fd0012008c5b0871711220e34412880126260d7c2cc8c3080fb044c03e80fd801230a443e8e5280fb00240118b6100fa0f6c57086a10faa2f6c62189f318621bd493c8a5a80fb044c0118b6104a21b3c61d406b8456594439f807d134a3c4c39d830f01e201aa03ed65100fa14fc47b407d82421f5407e873f018a02e4061822b2ca214dc648851900f9048609f943f03823aac090413f8e7e17ec71f86dd00d1048639f89a5192223e208ec11d00462e941a594ca823b0d2c2d985cf0bae0414011811d024204fc2eb94f8827f16cc2e785d7020a008c08e81210faa55a4aa1885910620f6ca928ad482432ebc5cc954310b220c425e9525001a2d5208ec34b0416047437787411dd20fdc9d288bd066e4da40df8f6b121e1b8c37082ee823b008c25e40a381462b52087d5352a4904162eb85d9020a2a742e78a8d0b66043c53194271526048423d811c82431764082810f14c6509c54985d7153a173c54685b30f0e53dc7fd84af036a103408ec10b1469043e2ec810e820b17640828aa301c217640828aa30bb2041453083d7008a2564134410f87ae043a085c3db021d04162ec81050bae2a5c011804507ae038452d41058bb216cc085810500461c5c4488861008a0f5c08e804507b60d2c517411da146038452f410584a217640118045020a0f6c1eb8a2f23722972085c10b0bb22a9c011804507ae0384532410f80460112085c10b020b0414134410b8b661bd4388888f22ce173c2ec8a872a522a82082c5cf0bb225640bf40e9952e2a1c5368aa325822a9a022ca4d148e292c13480450faa293a022c26901d2230493b81051486011451e86cb0cd628fc0ab8a40820b49dc44791670c2651c45244045a7fe01147d440e9861a2912070c00d04d1036e8db955081af19ac38840cd819a142c289913c819b44ec286914881930fd421440b38a920f3a057c7250dbe0f3a051c39b17f1028635d873a812315e40f0408f93fa54dc9f9407da7063b1c035c6e304f5013e0278b97002e2e240358bad00fa13ec2c0407d802e2e240278b970b6e2ecc9f18891104a01ac5d694a316f22a6c0598bc080df1f54134404f977252d45d9804f175a005c5c48bb90cba2244430886b089e2de2027cbb3002e2e243658b7904d22ee4a5a8891108220940068b6707b22b0c00b8b890b82013c22688631c49013e00b8b890b82007404d93651745005e5d9804f16f201ac5d6894b129e005c0378b970b761be49f1889910b601545e0861929d227a4a32919b1caa0c1c764852b100a1e9c8f28169009101be0ab801680d72ecc186801680ab1f5400b404f8cbe1a7c5d98bc1240a2eb40278017001a2d9c93b8e23111e22645d1916710b635b4850898f07b2148c352820b15860ecca6f89b5269642cc0809424809f16ec2938b96808b0f7402284c307d1011651d83e11472218c0bf4021877206b4111860d013607841dc833107024d7a00ec5470cdd006637b92f90d05004e04b82ec80171b1c74a4009994200241348c9a80130024581940b18360f5c0118b828013008cab540078e8250e2001c6f703f90006841800b20f2004c242907f001241f400184d31dc2000480281cd1fb2) (ReplayFast.packedGroup 6 0x24488c914721ce02b40858f19059a00e486090390d16107c392828d0c0216ba085d5bb105100e628991190a1e451c27f82c7059a00e416b90c11ece41ac07f82250482244a056c513223202b40b48191031640e494d8f668123143c289848d21b6144c287848d221213fc0a48513091a143c8848199205e0eb40858ff5058e084494f8f5721263c3c16b9061012233c20a4c64b01de107c146854082130134289850f021244248a3819900da03c428580cd01fa13fc163841d051a4ab42e98e9d1e4d0426289850f00da142c06680fd09fe123488c848d08361074487828d197208f42d740cd9d06123406640fd9c3e123470a404d80da143c289804d1f9612347de404d80da142c3f2806d0a1e01347dc8d6b1f3e06fc7cc8195083a0a3465c86870c8d013603684ff058e399424680fd009a3e7207ec0f1031245fa060ccf106ca3a92036c50500da3f14282850f09263eda036c50b0a1e141428980c12226455c8a5913f088203f42d185a5021205240368f608293386c16380ff1286419c34686ed0bc20d8405a8691217e0b4478a953d002240c2036c5051c36142c8a5851322ae01b481a81a1029101b601980ad02ee01b2084c505222605a40c8818b206a04247b041498d1a1bb2084c033015a01b207ec50f0a0a44fc2858e652295030628785050292124c8818dfb033203043eb8e9d224a3fcc07e836f07121a448489323216903f674e82331fe503066fd81990a0a143c70780ad0ba608ec0858ff30d1a57d4084815f24be0304892839321221a4485a83d304720f04090861d01f908ee70783830d1a57d2119cd7d12f23d4c94f90288293142c28785050a2613fc88a814922850896220836523763a144d38241048a47f2108c50f019a144c00d80ff04223d5c01c8f0e809b1a447c982cd05923b440268f80837f06fc3488f8e837f0b1c16682c91d9a3df4026c04d042100e60bb8038836f44e486c81b71e1a0b3434890b6836f0b1c108804d0d22417c16490b683430e0c08482b28293167c0cc8e650906385c0148445082d00e601c81ef00d9041e083820303320c2c74e859f1bb5042e0cc961c820b008c12540fd85fe0ad43dc83ea8193008c30d84bc813f052439d408787ea06fc06481df03c2234c94883d2810b0fdc39d819525ad020e55280831562008c02283db07ae28d4209810a8107003c3938aad0046011447183db07ae28d408591b904a20a0c12f83dd013e185454e401d803a19fc42b8f88810304142c740658d3e12fc0328694801f020400787130dee0892040c081001e2814070899307ae0682040c00f01fa09a40db8081004625141eb84131315020644881b7001e09a44479167101e1f84043808112d2283c041898b010a0f7411f809f013627c47b689a2810b51641124083810602141e241b7801e09a448683db0046003c134894481fb003c11980fd02fb0c340ac40fd846608ec0068891046621044078083010e0204350817d07ae03f4774814b017e267c4bf812120663db44c18e2312ed03f61eb800f1082203c0418087010225ec79e89830c0206dc07e8f6d0b82094c4bb41b787ae021c04188411e7a260cae486dd20ca1b344bb417d912208cc4308243001e21040418087049a24cc79e893b04c2572436e817d298e419447c892d134219dc0db4261810e020c42089331e7a24ec300880f001e02040ad8f6d0b8224b4129d09b0136130c2268656849b1a8444888610466090c44791671dd2052c05f895b126e056ca9482248497055c0bf42439136094485182248477003c0418081010a038447a83d711da202c1d3889b12fa09ac77381d11fb908ce011894507ae00344c5421189ce0b9a052c2af0669003e00780a50496008c4aa95c90db608cc0a1ce5901531a8415e8142814b08ec00789a50662090a04fd5c90dbe3eaa007c26711ce09c44cc800f07ee546a007c23b010e020c12989fb13d609844df8f3d108e22b450f824d04ce239c1388999001e275c0bc89710e021cac352964507ba5974121400f93f6094c1388999049a021c04189eb04c226fc79e884110ae210c418854704ce239c04f800f015202942da92030dfe46ccaa185972982044c66d895504221eac919921d08ea21dc33a886484e30f5c11d424d84a627ec4f5860f0c26275c50f94fd0499098613388e712c21374130825313f627ac0418087202e211c4568613143651c4112426793f6094c4f58083010e0204042802312aa137413389bf1dd2287c80b8613108a204c1eb899914363e441ed89ab1236026c15e8eee84cf04642e1900684c33ba450f42538046255412684f3038e0f6c48d82bd23724104769804d11990936011823312a9092e011895504870f6c48d423b80462552119c3d7133108b6a7d9044843318041438fcd04a505660ac815d84d225640ab8a0702fd05660ac82c704d2008c10c83db02ba0f64006919f15362d7210cc269001a01bc011821882b3008c0ac8269058e00341ed832082b309a4163800d045a0f6c93b8159112222641ec919f0b82210484d885b089a1a7c431899716bd08b6134800d00de08661638e3c842f183434f94a909fa026418841adac3a06b20ffc5ff0f1d05860b0815a836f06dc022414ba87a116c293814b03fe09748094215a5420bc2109c02b03ff1a8433382bb0d2e49a434d41fd8916))) (q (ReplayFast.packedGroup 6 0x151c30985e7280903ce16391b904a2003c14140c9819e138a050c2931be1027e1a98f8a80d70174050806b0192027c38587090506008c5bd8b99176a197478e85b901e501ae02e809f00d61c9c037811d0e12325c14180c90e161bcc36c80f302321f742dc8823104e04fc5fc92c917ad04fe41687d9067638ac0a2837d0cf2166a08ec709013e01ac64b828301921c2c37986d917ce333419d865d0ea2217c435882718cd03ce2ed80828193032402e824c819309ec04f40a1813e1b64413409f80ba03cc04f86d903fe032204fc70b013e2f845f88bd717f21c243858be7207a0a0a04fc283013e1c240508009198e31d47958cf48223021496b40a1827e0444079828302ca0324050854507ae0474624416581e603240b2811081431b8437280a082cb0f5c2098c22827f044407987090c365142079c1110506027c38587090de6325c079813f191a2f9c19d8165269e1974666416598ce1144666413f81e61c2464b809f0e1604fc5f08bf117d62f5c30781650ada209442b880d180105962288bf8827f1c9c03786e500460a0c0888709192e03cc09f81650cba0cec41980832ab2210c94581b5010a465c09884bc82cb04441eb83db1892104c599413f822203cc3848c970506027c379800918ea04fc32e8cf4827f0cec9a7845119e903ce36c80f282631d041ef411d8cba0cec36b87db10560d7481041118506008c38486d902b62e645c58bb5207a2dec079c60d0e824b92050cfab0e663ed204fc709073e01fc38585b30e820ee40d140858e82027c20882270109027e04f822704e1027e3a0809f0e160ff439c409f813e086c11386ba813f088c04f897900ba020c11580c5014207543c982a10952128c24b82951cee4f2c3c840a18446027c02e8023050608ac05080f302223994247848912d62dec1eb8c1281e70174011828901e504464bc805d0046020c11580c5014205d400582a101e74d7425e40c5823a1772050c05d01061d041fb91c1001a3dac48b89790dc61b941478337054e243c77a86bb232e0d6c0e681cb001605d441f85dc813f089c0c440858e76086c35d405d8e82017420090570662017406180b5010a242a02ec7d504d2027c02e8266813f01747b580858e121f541348085013e457c3798715111e20b404f87090dca02143ea8269045a008c4ef9197036a330c1348b1d014254ec1ed81c4813f008c3ea826904460ee4a8089de80bb08b43a0802300ba1a8404f8e9b07fe0fdc06286d90dc21ccc734869522f2248428a88f90052089c049939b07be525a062c741017a1f543a086a11d36008c02e809f07ee148c134822d17ea1c4c07988970eb252141eb86a50d82013a05bc1211fca3302050cb4f173e2e4ca92804480bb017404fc741013e10a409888f8813f1d0411380a080bb0b1c04287d504d21d0404f8223044e105420886a11d3623dc35d8189080a13fc06289790bba07640e790cb1f4a3fa44e591191de201740f882fb0341027e3a0809f016e031605c80690d76521a05bc0b7012e026c04f80b90faa08b43a0872303a6076c35d8189018a0f7c0b281110e69031610980c481e72f345b18c33183a297437d9278818b22c401640b7845a0fdc90f87230e82285414f9462813f08b43a088f911ee10ac04980f3053a04fa042d43f0faa027c13b822b045a1d0404280b7050a1ce4062890a850b027c13dc7410c0e1b640344277880226c204fc22b0c0e1f5413487410046027c04389de813f1f541348023013e0fdc4ef409f8456181c3a0809f134909ae13489de845b008c11687d504d209ac13889df044e02d435088f90126085410c427184d61d0447b890b0e761b8ca6386ba84d7132490c8ec484cf008c4ef41e983d21aea130c20d27a102fe35387270cba0dbc05f801929022ba4a5d9169112e13c4429875924aa4fa4a75850301ba08a212fc6132049083612f87130dee1be410683d7001a30b2106c7130046097c37b86f9172902fe38b927704be02fc6648a191e4102fe011871324ee1be412f871717360f6c58c80bf041a2a3a05fc25f24ee1c4c37c8b9b07b602fc58c425f82ae1f5412f87170e261bdc93b910e84bf3b6c38b4253804655b2126c0232b3508961128648801f003c30a424b801e468a033c00f00cd053e007814e8493003c3be4245801e09da121c00f13f108f600792008477003c9664239801e2282119c00f255108a60079298844b003c3a44211801e1d12101c00f252d06fe0078804836f003c91a41a1801e0c9a0ccc00f23b901360268df082930a0431282492835042e6418c6718be285c63a4109804655c207ec0311d8502b65cf83d7186501be04880ad00de03f205bc0b7017208a2037c06f08260f5c6198f7304d103f6056809100de104c3f640f18c16254a056c091015a01ba058c3db1c9d02b60488023163a1f5413494ca80df008c5d2806f173d0246679809119ce09a41eb800d187102460118ba680db01b416882d71b9101b66ce82cd1b3d013610e8d568073142c28784ff058e01b4026803901220a9408480ad01e20b1c187848d124259d40588203202a0c4c7f1929f01fa3d12084c0f1061e443449096750162080c189901b1fd24a7c7a580fda1260782048c4a50121033638c8428815b123488040918a1e142c24781b680730134036850b0a1e144c06680fd0212) (q (ReplayFast.packedGroup 6 0x34c06c87610ff237ac6f487971be5036600a82791cea3622069c0ef119101ce03980758ec239d403a407389361fe406380731b9a373c3cb8dd2818f369c0998da480e71fe402d8015046e034c6ed8dd9085e50bc10885870b1a03d46b283952ced019e24780cb0086012c00a86db0dde1c7c378849b0076019c0399223073e06540818cd3018e0aac1d8826907b62aa417888290d29031e18b829301b206c40778201018d03661039303072a009c23681ae80e7012c02180cb093600ec033853f00861c8436d87190e3e194c464869680cf1c8436c86dd1e6601742d3826f0d4a148c377879119a601cc13a87610ff2019c6c88e13242e3812033c6f10dde040c0ca8791073e03642c4846f28a638246d78d97030a59dc12a80f500cd036637781950cba1bc4081839f191a1b0431888790f2e15940c294b917cd032e02187210db21b74697848f1a5203640658f3300ba34c42d3858904ea09bc68c8637198d032e24780d9019602bc0c440d98db61c7c067c5150a321a52065c48f0936012c021828300ba3ccc69981a3015f0a4c69140ab802a376c9d88dbc80eb0054038827900e6032c6c4817b03aa3552030c2352711010e02187190db2012c00a87210dba123c2528e630b4e194c01d8061015601d46d78de31c260be405781e703ee07cc4418d731b02437474e827f031d02be00a8de301aa01c4928823b0afe144470c8e210d22475c6e94075802a07ec03a8dd91c0a381c06a82f90a1e162412440ab802a375c06c80d51d1901d600a81fb00ea378470880d505f2143c11d407583f6016c00a807500e21d843fc87971bb6369c17c8187254e3854706869123ae373a03ac01501aa032c6ed81d50b1208746aa4061802a34846938d251a5e34a469882f90b120184287879703f6087491981b71a2a033c0ea8d1280871c6436c87390dde1b740218f6f076e126c252848f0b4e01d46938d251a5e34c469981950e523c8422e40758096126c01d848f094a1c6436c87391ede0edc03a8829019601c43b087f901b20554183819b030e0a4c6f940758db21c6439c807480871c6436c87390096005438f8043031a0bc2021c4cf0e321b6439c804b002a1c8436f871f0a6a02ac05783d11d7614f424d848f094a00ec0ec8d21275e010a0ecc6dd0db2169c00a86ef03b237646ed8de11bc6379428885890f224b820ecc7190db21ce406a80710ec21d8c3fc876f01b2055417c81871b5e4fb46a4818d905201d20c3c1fb0a2608ea055c6db0e321b6439c85350e3e3af441484e10dba4194267804b002a123c25285a7030e07649e1869705e60c640558de11bc606341b640ab8dba1b642d386ef0156346c6d68d9d1a761e441df8d9a815702ac68991d71a7d076600a82471d76371c6f28db11c06352c18180aa830f00ec36d871f0d4a1a5c123818703460bec0cd41a39a4e34a468d8fc71a39066e06580710ec249443fc80d90336384c6de85130451066e02d85112c2a06fc0fd8dc4830f00546ec8ddb1b3e3f1c6da40cb802a03540658d4082ab385470f8e0b0f2e3882099c7971b5d03666fb8df91bfe1e5c70040d381aa01c43b187b10ec21efc164823704b2061a021c4cf091e012c6938d191a4a34a468d80d905f207b40558061085e344c2738d2b0a12164c101403b8076349c0218d1a81574fb43ba87cf019101d636d871f0e6e1a52025c29f1a46012c1448001091e00546ea80d51bea58546f5404b802a1c649cb403b806e00d46d24015851e04cc0ec816900761c640d182a5033602ac6628075093e124c2528d231b1600046f48deb1bde00546fa851d1be637b431c804a815700ec0ec813303460a9414d81550156127c24980d2834701fc0ec4195880a2f3a069c1690e421b6c36c86df0e321c7c36e836f25ee0e8450e8d8b0002348c6d08de91bd60cb40698235034610bc7e381dd05fa019c6fa8dcb01f21a446bd8e4707965862055c03b285a0dbc6c580011a4636846f880d3034602ac1828df5032a32f46f7419b8e421c64858418f8db21b7c97d839c8267076411786d90266105420d816900761c8436f86dd1bce063c691828f05364bdc0008da1046a00d40398761241212e46b390dd0bea04b46f9418f831e125c255819b1ace37ac6f8858d009907660ed803b0dde106c0ec41db854a0a9c14d8d231b4200d46918d8b00761c8438c871f03fe07740ed81f083ff362c01d87210226077c74e81f19f06359a0edc7210dde1bc474e837683b308ac3d18b4883a7053c3b041cf8db61b6436f86dd0992391a0c6c6ef0de2136a0c2c3b11be501d61dc833702d200ec39086d90e321b74487890b03ce087c21382050bea04b46cb80751a610496377805d14f21f0453e8185017e09a201dc2a7054a0a6c2c3832f0662049401d8da11a4600d40b68df115fe1bbc53c815913a505b6252849f0926073a01dc32f054e0a3c152829b0075049614d82a5051e0a9c1978331024a00ee2ea818d0db21b748f1803a824b1c8438c871f01063684691803502da077437886d90dbe1b7425e800d024a4f6a0b6c587022605b40268d670b3e129424f81cf9bd637bc9418de8834708d47bf934083133474694867d1a6505d615c9629265d05962e1801c812f0f740da9274803b184c00e40938126025c23f834d0806410472c81c3055d04fe9e08104823b) (ReplayFast.packedGroup 6 0x1bc40b980150086009441d807500321c64377803105ee0eb41dc84290652015c1ee87cd0676494492a934100e2001401980372756524c38287d10fb20dec95a8d831a9e363ca4b80c1062a516a018c015107637046c283b9005e01c43b58821113a3712017c6ef0de200bc0198037006200d46a98dbb1a7a366c09e81d1018226d498a403b802a010c012883b00ea0064378803b075a104402b8061058e01cc6dc82f906521f34928882f00e200cc02840738de20bdc19487cd24a249549a0882f00e20014019805f1aa23564408837505663532030c0151076016c19587cd0f92494492a882f00e20014019805105ee017c6ad8d59048a357202fc79b03aa34dc25c8d4480a334f40ea8d52808300cc01880351aa2075469d403d806247ca01dc0150086009441d807500320aac00082f7007605a49a2403b8de205cc39087190e3e00ec0ee803307b63b0a01dc6ef0de2014409e881103aa0b1c07e8d42804b00ec68a802500c2349c03a80191a3a0bdc02f80431a5a34c428282431a32075468984d7007a03b201dc6f1004a05cc03a80191a3a0bdc02f80431a5a037437780730b6600ec8e7805d00820284282808d23a607ec1ed81a0811b348c039806100320232050c6ef004a1bc40b9803b239e01740208d2300e616cc03080190ebe0236249829f034501065578119196500ee0398041007501ce0308d27008634bc2b58d2f1a5a1bbc698864f0c6a0022020c1a71a4500ee01280750032347417b805f008634b468c82431a6100960308d2700ea006468e82f700be010c69680731a56134405380611a4e009468a80410076010c69680731a56134421880191a3a017c691829f034e064468d8d2f1a2e08d42b580f70495009601d804300c201cc69580751a5a349c00c8d1d05ee017c06e8d23034a06740c58d2f1a32345c31d81eb004900ee0218d2d00c2349c0398d2b09a210c4280871f0e4213dc03a80191a3a0bdc02f80dd1a460a7c01d8d1b0142345404680a79a320a2c69840a1846a017c37786f106ba2db45ba8045109e2ddc2b5811500ba089411e8b7d07ce51f2046cd1b00ea006468e81d50f76344a039d3a91a3601d40218d2d0d7e34cc3488d1f01ba49f2030d3a9008601d400c8d1d05ee017c69680dd0e421c64377849f091234bc694850300c201cc04685870b1a1b540758d16811b51546958d2f0dde1bc410e86d31a2a48cca9881d103aa06dc07f8e4080e734bc00a80191a36347403a80430e421b6438c86ef0e3e1b741788d1305ae3b544ea89cf09e219642c3836f291e511a030c019002a122403081891a3a34a40218d2d093e0aac03a82f701ba01cca2a86911c4e347c23b925a80e7010c69685031a5e01d400c8d1d05ee017c06e8d2b0866023410e94831a2a48cc0ce818b00e606da046cd2f0b1234c2030c019091234a468e8d1b046a01d49d587830f7a344c401806080eb010c00a8ddf1a4220ec03a87670f5a1d8c3b78761003236d404680a11baa029c04180ab1b3e00d40578de123f60492057c0150dde1bc424f84931bb2376c831842f1a8208cc07a953c8157005414f8dd4814f00540d2818b033a37846b293791b11028602180151bbe348400c8db51076023405080151a8201d43b1876f24a21c8437781e311023a8c08d80d1058e37642678ddd08764c3ca2d8de300da141411490d71bad028600a80431bbe348400c8db51076028400a83b91ba902860468083002a355401980750ece1eb43b191ed0ec21e34928805b01423594a0080f71bae047c05380ab1f66595c6bc81cd1b1102ae00a8de10dde37542c385dd0c664f742088d88814f16dc10e40a1802a37546aa80a71d3a02842c3821d1bc1029e00a8dd5014e403a046c0750ec61dbc3b0805b002a37540468d5502ee3624053c4111bae0c0c1228de28143005436d9419020e375c28182291bc502360b480150dde1bc4a4b80a11a8200c4831808d1bb2133c87b40a182d21bbc37880152a7a075407f8d8902e2359203ac0150dde1bc43a98dd9268220bc03892b11b3e350401981691aaa37540609497013643da039cd1703d63462033c019008600546968dc11bbe36ac41d838b276100660218019052637ba00cc2930512005402180af1076006431280671baa36846e5934105ea1da43e789ac80cf005414480af008620ec00c86251b4237541648dca803309b400a827f1baa368403382d526821da43e787630f621d843fc80151baa0cac02e8035002a375436d871f0d7e37d40a68ebb0d22147c6f68deb245a0064053866304b5019e6d093410ed21f3c3b087ef0ff200546ea827d04fe1c8436d87190e3e019c99b807306561afc6fa8ebb0d22147c0e78ded1bd637cc8f386d31bd2161c731836c80e71b6c38f82c7001a049a033c0150e3238a2030d4551eba34aa025c01500da350469d82c91a7d010e25286db0e3e033c0658043009601846d6849b091e381c03380a11b85019e01a80151bc239d43b087f91c2210bc92880d500b61b6436e82f702c608cc1b780f51c3a169c2879677036e14940a38d7080c3032c021804b00ce123c24d803b00e602ac0698075002a1fe490480611b3648e46ce40ab81b21d843fc9209018e0054030c0ab1bb636d46ec842f00c102ae9d880ab1b761e5c6e240738096010c0658067091e126c01d80730526)))) (q (q (ReplayFast.packedGroup 6 0xfe0118099004a029c2e88ca90a8e088c0378d0902f22fe43808cf5271e02ac0a88d05007e46e40178fcd0e56029445384af28dd02ae5da871d017a5322053c07500462ed4666800d17f20cec050806d004a1a8415e806f1a121bfc67a80a70d4a1a642578fb50cb619a2053c54b2416480c45381b510824a24206406f80ea1d04338802300de2ed2050c07500462ed4045941e8133008c5da809380da5322039c073189102469d38024811f18bc19a407387ae01ca046cd0518f214a43198d0901164e3c31e82828117071c30082bd07a604bc97a85488103059465440759666008caba407380462ed2038c3d7003101be1eb805d18910146351860500a100564068875251a144c17d801480d3170c08c875c800b0014034406d800a5722033c0050685018e00295f480c30014310405f800a4d1a02dc0052b8d0166002878e80af001478f4055800a39a2029c00522e501460028f46809b00148684047800a4642021c0050e4900c600286ec80574814018805d0062182422f802b0b0a53cc7118527018900c6304845f0056160c2ab85430b0a16cc04080430a4e53cc04780311c46009409680630132026c4a980471fbe090402680510e5e04dc131814509be538cacc909f03263c8c7ca899518a2141c296960280a304845f88cc70eae340a026c269007a22444478899108220b442d804b19822fb48138cf6809717a4a72863e808f388c018860908be00ac2c185570086018c04d80468057012c09d845f0062010c34f802b04d6117c025869f005604ec01884bc805700ac304809b057e518a025c45f009a1a7c025404d827204a4018809b0595011e13584bc8063011c22f869f041246f4018860908be160c375869f04120de404c955b0a6a078c4a682c10165011e22f81290272011c02c86ad005a13041da82af2241012e09c812906223b2a023c13908be1a7c104802b006300c42a4874c8087008c22f94f30a4e05fa020d677062500f68df8bfa802b20349fd801503de066201cc8d714da19ac54b40378d4e1b12019c093110900960118037015a00dc0198269075a00943a18ce9247608c42d6890f1d8e14dca1f4025806600dc01180390162009201cc03304d2083444c885b0046017404883310072056c01e82510ffa2dc43658b810296281c5418b8f101a2e8a01ec03700462d7c0198269041a2244430805d01221bd401d8b7122e2197402a867280770cc4011813f0366026c1118117130100e60198269041a22444308037004600e4128825d04ca0f5c4388121022600ec60490b3027e088c0d9403b8d9619cc60c844d01e100e6198803304d2083444c885b006e017404887fd07ae048460486cb1832052c5038a83184e4b0461a4037800a00dc198803300ba024407095c9057a338466c935f18d249dc44b8759160a338a01bc0230066038458e403584a246e2019c005021200ccae48cde8067008c5d283d7186e01bc0848ce513ce03cc67740318a6a1552017c6a70505009655d8159173d00660118bb6802b03741078644800b001425480190b661b643778005004a011c36e85ab003216cc377801500090096002807f0dde006401285870b66193c1cf4025800a00642d982a90099006600284ab000a0aa46f840158c9e039a002c005077200c2002c031000a010c012807500321bc401b802f053e00546ca8dab02ee060200ac015107600cc03887690f9e00d46c28d8305ee012a01ac6bf02ee020c02e82611122218401a8aa7286645a201ac6ef010601743788045002a0f6c995916915022aac51b86a90ffa29ca017c031053e00dc0188005002a010c012883b00ea006437786f1006a36140178d9b1aa601c43b1876f263234f4a9e80ff1f06358a01ac2f7006a1afc00a883b0e3200e42148d8300b61c843b28d611b5e074c95a403985ee016c00a872126821eec3b087670ed21eb43e780cd0eca0c8c1648039037a366469c8d870d22364c6cb92a71a9e07447bb40399abe053c6b94035802a1c846ca8dab006a03343b28f831add00de018802500ea006402180371b8200e46ad803b03aa36ac3dd8d46807301d40218019006e370417b8031002a009441d803300e21d843b4829f263648243e78dab00ce058c382841104360c8c0648dfd1a8e1ea41b881cd1ade35fc07280f903e6161c11c823b0372087433084b10072153c846403b802a20ec37780c103aa0b1c01e8d46806f01d400286bf0062005402180251076016c00c829f008201c43b080371b8e0bdc2088e03048a388201bc015107601c43b1876f0ec24c6c01b8d9b00764c64028403b9b364c6469e81cd1aee03e401d91d71b6500ee3488dbf1b8a07d40294037802a20ec03887690f9e1d8402d82f7006e00ec02b8d3b1aa24c6c0e68d7501f2017c6ce86911b5236bc0fa92a680bf1edc2088da280af0bdc00a883b00970b54191403b85ee01c43b487cf0ec61dbc06480890116034401d804a806f01c43b1876f0ec2482400a80370f76022c03680d100771a446d4403783aa34ec11a816306de104402f4031802a010c012883b00ea00640188def00020bdc00a87210e321c7c9d68df30a0a00dc3b0882f00e2350c01981d503b900de02d87210e321c7c91881bf1af607e40e58d6703ba3a74019858702da0132018c0150e320dfa002c03b000a00549d640058076) (q (ReplayFast.packedGroup 6 0x3fe404e411b818602e435e411987ae02c208bc0a5022b0f6c050410b8046032a084c023020f03a40b9410587b60242081c3db012503a61ed8098818b0314038860f00e5039607280ac804b03a401240fd8bbe0722012c5f5004903e62fb802481ef17e401240f589860092079c4c9004903c6265802481df071c01240ed8abe0092075c601004903a62ac802481cf1bfc33440378dfa00da043c3170291020610d808680f342ec0d640518d4e190a00ec6650355003e0b9804901ce0094036815b0c26003c0568529204a033a007c00f01ce0094024809b00a2056c01580a502ca00740418103049e01e411190b3136a048c040942481cf039c0568049002a033c26195d728d20a42073c4cf015a005402480cf00da056c29490251d72186422680c9287a02c2060c5290159003e0b982c70182005403684132372056c0248251001e033a072c3db015d03860568257015d00fe1aa8340802b005401f402f802a00ba06ec01517a1036600a825281af0054b0240d5802a042a041c0150105034e00a81d681a3005472e40a3802a028a067c0150505033600a845c8197005425e40c9802a213a063c0150fe5031600a94e0818300544a840bf802a323205bc015198d02c600a8b98815f005457d40ad802a2dea055c01516d1029e00a8b54814b00545c540a1802a2c2a04cc0151679024e00a8b2c812300545a0408f802a33fa045c0151a2101fe00a8c8280fb005462a4073802a335a038c0151a05017600a8cb480b70054609404f802a3142025c0151845012600a8bc2808b005456a403d802a2c5a01cc015158900ce00a8cb08033574401240178aa6009200ac03d0072008c00b833100da052c00a83f11302012200ac039002e052c03682c700ba00cc015922b140e457c38a889711321d6442d80e90032282c67b8c7b002a341a00cc039002e052c019806d140e457c01e805d011604b43af90951145005e01c917d007200f40068a0700ba509c01c802b0066008c012804b009e2d3c00b801916ea011437d86130a52171c8cd404f807200ac0258025004600ccaa983db166228bc8058af4809700cc0118cc2807b024402e8039006600f4015814b2456012c036915f081e1c54447889922ce1f6442d80e9009e016c0398071245e18644068bd480b700cc6158c4b0c32016a039c0230066067a027c033138602dc5f6404b807a00e40a583b900fe429a01ec03d136e00e40ab833100ba008c0198161009e0f5c5c9804b0031013e01e803902ae0cc402e80331856312c025c9e907ba260201ec105007301cc0278023036600cc039808f14f200f4106804b00722a8a025c03d011e0264019807314f2013c163940b041a226442d88970eb200cc050807c807b00cc039808f14f2017401e8891014a024c551804b194d024e052803300ba01cc0478a79007a226442d8891014e012c5538a9714da024c07440a7814a00cc02e8073011e29e401e889910b632ac0048c5b0126203430c8c88809720940258119299a4c4c2a1904500490296047803300ba01cc53c803d0132226442d88970eb2013c163802302c22974050cc0d130e0054623409987ae012a047c06d009d01ce02583d7011e05a4027805d00660cc44db83b90446108c1ee80992816312c0908c47130e1bd403985c101ae303204cc04f06620ee4111842307ba4934350805d136e00cc90d82650132312c0908c470b8251f46224099844605441578142811f013c02e803306620ee46558223194e108c1ee8f711949013e02580332962012c027808f1ad2176c01994d100661d6cac64091804600cc4ef408f8096013c019937715c5013e025804f011e0174019804b15c60f6c59385c1007a224441293131cf6009445d81c4811f012c01981130232023c1ed8a2f008301fc1119229077206a42ea8707070a006c020408f8096013e019800d15c5012e02e8023009e00cc15b80190122056c2e091bf1132216c54d8b93011e012c5ba852927f6277c6b6820b0662009410c825d050d012e306804b10c60092025c5c1237e226442d889110822094025408f8066008c0ad8a9b172617048df889910b62244420882501262dd48c3869f011d024e2948d6d00dd02460488023006601b44ef409180ba008c01982b7003208ac1868b4f1ad2176c5c98045157e45942a28891111e2094416856f204e044c048408f823a0092025d2870c26151c089804a81031a84333934b057605d40a640758d3e0de41da874c80b700cc60691cb185500ee2ee84ac80670574134803300760204070805d00b6304460a80bf181d016e07080750d421b2c02d8120810300cc1068891104a218403a83bb010206ec365811312fa01b40b040818102008c01d83d702e602fc5bb408180ba00ec106889110c20f5c5be83c3113500ce040834d00ea0834448884110c24104019808b036a023c1288025095e273433640818046307c011805d238602fc612403b84d20834448886100ea0cc404d87fd04a219cc070844d26ca00ea039d16928ce1a94039407580ea020401180e11e9d02362f9802481030204070808d00ba01d413480bf07ae2baa046c07501c20ea4040c2690046017403a8ac7017e2b0203ac17d04d101ce9ff802480df22ec012403f80e602840118bb5012601d40378cf5007e020c01280a71a12052c040816f0119) (ReplayFast.packedGroup 6 0x600083db0b22065c00480070022004c00b8003001a006c2a5860f0046029c0c9801d818205ca00bc003002d006e7ff8082802700440048591002a008c05880a5015a056c81e80ce8023164400840098b220024008c02b00390026004835700020f6c2c88023002a056c05681730a5253f4024800b9d72033a004c0230012164400180150022004c00c800b0052056c05680a50e46009c0899517036a03bc0e195450c26009404280488023008c0048591000200441058085019e0f6c014815b015a05cc05d80488023164400480770036008c0418011003e060c2d98013004b002400c85910046002c0ad80ad02e6029439185292a7e079407780892ac6501200fc5910012006c0088077003e008c0418003002a000408991bb21ee004c012825701c200a40528027a592033a012d0011cda05c47bd4013800200541ed80c88023000c006815f2c3a02d49b480248013000c006800902560102004c5910ba2000400483db00150026008855b0006164433285d1003a088c00989890772008c00a871b0e4647e40408135084e047418e890f26d20f741e583c903ca131c34e803102261a9406786f3001100462c885d1003a088c00983b902a6009c333801123f20a6c1478eb4803b1a7c00e401381de03ac009809f14fe054a014c15b2896029200cc3db0001004601682c3264e1a6c28e93d6800f008c05840018b2200642918003005e001c04880110052028400680450126031c3068075012e000200cc0030126004401780070122184c01480a1006602bc3068001013206d400c9248806700540018093002200bc00380910c2600a405084512a5a026401480030756024a017c0110052000c049869f015e031c00a802f0066184ca7e80908067000c01480110d3e02bc06380150142114404c8093075654b2017c0a1012600f406e860f01b5004601480030142024c008869f013202bc00a845100de00f426c84af01f100a600a80030056005c0068fff0106031c04c802f019d005e07780170b8a00a2017c65d00060034022802300720cec049825f021e0244a7e803c8053182c0778013013e280ca8b40258006002c0008115004a1c7400e8003000e002c00883db01320244063806901060ee4111837f06260c741ee8037019d009600181030015007630680010016000c081800b0006001c0828003001603a4001800b022a0044309801c8017008c0088007009202940ad800b0c2605cc3068001003b06d49698019908e22b4a3880ce802303bc00c400b804605cc0ad80ad0a52001c024825f019d0026083800900a20332004c1070d8621ec43c882522ce58cc396805c8003001ca558003005e027c00c8043001202e4005801103be29fc9b38281004a0f4402f8033124a000400e815280034c1400086e10236019424f85a88003020c9828925019e030c014803104e6120400081fd021900ce00380c50e1e00a409481510bba0e7c88b4029855e00b4033843d00c90096003803e8023001c02180c3295600bc04f801907761064111804d083e0f4497f86eb0dca1ba408d82810b6203147d390cd21e63fac98680fb05f24a72005c0c3017252ac00184bf098e145428d93670832088c1e8874d25fe1bac3728a010f6617142d8803a8013001ca558003005e006401281e103be29fc0898053095e20a400880b5012a037c9eb80290cca110421d84ad0b6600241e883d500be1a4400580c502ce11ac0a080830d0a27d408b400b80c6033c04380010baa020a000cee30002002c33e939d1f3d00260018007005e00940f08a7f00a620a400880df003202549eb843b088212b42d98447016a038c25781df022652ac372803500be00249f29075260100261ee80c5239a11ac0a080830d0a035402e8033001202fc294901e806b0d1c37283390882111c00184af03be52ac21185e10b62031406780150cba039401a80e7020e409429480b68023027c008809d03820d5410b4053800e00bc0128a7f03c2014c06f805700be01843738ebc80c3001c53f81df0032018407f8151010605040628ebd0dc24f6a030c2af1d79015e003802f004a07840ef8a7f00a6027ca1883d10e9a1ba41aa80572a7e0f940b5892a80af0f440ef80b503c2038c21185e11f4201ea029c003000e02740e0803f8dd600744664019805e006407980f8805f0b041ea83d30dd24eca00cc0eb0026027c0128a7f0031009610d86c8800f0184774800701de03ac04f8025002603e407a80f31cca00bc00c8a0114fe1ecc9858221007500be1608408802703b407880f6800f3ba403583f7000e004c20581e88027000c3a0805302220c74774806b000e1a940848013001a0ce406780150cba1b0c43d8861110e428c38280a28027151c0094019803200b2009c0d90141000e209806d000603bc15e840d07a603cc054400380060af482083d30dd2050a001c013036a070c001808f06621a8415e91b90c5e4ce4ae2802f127e396434d8143039a480c22080b3084602dc9f283b900f1000e00680130c2606d401f85732cba12bc3529017108e22b43958003019d00fe3178142806b031403980d308c9004e00a805700fe033c038808b023e004c43d8861006a428a009c2bd007e1a84360928d0d4a0c74009886680af0af4350809b0c1a4d7c02b823e823f022c294807081f303bc07580f8823b))) (q (ReplayFast.packedGroup 3 0x3f418880ed011900661ac80190195005e090852900b50026011800782e600640684005802e0eec01180cb002e0f5c3a080bd0106006c00280090c663dcc0118007014a029c2a281930c1e1a8400e401b802e008c00d8023002e046400b83d70012008c0028633015a001c0528eb10d4a033c2388014800b182c3a080170776008c00280ca80370eec06840098046002400d806d02b50076075804280370f5c00b40098012005e000810b082601b4350801700b60214774804b00d6008c055804f024204c4041951d104a321a00bc6a101d6011a009c023001d0046011814b001b000406540098776042a003c01d02b5) (q (ReplayFast.packedGroup 2 0x3c1eb8001002e035c8124009800600ac002802300920f5c000807c8007008c00680030026001430680588007000c00283590e82015400640038032000c1eb804b00fa01b400480150036016c00b84510015006e00c800306b206cc19887fd04ca1a8c04d82150c1a0ee41118021216626d44d98101127e) (ReplayFast.packedGroup 0 0x5910012000c0158005019e008c0088007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39439 : (runProg 6 (evenMask 217) (s39439,get4 s39439 0) p39439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7403,(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R (R Z4675 u114 114) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1589 96),(R (R Z5506 u120 120) u124 124),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6590 u111 111),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u115 115),Z4867,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u100 Z1796 100),(R (R Z5750 u120 120) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2634 u52 52),(R Z6829 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4221,(R Z7748 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5269,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R Z5851 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z6997 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4390,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1369,Z5374,Z1369,Z1369⟩,⟨Z2186,(R Z6282 u111 111),Z2186,Z2186⟩,⟨Z3388,Z7211,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,Z7455,(R u65 Z25 65)⟩,⟨(R u78 Z795 78),Z4768,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u96 Z1652 96),(R Z5548 u120 120),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2412,(R Z6706 u111 111),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R Z7631 u111 111),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4889 u114 114) u115 115),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u100 Z1859 100),(R Z5772 u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6870,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z465 u14 14),Z4254,Z7772,(R Z465 u14 14)⟩,⟨Z1198,(R Z5289 u120 120),Z1198,Z1198⟩,⟨(R Z2024 u111 111),Z5986,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u126 Z3205 126),Z7049,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z586,(R Z4530 u114 114),Z586,Z586⟩,⟨Z1391,(R Z5392 u115 115),Z1391,Z1391⟩,⟨Z2225,(R Z6362 u28 28),Z2225,Z2225⟩,⟨Z3446,(R Z7251 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7506,(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4790,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5570 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6748,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3985,Z7684,(R u71 Z330 71)⟩,⟨(R u117 Z1064 117),(R Z5203 u115 115),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z5796 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6895,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z497,Z4287,(R Z7824 u111 111),Z497⟩,⟨(R u57 Z1248 57),(R Z5312 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),Z6058,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7128 u28 28),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4585,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1461,(R Z5416 u120 120),Z1461,Z1461⟩,⟨Z2254,Z6430,Z2254,Z2254⟩,⟨Z3519,Z7279,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,Z7551,(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,(R Z4823 u120 120),Z895,Z895⟩,⟨(R u100 Z1751 100),Z5716,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2521 57),Z6787,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4038 u120 120),(R Z7720 u111 111),(R u71 Z362 71)⟩,⟨Z1112,Z5228,Z1112,Z1112⟩,⟨Z1951,(R (R Z5823 u114 114) u115 115),Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R Z6961 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z541,Z4334,Z541,Z541⟩,⟨Z1317,Z5333,Z1317,Z1317⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7163,Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4630 u115 115),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1566,(R Z5471 u124 124),Z1566,Z1566⟩,⟨Z2308,Z6518,Z2308,Z2308⟩,⟨Z3591,Z7347,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,Z7419,(R u1 Z9 1)⟩,⟨(R Z754 u111 111),(R (R Z4687 u114 114) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1594,Z5534,Z1594,Z1594⟩,⟨(R u126 Z2391 126),(R Z6618 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z247,Z3837,Z7600,Z247⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4871 u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5755 u114 114),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u117 Z2749 117),(R Z6840 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4227,(R Z7753 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5274 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R (R Z5862 u114 114) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3056 121),Z7005,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z574,(R Z4398 u114 114),Z574,Z574⟩,⟨Z1375,(R Z5379 u120 120),Z1375,Z1375⟩,⟨Z2194,Z6306,Z2194,Z2194⟩,⟨Z3415,Z7221,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,Z7469,(R u65 Z32 65)⟩,⟨(R u78 Z799 78),Z4775,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5552,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2422,Z6719,Z2422,Z2422⟩⟩,⟨⟨(R u7 Z310 7),Z3883,(R Z7647 u28 28),(R u7 Z310 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4896 u115 115) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5777 u114 114) u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2831,(R Z6882 u111 111),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z473 78),Z4269,Z7782,(R u78 Z473 78)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5293 u115 115),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2044,Z6002,Z2044,Z2044⟩,⟨Z3231,(R Z7072 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z593,(R Z4546 u124 124),Z593,Z593⟩,⟨(R u84 Z1422 84),(R Z5397 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2237 u111 111),Z6378,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3470,(R Z7256 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R Z7522 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z4794 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R (R Z5575 u114 114) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2497,(R Z6754 u28 28),Z2497,Z2497⟩⟩,⟨⟨Z334,Z3994,(R Z7692 u28 28),Z334⟩,⟨Z1077,Z5208,Z1077,Z1077⟩,⟨(R u117 Z1911 117),Z5801,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6900,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z514,(R Z4295 u115 115),(R Z7831 u111 111),Z514⟩,⟨(R u121 Z1270 121),Z5318,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2091 57),(R Z6090 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z651 u69 69),Z4594,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1485,Z5423,Z1485,Z1485⟩,⟨(R Z2264 u36 36),Z6450,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3545,(R Z7287 u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R Z7561 u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z4851,Z907,Z907⟩,⟨Z1765,(R Z5726 u114 114),Z1765,Z1765⟩,⟨Z2570,Z6795,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z366 71),Z4046,(R Z7733 u28 28),(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),(R Z5233 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1956,(R (R Z5829 u115 115) u120 120),Z1956,Z1956⟩,⟨(R u121 Z2962 121),Z6975,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,(R Z4347 u114 114),Z546,Z546⟩,⟨(R Z1337 u94 94),(R Z5338 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2145,Z6198,Z2145,Z2145⟩,⟨Z3357,(R Z7178 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z4642 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),Z5480,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6538 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3611,(R Z7358 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,Z7438,(R u1 Z15 1)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R Z4699 u115 115) u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1638 96),(R Z5539 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2403,Z6638,Z2403,Z2403⟩⟩,⟨⟨(R Z271 u14 14),Z3859,Z7613,(R Z271 u14 14)⟩,⟨(R u84 Z1004 84),Z4876,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1851 100),Z5761,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u117 Z2761 117),(R Z6844 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z436,(R Z4235 u115 115),(R Z7758 u28 28),Z436⟩,⟨(R u71 Z1167 71),Z5278,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R (R Z5872 u120 120) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7023,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z578,(R Z4410 u120 120),Z578,Z578⟩,⟨Z1379,Z5383,Z1379,Z1379⟩,⟨Z2202,Z6322,Z2202,Z2202⟩,⟨Z3427,Z7232,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7474,(R u1 Z36 1)⟩,⟨(R u96 Z804 96),(R Z4779 u115 115),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u1 Z1666 1),Z5559,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2427,Z6727,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z317 7),Z3911,Z7661,(R u7 Z317 7)⟩,⟨(R Z1046 u53 53),(R Z4903 u124 124),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1882,(R (R Z5786 u120 120) u124 124),Z1882,Z1882⟩,⟨Z2842,Z6887,Z2842,Z2842⟩⟩,⟨⟨Z480,Z4274,(R Z7788 u111 111),Z480⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5300 u114 114) u120 120),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R Z2053 u36 36),(R Z6018 u111 111),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3246,(R Z7085 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z597,Z4558,Z597,Z597⟩,⟨(R u84 Z1428 84),Z5402,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2241 u111 111),Z6398,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3489,Z7266,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z7527 u28 28),(R u65 Z69 65)⟩,⟨Z864,(R Z4811 u124 124),Z864,Z864⟩,⟨Z1729,(R (R Z5584 u120 120) u124 124),Z1729,Z1729⟩,⟨(R Z2502 u111 111),Z6758,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u7 Z338 7),Z4014,Z7699,(R u7 Z338 7)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨Z1925,(R Z5810 u115 115),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z6913,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z522,(R Z4305 u124 124),Z7839,Z522⟩,⟨(R u121 Z1277 121),(R Z5322 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6114,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,Z7152,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z683 78),(R Z4603 u115 115),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5429 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2272,Z6470,Z2272,Z2272⟩,⟨Z3563,Z7301,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3822,(R Z7578 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨Z935,(R Z4857 u124 124),Z935,Z935⟩,⟨Z1782,(R Z5733 u115 115),Z1782,Z1782⟩,⟨(R (R Z2585 u54 54) u58 58),Z6802,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z4197,(R Z7737 u28 28),(R u71 Z370 71)⟩,⟨(R Z1128 u94 94),Z5260,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1965,(R Z5836 u120 120),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,(R Z4363 u124 124),Z551,Z551⟩,⟨Z1352,Z5365,Z1352,Z1352⟩,⟨(R (R Z2161 u46 46) u58 58),Z6218,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,(R Z7192 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z4651 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1580 96),(R Z5492 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2339,(R Z6554 u28 28),Z2339,Z2339⟩,⟨Z3632,Z7377,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7448 u28 28),(R u65 Z19 65)⟩,⟨(R u78 Z785 78),(R (R Z4722 u120 120) u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u96 Z1642 96),Z5543,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2407,(R Z6662 u111 111),Z2407,Z2407⟩⟩,⟨⟨(R u78 Z291 78),Z3863,Z7619,(R u78 Z291 78)⟩,⟨(R u84 Z1008 84),(R Z4884 u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1855 100),Z5767,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6852,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z456,(R Z4246 u124 124),(R Z7765 u28 28),Z456⟩,⟨(R u71 Z1174 71),Z5284,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z5970,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),Z7033,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z582,(R Z4415 u124 124),Z582,Z582⟩,⟨Z1386,(R Z5388 u124 124),Z1386,Z1386⟩,⟨Z2212,Z6346,Z2212,Z2212⟩,⟨Z3437,Z7241,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7485,(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4784,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5565,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6742,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z322 71),Z3947,Z7673,(R u71 Z322 71)⟩,⟨(R u117 Z1053 117),Z5198,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1897 u53 53),(R Z5791 u115 115),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2865 117),(R Z6891 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u78 Z484 78),Z4282,Z7819,(R u78 Z484 78)⟩,⟨Z1235,(R (R Z5305 u115 115) u124 124),Z1235,Z1235⟩,⟨(R u100 Z2061 100),Z6042,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7104 u111 111),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4571 u115 115),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5409 u115 115) u120 120),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2246,Z6414,Z2246,Z2246⟩,⟨Z3503,Z7274,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7534,Z88⟩,⟨(R Z885 u20 20),Z4818,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1739 100),Z5710,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2506,Z6764,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z342 7),(R Z4026 u114 114),Z7714,(R u7 Z342 7)⟩,⟨(R u30 Z1090 30),Z5224,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5817 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6940,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z529,Z4310,(R Z7850 u111 111),Z529⟩,⟨Z1288,Z5329,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6134,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,Z7158,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z693 78),Z4618,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5465,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2283 100),Z6502,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3572,(R Z7322 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3826,(R Z7589 u28 28),(R u84 Z184 84)⟩,⟨Z943,(R Z4862 u114 114),Z943,Z943⟩,⟨(R Z1790 u36 36),(R (R Z5741 u114 114) u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2629,(R Z6815 u111 111),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z392 1),Z4211,(R Z7743 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R Z5265 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,(R (R Z5844 u115 115) u120 120),Z1974,Z1974⟩,⟨(R u57 Z3021 57),(R Z6993 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z559,Z4382,Z559,Z559⟩,⟨(R Z1363 u28 28),(R Z5370 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2175,Z6250,Z2175,Z2175⟩,⟨Z3382,(R Z7205 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4666 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1584 96),(R (R Z5497 u114 114) u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2346 u125 125),Z6574,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3642,Z7384,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7405,(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R (R Z4682 u114 114) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,(R Z5508 u124 124),Z1590,Z1590⟩,⟨(R u126 Z2386 126),Z6598,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3831,(R (R Z7594 u28 28) u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),Z4868,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1817 u115 115),(R Z5752 u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2635 u52 52),Z6833,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4222,(R Z7749 u28 28),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5270,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z5852 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R (R Z6998 u28 28) u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4391,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1370,Z5375,Z1370,Z1370⟩,⟨Z2187,Z6294,Z2187,Z2187⟩,⟨Z3390,(R Z7212 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,Z7456,(R u65 Z26 65)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4770,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5549 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2413,Z6713,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z306 7),Z3880,Z7637,(R u7 Z306 7)⟩,⟨(R u84 Z1013 84),(R (R Z4891 u114 114) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5773,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u126 Z2818 126),(R Z6871 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4257,Z7776,(R u78 Z467 78)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5290 u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2030,(R Z5990 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3207 126),(R Z7050 u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z587,(R Z4531 u114 114),Z587,Z587⟩,⟨Z1392,(R Z5394 u120 120),Z1392,Z1392⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3447,(R Z7252 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,Z7508,(R u1 Z45 1)⟩,⟨(R u65 Z845 65),Z4791,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5571,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2479 u64 64),Z6749,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3986,(R Z7688 u28 28),(R u71 Z331 71)⟩,⟨(R u117 Z1067 117),(R Z5205 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R Z5797 u115 115),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6896,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z499,(R Z4290 u114 114),Z7826,Z499⟩,⟨(R u57 Z1251 57),Z5313,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,(R Z6062 u28 28),Z2083,Z2083⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7129 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u78 Z631 78),Z4586,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1464,(R Z5417 u124 124),Z1464,Z1464⟩,⟨Z2255,Z6434,Z2255,Z2255⟩,⟨Z3521,(R Z7280 u111 111),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,Z7552,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R Z4824 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1753 100),Z5718,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2522 57),Z6789,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4041 u124 124),Z7722,(R u71 Z363 71)⟩,⟨Z1114,(R Z5229 u114 114),Z1114,Z1114⟩,⟨Z1952,(R (R Z5825 u114 114) u120 120),Z1952,Z1952⟩,⟨(R u121 Z2956 121),Z6965,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z543,Z4338,Z543,Z543⟩,⟨Z1322,(R Z5334 u114 114),Z1322,Z1322⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z3352,(R Z7164 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4631 u115 115),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1568,Z5472,Z1568,Z1568⟩,⟨Z2310,(R Z6522 u111 111),Z2310,Z2310⟩,⟨Z3608,(R Z7355 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z7420 u111 111),(R u1 Z12 1)⟩,⟨Z758,(R Z4689 u114 114),Z758,Z758⟩,⟨Z1595,Z5535,Z1595,Z1595⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6626,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R Z268 u14 14),Z3840,Z7601,(R Z268 u14 14)⟩,⟨(R u84 Z1001 84),(R Z4873 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1848 100),(R Z5758 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2755 117),(R Z6841 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4230 u114 114),(R Z7754 u28 28),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R Z5275 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3057 121),Z7016,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z575,(R Z4399 u114 114),Z575,Z575⟩,⟨Z1376,(R Z5380 u124 124),Z1376,Z1376⟩,⟨Z2196,(R Z6310 u28 28),Z2196,Z2196⟩,⟨Z3420,Z7223,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7470,(R u65 Z33 65)⟩,⟨(R u96 (R u78 Z800 78) 96),Z4776,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5553 u114 114),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2423,Z6720,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z314 7),Z3884,(R Z7648 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z1017 84),(R Z4897 u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5778 u114 114),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2832,Z6884,Z2832,Z2832⟩⟩,⟨⟨(R u78 Z477 78),Z4270,Z7783,(R u78 Z477 78)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5295 u120 120),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2045,Z6006,Z2045,Z2045⟩,⟨(R (R Z3232 u61 61) u64 64),Z7076,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z594,(R Z4547 u124 124),Z594,Z594⟩,⟨Z1423,(R Z5398 u115 115),Z1423,Z1423⟩,⟨(R Z2238 u111 111),Z6382,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3471,Z7259,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R Z7524 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z4796 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5576 u114 114),Z1706,Z1706⟩,⟨Z2498,Z6755,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z335 7),Z4006,(R Z7693 u28 28),(R u7 Z335 7)⟩,⟨(R u30 Z1078 30),Z5211,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u117 Z1914 117),(R (R Z5804 u114 114) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2939 57),(R Z6907 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z515,(R Z4301 u120 120),Z7833,Z515⟩,⟨(R u121 Z1271 121),Z5319,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z6098,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,(R Z7133 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z679 78),(R Z4598 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1487,Z5424,Z1487,Z1487⟩,⟨(R Z2267 u36 36),(R Z6454 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3546,Z7289,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z7563,Z141⟩,⟨(R Z915 u114 114),Z4852,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1776,(R Z5727 u115 115),Z1776,Z1776⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6796 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z367 71),Z4189,(R Z7734 u28 28),(R u71 Z367 71)⟩,⟨(R Z1124 u94 94),Z5234,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,(R (R Z5830 u115 115) u124 124),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z6976,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,(R Z4350 u115 115),Z547,Z547⟩,⟨(R Z1339 u94 94),Z5339,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2151,Z6206,Z2151,Z2151⟩,⟨Z3359,Z7179,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z4643 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1577 u32 32),(R Z5486 u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6542 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3612,(R (R Z7359 u28 28) u111 111),Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,Z7440,(R u1 Z16 1)⟩,⟨(R Z780 u14 14),(R (R Z4702 u115 115) u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u96 Z1639 96),(R Z5540 u124 124),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2404,(R Z6642 u111 111),Z2404,Z2404⟩⟩,⟨⟨(R u78 Z287 78),Z3860,Z7614,(R u78 Z287 78)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4881 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5763 u115 115),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u117 Z2764 117),(R (R Z6845 u28 28) u111 111),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z440,(R Z4242 u120 120),(R Z7759 u28 28),Z440⟩,⟨(R u71 Z1169 71),(R Z5279 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z5954,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7024 u111 111),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z579,(R Z4411 u120 120),Z579,Z579⟩,⟨Z1381,(R Z5384 u114 114),Z1381,Z1381⟩,⟨Z2204,Z6326,Z2204,Z2204⟩,⟨Z3428,Z7234,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7476 u111 111),(R u1 Z37 1)⟩,⟨Z811,(R Z4781 u120 120),Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5560 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6731,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z319 71),Z3919,Z7667,(R u71 Z319 71)⟩,⟨(R Z1047 u53 53),Z5193,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1893,(R Z5787 u120 120),Z1893,Z1893⟩,⟨Z2843,Z6888,Z2843,Z2843⟩⟩,⟨⟨Z481,Z4275,(R Z7791 u111 111),Z481⟩,⟨(R u84 Z1220 84),(R (R Z5301 u114 114) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2055 u36 36),Z6026,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3255,Z7089,Z3255,Z3255⟩⟩,⟨⟨Z598,Z4562,Z598,Z598⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5405 u114 114) u120 120),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨Z3498,(R Z7269 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R (R Z7528 u28 28) u111 111),(R u65 Z70 65)⟩,⟨Z871,Z4815,Z871,Z871⟩,⟨(R Z1734 u36 36),(R Z5585 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2503 u111 111),Z6760,(R Z2503 u111 111),(R Z2503 u111 111)⟩⟩,⟨⟨(R u7 Z339 7),Z4018,Z7701,(R u7 Z339 7)⟩,⟨(R u30 Z1084 30),(R Z5219 u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1928,(R (R Z5814 u120 120) u124 124),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z523,(R Z4306 u124 124),(R Z7841 u111 111),Z523⟩,⟨(R u121 Z1279 121),(R Z5324 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6118,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z687 78),(R Z4610 u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5430,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),(R Z6482 u111 111),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3564,(R Z7304 u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3823,Z7582,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z938 u20 20),Z4858,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1787 u36 36),(R Z5735 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6808 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z386,Z4198,(R (R Z7738 u28 28) u111 111),Z386⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨Z1966,(R Z5837 u124 124),Z1966,Z1966⟩,⟨Z3018,Z6986,Z3018,Z3018⟩⟩,⟨⟨Z553,Z4366,Z553,Z553⟩,⟨Z1355,Z5366,Z1355,Z1355⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6222 u111 111),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3376,Z7196,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R Z4654 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1581 96),Z5493,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2342 u111 111) u125 125),(R (R Z6558 u28 28) u111 111),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3633,Z7378,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7449 u28 28),(R u65 Z21 65)⟩,⟨(R u96 (R u78 Z787 78) 96),(R (R Z4723 u120 120) u124 124),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1649 96),Z5544,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2408,Z6674,Z2408,Z2408⟩⟩,⟨⟨(R u78 Z293 78),Z3864,(R Z7620 u111 111),(R u78 Z293 78)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4886 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5768 u114 114),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6863,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z460,(R Z4247 u124 124),(R (R Z7767 u28 28) u111 111),Z460⟩,⟨(R u71 Z1175 71),Z5285,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5974,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),Z7038,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z583,Z4417,Z583,Z583⟩,⟨Z1388,Z5389,Z1388,Z1388⟩,⟨Z2213,Z6350,Z2213,Z2213⟩,⟨Z3441,Z7242,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3730,(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4785,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R Z5566 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6743,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z327 71),(R Z3955 u115 115),Z7674,(R u71 Z327 71)⟩,⟨(R u117 Z1056 117),Z5200,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1898,(R Z5793 u120 120),Z1898,Z1898⟩,⟨(R u117 Z2866 117),Z6892,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z485 78),Z4283,(R Z7820 u111 111),(R u78 Z485 78)⟩,⟨(R u57 Z1239 57),(R Z5306 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2067 100),Z6046,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7108 u28 28),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4578 u120 120),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1447,(R (R Z5410 u115 115) u124 124),Z1447,Z1447⟩,⟨Z2248,Z6418,Z2248,Z2248⟩,⟨Z3505,(R Z7275 u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,Z7535,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z4819,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1740 100),(R Z5711 u114 114),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2507,(R Z6769 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z343 7),(R Z4027 u114 114),Z7717,(R u7 Z343 7)⟩,⟨Z1103,Z5225,Z1103,Z1103⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5818 u115 115),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6942,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,Z4311,Z535,Z535⟩,⟨(R u30 Z1293 30),Z5330,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2123 121),Z6150,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z7159,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z696 78),Z4619,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5466,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2286 100),Z6506,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3574,Z7326,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3827,(R Z7590 u28 28),(R u100 Z185 100)⟩,⟨(R u84 Z944 84),(R Z4863 u115 115),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1791,(R Z5742 u114 114),Z1791,Z1791⟩,⟨Z2630,Z6818,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z398 1),Z4213,(R Z7744 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R Z5266 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R (R Z5845 u115 115) u124 124),Z1975,Z1975⟩,⟨(R u57 Z3022 57),(R Z6994 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,Z4383,Z561,Z561⟩,⟨(R Z1364 u28 28),(R Z5371 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,(R Z6254 u28 28),Z2177,Z2177⟩,⟨Z3384,Z7207,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4667 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1585 96),(R Z5498 u114 114),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2377 126),Z6578,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3644,(R Z7385 u111 111),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R Z7413 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R (R Z4683 u114 114) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,Z5532,Z1591,Z1591⟩,⟨(R u126 Z2388 126),Z6602,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),Z4869,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1845 100),Z5753,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2637 u52 52),Z6835,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4223,(R Z7750 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5271 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z7000 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4394,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1372,(R Z5376 u114 114),Z1372,Z1372⟩,⟨Z2188,Z6298,Z2188,Z2188⟩,⟨Z3412,(R Z7217 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,Z7457,(R u65 Z27 65)⟩,⟨(R u78 Z797 78),Z4773,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5550,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2415,Z6716,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z308 7),Z3881,Z7639,(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4892 u114 114) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5774 u114 114) u115 115),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2825,Z6873,Z2825,Z2825⟩⟩,⟨⟨Z469,Z4258,Z7777,Z469⟩,⟨(R Z1205 u20 20),Z5291,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2033,Z5994,Z2033,Z2033⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7058 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z588,(R Z4534 u115 115),Z588,Z588⟩,⟨Z1393,(R Z5395 u124 124),Z1393,Z1393⟩,⟨Z2235,Z6370,Z2235,Z2235⟩,⟨Z3449,(R Z7253 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z7516,(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4792,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R (R Z5572 u114 114) u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6750,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3987,(R Z7690 u28 28),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),(R Z5206 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1908,(R Z5799 u120 120),Z1908,Z1908⟩,⟨(R (R Z2902 u54 54) u64 64),Z6897,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z503,(R Z4291 u114 114),(R Z7827 u111 111),Z503⟩,⟨(R u121 Z1265 121),Z5316,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z6066,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,(R Z7130 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z632 78),Z4587,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1473 u61 61),Z5420,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2258,(R Z6438 u111 111),Z2258,Z2258⟩,⟨Z3522,Z7283,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,Z7553,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z4825,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,(R Z5722 u120 120),Z1756,Z1756⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6790 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4042 u124 124),(R Z7727 u111 111),(R u71 Z364 71)⟩,⟨Z1118,(R Z5230 u115 115),Z1118,Z1118⟩,⟨Z1953,(R (R Z5826 u114 114) u124 124),Z1953,Z1953⟩,⟨(R u121 Z2957 121),Z6967,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z544,Z4342,Z544,Z544⟩,⟨Z1328,(R Z5335 u115 115),Z1328,Z1328⟩,⟨Z2138,Z6190,Z2138,Z2138⟩,⟨Z3353,(R Z7167 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4638 u120 120),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1571,(R Z5476 u115 115),Z1571,Z1571⟩,⟨Z2313,Z6530,Z2313,Z2313⟩,⟨Z3609,(R Z7356 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3671,(R Z7424 u28 28),(R u1 Z13 1)⟩,⟨Z765,(R Z4690 u114 114),Z765,Z765⟩,⟨Z1605,(R Z5536 u114 114),Z1605,Z1605⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6630,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R Z269 u14 14),Z3854,Z7606,(R Z269 u14 14)⟩,⟨(R u84 Z1002 84),(R Z4874 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1849 100),(R Z5759 u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u117 Z2757 117),(R Z6842 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4231 u114 114),(R Z7755 u28 28),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5276,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R (R Z5867 u115 115) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),Z7018,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z576,(R Z4402 u115 115),Z576,Z576⟩,⟨Z1377,Z5381,Z1377,Z1377⟩,⟨Z2198,Z6314,Z2198,Z2198⟩,⟨Z3422,(R Z7224 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R Z7471 u111 111),(R (R u65 Z34 65) u69 69)⟩,⟨(R u96 Z801 96),Z4777,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1659,(R Z5554 u115 115),Z1659,Z1659⟩,⟨Z2425,(R Z6721 u28 28),Z2425,Z2425⟩⟩,⟨⟨(R u7 Z315 7),Z3885,(R (R Z7649 u28 28) u111 111),(R u7 Z315 7)⟩,⟨Z1023,(R (R Z4901 u120 120) u124 124),Z1023,Z1023⟩,⟨(R u100 Z1866 100),(R (R Z5781 u115 115) u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2833,Z6885,Z2833,Z2833⟩⟩,⟨⟨(R u78 Z478 78),Z4271,(R Z7784 u111 111),(R u78 Z478 78)⟩,⟨(R u96 Z1210 96),(R Z5296 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2050,Z6010,Z2050,Z2050⟩,⟨(R (R Z3233 u61 61) u64 64),Z7078,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z595,Z4554,Z595,Z595⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5400 u120 120),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2239,Z6386,Z2239,Z2239⟩,⟨Z3472,Z7261,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R Z7525 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R Z4797 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R (R Z5578 u115 115) u120 120),Z1712,Z1712⟩,⟨Z2499,Z6756,Z2499,Z2499⟩⟩,⟨⟨(R u7 Z336 7),Z4010,(R (R Z7694 u28 28) u111 111),(R u7 Z336 7)⟩,⟨Z1079,Z5212,Z1079,Z1079⟩,⟨(R Z1919 u69 69),(R (R Z5805 u114 114) u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2940 57),Z6910,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z518,(R Z4302 u120 120),(R Z7834 u111 111),Z518⟩,⟨(R u121 Z1274 121),Z5320,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),Z6102,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,(R (R Z7134 u28 28) u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z680 78),(R Z4599 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1490,(R Z5425 u114 114),Z1490,Z1490⟩,⟨Z2269,Z6462,Z2269,Z2269⟩,⟨Z3547,(R Z7291 u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3787,(R Z7568 u28 28),(R Z162 u20 20)⟩,⟨Z917,(R Z4853 u114 114),Z917,Z917⟩,⟨Z1777,(R Z5729 u120 120),Z1777,Z1777⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6798,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z4191,(R Z7735 u28 28),(R u71 Z368 71)⟩,⟨(R Z1126 u94 94),Z5258,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,(R Z5831 u115 115),Z1962,Z1962⟩,⟨(R (R u121 Z2964 121) u125 125),Z6978,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z548,(R Z4358 u120 120),Z548,Z548⟩,⟨(R Z1340 u94 94),Z5363,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6210,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,Z7182,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4646,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1578 u32 32),(R Z5488 u114 114),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6546 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z7364,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,(R Z7446 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z782 u14 14) u32 32),(R (R Z4703 u115 115) u124 124),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u96 Z1640 96),Z5541,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2405,Z6650,Z2405,Z2405⟩⟩,⟨⟨(R u78 Z288 78),Z3861,(R Z7615 u111 111),(R u78 Z288 78)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4882,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u100 Z1853 100),(R Z5765 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6847 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z444,(R Z4243 u120 120),(R Z7762 u28 28),Z444⟩,⟨(R u71 Z1171 71),(R Z5282 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z5958,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7027,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z580,(R Z4413 u124 124),Z580,Z580⟩,⟨Z1384,(R Z5385 u115 115),Z1384,Z1384⟩,⟨Z2207,Z6330,Z2207,Z2207⟩,⟨Z3430,(R Z7235 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,Z7479,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z4782 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),(R Z5563 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,Z6733,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z320 71),Z3939,Z7668,(R u71 Z320 71)⟩,⟨(R Z1049 u53 53),Z5194,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),(R Z5788 u124 124),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2849 u53 53),Z6889,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z482,Z4278,Z7793,Z482⟩,⟨(R u96 Z1222 96),(R Z5302 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u100 Z2057 100),Z6030,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7097 u28 28),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z599,(R Z4566 u114 114),Z599,Z599⟩,⟨(R u96 Z1432 96),(R (R Z5406 u114 114) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2243,Z6406,Z2243,Z2243⟩,⟨Z3500,Z7272,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7530 u28 28),(R u65 Z71 65)⟩,⟨Z873,Z4816,Z873,Z873⟩,⟨(R Z1735 u36 36),(R Z5586 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2504 u111 111),(R Z6761 u111 111),(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R u7 Z340 7),Z4022,Z7706,(R u7 Z340 7)⟩,⟨(R u30 Z1087 30),(R Z5220 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1931,(R Z5815 u120 120),Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z525,(R Z4307 u124 124),(R Z7843 u111 111),Z525⟩,⟨(R u121 Z1280 121),(R Z5325 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,(R Z7155 u111 111),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z689 78),(R Z4614 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5458 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2277 100),(R Z6494 u28 28),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3568,(R Z7310 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3824,Z7584,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4859,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1788 u36 36),(R Z5736 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2625,Z6812,Z2625,Z2625⟩⟩,⟨⟨Z387,Z4199,(R Z7740 u28 28),Z387⟩,⟨(R u7 Z1132 7),(R Z5262 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1969,(R (R Z5841 u114 114) u124 124),Z1969,Z1969⟩,⟨(R u57 Z3019 57),Z6988,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z555,Z4378,Z555,Z555⟩,⟨Z1358,(R Z5367 u114 114),Z1358,Z1358⟩,⟨Z2166,Z6238,Z2166,Z2166⟩,⟨Z3378,Z7198,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z4655 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1582 96),(R (R Z5494 u114 114) u115 115),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6566 u28 28),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3635,Z7382,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R (R Z7450 u28 28) u111 111),(R u65 Z22 65)⟩,⟨(R u78 Z788 78),(R Z4730 u124 124),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u96 Z1650 96),(R Z5545 u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2409,(R Z6690 u111 111),Z2409,Z2409⟩⟩,⟨⟨(R Z296 u69 69),Z3866,(R Z7624 u111 111),(R Z296 u69 69)⟩,⟨(R u84 Z1010 84),(R Z4887 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1857 100),(R Z5769 u115 115),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6866 u111 111),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z461 u14 14),Z4249,Z7770,(R Z461 u14 14)⟩,⟨Z1182,(R Z5286 u114 114),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z5978,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),(R Z7043 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z584,Z4418,Z584,Z584⟩,⟨Z1389,Z5390,Z1389,Z1389⟩,⟨Z2219,Z6354,Z2219,Z2219⟩,⟨Z3443,Z7244,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,Z7495,(R u1 Z42 1)⟩,⟨(R u1 Z827 1),Z4788,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5567 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6744,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3967 u124 124),(R Z7675 u111 111),(R u71 Z328 71)⟩,⟨(R u117 Z1058 117),Z5201,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1899,(R Z5794 u124 124),Z1899,Z1899⟩,⟨(R (R Z2876 u115 115) u120 120),Z6893,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨Z490,Z4285,Z7822,Z490⟩,⟨(R u57 Z1242 57),(R (R Z5310 u120 120) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2069 100),Z6050,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7112,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z625,(R Z4582 u124 124),Z625,Z625⟩,⟨(R u30 Z1450 30),(R Z5411 u115 115),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2249,Z6422,Z2249,Z2249⟩,⟨Z3506,Z7277,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,Z7546,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),(R Z4820 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,(R Z5714 u120 120),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6773,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4030 u115 115),Z7718,(R u7 Z344 7)⟩,⟨Z1105,Z5226,Z1105,Z1105⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5820 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6949 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z538,Z4314,Z538,Z538⟩,⟨(R u30 Z1305 30),Z5331,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2125 121),(R Z6158 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,(R Z7160 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4622,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1553,(R Z5468 u115 115),Z1553,Z1553⟩,⟨(R Z2291 u124 124),Z6510,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3575,(R Z7333 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3828,(R Z7591 u28 28),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z945 84),(R Z4865 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1792 100),(R (R Z5745 u115 115) u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2632,(R Z6819 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z402 1),Z4214,(R (R Z7745 u28 28) u111 111),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),Z5267,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,(R Z5846 u115 115),Z1976,Z1976⟩,⟨(R u57 Z3029 57),(R Z6995 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z564,Z4386,Z564,Z564⟩,⟨(R Z1365 u28 28),Z5372,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2183,Z6270,Z2183,Z2183⟩,⟨Z3385,Z7208,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4670,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1586 96),(R (R Z5501 u115 115) u124 124),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2380 126),Z6582,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3645,Z7387,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7417,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R (R Z4686 u114 114) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1592,Z5533,Z1592,Z1592⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6614,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,Z7599,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R Z4870 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1846 100),Z5754,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2748 117),(R Z6839 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4226,(R (R Z7751 u28 28) u111 111),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5272 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),(R (R Z5861 u114 114) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z7003,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z573,(R Z4397 u114 114),Z573,Z573⟩,⟨Z1373,(R Z5377 u115 115),Z1373,Z1373⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7458 u111 111),(R u65 Z31 65)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4774,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5551,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2418,Z6717,Z2418,Z2418⟩⟩,⟨⟨(R u7 Z309 7),Z3882,(R Z7646 u28 28),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4893 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u100 Z1862 100),(R (R Z5776 u114 114) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2830,(R Z6878 u111 111),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z472 78),Z4259,Z7778,(R u78 Z472 78)⟩,⟨(R Z1206 u32 32),(R Z5292 u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2038,Z5998,Z2038,Z2038⟩,⟨Z3211,Z7062,Z3211,Z3211⟩⟩,⟨⟨Z591,(R Z4535 u115 115),Z591,Z591⟩,⟨(R u96 Z1421 96),Z5396,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2236 u111 111),Z6374,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3469,(R (R Z7254 u28 28) u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7518,(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z4793 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R Z5574 u114 114) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,Z6753,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3990,(R Z7691 u28 28),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1076,Z5207,Z1076,Z1076⟩,⟨(R u117 Z1909 117),(R Z5800 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6898 u111 111),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z512,(R Z4294 u115 115),Z7829,Z512⟩,⟨(R u121 Z1268 121),Z5317,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z6082,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,(R Z7131 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z635 78),Z4590,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1484,Z5421,Z1484,Z1484⟩,⟨Z2261,Z6446,Z2261,Z2261⟩,⟨Z3524,(R Z7284 u111 111),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,Z7557,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z4849,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1763 u114 114),(R Z5723 u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6794,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4043 u124 124),Z7729,(R u71 Z365 71)⟩,⟨Z1121,(R Z5232 u120 120),Z1121,Z1121⟩,⟨Z1954,(R Z5827 u114 114),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z6972 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z545,(R Z4346 u114 114),Z545,Z545⟩,⟨(R Z1336 u94 94),(R Z5337 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2140,(R Z6194 u28 28),Z2140,Z2140⟩,⟨Z3355,Z7169,Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4641 u124 124),Z705,Z705⟩,⟨Z1572,(R Z5479 u124 124),Z1572,Z1572⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6534 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,(R Z7357 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,Z7428,(R u1 Z14 1)⟩,⟨Z776,(R Z4691 u114 114),Z776,Z776⟩,⟨(R u96 Z1637 96),(R Z5537 u115 115),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2402,Z6634,Z2402,Z2402⟩⟩,⟨⟨Z270,Z3858,Z7612,Z270⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4875,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5760,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u117 Z2758 117),(R Z6843 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4234 u115 115),(R (R Z7756 u28 28) u111 111),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z5277,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R (R Z5868 u115 115) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u115 115) u124 124),Z7021,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨Z577,(R Z4403 u115 115),Z577,Z577⟩,⟨Z1378,Z5382,Z1378,Z1378⟩,⟨Z2200,Z6318,Z2200,Z2200⟩,⟨Z3425,Z7231,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z7473,Z35⟩,⟨(R u96 Z803 96),(R Z4778 u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1663 1),(R Z5557 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2426,Z6725,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z316 7),Z3895,Z7654,(R u7 Z316 7)⟩,⟨Z1044,(R Z4902 u120 120),Z1044,Z1044⟩,⟨Z1871,(R Z5782 u115 115),Z1871,Z1871⟩,⟨Z2834,Z6886,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z479 78),Z4273,Z7787,(R u78 Z479 78)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5297,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2052 u36 36),Z6014,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7079 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z596,Z4557,Z596,Z596⟩,⟨(R u96 Z1426 96),(R Z5401 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2240 u111 111),(R Z6390 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3475,(R Z7262 u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R Z7526 u28 28),(R u65 Z68 65)⟩,⟨Z859,Z4798,Z859,Z859⟩,⟨Z1720,(R (R Z5579 u115 115) u124 124),Z1720,Z1720⟩,⟨(R Z2501 u111 111),Z6757,(R Z2501 u111 111),(R Z2501 u111 111)⟩⟩,⟨⟨(R u7 Z337 7),Z4011,(R Z7696 u28 28),(R u7 Z337 7)⟩,⟨(R u30 Z1081 30),Z5214,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1924,(R Z5806 u114 114),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6911,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,(R Z4303 u120 120),(R Z7837 u111 111),Z519⟩,⟨(R u121 Z1276 121),(R Z5321 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6110,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z682 78),(R Z4602 u115 115),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5428 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2270 100),Z6466,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3550,(R Z7297 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3789,Z7572,(R Z163 u36 36)⟩,⟨Z932,(R Z4856 u120 120),Z932,Z932⟩,⟨Z1779,(R Z5730 u124 124),Z1779,Z1779⟩,⟨(R (R Z2584 u52 52) u58 58),Z6800,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z4194,(R Z7736 u28 28),(R u71 Z369 71)⟩,⟨(R Z1127 u94 94),Z5259,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,(R (R Z5835 u120 120) u124 124),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6979 u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z550,(R Z4362 u124 124),Z550,Z550⟩,⟨Z1341,Z5364,Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),Z6214,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R Z7185 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4650 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,(R Z5491 u120 120),Z1579,Z1579⟩,⟨(R Z2321 u61 61),(R Z6550 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3620,(R Z7367 u111 111),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7447 u28 28),(R u1 Z18 1)⟩,⟨(R Z783 u32 32),(R Z4707 u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1641 96),Z5542,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2406,Z6654,Z2406,Z2406⟩⟩,⟨⟨(R u78 Z290 78),Z3862,Z7618,(R u78 Z290 78)⟩,⟨(R u84 Z1007 84),(R Z4883 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5766 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6850,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z455,(R Z4245 u124 124),(R (R Z7763 u28 28) u111 111),Z455⟩,⟨(R u71 Z1172 71),(R Z5283 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z5962,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7031 u111 111),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z581,(R Z4414 u124 124),Z581,Z581⟩,⟨Z1385,(R Z5387 u120 120),Z1385,Z1385⟩,⟨Z2210,(R Z6338 u111 111),Z2210,Z2210⟩,⟨Z3433,(R Z7238 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,(R Z7483 u111 111),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4783,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),(R Z5564 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2461,(R Z6738 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z321 71),Z3943,Z7669,(R u71 Z321 71)⟩,⟨Z1051,Z5197,Z1051,Z1051⟩,⟨(R Z1895 u53 53),(R Z5790 u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2851 u53 53),Z6890,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u78 Z483 78),Z4279,Z7818,(R u78 Z483 78)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z5304 u115 115) u120 120),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2058,Z6034,Z2058,Z2058⟩,⟨(R Z3259 u125 125),Z7101,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4570 u115 115),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1434 84),(R Z5407 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2245,(R Z6410 u28 28),Z2245,Z2245⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3759,Z7533,Z87⟩,⟨Z882,Z4817,Z882,Z882⟩,⟨(R Z1736 u36 36),Z5709,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2505 u111 111),Z6763,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4025 u114 114),Z7712,(R u7 Z341 7)⟩,⟨Z1088,Z5221,Z1088,Z1088⟩,⟨Z1937,(R Z5816 u124 124),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6936 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z526,Z4309,Z7845,Z526⟩,⟨Z1282,Z5326,Z1282,Z1282⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z7157,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z691 78),(R Z4615 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5462 u124 124),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2279 100),Z6498,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3570,Z7314,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3825,(R Z7588 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z942 u20 20),Z4861,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1789 u36 36),Z5737,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2626,Z6814,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z389 1),Z4210,(R Z7742 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R Z5263 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1971,(R Z5842 u114 114),Z1971,Z1971⟩,⟨(R u57 Z3020 57),(R Z6992 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,Z4379,Z557,Z557⟩,⟨(R Z1362 u28 28),(R Z5368 u115 115),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2171,Z6242,Z2171,Z2171⟩,⟨Z3380,(R Z7199 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R Z4662 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1583 96),(R (R Z5496 u114 114) u120 120),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6570,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3641,Z7383,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R Z7452 u28 28),(R u65 Z23 65)⟩,⟨(R u96 Z790 96),(R Z4731 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1651 96),(R Z5546 u115 115),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2411,Z6698,Z2411,Z2411⟩⟩,⟨⟨(R u7 Z302 7),Z3868,(R Z7627 u111 111),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4888,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5771 u120 120),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6869,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4251,Z7771,(R Z462 u14 14)⟩,⟨Z1186,(R Z5287 u115 115),Z1186,Z1186⟩,⟨(R u71 Z2022 71),Z5982,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z7047,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z585,Z4419,Z585,Z585⟩,⟨Z1390,(R Z5391 u114 114),Z1390,Z1390⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨Z3445,(R Z7250 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7502 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4789,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5569 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6745 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3982,Z7678,(R u71 Z329 71)⟩,⟨(R u117 Z1062 117),(R Z5202 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z5795,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2888,Z6894,Z2888,Z2888⟩⟩,⟨⟨Z493,Z4286,Z7823,Z493⟩,⟨(R u57 Z1244 57),(R Z5311 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2074 100),Z6054,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3293 126),Z7122,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4583 u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u30 Z1455 30),(R (R Z5415 u120 120) u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2252,Z6426,Z2252,Z2252⟩,⟨Z3517,Z7278,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,Z7548,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),(R Z4821 u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1749 100),(R Z5715 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2516 57),(R Z6783 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4031 u115 115),Z7719,(R u71 Z361 71)⟩,⟨Z1108,Z5227,Z1108,Z1108⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5821 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6955,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z540,Z4330,Z540,Z540⟩,⟨(R (R Z1312 u28 28) u58 58),Z5332,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2126 121),Z6174,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z7162,Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4626 u114 114),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1565,(R Z5470 u120 120),Z1565,Z1565⟩,⟨Z2295,Z6514,Z2295,Z2295⟩,⟨Z3579,Z7337,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3829,(R Z7592 u28 28),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z948 84),(R Z4866 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1793 100),(R Z5746 u115 115),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2633,Z6823,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z415 65),Z4215,(R Z7747 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5268,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R (R Z5850 u120 120) u124 124),Z1977,Z1977⟩,⟨(R u57 Z3030 57),(R Z6996 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4387,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1366 u28 28),Z5373,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2185,Z6274,Z2185,Z2185⟩,⟨Z3386,Z7209,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4674 u114 114) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1588 96),(R Z5502 u115 115),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u126 Z2382 126),Z6586,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3647,(R Z7401 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39439 ok39439)
