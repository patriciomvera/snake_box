import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s24936 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026938372113596502) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 128657893703776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8120967193) (lf 8191246156226359771144) (lf 8120967193) (lf 8120967193)) (lf 140204310388959)) (node (node (lf 614411) (lf 963853888912719896) (lf 614411) (lf 614411)) (node (lf 16577405079) (lf 1053967664244621356) (lf 16577405079) (lf 16577405079)) (node (lf 6913040483) (lf 828750302701420570) (lf 6913040483) (lf 6913040483)) (lf 3473723)) (node (node (lf 1220629) (lf 14630469660) (lf 1220629) (lf 1220629)) (node (lf 12027664488512300269574) (lf 8412679180088710447180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 136905372803303) (lf 3408249)) (node (node (lf 10478164980977407000588) (lf 524332) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16040845519) (lf 8855473100950141190230) (lf 16040845519) (lf 16040845519)) (lf 9372022478413690945710) (lf 15301927012))) (node (node (node (lf 1597575) (lf 1117012563684425818) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 139654083887216) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410617757850) (lf 6051207673089068548108) (lf 120410617757850) (lf 120410617757850)) (lf 3326217)) (node (node (lf 647185) (lf 7896125281440327368728) (lf 647185) (lf 647185)) (node (lf 11585104751532957843482) (lf 981896874993221690) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076773038304280612) (lf 7453277327278972731424) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260741)) (node (node (lf 10256777031044749778950) (lf 139646432804892) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 15637995657) (lf 9150621000632472748108) (lf 15637995657) (lf 15637995657)) (lf 129207851638955) (lf 3408255)) (node (node (lf 14966595743) (lf 15301640250) (lf 14966595743) (lf 14966595743)) (node (lf 1080987069697327248) (lf 9371972930014716657754) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 974931) (lf 119856096297004))) (node (node (node (lf 2483200005) (lf 1080992562489983082) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 136347495432236) (lf 11879702699) (lf 11879702699)) (node (lf 69825364451415) (lf 7010528436916257636364) (lf 69825364451415) (lf 69825364451415)) (lf 3211543)) (node (node (lf 1433759) (lf 8412679151501408124952) (lf 1433759) (lf 1433759)) (node (lf 1597507) (lf 1035953265466703930) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 999900283486847014) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145)) (node (node (lf 2214797333) (lf 1026937269984591900) (lf 2214797333) (lf 2214797333)) (node (lf 129207314800843) (lf 8855419056655101018196) (lf 129207314800843) (lf 129207314800843)) (lf 1957999) (lf 1035911486507892760)) (node (node (lf 87046200935750735069642768) (lf 119860458373196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 102762974726246480931749908) (lf 9150621013826612281444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523800679) (lf 128652189450298))) (node (node (node (lf 1122439) (lf 10201022488) (lf 1122439) (lf 1122439)) (node (lf 11879694480) (lf 1144030862041055276) (lf 11879694480) (lf 11879694480)) (node (lf 140202699579599) (lf 6493992585651732906004) (lf 140202699579599) (lf 140202699579599)) (lf 3162407)) (node (node (lf 11879456905) (lf 8855464059666025971736) (lf 11879456905) (lf 11879456905)) (node (lf 11953940565910645915652) (lf 1008926169741606976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8781695141208057757862) (lf 3342697)) (node (node (lf 1269787) (lf 1117012562409111580) (lf 1269787) (lf 1269787)) (node (lf 1695823) (lf 9150639019429028773972) (lf 1695823) (lf 1695823)) (lf 140203907735783) (lf 128652189450268)) (node (node (lf 11476983971) (lf 119861129461846) (lf 11476983971) (lf 11476983971)) (node (lf 135804653068439) (lf 101166210785318) (lf 135804653068439) (lf 135804653068439)) (lf 136905708339384) (lf 1026932874555457612)))) (node (node (node (node (lf 155655) (lf 1080981567642140758) (lf 155655) (lf 155655)) (node (lf 90068884478223274941366282) (lf 126459138850916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (lf 140204243140798)) (node (node (lf 1663115) (lf 1053925882802307096) (lf 1663115) (lf 1663115)) (node (lf 104465954029718) (lf 1080990361923141676) (lf 104465954029718) (lf 104465954029718)) (node (lf 15772459235) (lf 6493992588950267789338) (lf 15772459235) (lf 15772459235)) (lf 3277119)) (node (node (lf 10182981044251920580612) (lf 16107044892) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 98531217821735768159698950) (lf 8265123241897275113548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712016101) (lf 3539321)) (node (node (lf 2214846487) (lf 15033172012) (lf 2214846487) (lf 2214846487)) (node (lf 1843407) (lf 9371999949413457674326) (lf 1843407) (lf 1843407)) (lf 13577312605488510992432) (lf 15436177510))) (node (node (node (lf 1335443) (lf 1080987065200279648) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 119852807700524) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6241869901) (lf 6272586616372495335436) (lf 6241869901) (lf 6241869901)) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 9150503878454858579992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823350956063) (lf 963886874261880890) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108474425509) (lf 999900283084193824) (lf 128108474425509) (lf 128108474425509)) (lf 3227975)) (node (node (lf 14429659287) (lf 139646432968732) (lf 14429659287) (lf 14429659287)) (node (lf 1908873) (lf 9150666036628746534988) (lf 1908873) (lf 1908873)) (lf 129207784521898) (lf 9328361479)) (node (node (lf 12819095703) (lf 17046683706) (lf 12819095703) (lf 12819095703)) (node (lf 14430150867) (lf 9371999951612480929882) (lf 14430150867) (lf 14430150867)) (lf 679987) (lf 128652189450284))) (node (node (node (lf 11074084997) (lf 1144042957541720170) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 1008918473160097836) (lf 11745452199) (lf 11745452199)) (node (lf 105785658223678075989245982) (lf 1044936278015803404) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326231)) (node (node (lf 1187857) (lf 9150548914451132366872) (lf 1187857) (lf 1187857)) (node (lf 13624713411) (lf 1144040757645852730) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 8560081977201117233194) (lf 131407277777063) (lf 131407277777063)) (lf 3490139)) (node (node (lf 84122774184073) (lf 1144030862041055260) (lf 84122774184073) (lf 84122774184073)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (lf 69826572574823) (lf 1080947482781679640)) (node (node (lf 1008894837821472912) (lf 131955086458956) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117112082825364) (lf 9371999957110039068772) (lf 117112082825364) (lf 117112082825364)) (lf 16712130791) (lf 112159514787904))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (node (lf 131953275027600) (lf 1117010363385823276) (lf 131953275027600) (lf 131953275027600)) (node (lf 9371954918371161194654) (lf 828750302432985110) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309863)) (node (node (lf 1450129) (lf 9371981900930087698456) (lf 1450129) (lf 1450129)) (node (lf 117111747289283) (lf 1035953265466703936) (lf 117111747289283) (lf 117111747289283)) (lf 1908841) (lf 3162479)) (node (node (lf 85232590957989897410068490) (lf 1080987063388209180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6375989319) (lf 8486484176279750525014) (lf 6375989319) (lf 6375989319)) (lf 140203907735727) (lf 1105964)) (node (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (node (lf 1108007568553951382) (lf 828743704423596040) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040507) (lf 1117004867103031372)))) (node (node (node (node (lf 286739) (lf 1144031962425442390) (lf 286739) (lf 286739)) (node (lf 1053937981793255562) (lf 139653278580836) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 104576584825608357357961242) (lf 828743704692031500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3252619)) (node (node (lf 81000833945388945089052676) (lf 954846689523875864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135252682260630) (lf 1117021358502264876) (lf 135252682260630) (lf 135252682260630)) (node (lf 15504007363) (lf 7010528444612839030810) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 10268876933) (lf 112155286667292) (lf 10268876933) (lf 10268876933)) (node (lf 15503843527) (lf 8412724216084984234060) (lf 15503843527) (lf 15503843527)) (lf 61030076604459) (lf 3391869)) (node (node (lf 4228112411) (lf 16107044908) (lf 4228112411) (lf 4228112411)) (node (lf 1679505) (lf 8412724223781565628506) (lf 1679505) (lf 1679505)) (lf 132507192074417) (lf 16107266160))) (node (node (node (lf 1089541) (lf 1080989263955099748) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 136347495383084) (lf 4228259887) (lf 4228259887)) (node (lf 6510321693) (lf 6272613637970259607564) (lf 6510321693) (lf 6510321693)) (lf 3293455)) (node (node (lf 1433745) (lf 8412670144302153367576) (lf 1433745) (lf 1433745)) (node (lf 11732696719070832476190) (lf 1080981565829988410) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1044961022799544484) (lf 8560054952304818077732) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3162443)) (node (node (lf 1253401) (lf 1008918473160097820) (lf 1253401) (lf 1253401)) (node (lf 58829174317131) (lf 8486466160781729382484) (lf 58829174317131) (lf 58829174317131)) (lf 7315742797) (lf 83572212203544)) (node (node (lf 1318945) (lf 14630469696) (lf 1318945) (lf 1318945)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (lf 16510632146) (lf 136348770959404))) (node (node (node (lf 13221601413) (lf 83565836730392) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 1117004865827602476) (lf 16040452263) (lf 16040452263)) (node (lf 123710025195679) (lf 6272586620770541846548) (lf 123710025195679) (lf 123710025195679)) (lf 3277083)) (node (node (lf 2214731785) (lf 9371927857734559154200) (lf 2214731785) (lf 2214731785)) (node (lf 14161600707) (lf 1117004865827602496) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 1044939579503476798) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 88520954912905) (lf 1080981565829988380) (lf 88520954912905) (lf 88520954912905)) (node (lf 12249124504285601153092) (lf 9371954912317672259668) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 110620845065368920025317422) (lf 9328492572)) (node (node (lf 123156108083344) (lf 119860995244116) (lf 123156108083344) (lf 123156108083344)) (node (lf 6376054855) (lf 9371999958209550696550) (lf 6376054855) (lf 6376054855)) (lf 17114783959) (lf 125353654517824))) (node (node (node (lf 1188963496369373188) (lf 126454038577176) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515669) (lf 1035947767908483116) (lf 1515669) (lf 1515669)) (node (lf 1843297) (lf 6493992586751244533782) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 1812127763) (lf 9150666008041444212760) (lf 1812127763) (lf 1812127763)) (node (lf 15369609413) (lf 8043735291414593568844) (lf 15369609413) (lf 15369609413)) (lf 66528037642341) (lf 3342703)) (node (node (lf 119857170497674) (lf 1053967664244621340) (lf 119857170497674) (lf 119857170497674)) (node (lf 1695943) (lf 8634085150467459645526) (lf 1695943) (lf 1695943)) (lf 140203773485231) (lf 1138752)) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (node (lf 8120885333) (lf 8191029983444245594120) (lf 8120885333) (lf 8120885333)) (lf 1007725) (lf 1008922874092453972)))) (node (node (node (node (lf 1204357) (lf 1035947770391609434) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 131957099724906) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3211529)) (node (node (lf 112159850864778) (lf 1008889885857677336) (lf 112159850864778) (lf 112159850864778)) (node (lf 16711622809) (lf 1144050653250650156) (lf 16711622809) (lf 16711622809)) (node (lf 8634112179769926238370) (lf 1071957876719599642) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 954846693886673028) (lf 125351036813340) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15637995717) (lf 8855464088253328293964) (lf 15637995717) (lf 15637995717)) (lf 109412288167125515646877738) (lf 3506557)) (node (node (lf 6375858207) (lf 13690830906) (lf 6375858207) (lf 6375858207)) (node (lf 1974497) (lf 9150593986731289870426) (lf 1974497) (lf 1974497)) (lf 958563) (lf 17046790270))) (node (node (node (lf 4630585349) (lf 1080990363735162982) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 123151745286188) (lf 7449468971) (lf 7449468971)) (node (lf 1826911) (lf 8560027917512914272268) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 1695883) (lf 9150539907251877609496) (lf 1695883) (lf 1695883)) (node (lf 35738356162593) (lf 1053962166686400570) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 855785095410728998) (lf 61029942616135) (lf 61029942616135)) (lf 3490125)) (node (node (lf 18143619768329) (lf 1144026463994478620) (lf 18143619768329) (lf 18143619768329)) (node (lf 99740291233317385788735498) (lf 9371909876321398472788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584194605) (lf 981868290979348504)) (node (node (lf 35736342732817) (lf 16107044928) (lf 35736342732817) (lf 35736342732817)) (node (lf 14698569875) (lf 9371981940512506298464) (lf 14698569875) (lf 14698569875)) (lf 2023543) (lf 119856096297018))) (node (node (node (lf 73735) (lf 1053925882802176024) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 1026937269984591916) (lf 62126769446957) (lf 62126769446957)) (node (lf 140202833862815) (lf 6493974571253223391252) (lf 140202833862815) (lf 140202833862815)) (lf 3178785)) (node (node (lf 10805715085) (lf 8855446045267516456984) (lf 10805715085) (lf 10805715085)) (node (lf 1613893) (lf 1053958868151468096) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1044946176573243466) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 828750302635278484) (lf 1026940568519524380) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13758980293) (lf 9371972926716181774420) (lf 13758980293) (lf 13758980293)) (lf 132507192090855) (lf 116557561364508)) (node (node (lf 2886000675) (lf 128657088397396) (lf 2886000675) (lf 2886000675)) (node (lf 122609976631495) (lf 666609718516678668) (lf 122609976631495) (lf 122609976631495)) (lf 2023639) (lf 136348770959424))) (node (node (node (lf 1138699) (lf 139648178307096) (lf 1138699) (lf 1138699)) (node (lf 12819308711) (lf 1080987063388209196) (lf 12819308711) (lf 12819308711)) (node (lf 1585320401457348640) (lf 1044936278686892054) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3244337)) (node (node (lf 10403111059) (lf 524316) (lf 10403111059) (lf 10403111059)) (node (lf 125908377247941) (lf 8855392030659290234956) (lf 125908377247941) (lf 125908377247941)) (lf 1621361844068098148) (lf 3482023)) (node (node (lf 15944730714125) (lf 1144040757645852700) (lf 15944730714125) (lf 15944730714125)) (node (lf 14966972619) (lf 8486529212276024311894) (lf 14966972619) (lf 14966972619)) (lf 9372026984762366017710) (lf 14362402902)) (node (node (lf 10847144907794593103878) (lf 136354072559706) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8120885273) (lf 828753600028393480) (lf 8120885273) (lf 8120885273)) (lf 69826438225983) (lf 1117009264881107028))))) (node (node (node (node (node (lf 155653) (lf 1053959969609433174) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 1549291054145634328) (lf 5534689831825006821388) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 140203773386943)) (node (node (lf 1155211) (lf 1008889885857513496) (lf 1155211) (lf 1155211)) (node (lf 12819161239) (lf 1080989262411497516) (lf 12819161239) (lf 12819161239)) (node (lf 7181475939) (lf 7453205266386399789082) (lf 7181475939) (lf 7181475939)) (lf 3506491)) (node (node (lf 46731190542357) (lf 15033171996) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736546106338197510) (lf 8634040108973627719756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175145191) (lf 3424633)) (node (node (lf 10478164982626875768844) (lf 13690830892) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1695949) (lf 9150621006130030886998) (lf 1695949) (lf 1695949)) (lf 1974385) (lf 15301959780))) (node (node (node (lf 1204363) (lf 1026943869671735392) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 139654620758136) (lf 26941055082509) (lf 26941055082509)) (node (lf 999919527894007962) (lf 6272568601973985820684) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178765)) (node (node (lf 253963) (lf 8043699234030272217112) (lf 253963) (lf 253963)) (node (lf 11585104749883086422042) (lf 1026932871938015290) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076771388835266596) (lf 8191147090228696973344) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661)) (node (node (lf 10256777031044682629126) (lf 128649974464540) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1908933) (lf 9371981929517390020684) (lf 1908933) (lf 1908933)) (lf 130857656139978) (lf 3441023)) (node (node (lf 10671579287) (lf 15435874362) (lf 10671579287) (lf 10671579287)) (node (lf 1728595) (lf 8634112174264247173210) (lf 1728595) (lf 1728595)) (lf 974899) (lf 123154631229484))) (node (node (node (lf 4630683653) (lf 1080992562758418538) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 954875276826345516) (lf 11879702695) (lf 11879702695)) (node (lf 69825364418591) (lf 7453250294686092181516) (lf 69825364418591) (lf 69825364418591)) (lf 3227927)) (node (node (lf 1695903) (lf 8486466127796380549144) (lf 1695903) (lf 1695903)) (node (lf 4765294659) (lf 1080989262411497530) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 1044936279760633894) (lf 131407277777123) (lf 131407277777123)) (lf 3359067)) (node (node (lf 1677893641) (lf 1053958868151468060) (lf 1677893641) (lf 1677893641)) (node (lf 8043708269824413548682) (lf 9150566961834990714964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856929895) (lf 1053925884748972056)) (node (node (lf 87046201075363972919787536) (lf 123158993305676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117112149942421) (lf 9371981942711529554020) (lf 117112149942421) (lf 117112149942421)) (lf 8523800663) (lf 131950724382778))) (node (node (node (lf 1237127) (lf 10201071640) (lf 1237127) (lf 1237127)) (node (lf 16107577518) (lf 1008923970718318636) (lf 16107577518) (lf 16107577518)) (node (lf 140202699579551) (lf 828753600833699860) (lf 140202699579551) (lf 140202699579551)) (lf 3211559)) (node (node (lf 1187977) (lf 9150611964845915668504) (lf 1187977) (lf 1187977)) (node (lf 11953940565911115702276) (lf 1026943867054456896) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9076843046387410583718) (lf 3359083)) (node (node (lf 50031738724379) (lf 1144034160575987740) (lf 50031738724379) (lf 50031738724379)) (node (lf 5302214727) (lf 9371999948313946046548) (lf 5302214727) (lf 5302214727)) (lf 132507192058063) (lf 131950724382748)) (node (node (lf 15235080355) (lf 123159664394326) (lf 15235080355) (lf 15235080355)) (node (lf 135804116066455) (lf 101166210834470) (lf 135804116066455) (lf 135804116066455)) (lf 16712122552) (lf 1053954472319729740)))) (node (node (node (node (lf 155659) (lf 1117010364392734806) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 128658162139236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51133398212635) (lf 6124985642184786214924) (lf 51133398212635) (lf 51133398212635)) (lf 140203706269886)) (node (node (lf 1155085) (lf 1080947480969183256) (lf 1155085) (lf 1155085)) (node (lf 135252682408102) (lf 1117019159478976556) (lf 135252682408102) (lf 135252682408102)) (node (lf 15369789635) (lf 828753601236353050) (lf 15369789635) (lf 15369789635)) (lf 3309887)) (node (node (lf 10268876947) (lf 16643981340) (lf 10268876947) (lf 10268876947)) (node (lf 14430036163) (lf 8412697194487219961932) (lf 14430036163) (lf 14430036163)) (lf 16712081641) (lf 3187075)) (node (node (lf 4228128799) (lf 15301640236) (lf 4228128799) (lf 4228128799)) (node (lf 1974479) (lf 9150666042126304673878) (lf 1974479) (lf 1974479)) (lf 1657386792662171696) (lf 15704612970))) (node (node (node (lf 1597587) (lf 1117015862219309152) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 125351036928044) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 6493947545257412608012) (lf 6241869853) (lf 6241869853)) (lf 3211535)) (node (node (lf 1187979) (lf 9371864807339775852568) (lf 1187979) (lf 1187979)) (node (lf 69823216705567) (lf 981901273039798330) (lf 69823216705567) (lf 69823216705567)) (node (lf 125909316706469) (lf 1044936279357980704) (lf 125909316706469) (lf 125909316706469)) (lf 3260743)) (node (node (lf 14429642899) (lf 954875276826345500) (lf 14429642899) (lf 14429642899)) (node (lf 127556637982856) (lf 8043744303011894837332) (lf 127556637982856) (lf 127556637982856)) (lf 1071985919098699946) (lf 83572212072472)) (node (node (lf 14966579351) (lf 13690830912) (lf 14966579351) (lf 14966579351)) (node (lf 14698586323) (lf 9372026973210245202010) (lf 14698586323) (lf 14698586323)) (lf 2023651) (lf 131948911886343))) (node (node (node (lf 13221568645) (lf 1117024658312331376) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 1026932871938015276) (lf 12819226795) (lf 12819226795)) (node (lf 123710025195735) (lf 7453367388276404027404) (lf 123710025195735) (lf 123710025195735)) (lf 3162395)) (node (node (lf 1140957193) (lf 9371909843336049639448) (lf 1140957193) (lf 1140957193)) (node (lf 14161584323) (lf 1144042956669141050) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 1044936280029069354) (lf 135805324288199) (lf 135805324288199)) (lf 3539291)) (node (node (lf 88520954929289) (lf 981902372551442460) (lf 88520954929289) (lf 88520954929289)) (node (lf 42336231399437) (lf 8634085149367948017748) (lf 42336231399437) (lf 42336231399437)) (lf 69826438324327) (lf 1116976279532273688)) (node (node (lf 123156108132504) (lf 136353133035596) (lf 123156108132504) (lf 123156108132504)) (node (lf 117112082825364) (lf 9150666049822886068324) (lf 117112082825364) (lf 117112082825364)) (lf 16712130775) (lf 116557561364544))) (node (node (node (lf 9739988966106397196292) (lf 119856968712216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16107577488) (lf 1144031961552699436) (lf 16107577488) (lf 16107577488)) (node (lf 9371954918371161129118) (lf 8191075027137100775446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326247)) (node (node (lf 1204243) (lf 8855491081263790243864) (lf 1204243) (lf 1204243)) (node (lf 125907840311491) (lf 1053967664244621376) (lf 125907840311491) (lf 125907840311491)) (lf 62129454243941) (lf 3244399)) (node (node (lf 120407194820755) (lf 1117015860944044060) (lf 120407194820755) (lf 120407194820755)) (node (lf 7449731143) (lf 8855419057754612645974) (lf 7449731143) (lf 7449731143)) (lf 140203773485287) (lf 1138732)) (node (node (lf 15369281699) (lf 136353804124246) (lf 15369281699) (lf 15369281699)) (node (lf 1108003719927611542) (lf 8559955857719852957704) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1007723) (lf 1144026464867303500)))) (node (node (node (node (lf 548883) (lf 1008926172627337306) (lf 548883) (lf 548883)) (node (lf 128654538793098) (lf 131956831289446) (lf 128654538793098) (lf 128654538793098)) (node (lf 104576584816600607743361050) (lf 7010429357724455305228) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 963853888912834584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515673) (lf 1144042956669141036) (lf 1515673) (lf 1515673)) (node (lf 15504007331) (lf 7453250302382673575962) (lf 15504007331) (lf 15504007331)) (lf 3473729)) (node (node (lf 117108257235077) (lf 116553870049308) (lf 117108257235077) (lf 117108257235077)) (node (lf 15503909063) (lf 9150593979034708475980) (lf 15503909063) (lf 15503909063)) (lf 109412288176133265261609034) (lf 3416479)) (node (node (lf 6375596059) (lf 16643981356) (lf 6375596059) (lf 6375596059)) (node (lf 16175079629) (lf 8486511200076538052698) (lf 16175079629) (lf 16175079629)) (lf 16175194289) (lf 16644104312))) (node (node (node (lf 872488965) (lf 1080989264223535204) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 139646432919596) (lf 7449485359) (lf 7449485359)) (node (lf 6241820749) (lf 6493974566855176880140) (lf 6241820749) (lf 6241820749)) (lf 3326223)) (node (node (lf 1695889) (lf 8486457120597125791768) (lf 1695889) (lf 1695889)) (node (lf 17114325167) (lf 1008926169741606970) (lf 17114325167) (lf 17114325167)) (node (lf 125909249589412) (lf 8560081973902582349860) (lf 125909249589412) (lf 125909249589412)) (lf 3195211)) (node (node (lf 18143619768341) (lf 1026932871938015260) (lf 18143619768341) (lf 18143619768341)) (node (lf 58829979623499) (lf 8634040113371674230868) (lf 58829979623499) (lf 58829979623499)) (lf 7315742765) (lf 83572212318232)) (node (node (lf 35736342749213) (lf 15033172032) (lf 35736342749213) (lf 35736342749213)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (lf 991349) (lf 139647305891884))) (node (node (node (lf 11074183301) (lf 918817891967795224) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 1144026463994478636) (lf 16040583343) (lf 16040583343)) (node (lf 140202833862871) (lf 828747003763834900) (lf 140202833862871) (lf 140202833862871)) (lf 3293467)) (node (node (lf 3288473609) (lf 8412724187497681911832) (lf 3288473609) (lf 3288473609)) (node (lf 15235342531) (lf 963886874261880896) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 999907981276201030) (lf 127008828350631) (lf 127008828350631)) (lf 3408225)) (node (node (lf 101715631349897) (lf 1117010363385823260) (lf 101715631349897) (lf 101715631349897)) (node (lf 12249124504285601153036) (lf 8486529211176512684116) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 110621361578709332567638062) (lf 9328607260)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (node (lf 6376054807) (lf 9372063008604333998182) (lf 6376054807) (lf 6376054807)) (lf 2089207) (lf 126453166161984))) (node (node (node (lf 1188963496839159814) (lf 128653061865496) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416491669) (lf 1080983764853276716) (lf 12416491669) (lf 12416491669)) (node (lf 6510338141) (lf 828753600967917590) (lf 6510338141) (lf 6510338141)) (lf 3391789)) (node (node (lf 10134659219) (lf 9372026936926361485336) (lf 10134659219) (lf 10134659219)) (node (lf 15369674949) (lf 8265096220299510841420) (lf 15369674949) (lf 15369674949)) (lf 1621357445551800420) (lf 3375473)) (node (node (lf 981871590588432522) (lf 1080989262411497500) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1827023) (lf 8855446079352376918102) (lf 1827023) (lf 1827023)) (lf 140203773452495) (lf 13691347020)) (node (node (lf 1324083581831888902) (lf 126458467762266) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5839167513) (lf 8559964864919107715080) (lf 5839167513) (lf 5839167513)) (lf 893021) (lf 1026937272601968724)))) (node (node (node (node (lf 1335429) (lf 1053962168901124186) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 136355146301546) (lf 26941055131661) (lf 26941055131661)) (node (lf 122060489244874) (lf 8191020978444014092300) (lf 122060489244874) (lf 122060489244874)) (lf 3227913)) (node (node (lf 112159649513604) (lf 1026904284635594776) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638576050203) (lf 116553870213178) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 828753601639006240) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 10256524826167014998022) (lf 128649974349852) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277897) (lf 9150611993433217990732) (lf 13356277897) (lf 13356277897)) (lf 131407411962059) (lf 3539325)) (node (node (lf 10805829787) (lf 14227767354) (lf 10805829787) (lf 10805829787)) (node (lf 1843345) (lf 9371954915616207143002) (lf 1843345) (lf 1843345)) (lf 958547) (lf 9328607276))) (node (node (node (lf 1409392645) (lf 1117019160485757030) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 125351036977196) (lf 4228243495) (lf 4228243495)) (node (lf 53332690034775) (lf 828753600296828940) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 1302663) (lf 9371900836136794882072) (lf 1302663) (lf 1302663)) (node (lf 175926223028272) (lf 1080983764853276730) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 882806693175001126) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 2214797335) (lf 963886874261880860) (lf 2214797335) (lf 2214797335)) (node (lf 120410416455883) (lf 8265123246295321624660) (lf 120410416455883) (lf 120410416455883)) (lf 7315693645) (lf 1026904286984699928)) (node (node (lf 53330676293661) (lf 16643981376) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043744303020015894674) (lf 9150666047623862812768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523817079) (lf 123154631229498))) (node (node (node (lf 188423) (lf 1116976278524887064) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 1053958868151468076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202699612375) (lf 828750302298767380) (lf 140202699612375) (lf 140202699612375)) (lf 3211553)) (node (node (lf 11879456909) (lf 9150593950447406153752) (lf 11879456909) (lf 11879456909)) (node (lf 55531042086981) (lf 1080980466318344256) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1044957171689521246) (lf 135805189808295) (lf 135805189808295)) (lf 3457381)) (node (node (lf 828746454143238280) (lf 1035947767908483100) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13758980237) (lf 9150621005030519259220) (lf 13758980237) (lf 13758980237)) (lf 140203907735787) (lf 119856096296988)) (node (node (lf 11208532131) (lf 131955623329876) (lf 11208532131) (lf 11208532131)) (node (lf 122609976631447) (lf 666609718919331852) (lf 122609976631447) (lf 122609976631447)) (lf 2039929) (lf 954875280517398604))) (node (node (node (lf 106507) (lf 83567179038744) (lf 106507) (lf 106507)) (node (lf 12819308695) (lf 1117015860944044076) (lf 12819308695) (lf 12819308695)) (node (lf 15101321377) (lf 7453376400973216923670) (lf 15101321377) (lf 15101321377)) (lf 3309873)) (node (node (lf 14161207443) (lf 13690830876) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311429) (lf 9150539935839179931724) (lf 125907840311429) (lf 125907840311429)) (lf 132506789404901) (lf 3539313)) (node (node (lf 18143888187405) (lf 1080992560946429980) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040714443) (lf 8634103164865969160278) (lf 16040714443) (lf 16040714443)) (lf 8855513644349823500462) (lf 14630871130)) (node (node (lf 11745419427) (lf 139652607492186) (lf 11745419427) (lf 11745419427)) (node (lf 8120967253) (lf 7453250292487068925960) (lf 8120967253) (lf 8120967253)) (lf 14093884496544902529118) (lf 1117009265149542484))))) (node (node (node (node (node (lf 286725) (lf 1053959969877868630) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 136354475212896) (lf 58827831877675) (lf 58827831877675)) (node (lf 1549304248285167640) (lf 5682263784414951669772) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 140204243271902)) (node (node (lf 1269899) (lf 1026904284635430936) (lf 1269899) (lf 1269899)) (node (lf 16577454247) (lf 1117018059967332396) (lf 16577454247) (lf 16577454247)) (node (lf 7181492323) (lf 8560009910810986151962) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 10182728842672787832836) (lf 15301640220) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027736550504384708614) (lf 8855401037858544992332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712016103) (lf 3449251)) (node (node (lf 1302559) (lf 14227767340) (lf 1302559) (lf 1302559)) (node (lf 15101190349) (lf 9371981935014948159574) (lf 15101190349) (lf 15101190349)) (lf 62129856913457) (lf 15436144742))) (node (node (node (lf 1335435) (lf 1035951068926492768) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 4295442476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510321755) (lf 6493929530858903093260) (lf 6510321755) (lf 6510321755)) (lf 3195149)) (node (node (lf 647199) (lf 8265060162915189489688) (lf 647199) (lf 647199)) (node (lf 1564735) (lf 1053954470104891450) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304034852) (lf 8560081971703559094304) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162439)) (node (node (lf 10268893331) (lf 125351036977180) (lf 10268893331) (lf 10268893331)) (node (lf 1613961) (lf 8855491109851092566092) (lf 1613961) (lf 1613961)) (lf 130857656139946) (lf 3506559)) (node (node (lf 12819095707) (lf 16107044922) (lf 12819095707) (lf 12819095707)) (node (lf 6107603027) (lf 8855473103149164445786) (lf 6107603027) (lf 6107603027)) (lf 1007715) (lf 125353654517804))) (node (node (node (lf 9463472261) (lf 1117021359509012586) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 963882476215304236) (lf 12819243183) (lf 12819243183)) (node (lf 105784551419033653416149022) (lf 8560054939110678544396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277079)) (node (node (lf 1695919) (lf 8634040080386325397528) (lf 1695919) (lf 1695919)) (node (lf 5033730115) (lf 1117018059967332410) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 1071957877524906022) (lf 128108608643271) (lf 128108608643271)) (lf 3391835)) (node (node (lf 2214797321) (lf 1080980466318344220) (lf 2214797321) (lf 2214797321)) (node (lf 8634004080183119200394) (lf 9371927890719907987540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826572574827) (lf 1053925885017407512)) (node (node (lf 123705863954585) (lf 125358016593996) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295908548) (lf 8855491123045232099428) (lf 14295908548) (lf 14295908548)) (lf 7986798679) (lf 136348770959418))) (node (node (node (lf 1368199) (lf 112160387203096) (lf 1368199) (lf 1368199)) (node (lf 131953275027600) (lf 1026938369496236076) (lf 131953275027600) (lf 131953275027600)) (node (lf 9371954918371161194702) (lf 7453250299084138692628) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227943)) (node (node (lf 11879587985) (lf 9371972893730832941080) (lf 11879587985) (lf 11879587985)) (node (lf 14295802051) (lf 1117015860944044096) (lf 14295802051) (lf 14295802051)) (lf 9076870068535266164902) (lf 3391851)) (node (node (lf 85231410240267290920763402) (lf 1026943867054456860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6375989323) (lf 9150666041026793046100) (lf 6375989323) (lf 6375989323)) (lf 132507192058031) (lf 136348770959388)) (node (node (lf 15235113123) (lf 125358687682646) (lf 15235113123) (lf 15235113123)) (node (lf 1108007568553951430) (lf 1044931878828441648) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905708339384) (lf 1080976070084001868)))) (node (node (node (node (lf 286731) (lf 1117010364661170262) (lf 286731) (lf 286731)) (node (lf 129204361715875) (lf 131956697071716) (lf 129204361715875) (lf 129204361715875)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (lf 1148553160883421374)) (node (node (lf 42334217805837) (lf 1116976278525018136) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682408086) (lf 1144040757645852716) (lf 135252682408086) (lf 135252682408086)) (node (lf 15369789603) (lf 6494019610548032061466) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 117108257235091) (lf 17046683676) (lf 117108257235091) (lf 117108257235091)) (node (lf 15503777987) (lf 8634058123372137234508) (lf 15503777987) (lf 15503777987)) (lf 1117024664621465828) (lf 3219847)) (node (node (lf 6375612447) (lf 15435874348) (lf 6375612447) (lf 6375612447)) (node (lf 1843405) (lf 9372026971011221946454) (lf 1843405) (lf 1843405)) (lf 1657386792527921200) (lf 16107233392))) (node (node (node (lf 1597603) (lf 1053967666190827620) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 128649974464556) (lf 3288719403) (lf 3288719403)) (node (lf 6510321749) (lf 828747003226963980) (lf 6510321749) (lf 6510321749)) (lf 3244303)) (node (node (lf 1187975) (lf 7896161310237346398232) (lf 1187975) (lf 1187975)) (node (lf 11732417495893935505438) (lf 1117009263874179130) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 127558718603460) (lf 828753601907441700) (lf 127558718603460) (lf 127558718603460)) (lf 3293511)) (node (node (lf 14429708439) (lf 963882476215304220) (lf 14429708439) (lf 14429708439)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (lf 7584194667) (lf 10201653272)) (node (node (lf 14966841503) (lf 14227767360) (lf 14966841503) (lf 14966841503)) (node (lf 14295916739) (lf 9372063002007264231514) (lf 14295916739) (lf 14295916739)) (lf 2023635) (lf 131950455947308))) (node (node (node (lf 10000375941) (lf 1144046256076603504) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 1053954470104891436) (lf 16040452267) (lf 16040452267)) (node (lf 123710025195727) (lf 828744804740546580) (lf 123710025195727) (lf 123710025195727)) (lf 3195163)) (node (node (lf 2214731789) (lf 8265123213309972791320) (lf 2214731789) (lf 2214731789)) (node (lf 15235326147) (lf 1144050653250650170) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 7453340383171314171946) (lf 128108608413863) (lf 128108608413863)) (lf 3162463)) (node (node (lf 101715631349911) (lf 1008923970718318620) (lf 101715631349911) (lf 101715631349911)) (node (lf 59928551710733) (lf 8855446078252865290324) (lf 59928551710733) (lf 59928551710733)) (lf 61030076833839) (lf 1116976279800709144)) (node (node (lf 123156108132496) (lf 139651667968076) (lf 123156108132496) (lf 123156108132496)) (node (lf 14295793812) (lf 9372026978707803340900) (lf 14295793812) (lf 14295793812)) (lf 2040055) (lf 117657073008704))) (node (node (node (lf 9739988966106397196292) (lf 123155503644696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959840803) (lf 1008926169741606956) (lf 3959840803) (lf 3959840803)) (node (lf 9371954918370892693662) (lf 8560009908611962896406) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162411)) (node (node (lf 1543675923) (lf 9150638986443679940632) (lf 1543675923) (lf 1543675923)) (node (lf 125908377182403) (lf 1080989262411497536) (lf 125908377182403) (lf 125908377182403)) (lf 66527500755045) (lf 3285391)) (node (node (lf 86871821664394) (lf 1144037459110920220) (lf 86871821664394) (lf 86871821664394)) (node (lf 7449862223) (lf 9150566962934502342742) (lf 7449862223) (lf 7449862223)) (lf 131407411994831) (lf 1138746)) (node (node (lf 15369281669) (lf 139652339056726) (lf 15369281669) (lf 15369281669)) (node (lf 1108007568553853078) (lf 6493929528659879837704) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1007707) (lf 963886877818667092)))) (node (node (node (node (lf 548899) (lf 1026940570868416602) (lf 548899) (lf 548899)) (node (lf 128654337392778) (lf 136354877866086) (lf 128654337392778) (lf 128654337392778)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 79174300680324) (lf 954846689523925016) (lf 79174300680324) (lf 79174300680324)) (node (lf 2039993) (lf 1117024657037197356) (lf 2039993) (lf 2039993)) (node (lf 15772442819) (lf 909828290133966874) (lf 15772442819) (lf 15772442819)) (lf 3506497)) (node (node (lf 14295441557) (lf 119852807585820) (lf 14295441557) (lf 14295441557)) (node (lf 8486466157489704943750) (lf 8486529206778466173004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 109412288176133265261609002) (lf 3441021)) (node (node (lf 4228112407) (lf 17046683692) (lf 4228112407) (lf 4228112407)) (node (lf 15101173905) (lf 8634085152666482901082) (lf 15101173905) (lf 15101173905)) (lf 16175145137) (lf 16644137080))) (node (node (node (lf 1409359877) (lf 1144039659006836836) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 112155286831148) (lf 3154468903) (lf 3154468903)) (node (lf 6241820701) (lf 828750301761896460) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 1302667) (lf 8634031073187070640152) (lf 1302667) (lf 1302667)) (node (lf 17114325151) (lf 1026940568519524410) (lf 17114325151) (lf 17114325151)) (node (lf 127558718357668) (lf 828755801064947750) (lf 127558718357668) (lf 127558718357668)) (lf 3342667)) (node (node (lf 13745439023113) (lf 1053954470104891420) (lf 13745439023113) (lf 13745439023113)) (node (lf 99739700883462732043010058) (lf 8855401042256591503444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7584194661) (lf 918817896196046872)) (node (node (lf 35736342732825) (lf 15301640256) (lf 35736342732825) (lf 35736342732825)) (node (lf 14430134419) (lf 9371972933313251541088) (lf 14430134419) (lf 14430134419)) (lf 958565) (lf 9328656442))) (node (node (node (lf 13221666949) (lf 981868287690506264) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 963886874261880876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123710025162911) (lf 7453178241490100633620) (lf 123710025162911) (lf 123710025162911)) (lf 3490077)) (node (node (lf 3288604689) (lf 8486511163792654336024) (lf 3288604689) (lf 3288604689)) (node (lf 14161633475) (lf 1008922871206674496) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 1044943977549987910) (lf 135805726941383) (lf 135805726941383)) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 1144031961552699420) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100344827939107644646129676) (lf 8855464092651374805076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 110621361578709332299202606) (lf 9328656412)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (node (lf 5839052823) (lf 9150666053121420951658) (lf 5839052823) (lf 5839052823)) (lf 16577781975) (lf 128652189450304))) (node (node (node (lf 10268844169) (lf 131951596797976) (lf 10268844169) (lf 10268844169)) (node (lf 1351829) (lf 1026943867054456876) (lf 1351829) (lf 1351829)) (node (lf 6510338081) (lf 6494019608349008805910) (lf 6510338081) (lf 6510338081)) (lf 3457325)) (node (node (lf 10403094675) (lf 360476) (lf 10403094675) (lf 10403094675)) (node (lf 14295801989) (lf 8412670172889455689804) (lf 14295801989) (lf 14295801989)) (lf 1621361843598311524) (lf 3408241)) (node (node (lf 18143888236565) (lf 1117018059967332380) (lf 18143888236565) (lf 18143888236565)) (node (lf 1958095) (lf 9150593984532266614870) (lf 1958095) (lf 1958095)) (lf 140203773452463) (lf 14228185172)) (node (node (lf 10847144907794593103878) (lf 128657491050586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8120967255) (lf 828750301493461000) (lf 8120967255) (lf 8120967255)) (lf 1711434936395595868) (lf 1053958870366240852)))) (node (node (node (node (lf 1597573) (lf 1080983766665396314) (lf 1597573) (lf 1597573)) (node (lf 59926672416811) (lf 139653681234026) (lf 59926672416811) (lf 59926672416811)) (node (lf 122060489244826) (lf 8559955859918876213260) (lf 122060489244826) (lf 122060489244826)) (lf 3260681)) (node (node (lf 253969) (lf 1116976278525181976) (lf 253969) (lf 253969)) (node (lf 11585104751532957909034) (lf 119852807749690) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731139018789) (lf 6494019613846566944800) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)) (node (node (lf 84023517438318590189256710) (lf 131948911886364) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1908935) (lf 9371972922318135263308) (lf 1908935) (lf 1908935)) (lf 131407411962027) (lf 3359103)) (node (node (lf 10805829783) (lf 14362001466) (lf 10805829783) (lf 10805829783)) (node (lf 1974417) (lf 8855464095949909688410) (lf 1974417) (lf 1974417)) (lf 1007735) (lf 9328656428))) (node (node (node (lf 2483134469) (lf 1144040758250029158) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 128649974513708) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701915) (lf 6494019602851450667020) (lf 69825498701915) (lf 69825498701915)) (lf 3326229)) (node (node (lf 1433735) (lf 8043744270026546003992) (lf 1433735) (lf 1433735)) (node (lf 175926223028256) (lf 1117012562409111610) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 891813892429758502) (lf 57731273252903) (lf 57731273252903)) (lf 3490133)) (node (node (lf 1677910025) (lf 981901273039798300) (lf 1677910025) (lf 1677910025)) (node (lf 120410282221763) (lf 8486484175180238897236) (lf 120410282221763) (lf 120410282221763)) (lf 7315693613) (lf 1026904287253135384)) (node (node (lf 53330676293657) (lf 17046683712) (lf 53330676293657) (lf 53330676293657)) (node (lf 1744981) (lf 9372026976508780085344) (lf 1744981) (lf 1744981)) (lf 8121147495) (lf 125353654517818))) (node (node (node (lf 319495) (lf 1143997876691763224) (lf 319495) (lf 319495)) (node (lf 11216124826914795126800) (lf 1080980466318344236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245099679) (lf 7453205263087864905748) (lf 122610245099679) (lf 122610245099679)) (lf 3244321)) (node (node (lf 1187981) (lf 9371954879332323426328) (lf 1187981) (lf 1187981)) (node (lf 11953868503918561476612) (lf 1117009263874179136) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266394310) (lf 1071984267011932264) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383)) (node (node (lf 828750302635278472) (lf 1053962166686400540) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13758931085) (lf 9371981933915436531796) (lf 13758931085) (lf 13758931085)) (lf 132507192090831) (lf 123154631229468)) (node (node (lf 11476967587) (lf 136353669906516) (lf 11476967587) (lf 11476967587)) (node (lf 135804653068487) (lf 1044912087619141644) (lf 135804653068487) (lf 135804653068487)) (lf 1693419988264583272) (lf 981896878281670732))) (node (node (node (lf 221195) (lf 918817891967926296) (lf 221195) (lf 221195)) (node (lf 12416508055) (lf 1144037459110920236) (lf 12416508055) (lf 12416508055)) (node (lf 15101313184) (lf 6272613645666841002010) (lf 15101313184) (lf 15101313184)) (lf 3359035)) (node (node (lf 14161240211) (lf 14227767324) (lf 14161240211) (lf 14161240211)) (node (lf 8412670172895966150788) (lf 9371900864724097204300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835916005) (lf 3252619)) (node (node (lf 10478164982626875818004) (lf 1117021358502264860) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14966972615) (lf 8855464093750886432854) (lf 14966972615) (lf 14966972615)) (lf 9372026984762365821102) (lf 15033491552)) (node (node (lf 15503515811) (lf 125359358771296) (lf 15503515811) (lf 15503515811)) (node (lf 6510256153) (lf 891813890416492552) (lf 6510256153) (lf 6510256153)) (lf 14093884496544902529086) (lf 1008923973604081750))))) (node (node (node (node (node (lf 548869) (lf 1080981567373705302) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 139653010145376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1549304248956256280) (lf 5903624713299868942348) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 140204243271870)) (node (node (lf 1400971) (lf 1035911484024389656) (lf 1400971) (lf 1400971)) (node (lf 16577454231) (lf 1144039658134208556) (lf 16577454231) (lf 16577454231)) (node (lf 15504023779) (lf 6272631660065350516762) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 83418980732527781374738436) (lf 15435874332) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12027736550504854511622) (lf 9371909871923351961676) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16175145189) (lf 3473785)) (node (node (lf 2214846491) (lf 14630469676) (lf 2214846491) (lf 2214846491)) (node (lf 16174932173) (lf 8855491115348650704982) (lf 16174932173) (lf 16174932173)) (lf 1657386792662171752) (lf 15435874315))) (node (node (node (lf 1597579) (lf 1053965467436007520) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 112155286781996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6241869909) (lf 6051225687487578062860) (lf 6241869909) (lf 6241869909)) (lf 3244301)) (node (node (lf 647215) (lf 8412634115505134338072) (lf 647215) (lf 647215)) (node (lf 69823350956091) (lf 1144026463994478650) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474425541) (lf 8781442900588476366880) (lf 128108474425541) (lf 128108474425541)) (lf 3211591)) (node (node (lf 10671562903) (lf 136347495432220) (lf 10671562903) (lf 10671562903)) (node (lf 15637979273) (lf 9150639015030982262860) (lf 15637979273) (lf 15637979273)) (lf 130857655943338) (lf 3539327)) (node (node (lf 14966579355) (lf 16643981370) (lf 14966579355) (lf 14966579355)) (node (lf 6107619411) (lf 8855491117547673960538) (lf 6107619411) (lf 6107619411)) (lf 811091) (lf 126453166161964))) (node (node (node (lf 10000343173) (lf 1117021359777448042) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 981896874993221676) (lf 16040468655) (lf 16040468655)) (node (lf 105785658228184424395685918) (lf 8560081960708442816524) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293463)) (node (node (lf 7600842271574581133446) (lf 8855401009271242670104) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5033746499) (lf 1144039658134208570) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 828759099868315690) (lf 128108608643239) (lf 128108608643239)) (lf 3473755)) (node (node (lf 88520954929301) (lf 1117009263874179100) (lf 88520954929301) (lf 88520954929301)) (node (lf 8634058124478159274122) (lf 8412724220483030745172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856929871) (lf 1080947482513244184)) (node (node (lf 88521290481808) (lf 126457528238156) (lf 88521290481808) (lf 88521290481808)) (node (lf 14295908500) (lf 9150639028225121796196) (lf 14295908500) (lf 14295908500)) (lf 17114800375) (lf 139647305891898))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (node (lf 131953275027600) (lf 1080981565829988396) (lf 131953275027600) (lf 131953275027600)) (node (lf 8265145767599913156766) (lf 1044936278552674324) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260711)) (node (node (lf 1319057) (lf 9150620972045170425880) (lf 1319057) (lf 1319057)) (node (lf 15369543875) (lf 1144037459110920256) (lf 15369543875) (lf 15369543875)) (lf 9076870067985174806694) (lf 3457387)) (node (node (lf 85232590831888008332066826) (lf 1053965465221333020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7449731147) (lf 8412697199984778100822) (lf 7449731147) (lf 7449731147)) (lf 140203907735759) (lf 139647305891868)) (node (node (lf 1017906985415508131) (lf 126458199326806) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 999917328870719638) (lf 5460866824533992112136) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712007864) (lf 1117004866834595916)))) (node (node (node (node (lf 548875) (lf 1144031961552699403) (lf 548875) (lf 548875)) (node (lf 95668988559498) (lf 136354743648356) (lf 95668988559498) (lf 95668988559498)) (node (lf 104576584825608357357961290) (lf 6493920523659648335884) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3187075)) (node (node (lf 80999653353768227677749252) (lf 1143997876691894296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135252279607446) (lf 1080992560946429996) (lf 135252279607446) (lf 135252279607446)) (node (lf 15772475619) (lf 828755800259641370) (lf 15772475619) (lf 15772475619)) (lf 3408193)) (node (node (lf 14295408787) (lf 4295327772) (lf 14295408787) (lf 14295408787)) (node (lf 14430101703) (lf 9150566957436944203852) (lf 14430101703) (lf 14430101703)) (lf 1925227) (lf 3375485)) (node (node (lf 2080595991) (lf 15704342572) (lf 2080595991) (lf 2080595991)) (node (lf 1974477) (lf 9372062999808240975958) (lf 1974477) (lf 1974477)) (lf 16175194345) (lf 16107044875))) (node (node (node (lf 7158066364012550996100) (lf 1053967666459263076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 131948912001068) (lf 3288719399) (lf 3288719399)) (node (lf 6510321741) (lf 7453178237092054122508) (lf 6510321741) (lf 6510321741)) (lf 3260687)) (node (node (lf 1302673) (lf 8265096191712208519192) (lf 1302673) (lf 1302673)) (node (lf 11732696719620923834398) (lf 1144030862041055290) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 127558718603428) (lf 828755800930730020) (lf 127558718603428) (lf 127558718603428)) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 981896874993221660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 50033081294923) (lf 8412679184486756958292) (lf 50033081294923) (lf 50033081294923)) (lf 7315742821) (lf 10201686040)) (node (node (lf 8191210140627843104918) (lf 14362001472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (lf 1859795) (lf 131950724382764))) (node (node (node (lf 11074117765) (lf 10200776728) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1080976068271767596) (lf 12819226791) (lf 12819226791)) (node (lf 140202833862875) (lf 8559964871516177481748) (lf 140202833862875) (lf 140202833862875)) (lf 3244315)) (node (node (lf 3288473613) (lf 8634058094784834912280) (lf 3288473613) (lf 3288473613)) (node (lf 13624729795) (lf 1026932871938015296) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1044936280431722544) (lf 131407143526599) (lf 131407143526599)) (lf 3277151)) (node (node (lf 101715094462601) (lf 1026938369496236060) (lf 101715094462601) (lf 101715094462601)) (node (lf 59928551661581) (lf 9150593983432754987092) (lf 59928551661581) (lf 59928551661581)) (lf 110621361578709332567834670) (lf 1138716)) (node (node (lf 1008894837821472912) (lf 117661971955796) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1761367) (lf 8855491124144743727206) (lf 1761367) (lf 1761367)) (lf 17114783975) (lf 119856096297024))) (node (node (node (lf 1188959098322862084) (lf 125354526933016) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515685) (lf 1026940568519524396) (lf 1515685) (lf 1515685)) (node (lf 9371950412022486253726) (lf 6272631657866327261206) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195179)) (node (node (lf 1812111379) (lf 9371999915328597213208) (lf 1812111379) (lf 1812111379)) (node (lf 14295867589) (lf 1144039658134208576) (lf 14295867589) (lf 14295867589)) (lf 66528037642343) (lf 3309935)) (node (node (lf 119857371897994) (lf 1035953265466703900) (lf 119857371897994) (lf 119857371897994)) (node (lf 1695947) (lf 8412724221582542372950) (lf 1695947) (lf 1695947)) (lf 140203773485263) (lf 1105984)) (node (node (lf 125355399856260) (lf 123159932829786) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510272597) (lf 828744803935240200) (lf 6510272597) (lf 6510272597)) (lf 1007675) (lf 981901276328181844)))) (node (node (node (node (lf 1138821) (lf 1026940571136852058) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 139653412798566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122610245066907) (lf 7305577262904345001996) (lf 122610245066907) (lf 122610245066907)) (lf 3178761)) (node (node (lf 918813498284261508) (lf 963853888912883736) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711622809) (lf 1144046255204073516) (lf 16711622809) (lf 16711622809)) (node (lf 15772442787) (lf 1044936278955327514) (lf 15772442787) (lf 15772442787)) (lf 3522881)) (node (node (lf 14295408773) (lf 123151745122332) (lf 14295408773) (lf 14295408773)) (node (lf 1630405) (lf 8634103159368411021388) (lf 1630405) (lf 1630405)) (lf 109412288176133265261412394) (lf 3473789)) (node (node (lf 6375596055) (lf 524346) (lf 6375596055) (lf 6375596055)) (node (lf 16174915729) (lf 8855446081551400173658) (lf 16174915729) (lf 16174915729)) (lf 132507124957360) (lf 17046683659))) (node (node (node (lf 2483101701) (lf 1080990363466727526) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 116553870213164) (lf 4228243499) (lf 4228243499)) (node (lf 6241755165) (lf 7453205258689818394636) (lf 6241755165) (lf 6241755165)) (lf 3195157)) (node (node (lf 1433739) (lf 8855392002071987912728) (lf 1433739) (lf 1433739)) (node (lf 139650795946142) (lf 1035947767908483130) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892455) (lf 828759099599880230) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 1677910037) (lf 1117004865827602460) (lf 1677910037) (lf 1677910037)) (node (lf 99740291179273090748661770) (lf 9150548947436481200212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584194637) (lf 954846693215076376)) (node (node (lf 53328528777241) (lf 15435874368) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698569923) (lf 9150621011627589025888) (lf 14698569923) (lf 14698569923)) (lf 958549) (lf 112159514787898))) (node (node (node (lf 13221798021) (lf 1026904284635299864) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1008922871206674476) (lf 1450033) (lf 1450033)) (node (lf 140202833862863) (lf 6272613642368306118676) (lf 140202833862863) (lf 140202833862863)) (lf 3522845)) (node (node (lf 9731940489) (lf 8634085116382599184408) (lf 9731940489) (lf 9731940489)) (node (lf 15235375299) (lf 1035944469373550656) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 1071965575314260038) (lf 135805726941351) (lf 135805726941351)) (lf 3391845)) (node (node (lf 720660063086346376) (lf 1008926169741606940) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12249124504285601103884) (lf 9150611997831264501844) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 110621361574202983892762670) (lf 112159514787868)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (node (lf 52232641372183) (lf 9372063010803357253738) (lf 52232641372183) (lf 52232641372183)) (lf 2023655) (lf 131950724382784))) (node (node (node (lf 684626317392527492) (lf 136349643374616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12349374612) (lf 1035951066443415596) (lf 12349374612) (lf 12349374612)) (node (lf 6510321697) (lf 999900282413105174) (lf 6510321697) (lf 6510321697)) (lf 3178801)) (node (node (lf 14161191059) (lf 475164) (lf 14161191059) (lf 14161191059)) (node (lf 15369543813) (lf 8634031101774372962380) (lf 15369543813) (lf 15369543813)) (lf 1621361844068098150) (lf 3457393)) (node (node (lf 18143888236557) (lf 1080990361923141660) (lf 18143888236557) (lf 18143888236557)) (node (lf 13893198023) (lf 9371954913417183887446) (lf 13893198023) (lf 13893198023)) (lf 9372026984762366017742) (lf 14228217940)) (node (node (lf 1324114368627269638) (lf 131956025983066) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6510272537) (lf 8560009900915381501960) (lf 6510272537) (lf 6510272537)) (lf 2089087) (lf 1080980468130512980)))) (node (node (node (node (lf 1204359) (lf 1117012563415990362) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 136355548954736) (lf 24741897609229) (lf 24741897609229)) (node (lf 122060489179290) (lf 8781316788803793485836) (lf 122060489179290) (lf 122060489179290)) (lf 3293449)) (node (node (lf 385041) (lf 1143997876692058136) (lf 385041) (lf 385041)) (node (lf 11585104751532957909018) (lf 139646432968762) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280644) (lf 7453250305681208459296) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227973)) (node (node (lf 10256777027746147745798) (lf 136347495268380) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1630345) (lf 8855473095452583051340) (lf 1630345) (lf 1630345)) (lf 131407411765419) (lf 3383707)) (node (node (lf 12819112095) (lf 15033172026) (lf 12819112095) (lf 12819112095)) (node (lf 16175079569) (lf 9150612001129799385178) (lf 16175079569) (lf 16175079569)) (lf 974947) (lf 116557561364524))) (node (node (node (lf 4630618117) (lf 1144040758518464614) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 131948912050220) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701911) (lf 828755799320117260) (lf 69825498701911) (lf 69825498701911)) (lf 3162391)) (node (node (lf 1695879) (lf 8265105198911463276568) (lf 1695879) (lf 1695879)) (node (lf 175926222913568) (lf 1144034160575987770) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 909828290939273254) (lf 61029808136231) (lf 61029808136231)) (lf 3178841)) (node (node (lf 18143619751945) (lf 1008922871206674460) (lf 18143619751945) (lf 18143619751945)) (node (lf 129207314784459) (lf 8634058127770183745620) (lf 129207314784459) (lf 129207314784459)) (lf 7315497005) (lf 1035911486239457304)) (node (node (lf 87045020344130017658339344) (lf 116561923440716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5704818709) (lf 9372063005305799114848) (lf 5704818709) (lf 5704818709)) (lf 8121147479) (lf 126453166161978))) (node (node (node (lf 581639) (lf 10200907800) (lf 581639) (lf 581639)) (node (lf 11216124835161333678096) (lf 1117009263874179116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 140202699612367) (lf 8560009907512451268628) (lf 140202699612367) (lf 140202699612367)) (lf 3277089)) (node (node (lf 10805715081) (lf 8634103130781108699160) (lf 10805715081) (lf 10805715081)) (node (lf 11953940561512599404548) (lf 1117010363385823296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9076870068535266394278) (lf 3309929)) (node (node (lf 828750302635262088) (lf 1080983764853276700) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 112713499443340) (lf 8855491114249139077204) (lf 112713499443340) (lf 112713499443340)) (lf 132507192090799) (lf 125353654517788)) (node (node (lf 15235063971) (lf 139652204838996) (lf 15235063971) (lf 15235063971)) (node (lf 122609976533143) (lf 1044923082332766240) (lf 122609976533143) (lf 122609976533143)) (lf 16712122600) (lf 1008918476045942860))) (node (node (node (lf 352267) (lf 954846689523761176) (lf 352267) (lf 352267)) (node (lf 16577405095) (lf 1035953265466703916) (lf 16577405095) (lf 16577405095)) (node (lf 1859683) (lf 6493974574551758274586) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 945840594210685075) (lf 14362001436) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1630279) (lf 8043744298613848326220) (lf 1630279) (lf 1630279)) (lf 15638257893) (lf 3375481)) (node (node (lf 10478164982626875817996) (lf 475180) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16040714439) (lf 9371972927815693402198) (lf 16040714439) (lf 16040714439)) (lf 9372026984762097385646) (lf 15033524320)) (node (node (lf 15503581351) (lf 126458870415456) (lf 15503581351) (lf 15503581351)) (node (lf 8120868889) (lf 1044936277747367944) (lf 8120868889) (lf 8120868889)) (lf 14093884496544902398014) (lf 1026938371845161046))))))
set_option maxRecDepth 524288 in
private def p24936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fe0c38df48b9317a42ff45058b9214126fcc5cb0bc534d60438d349a6f021c69b4d33810e34ca1a1c0890685026e041809a868b02241a2420180ca0802107c087041d084604382108427021c1094cf9810e33e210ac0870429025e04180968133020c04c412f80c604ba0b6c08502d905c604281708a0317242804df784a636726fac07d01de05d40b24df3892a00ba33ac6f90ce937c60ce81c6812b020c04a4c5d8b96177a61bcc3702ee05d460c4c37986e05e462e4daf8462035415c825a9abb064402e8dae9a3311ec68c431580ce0c52345c3b108411a1e6c586698da21a2a329c6530cd1199611d81910536357415886650dfa1a1a35ac68d0d6934be0248d2e80ef011c03b464b8e16192a6f7c07b019e088c01e808e9bdb06740634deb83b607ba67dc31307d519be337820a8c5f021c67d40a98c5e02a26f4c0491a21379e0748371018d37960748de386e6031a03bc14900ed18ee376863a9aff016405480591afd06fe15c81be9bc301fc6cb4ddf8d4a185a37dc6fb0d321a5c15f4da99b52070a6eec2c71b8535f66be80a89bb708d46ae4dd98d4e1ace38686b29b07021c12080c68c53016405486290e16185c03780051ac111262fc84488d5302a46c1811c8c5b02a4314862d0e161bf430b86a900da001c180434781120d1a6ebc0650486031a6eac19100fa03c46cb4dd3816609a26e8c49b03dd373e01980929b9b034c1b186109b97034c1b484bd0c213726054862d0c3601ba319c6330151371e139828c9b8b016409c811c9b87144419c461180b218426e0c629015135866b081f480d7016401b806a9b7f04e4068822f1ad936f6149828c9b77016401c806c9b730ae412f4db7815e03042fc85550b0609a26b6c0591b161b4433481f3002200146b64d8b80b2187c3238d8a9afb35f40fb46898dda1a226dac59504c9085e04382168d3f1bf434f46af8d1a1aba2c8c59104d1194e36886528c5718ac0544db380b2032c047806d1b63186c3134daf81e2046a103c29b040d36b621d8bb49b4b16cc6d24dab854e0aea33fc7130cfd36a6321865c9b1f020c06d8d8e8d231c0c3484da78bba17d438087130e2136962dd85dc9b471c84362c7130d891c0e38287028c6318c405446bb8e261aea2ffc5c3087e17fa6d0c4ed19ed367e06c8d588c6f18dc38686189b3b0dd40634d9b870211aa6b7c2090cdf02a46b7866e8cdb1c2c33641f983b212fc0fc4d998dfa199230dc6fd0c35365e02d80a91b06048a33ec71f0cf9189638686248e3b1c742ff4cfd8b66351c38ec5f519fa1c726c7c04f01293606386866e9afb3604332466180ba363a311c18702ee02a404886290e16188a12ec0cf04460972309c083008a0252307c6610cd2183c30986170d5a35f26cac62d0151184605486290c5a183c30886170d5235f66be806e9b271bf43544d918cd21b443564d8f83b207d26c6c2c707ae0c226c5c06b0006046a6c4c08906de031a6c3cd83015136166bf80a88c871bf43214d838c86360637e862c9aff18bc265811a8cf7184c33d4d7d800e0c0a6acc0831ab118fe385863e9af7016c01b80d1027235e60358d5b8152356c30b46518dda19426b4cd690cc135de0c7811a9aeb1c2c3304d7380c201da326c70d0c99085e0ee82168d4b1c2c3524d71815219346b7c70d0c5505be042816e8c8b191437686669adb046c0358d6b8c7e35a638586169acf196c6b2c70d0c6d357e0438d5e9a4302246904d638c2619a2372c7130dc9358633480a90c2618c26afc24b042505ce04281729abb07640f9417381f205ca6adc70b0c51356602680949aaf0a542f04d5580ca093c0ed82008def162430ac6150ded354e17983c49aa302140b94ceb8b7633aa6a7c5610c0d353617783c49a97078c2d845058a0a177a6a4c129051d05f60b1817c9a8f16ec69f4d418bea11e46a087109a8b173414a85e28d2b1a5415e4d439a4600ba6a0c7130da534fe2f485fe8d871c7c36145018a02177a69ec0e504c134ee28585de9a7300a401584989a6f092c1074d3584920842379c71d0e3e1bca699c1dd041d34c61ef83d901fd34be03080e100ed0fb616783ec964302241bb82cf068d2c5658a8d2f09d613c45904d2f965213b458f4b1596362c642778b148cef198438586769a5b0df40d583df08cd072605980c3039134ae35584cb8dda1912262c4c5099616c2694c0b9017e00ba693c5b5094a34962fa86d90e0a1c52691c1df0b6134861bc83469a3f037c0ce814b038d34761c080c69a3703dc1dd4d1986e6345e0d084669a2b17242f24d1381be06740a581c89a23037c030815300ed1b3638586cc83a3051c07981188397074405781ca9a1f171c2f14d0d81820732685c2470afd0fb6044837706850f9e1f685ad07cd341e18b83e688d302241648d0688cb11a406184649a130dcc2354d0786b20dbc1a14d058bea0aec38887130d1d340e0f681eb005d340621485ed066614c467fc40f0bea1b0c67ec71f0e1d33ee126821299f307841074cf78b6617742508cf58e021b5e38986d6844b17b4214853f044a33ce2fa86750df21c5a678c5ad034606941464cef8bda10a4199841299db0e241cd80c699d717742fe86ff19d31c7c38e4ce7852e178a672c3ad075e00ba50cc9910a662862671c53904b21632670c3f51365337e12c85390449) (q (ReplayFast.packedGroup 6 0x1b9c34046f78dee1c5a36dc7170db6127a628c083010e02146148c7d02f63142737c3631cdd162e38b86150b153c0e3f18e170fc13c0604480850762116c2114eff8112021c7174efd9dfa210c29c87a89dfb14b429987ae9df713c43c84ef98bde0a72419c8330a6a14bc4214833905e14b44194db1887a1042376c03300da36c43764ef78fde0fec4094ef58c2a1c5a779c24903c20802778cdbb1ddf35ac08d4eed84863ba214ec533040a1c3c33e829c9dd707942d84ee983b60802773c363058e0c246ec83389dcb03a41d04ee386ce0b1c25f83089dc312fc1834edf9d6e0d1a76ec08106ca1b5276dc23b0332365276cc13d024117062e085fc9daf039476ac19f018d3b4e2ca82629da303940d080c69d9f09046994ecd80563aec67281189c07037c7014eb98a6a3ae267accf50bb93b160318ec48947120c2514ecb84b23412764c5890c2a1c1a730ce6106013b1e09e8c029b47368c2084ec580ce0f9a19bc511066d38160218e049d87021c12580c69d830efc2014637877e18dc0364ebf81da03c460246378c6e041a354c05b0d513af602b802e9d771244104c5d70b61075e11681d7043208226c3c36b09720c0a135c1891b0e048206dc0db012d098e13580b104c53ae624084a09d6f0ec420e4eb585de0f32759c5091d630f142d784ac9d5f0eac6a64ead87560f12755c2710bc53aa638b86150b193a9e35e87189d4b0eac1e34ea3867e3952750c3ab07953a7e15382a09d3b141c25645178a661c3c37185169d3717641464e9985e60ea41e44e9785e60f3274ac7170dce1462749c3a9078d3a4617c84b29d1f03d40b64e8d8bb204a41464e8b867e106a744c2f309593a1e246802e9d0b1234245802e9d0706c423e4e81834a05b273fc2530af539f618b83c49cf712242574e798d6e1b1a73bc39f018d39d61bd857a9ce717443064e7180ba1ab46c98d631b2a00340fa42b185360ac26fec0e71bf939be1638e6d8606377c0374e6b8342039c6f1470d80b60f5c3868d2b024539a601c8e6781a601ba732c48f0a45398e067834b007e024a730cddf00d9397e02280969cbb091c2c98e5b86ea15ea72cc1a301f205b272bc195023539561d8844b0835394e07a8e51833605b2727c16d02de03f420d4e4d87a6048a6f9c4971be513561238e46899f133c26a85b09c9712642d84e4981ca071a723c59304d1391616982d10b6119be03f8237053619ba721cd6903e935766ae864503e539061d483c48acf159c3024db581d236d21bec37d062938fe03181a9018d38f6019806c9c7711ec0e74e398ba2114c3044e3780da38d66d880909c6715bc3024e31891212b2717c55b0a4d38b60a78d2e8b23091c2c84ded80c637b2715c2391b2938a630b806c82cb0a6c0c881649c4f09140d68de49c4b06b468e4e23891e14a2710c3a91a99387e16183008abb15740634df78352018c6fb4e1d802a0c0a703c3811c0d386e14385b09c3308bc25d85850aa134761298d1c9c2f12242944e158c72189a709c48f09c5381e3018e069c2303bc0824e0d8daa18cc30b86af1c19383e69181ee9c1b01bc00383009c1707d4331866b0d3a1abc37082e1060a0fc427a4e0987ae048a703c2530afd38161df81069c0701246b94e018c060ada6ffc2c3060537f623d81cc9bf70dc418a4df58ba218126f3c2531bbb0dfc063470580661c126eac61b00d9373e31f8d769b9b03741ae80969b9717d434b82bc859b0b3416585b09b8b01b46b58d769b87174422986049b83037c6dfc1511b73011c6b94db7827235da6d9c0dd012936466c883029b1b0db46db4d6180ba35826bec05d1af91c762f4871c8c4703343114d7b8102373267ec22f1b95183e02f860e99d706246bd466580ba1992103c07f040d1c7e1188db88e3702046e1471381023772224c36d08911c4611d8dd483f3017c0fc470d86ca3632385c5e919f91c1603d8db28dfb17a467546f980ce379a378c1891b891bbe0c48dbe8ddb01ec6e7406f80b201ba038c05900e101b602c806c80e7016403945178bd6145a28cc5eb0a3114562f585148a2717ac289440f8bda103a251c5b50945059603e816483e701740f9409380f6024a104c07f0411059e03e816682d301f40b4430580be0c12181c05f0605023e03d808e866f020419b430180be0c02184c05f06110c1e02f830683eb01740fa41f780ba07da091c05b0245047602d811c823f016c08f412180b6048208dc05b02350cd60408334812301ec04843c18b6e0f02105c07f04150ce604083388bbb16cc2ee45fb8bd217ea14ec5ef0539104e2f68412882317b420842a38bde0a8a150c5ef05410a7e2f7829e8bfb17a42fe44a58b6a129224fc5b5093d12862da84a080ef018c03b46d98e0a1b62374c7130e2119ce38986728c731bf431c46d58e163702358c70b0dd11a6638586b08d2f1a6434b46858d321a1232bc6990cad1b2636a86c88d7b1b5435e46b98daa1ae232ac6d50ca91b9e37c86e68dbb1be436e46b78df21ada36dc6f90db51b8e38f86e28d1b1a3437846e18d1a1b82351c68d0d451b4636886ee8dbf1b4436f46cf8dda1b3a360c6ed0d81197e376865e8d3b1c3434e45f58e3617d238cc7190be91c4638885f48e1f1c3c2fa47178e2e17d238ac7150be90ab614d8191046e0ab26edc05d1bb535de078805b1aed) (ReplayFast.packedGroup 6 0xf601e809292f7064c4bd4e4d832e3932770c36b1dc13b5e1228ed6840f08dc103471f81aa1c7a38dc3670e351c4e1b187128893066422441f9847207e237ec5b30df915e60d385789f43069c63b4091807602423d6c19d0f5925162e889449d7313ac75c4dfd834237f27cfc24b1a651e9629f87a49e2f17bc78b4cf9849233e27cec4bf0c1d3e6e2d384129cc30e0412680c68c5b18b4000800f1cc13e6629a849e9f2f04e43fc4f9581a6183a7c9cd6b00d93e4616183049f1f037404c4f8d843236ba600c37b049a147c2bd460f9802183a7c5c381035a180c2354f8988b63ada5e9c42717a52b0627884ef15813e1e66c8cdd0a22332a251c2db09453e1652d853916bd2f4e21a8433125d17162e285bf0b862f4a68ec5d7090e137206bc06101ae347272fc0d71cbd3e0e02380f3029204627c0c1dd03dd3dfe1d5841c9efb069c747417d885605f27bdc5b1059a3de6249802e9eef147c76f4d3583c234d22bcc379083211aa2bbc577018a15e27bac24304012d3e1f983f707f22d3a7b9c53b093d3cbe2de84811e5e17725d2c4bf17493d9e0bd8f66821304743208d6502113dc60ea8e7c9edf10242334f6d877616c27b5c1971ed30f5c08e4f678446023a7b2c259057d3d8e1de8106812305ec06680909ec317641484cd3807603346694f5f8b5e0f2a7aec06700ca175427140938446024a7adc48709593d660ea81f29eaf07646b04661846a19827aac78d04b21dba2efc5c70bbd3d4e05e80ad04d13d4628f82109e9f1aac6c984cb1b2a002c08e4f4d8bee0f3c2364f4b890614bc2504f49890e12ba7a3c5af0b560faa7a2c487096531de20c8d508c4701f431147f9847635b2272c80b0ff2175463b44e189ca16ac2704cd382f6334a2fdc5bb0bf53d0e19f85229e73173c79c4e6d854e351a70ac2c70669334e0488e15020d300600a80051cd92fc630182908bc700e403682df85be0a6634e8618839f178c14c872d039e2fc43be8c0107ee1de463bc06700c631ae1d483ea98031df41fe877497e302fc05d85cb1e85073e63b85e318020a645f88063017602b40e78c6b028a1cb2600cc7717e204f439682970bc52fc6033806300c22fc41ea8c0098ef018c03383e70ef1178e2f1806300ce0f9c6698c7707aa1de22f1c0bf0176178c6fc8f438b8e11b27a0c13b17dd3cfe0fa864502453cf605e80bb00ca018c15b82889e771a5c3934f3980ce01942b084e49e6f02f40568e469e6b0194031828e9e2b019c0328ec5890e138a741c51f0a42137273ec22f1ac1183e30781f4979f253c1fa8964974f07545d2c23d03e92e0600e8021004e00b458fcce5079114ae04480870a82144478a87c10f7e123c29544cd899a3ba2558c2c906852a262e9860694e708cc0678d9492f710340b44977831e03c40914839876620de16b85b08f5b051c097468388320fb2151c195024505fe1518e391b86114c129817f0f860d3615a829d9d8a33b20bfc5bd069a25dc1518e391b86094c2de834d10720a7415a8837179e15bc0638ab1174a2e0415284530b4616842ce85b302c60a7c34186850caa1b242fa841302fe0e5458f434d854638e46e1829d056a2ac45c082a50b4616842ce85b30ae615ac5d3897b02c60a7c34186850caa1b242fa84131c72370c12988411086031c229817f072a2c920bfc34d1d0605fa14ec2a31c72168c2d9859d054a2e0414e8dc30b7a1eb42b98a888f5b0a8c71c85a30b6616741528b81053a1ebc1518e391b86094c55882b50b4616cc2ce82a517020a742a087ad14e63cd452747ad872a1eb40634b81854616e44a2868115630a8c2dc83b108a62ac475b4b4186f6146c16b83449563114c4a8ce5907d1251622983a91cfa0f92340c681084e10ac4a24681968210d44af42a38b7a16fc2dc8b8105462dac22786090c0a0a942a0856b15622e1c79b85f30d020eac59a843512a11a062d1859f083a106c0b0832d053e1a042894f378b7e168c2ce85b3053a299a151c5bd0b7e2e042d185b90b42167c79b82a315613cd62ce859f1e710a8e79a86050a8215ac1514f39866614c438b86e70a253cd615284391e6a0a7c34186c9082210ac4a84f378b7e167c2dc85a30b7a2e0430385410ad60a8c55846c78dce1b1a151cb871e6a0a8c5334f3582c62542799c12f05213cc60328201004a031a797c7010dae127a796c5611e57173c3024f2987523c9e2ec85b09bf737ec1954f258906127a791c19f1d853c8619f835e9e27121c78943578a7e023438b86b706ad3c7e2ec83e49e3b0b9c17b802e9e37014404d4e238112021c7114f1989de1e22721ce4300dd3c5e2f485eb0f8e3bfc3e04f158112021c2a585270f813c4e27f84ac9a9f173c6a74f11854a181a787c223187d321e2988c869e0714fc7814c5b88721c2a629cc5b18a605dc60847a58112021c29d85310f4a385c3d44f0d886e10ac3ee4cfb8baa33ea785c78309da1e22784c205185531460448085089e107a615c08718a230ac0bb817918ad30ae6288083010e30340ba8c30984f020c043808502c602346138c2b043230a2649c16319253c0e04480870a6614f47814f078666103a644c089010a3c1a643c483040a0ccc28c4c278106021c0428c27190e086c6444f0787561082649c2050666324a782c71718fb18542c342a38a66081415185150d03))) (q (ReplayFast.packedGroup 6 0x29ea565c5ef0bd62b2a55fc5ed0bde2afa5c0c2ed17013c3e2ac85249a7f168c69f4caf998e3c3c65750658112419283ac2a7053d41ce1b9846ca0e302ac05b8260a0df0ec4793506d8482091c292506b834604ba834c0570959419e0ee8214a0cb0b24017506381da0472830c24b04210b5616a8342a0bf0a3c14581a9025d417679390139f5e404a677c0af19dd416e0948d251d3641661278200a0af0a9c15e5055840a089a829c29b10c14146147904f81f616c2826c0b1015e0ada6e6c5290abe083a028c0511b992db6128820095a710fc5b64897912e2b4a7d7c5d91f5d3d8621c87229a933e2c235846503563d82692c5d91a91233669288cd088222fa825c8d10876232a316c05f0c59412607b85b0a08f06842365045833e0ada337c1d90cdd170615385c0970b16fc4f64adf8b7a2e12391c7230bf52b4e56f8adc912f2b4c1f88ad307fe225a821c3b7068941061238264916b22d41f883ff118940fe1fc88b695a72b4c1fc889497172d9447883f317152b7e56f83f31139295652a83f107fe220252aca5507f221fa45acb3307f222d281eca5f14d20fcc446503b8b7616fc5c650398b5a0f1281bc5d709bd2d8e2f485eb16c51b0e361870ea06b3cec2fe4cef816611ba1c2c395070a031a363c6c719dd3ffe2f584291ffd40ce2ea85b11ef312447bc503187e22dda817cffb005d40b61ff886c8b530fe446e44118b5210427e0c5451f8140ae1fa83fb14a940862819020a05314f42978a909f8313c47e050278ac23cb471385969f8314f42da86e90e1e3f0437a86e30b12086437d502589da27fa73cc3ff07e222fa1a8ce7906a1035e2f580d6a04702a43678444a0430c4c2704da38b860e9c2208da31a7d3ae621489ee8db31b6475c501f88721c7280ec2970bc1035e19980d69a77172c69d4a81950214b4299852f15052dae21e843f16d5349621e843f11791bee24185148d2717ac6928f248b1b1bec2c6445f84b2338c34982ba8677117c19d841e861f118418783e6a0370de4233459b8706166a80cc6c70a2537760338ddc9fbb00b41dd4b179fba2c5a80bce45062940562da8fc08d27185434950138766340a808c50918b9403e1d98fbc8b1709642c5500d876616c2764c5451d911bde12c86f68d871b0c208500b84b21622800c98904b226ca5ebc5e90bd62f5a36ec3790689130638386dd09812cee2438b3a9fcb077480044b1890e12c259dc3131f912bce7f28af294b72cec29f853114b52cee57b853314852bce579842f084a2bc2579caf308522cea6d8c48704112ea62f58ba8874b0e946d84f859f0a14b42998a5ca01317b42f58b3e9d5309647545007890a150c28a5005911a0fdc53450038166119a450c8c5066622827dccfb906bd400612082109acf041c6b381c09fff1c3c3618cee9ffb0b241a24a4d949a14c4299852d149d2c9659285330a5a2a52593cb270a6214cc5284b27952214fc5934ec99d9236927cdc54909de161a7bdc2510af92ea62f485ed17512f16374868f057d0b5e16b84ac964b2f5429c8a90951f173c7bd4a4d949a2c9429f8a8e949b14dc29c8a4c95032f1429c853515012f165e2853d151d25c6218842512b9246e4b8853d12352c4e21e8f9a961f2c3c214842516252c3e5cc842f161d3fee2eb8ff9892616c27fbc441087a2dd27fac42512012dbe2208b6e99eb0b6467a44fb890e13ec2564b238b7616f45914ff38baa16c248cc52f0a6624627e5c52f1f951a5632a869496232c44217843112653fc621b890296232c4421b89649fdf0eac02b805307953fb67f68425085624fa7f6cb3b086224f267ac52f19ea3c927f5c53d0dd13f9e21a8fe69fd31b443564fe7884e10b44ab4fe5884e10cc2168b089f9714cc51d4e878dbe1ab26d0c4810b7a368217dc4b5095e0bec7434f1f8bae0a3a420c3b11e3d1ae62ea831307c90d562de8fca81af0b6c29885b70e321c5442086b90db20d5410f80d6906f0b5441b4fe387e20fec5b74fdd8a5e3f727f0c597048603a41304fdf811a089a58bcb170a7a14ec5264b17950214fc58b4fdd8a6614c45254fdb99e6089a7ecc08d0e321ae41aa4fd78a0e12ba7eacfd51fae24ac217893e9faf10c421b8af29fab10cc216843512613f4e02780969fa306ec6e54fcf890e13ec2574fcd86de0d127e5c4ed0bb93ec62988fb09f93175426e4fc7859e0ddc1a24fc587e225327e1c3f116e13f062f584830a5e3efe69284a09f7b17442d848d3837606d446944e78baa139a7ddc5c308821c727dcc36f068d226e44d89249f3710fc5b34e959ca611f22cdc391018d146609483e688273a542cc859b0a321b1c2094e958e1e3a543618f9a9f57173c27347239f561c8a7dbc5af0b560f927dac2f11e2505ce0d181729f4f17a47d3483990720d1a753cea707813ece37a85869f63121474a4faf876a16c27d6c2f109653eae3818da48b8315242e04fa98336031a7d3c6e90e023692135c05b04d53a562f58e949f4b14b45e5489b836e226a7d1c5b5108122b61fa88ac9eef066c0e648418bd614bc2418e9490632f5429a8bc6905b20b4296852f106120b6416853510810d5e21b83568cdf06443374f6786f63dda797c4ed1e5d3b6e06a8f6694e701ec5394d5d80ba3b6a386c1970e190ac611b82b0894708ec6ae40d78a5e128a049c08301ad) (q (ReplayFast.packedGroup 6 0x20ba5fdc77b0f16321c3b647f5840a1d023f1cc330fa213b43e947bf810e30b4426475198661d4427687bd054e1f423a8c7bf054e1f4a39ec73d09d2388a3a0c0890106021c042808d188630a419981630f811cf64b887ef0046005c08c873d0eb61e843dc8c2a8e7b1fbc1c78017004604640558089010e1cf439587530eae1d843a88333040a319464f813f1ae62fea39ec7ef0106021461587410e7a30bc3fa87e30f821ea4081808d02c63012617d11d0666260a3edc7db1027204c3ad8429071e1d5a3edcc890eb31d6421a843708621f6c1c987f08eb31d64219842d0eae0e4c3ae4813886210ac786839310251e0e3c589710f0520966198087104e25c4616882309da209239ecc33010e1ce439a83330e8a25c439e47418112020c0428c3718aa320c0bd8c2e8e7b1cf461684ed0e813ac6619883f09da20d262ac0890106021461b8c549c470bcc75848339c4620ca17cc2f906bd3c2e619881d09e2205a3f0cc330fca13c43f04f0385e63902426cf0b18651e9678187a513051fbe05a80ab038d1f5e61987d109e21f5a3e1cc330f7a13c43e14791a1021fbc21487da8a2f30cc42684f1106908964b88c330b661dec3c587910eda1dac1028f191f6a1dcc19982250852161428b4efb8f063bec61950db9912008c00b8118a033446c3e24fb1822a3a5a765c1151d25103e19985312032103a6abc31709f5318610f821b18c131fe1028fb089f300cc27c90db0dc2188262cc5391d9530ce6ab8794978b06d462c8c3302f231fa424c4310bde06ec5e247c78f8e0814424481b85e20d7a3dcc7b9040a206a88ec2050f720ccc3db511b840a1ec288ccc09093a30526abc5cd1aad445e0bb81c09aaf13a46ab51158f161dac102876c90871ebc42182050f85444e05b80b5056d108e1d884229ff3173c7fc511180560edc6d4c4211b52106a5cdc96308622e6a4b8c0870112385a4b3c97112ce10ac5ca4df588b637d281ac2a7206a415a887c4310dd1345e20c8d16a21b03b408f510b8d4a1afa884cfe9060d441e6ef90aca20b377c03851038a6a120436d5101854e1c2a87fc1c508aa11f2349c52f0d251186230856696932d2420088b291ab0fec1ff88d4a14f0fec1ff88d8a0970ffc46048dd8086429a466c8cd2096237287ec5d70521139e18984e6a1f7123c2b58524a1f303d47d050f7835a119a87ac5ef1a0943ce1d583c71e2310847be841a85770aec2a08f10a1e3013404d50ef85f20f12876cfaf005d3b461c08ed088c717442318608a1d7173c2b584dea1d30ec416a50e18752176409483ea9acf03b40c48d669e1f3a4c02a83c49e0f0e9c7834c2d891e3c3a509d0e1142630b2873c0f501ee1072872c5591cc9438e043824d211543860bd8c2c97072e0c47383f316b5437e11d81f6a1bb16b41454f9d86d63e727f3c3d51fcd0b7e01c82c506960b7c86dc0cb00dd43662bb857b0702182286bc24d04214356073847c9c2716dc21a86e8990315f4709857e986b30546058c1706d607541618d90985b30d40ba8c2c942705e464044eb9412283c50f84eb142928265098a0d09de2822509c4ed09e2284a869cf190f213d060a28f4097db051409d8beca1a3080413f8d4aa19f00cc04750cd81e20472865ceeb041d43267758d36a18f0f54201506b858e0d8c1814dd386de3ff26d4c1a702d934260c48da902352f060d58d08975f03e48354b53975e2d4c1fd8bc0974f0ddc167831495cf12ec5d3866b0dc213ca494ce710606227e00780151ac1217642e8ae7113e06dc494485d90ba25b40da88dc90bb06f40dd885c9a17091c6e98d0a9fd33fa42a8455786da155a862c44f0839430e226836f08351796094815c8b97172c2f245e1852a17342f050c1886a244283bc29320ee416a85fc115079140f61bc834290ff40f444183fb10fd223652f8a7b07fa223281ec40107fe295a52aca55207942f61da83eaa17710ac37450b980ae419282dc29320b542de2068c8aa16b12fc25d8cd49f2b08bc7ca4dc980b2372283ec03501de05d4068816720fa01b2831c19707a6418a859c3691c3d42c60718061035a378a857c0870492031a856c363058e0c0271bc34b1c6d0796109820f03ca148a855c0f91f4118de01a8636a153063c08e4e09832e3822853c2c3077e0b72852c4890a49428e2ad8596a143156c292509f8c3a01b279dcf3b20ad427621786e8a137147c1a2509985e63a725fbc13502662fda7afcf5f096542561798f129fdb13645b64edb80763b6a158c19105613f9e09990948df714bc37d4f259fce3fb2067c52f1e49024e0d68092807b033c01e50978bd22afa565c5e915951eb607987ac99cf17346734ecd805a3b326eac1371ba9363611f8d8c9b0b016c6c245178bd6145a7a7c05b1e9d010602082c3093a0efc1704d91897e36445d250958312418a849c6670c3a01b400281f49fd716d47f5509188521c52847c5cf0aea181a846c115078d171e2e38ce6a117039c6ce4ed1848e3b421afc08301120d7a844c12b1e8d421e095828ea10b049414750838b5a03fa176c48b05da12b2840c42708661f7283fc5ab051941f6326861889af135c2d8507b887211f283cc5d709c53fde1d583af1aa12e660cd8d5095a73fdc5698b98a01b12347eb4adf8bb240322e2c5c515bd41de0ed8d249d6f112c75b5005a00a) (ReplayFast.packedGroup 6 0xdcc60384f788f61ed21bbc09d09761984335868d09ee143c2888c1906ee2c82221c22f097613dc287854f03ea19ac357858506da1f342aa8443060e1c9e18f8c168a9f074c0ec9061181913de1528585097606041178e190a9e0dac1b68c171836019c27b81d9181a092c73590b1180e2f9c370c7d103ed13de2c284bb045e07d43e5866b0dc213dc6a387270d2e366433c825f057a1f466ba86170f9f051403947cd8b0a12ec11787c700fe003460681f5049619ac109868d0a1e15423e3c22f1ac23dc40ec8c091f3e3032345c4bb0f821a2a1bbc185014a0ddc0738c07030e06343e3437786ee019c2c284bb045e3b0c60686610cd635d434686170aa2143c7e38359182a39a43e5c31f17cd1f260cc81910f8f306c20c8c048f8703e474047c18002003472147bf813a065460183df175e04c40a5807317cd1ef660187bb9d8e35b23dcc189030e1ee23dbc7b7182606440ca87b9980a42ac60147b7830a38023dac4bf1dc23d342aa41f9864207e460b414f829e30423aec4bf05860dac184475b818e0dcc2b342d38bd61d720d7c4d904a20dfc0d7875b062a2e9c1698529056a16023adc1af09b209441bf82b50b021d6c2d783b10a520e3c1f647b380a604623d7c8850f4714fc45347a18a7a14ec529479f8a7621f23adc1af050a1d6c2d8479d87fe10045a3479b9426314a1eec3d907ba352a3aacbf5027a31a20d7c25109b21d545d3837f08c6160428d81ae8f072a6453e83fb14c106be0968f2720de3a6c7d783d921d20a4c1c981cb02e206ba3bbc777043e086461247779842086c6384773946e28e41fd8a408ecf21fc446476387c616c23aec5ed0bde2ae23adc1e31fd91d6614d820a8eab09443aa4757827204823aac4d906fe1d447f6846303c614a42c047538586361a3a8c37f1fda136401683148e9f06241ea81208e7b115c2b3470b80ae0bf2376c0cb0dd91a2e11e86288cfb1aa47a7851780260c0223cc1c508f9102e23c840a89f710b421888fc88f311e40de81b711f111e64d981b51205102e43688630376213a130c24304c1089e836855f0b2d08962e6901c83031db405b84e91866060423c82270d1602d411287d309f619f415b839905e60a4c28b42258ed613a46198479044e1a2c20582248da70a9c87a440b893602dc05a8089010e02143c187890a66081433e8799056e0a9c6668c910816103438546b78a623ffa345cc33044e126c3c1822508f20e3c3b983330a62121434580b70bda16cc05584e90e1e1b8c289854104c2165a33ec4870ac2173c6ab84dc8a570ea47f945179d1a1952150c3170959089e3b8822508f230cc28b868b09da14ac2f685b3010e2134616870f0cfa1db488a82270542058c3a7468b8812204a295c0870a5e14f43d48c2d0f4d145e23c8225030221340438c2d105e1ef42048089010a0a4c3af881302c6145c64a8c8f0ac2144464c45178fa21ef405b80b5056e20d474682a71b46200223ccefb08f20d243ab447988f21f947da875088f302dc05582670a2d108e17884b486a71cf43ce4225844a32243bd4227909a0a941538d4f0f31089605580b704c21a2c3d2822518660224042875908460d4c29582270eb61d4c62884790ecd14ae04480850f421e6c62887b308f3107c1538c5a86a702143e787cb1d6e0fc43e64227844a108c3ac868b0f4a3c5c61985b3016e02d404480850dd21c5c39086b708f2089c62882b7083e10e43aa808d0da61f1c38585fb054e14ac1a946d38106021c6208c3d05721b4a3aac7b722021faa369c083010e37f461842278d161f7404682268ceb07a42fec29304ed11e64b885fc844f089478b8759186616cc38b86750302020c04387630f72089c0f486d288471d3c23c81e9044a060404180870ed6108c41287bb040a1b4e1498cae88471a2c11287590f4a30cc21181bb0ee1108e78b842288f330cc23c879f07f61e8a23cc68b044a1d6478b87a5186616cc38b86750eba1d3c3aa84238b661ba43698089010a11e421c865508463bda3b1c9710f7d1d763ef88250f761d7404690548eab06ec3e487551fbd0896345877b044a1d5e05580b704ce25c40c08083010e0a4c28b87e50ec6210c3d7808d187d145e0c08293010e1dc428b876b04b21db41028cc68a2f25c43c542258eae1f8421987c318661f5c28b83fb0449145e3a88833186616cc044808518a2145c20f85bb054e407a345cc33011202143bb868b071a19523bbc38f18663c2c40e84ef1f6a2062112c22518651b9e2f785eb0f81195632a83f107f61ff232ac7ed07ea1fc2112c82909e2208a0c0c1810eee1b9c61984e90caa436c112881d09de3d2440c46558eee1db424d87ef0ca906063b687ef03021ddc24d86558e9e1dac7848782830306043a742258eee1b9c0f48224830304042f6877712e21b9c61985b30046005c215816302323bf438c865503020be43b5808d0ee51dde3738efa8ec31d8c4218c2a8eaf30cc3fb84f10fe51d468698c328bfb30cc04480871c5e30b42938eb10a8216ec3a885fc8dcf1b9c3978c3307fe32243bb47558f6a1d544b887d5040a1e723aac7b5010e1f8c3b58c2d040a1f5239ec7550faa1f3c3e487f50f691b9e3ed838f0e7a1efc3b586e70eb61d4c3af87570ec208141998fa28dcf3c5c61985b30f4a1c5c373876b0ee62fec40b87bd0fea)))) (q (q (ReplayFast.packedGroup 6 0x13546068c09181e08644bf42078c8219246c086af0442074c0ed81e11812303410382191a7a303a110c2011fda12dc60b83690d0d060e603819f1826068460d819b180a03040c18201009612dc60f8d7706da08fc32388630da2034c3cb4183980e067c609819b180a2f645ed81db03c23024606829b10c207144cf88f70862060c32b85f5044225fa05dcbe70182229c1e983d51836305c0d381a1017630146038c1d01a213344174165863e00c40ac81311806301c60b83d50e9e190432386490c9a19a4357816518360da43ee416584fe09e40188c070182069c75f816503c23bcc108804b091e0ca426e4165834e30146098c0d05360ab40b2899d037611544cf45919b6a303a05dc1ab035a068460180bb180d012e06082011fda305c25b81850096049c60183d50242192426586af0c3a0c147c88007182a01c41928be680973fb460b80c10402132460e84b7015e164455c8c1b035606846018c0701760f543a78d730c92012c3578ae79f22305255ccfed182e0da41e88ab910d204b46014591835206b460183e718360f4c43441af97ce06140ed8c09006e06bc609819f035206940d68c0718063afc60d80d107a601b46b5811c835f078460681af180e066c8298c04835f07846068237054a2f9c0ed807f181200dc02c818501a201b46bc861f0cf63e3460781af0b22306c60e81ab0176300a0d7c47510da0da460b84d90ea206bc71c8d0a95730f4c0c280c104023fb425b8c170242294e32486af0d0d111e1e890b3088e284e36786aa914f3b1c0a2819d180d1e5e6c68c0e8d0f0f5c1834591815e1642135c185047e0dac13583d71836069c6028ebf00fa3612135cf4f04d601fc305c00f181a0c2425b8ef281772f9c06881850176302401b8dc500da301430b81a70c7e306c1e98756817702ec60f8be701a2304c5298c17142601cc60d8617034e18fc6db8c0481772f9c0688c13030a02ec4538c05034e306c2fc860b055e303a305cbe701a2229c60281a70176304c60d85f906da150406881851b161b446c684b70c163bb43cb8ceb18110abe06882b90d0e0aba529c0c109b23ba2509c0d1030a02bc06083d706d218b411f8231183e391c60748a7817606145f3807d114e305c25c836b0c21229e07888a684bf161412f48a7830a2f9c778888d862e3052431c0f100fa06146bf40bb818602bc05d8be7013e08e411f8233181a304c6078f23035206946038c03180a04e4767882f981200dc6e2437780ce06040638ec3049e09146068c0b181e01fc0ec882f01a60ddc73e484d89724414183484386fe0c5241ac18108861f563e88c12888708c411f8c0f183e03a41ba8dd684c30f5460140e181c20982190c0e51bd9054e1908c1c80630c7c60b8031065230740c08061064a30541618c111bd2344488c801b04fa300c1ea815304022db41218c1f0faa303a0a9c1ff096239ac1f389e481bf376c33586af07aa3e42018cc0b01be110c60f8031181e054c6978d731812012c18f8c348063054c0188c17065230742c28e03063620ce604911915cd110e6058329183a20cc6078031182e110c0a98e030636446425a87de8063054c1948c1d064a305416184bd045e037c6b98e030062302488c81d51c1520ce1238d3c8fab16143ea444386fe037c03080871e46093460980c71bda08ec0d0819b1806306c75f8e4d0c8e358c7ac8442905f060425e84bb182e379c60f444388863022008c29b02d100360ca805b001636546cb8d990021002e005800d1e7d20a66fe8c06904b08ac1218c0b03b207d43228976904706240c5881d98060a0c60947cf8192039c0718c070f9e2f9a40cc013002a047432281f490271aac35684cb1ac60474008c01103e920061948c1c8ffb018407080c68fe7062c11886d48fe305b460247ef80fe08dc6ca4297829e0a5c0a6c14d1821053e0a5814f18260c7c60b836b0f8e094c60f429782be09ec609814f980e04a40938063029e02ac05880e901c6303c0af82b9052e26ec4d783f519da26ca0a7c129024e018c09880a106c2053c5f3815f04fa0a0460587ef182e405c25b8317182a36ec30b8d7521bd1fbe05080a706c20d8c1b58c19183e0224063824d181a07640f98d6900e51fb6608827d18151fae1668ebc80d70194035806d181200c40ed8039005e0b3460a47e598221f8e13e8c028fc306ac09747df981a3024607821913151f1e1b487c718351f7670f83251829054e0a98c108fb7147c69a47d784fa30423eac4b92232361c74384f28fa7049c14647d184f230423e5c05d0c66358435a801506711ee603f8f568f6b01fc0408c0d18320dbc761454f83ee35f46ba80011c5107c60f880d5180e110e6f48c1083e30ca460e8585047a0dac25f868d0dd6154428785550cf2038c03082571252097c0c282a91826110c2a78c1b1b220dcc1638ec303e23062346c4bf06d6364c6cc8303002a2e920f8cc0f181a08d40f88be701a63e7227bc3591ba507c61b78c0f181a08d40ec84bf03ea366433c866b0d1a0dac2a081f1011201840718329183a16142aa84f71826095438f85f9018e301c0d08c1a89ef1abc25f836b09ee306c1e8830689ef16141b78235035a1ed427b87b9180d13de34686af06d613da3e3c3631832022485847b5845a076425e81f50cd61a3435781ad00fe16141b587c701aa) (q (ReplayFast.packedGroup 6 0x147428f85b108421f3a008c023003e012c06387590ca20df426d80f9180a06443eb8c0b01f603ac01580290da20f8c3378c190ec608446908c0d08120042337c02b06fa0f8c3cb8c1709b603e4602807d014e06443eb8c0b00ba03ec011801f0096031c36886330d6a1d643448029058e19bc1088581181a17dc158466f80ba012c287833908121f3c2d8851d0cdd1f3e30083e108dd0f8e1be84db01f2301403e80a703221f5c605805d005603ec011801f0096031c36886330d6a1d6432880eb0052306c3e78c19081a25ec14d8c0d0422147428785b106720b1c60b83e310851f3e6028763083a0d1a3b1c05d0a1e147c337c66f18191b463688c1b06d20d9460b8c190cb7210c32d87628da3012c3cb8c170da20d8c60c46d18da20e5c1cf86dd1682156c2d883e108d91e5e1ef88428eb30df430e80f9180a064403e80a70fae302c02e84db0152008c00f804b06c21f3c06346d18af615fc28d86010b61136e00f8023009603246ce437d81f230143eb8c0b003e008c0258c1f06fa0324063837106e60dbc60b8c1b183210341e884da8c57143c1088c0c89b73b8c509844886fb307c07c8c0503221f5c605805d00fa029c3158671015236543678d9306fa0f3c26d8ee1182d136e1e780f9180a007c011804b07be306c2248409081a30642cd83ec86fb03e4602807d014e06443eb8c0b00ba19c431886d106fa306c26d84bf0976305c2abc31d1839136e2fc80a70aae143c26d437d8ce200ac1be8c170fae302c25f80f9180a01f405381911af919c607c836d06d60d9c60d8c17183234c45d3462b8bae18aa26dc0f9180a06443eb8c0b00ba029c01484da8c5712dc60f80f9180a06443eb8c0b00ba03ec05380290b62123c26dc211181a076414d84db0416144460c87b90056007c011804b06c2166c1a244db80fa029c07586711b021944315816906d60d9c2048c1716423062269c4d309b616c22b6c0e701c6301c5f3813900e5029e3fc8c1f105e305c3cb8759014e03ac0258863096e13442b5856d09ae3ebc07d83b9180611bc60d8a531c11218e3ac822b10c300a410047f9847e1fe4609482f8eb21f543cb8759005608fc11b8c1f181a136428e8faf10851fe63e887588fbb048c69590ac8f2f1d6411580290422303411b87d489af134426b4759981608ec6098235181a00a469b474f8c0a16ac291465b86f6146c76f465784f630422c8c199094709ec609444386d60d9c60b8c1901121be2157c5f7180e06240558c0f009604e460882791826110c15742e381d605b475f41f7896e07da135c2471b39097e068814500d908863358d750d5e185c181800700e107de25f8ef3181507867a7830081a7358c33040bb86323052025c0bb17ce00c460380d30c92012c601872703ab04ec3a7404b83ee303c05d8be71822097c0f08c1d0096302c0d48e2d1826302411d81d5044207d212fc66b01a71abc0f08c1d01762f9c0258c0b063e0c9460b8c15097a3e441e883d501a6306a0fbc1e1183a02ec5f38031180e012c6058185045e035418f8325182e305425e82c3125207dc1b4866b18361abc0d582610609088625e872683c302ec1948be681a706ac60140bb817630740698c13033e06a40d281ad05c6301c6018ebf18360344191831d182a305c01c8f931ed5034e05d8c1d0182164445380d31806067460380d10356306c0c282b903c211d40e141e1914e034c601819d180e03440d18c0500fa06ac60d804b181608ec02e81850cb6196432f8d810daa424c32b8369096e307c1108c16833703046da40d3914e012c60580bb183a061406087f901a6164205dc04b181607840688c07033a066c0cf8c03180a304c45380bb0946132c002861d00e1078612f804b181606141358c17097a24a411d8c1305c605940f042e3833e06a46038139180509ae1718c190102012c605826b1836097c45380730c2e186c31f8d5d182606a40d28c03180a0f4c75f90a885c7012c605825f030a0c5c4538c1500e600e430c861f0d3a1b7c27a8c1f0eb208d41178c0d181e147c1718e5c8eb3229c0258c0b00ba06146bc807d180a068c3de44f5847a1a2a171c313096e0c5c60a8fc706920e347da875903ba446427a8fe305c51d6606082108de3123c28f84de84bf195c60f80a104d6306c1b48c1704be185c453807284d7012c6058185035606b40d08c0304d6304a32bc0a1014e012c605818506da306c0d587bc83ef029c0258c0b097a07da12fcd75014e012c605825f096e07da266cf511831097e31f866d0142012c605818504be304c1108c1b03560684601826b9f2e301a12fc19f035206940d68c0718063afc60d86f106ca0f3c5d38c1884430284053804b18160614061843906ca30641678ba70f7a068c6028edf1ece143c60681d90eb1081e06a80d3180e00c45f341e1830a06a40d281ad18063afc7b48c1a830708cc12f40bb833a066c6018d771809012e3eb80bb063e305c0f08031180e012c60f8c0301c2303c06a826b0fa902ee601818517ce229c0c180d101763b640b2c4cb0c3a01ca025cc03018205940258fed182e07845f38139180e066c0d0819f180a3afc60d8c13040e38220f0cc03035f00c409d8c0682cb02bc00d81af02ca35ca0d7c1e117ce300c0d8813902ae06ba0f0c1db03c230340578c070336067c6028c130536) (ReplayFast.packedGroup 6 0x44601819707ae029c07581f30016365a072c001182e004460180eb048230340728e0882d3054c60780111806065c0008c1707ae029c075824709b6365c0b0c02900fe02042668c0c82a7004460181970002305c1eb80a701d6081c0a98be70062301c0b48c1f02c204ee09d86a882c300a40b04169840e004460181970002305c1eb80a702cb12fc08f4153840e004460181970002305c1eb80a70052047c25f8c1f02a6058603f8081181a30641268f5082a7004460180a7032e000460b83d701d63b1c354411f9ce2227c18440a98152047c60f801f0046012c12384db02a603a40634153823e307c0088c03031e01f40008c1700b6029c1b0837b070218cc60c8c1b0d5e0b1c1eb83008153303c0a980a91816000460b80111806007c011804b02d2304c0b283610f8e05840634165981e081c0b2416982a6081c0548c0b0022300c0008c1702d20f5438841698022300c00f802300960d8406380e302c3039c5f386ef180d054e103811f183e02a4605801102c2420c601818f0002305c05380eb0056012c0628253049a304c606829b02a605940b4836906c6102460d8c19068e15c485e846e823f0ac46078207023d0ac61588001182e02a460584bf0022300c1208c0d07aa209208fc001023e305a158c001182e0dac0548c0b097e0044601818f00fa016c05381f30c6218cc6b186af1c3a07d20f9c001182e004460180eb003e008c02580c9018e0dcc1b78c1b0e1a3062054c029015207cc1038f75181d07ce0b081650002305c0088c03003e008c025836106d60da460f8c1b04a2422c6f280c701c603fc5f383b9076a0abc67740a98fa202a460e81f3040e303c1218db483e702a460e84c90002305c60f811f86d6047a0b2c001182e047e0088c0300fa063c07580a707aa365a054cc1302c200040088c03003e008c02584e9023e094426d80a906c2031c073856d01c6301c30b8be70c7e36da054c01100020584274811f04a2136c26884b71806063c03e8c1700b6029c075804b0c6218cc05486690d5e132c704897718360f3c1c08303058e30640b285f708de0ee4104416585621f6c606411fa10613742d780fe823b185c039400582ca0472000c3710022047c265861d063e2f9c0028c0b0002303c763820700e50006014804b0002090c1be4005863e2f9c08f84cb0c3a191c6b180a7035e001460780a100010016053800500dd06be7338005800a07ca08fc011180600ac02583e3182606bc0528189031e301c602803101fa2f9c08f8315099e039c60f8443863a0ddc60e411f8022300c07583cf1d8e047a0d7c011180603ac0d743e38022300c0758195035f046c0d78ec717cd00060088c0301d600041238243048a090460f8c0b1826303418e8c1d097619846b1831f0c8e2f9c7638e5681cb191433040018022300c05380eb003e008c02580c70ffa03240728be7180e04e40c4811b1b0a132c000909e86fb110c60f84d9040107e66fe8c1a82a7193c6cc81d903e5004605380eb005603e407d8c0500fa00442628153183e091c129824d04a2303c6098c0d1816081c14d805d07c607e460b87971836196c60c897b06ca35c20fcc01102a6307c1288c0b03f209341be41f98022054c60f82511816017407c8c0504a6304c1268c0d053607641238c0f040e1314062807d014e03ac01586631b3236043268d95041605a41b1850f03f10f8e0088153183e0944605824d181a07641238c0f040e094c60980c501f2301407d80a7096e133c60b866f0ca607d20a9c01102a6303c1208243181a302c1f1866309e612dc33044f387c6198c0088153181e090c6058241181a07642798ba5182d13ce0088153181e090c60580f9180a09146098241181a0a6c2a080c500560c546988e73063a306c60e85f909762b221f1c0f9180a00440a98c0f048a304c1208c0d0536090c60581d9098a031405380eb00563604326820b02d2143c28881f988120d1c60c41538fda081c262801101f2301403e80a703f2306c1b683e317ce13cc60b84f50976054a27ac4f3182e00c4603805d040e18c433d87b9181a092c609871f0b0a054a279c207097e3dc40f88c0887c7131407c8c0500fa029c1f18c17097e35f21f1c4c501f2301403e80a70177372427a8039017630720fcc019005207e41b58671182e12dc18b831f063a30545f38c1d0b0a39a4419861f0dbe374427941f980ba081c262801101f2301403e80fb014e00ac318867b1ac607e460983e317ce00c4603871f0b0a20021f1c4c500ba03e4602807d014e365400880c500560f8c3468c1687c70f7c18a84b70c5107e610380c50162092c3e68c0d183a07640fc8ba517ce0f8c60b44c58022031405880f9180a03ec053802b003e008c04e80a50326061c0c88c1b180e304c7128031049e307c5f38c0b07c63e7460b43e380960ddc1ef8c1d098a0c521bfc0e7180d0df66ed8c0c8023004432b8c1280231f5c605805d01f2301403e80a701d600a40c8837d09b61d64328801106c20dfc1c0837b0c66305c60d8c190d6a10344bd82c7053618ac19c40118eb219441be84db01f230140c887d7181601f407d80a70052012c00884b7099e305c3378c0d04220f8c287851f183630641b4840d0f9519be0c880a701d600ac0ec829b0f7219840b483630cc6102460c8d81068e143c10543e38422))) (q (ReplayFast.packedGroup 6 0xc7c1948c1d0a820604030800109c2038402481db005e12442eb84dc81c31504194831f09c2305c1b58c1d064a305416183031b26038c02f8031180e018402584b103a603848578c0f0716081c2c2878f104608cc6ca41d386523074192911901c6060402587df0393375c12181af871609920a7c14f025d05a60cb81991039058602580e91bad01ae0b08823181e081c000804b0fa205a4608827d04fe300c03582e31ddd05a66098c0d010a301414d876c82c304e43f24157806e0324037414d845e186c6cc81ae8247300c0ca87bc81a7122425940118022307425b814d01c62f9c0698c0f06ea163c608812302ae302c1178c07040e1b82008c14d01c62f9c0698c0f183a0dd42c781230162301c103854117b22f6c2bf85f7028a01cc30e861f0cbe19ec18e8323182e30540b08c131c0e306c008818d08ea111a0abc0b1099215fc13e82af180505361ba8c1d0096053460e80d3181e0ca45f3822f00ba048c603820706ea15040258bd917b60514039861d0c3e197c33d8323182a00e40b481611826055c06381c9010a061c602415780c6055c39641c986ea012c06387b5003e35e20b0c145031636bc38f82b90a7205820b4c2070a822f645ed8253049a304c606818b1b5e1c7c15c821d02c3070c23b8f04829b302c12884c91e61048e07382070b1e0dd40a68169181a185c336816118160944091416980622f9c0378039064630520b0cd751bb505360188be701ce163c1ba804b010e09348718ded00ce300c60b8ec707aa01cc6ef90ad1832300428f84b709ee2b9a091c04b00ca13248578ee90af63034604850f03ad034e1238db5183901a60688c07029a06041038c0f009601a409d806301a2301c1908ced039102760c08207181e012c034813b0df2305c60183d51d8e300c0c08207181e012c034813b0df2305c050809d013e034c60d8de500ca302c25e881910260c0a069cec7180606041038c0f009601a409d86f9182e028409180d30d0e019425e8c0a82471aac35784cb0c42048c7b5413b97ce081c60780a10002012c12382430482307c6058c0d0976198433586af0276305c7708221079e04c40978ec682772f9c1038c0f0486302c1238c1f0976090460686610cce1b3c1228c1301a2301c09d814d01cb0004025812f079e0f7c60d85f90892199420480e48277300c7638207181e090c6058247183e12ec1208c0d0cc235d430b86670996027408d8123800601c2069c04b019206041038c0f04d6307c37c80c7182e0dbc6c382c7183102a616383670d4a0c0c25f8c0b096e017c34c866d0102000402580a9181a1c4c288840901a6303c121820103a6082c14d80e59aa23012069c2070daa06540c88c0302e63012054c2c706ce1a940fb8302814f063476e401186d20042006c0e904d5002e6038be7001a002c79b8c0e801b007c025800d048e379200fc0890302306460e836300230c7460b400b80ca002a006cc0717ce303c0068139014202941b0804b018e1bbc605801f18260ae4157801108e234240e180030cba186c12f4011980e0ae45f3800d014a0d84025846d08d600441e785d9076230143ab8d4b0c8e19a41568c0d04221474837401186c2012c008846c803f301c5f386ef0fa2302a008c57918320d8c60b84d907ba0802006c25100171bbc60540018056000460b80a9180a03f4005836106d60da41b18c1f1836306420c83470686146c2d88601071a15e2005c00b0246301a005c0d3183e002c60d81f31816029c00f802300623b445f38c0f001a1ab43578d630c4206ba006c001182e034c60f800b183600c45f380111806029c02d8169001a03940b08e0d215a1edc60c4123801a034c60f81610016306c07281690022300c05380eb031204ea069c001182e07cc60584bf0016306c00680e502d2004460180a7003e008c08f81891cd6301a006c16903e6302c0008c170022300c053826101a60a1460f84bf001a304c1258c0d0cc219ac3578ee30eba30642348c1481a705a40f98c0b0002305c0088c0301d602741038c0f048e09040918c1f181a191c25f80d2850b05a40088c03014e03ac129824d182630340ca8de084c305a40058c1b015230140088c03014e03ac20c8c19010209841428c1f04a6304c0ca8d96850b09840548c050016306c20c8c19081205a40f98c0b0002305c0088c03014e12fc0068ee7182614441258c0c84c305a40058c1b0022300c075809d040e303c12382410246307c60686410d6602a46028001182e102420c8713183107ce0088c030002305c1ea81f30486303c10380111806093c60981950492303403f80a701d6365a0f9c1690002305c0088c0301d6218425b83070d56132c15187d482d3000460b801104c1054e1bc8d1681cb007c011804b0192378a005c00b1816039412780111806065c0008c1707ae02a460280fd014e03ac0a98d9700fe02046068c191a6a148414285b082a700a40a940e58016302c01480e5040e303c121815383e612dc10040e5982603940008c1701d600446018e090c86002c605819707ae016c0538d970fde30341248161183e0a3474d85d30bf2203a072c001182e03ac0088c031c12192435786430016302c0cb83d700b6029c0728d970fde182a072c0a9180a03f41038c0f0486434425b81f28017054c6078001182e05a460f84bf01ca) (q (ReplayFast.packedGroup 6 0x405c117818b096e153a001c01f0006305c0338069013a302c117803117ce081c02c804b06e202a40088181018e0934606807f0176365430d8006817702a40018c1700ce0dc402580110302031c1298c13049a303404e8c0b033206440c58c1b180a301c6ed8d690f7d02a60548c190102307c0018c1706e2007c034809d181608bc0188be7040e012c18e814d0176307433c86eb0b0a12ec1bb81830aaa0aa460940a9983e007c0018c1700d20274605822f00622f9c10380a9182603845d3831d183a048c34583df0332306a070c09d0096000c60b80671b1201a412b8c1f01520954609801f181608bc0188be7040e12dc18e87c10176175c3e486f1164102a60018c1706e2007c0188be70096110a00fc003182e019c034809d181608bc0188be7040e012c1b080a902463b1c6098ec3181a007c60f8317182a00e4036831d0c2e30746ba84bb0cc1007e0708c1b00d20274605822f040e00c45f380a90246304c0018c1700ce007c71240e180d20274605822f040e00c45f380a90246304c0018c1700ce012c1b68365183e30641298d888153000c60b806700622f9c034809d181600040258297025e0f7c60d836d06ca307c60c8d89049a30346ed8d750c2e001e734888c8007000402580a9014a000c00383cf052e04ba054c09d1816002c034822f00622f9c103860e801712fc00540078006018c0548363000e3062054c069013a302c11782070043047c0b2800b897a004460f400780963624034809d181608bc0188be7040e3e7460f8011049a12f460686610cd635d43578617060a001c733400385fe01a404e8c0b045e00c45f382070096300c01084b70152307c008837509d2060430783691836002c23d83d50006304c3018e2508da3d1c7ae4003a1be199c6ba84cb0c2e0a8c0018e66815300c45f38069013a302c11782071f390086034809d181608bc1038021183e12fc1b587871af900866018069013a302c117803117ce081c0258011097a1e1c7ca8d7b19fa306460d800b004230343308d750c2e3b1c0394021a1c6300428f8021071e1b7204ec09d00d20924606807f049e304c1288c1f0456081c0188be701c2161460e831d0646305c60a836b058600e40378dc90c2e06640c8818b0d4a02a460d8c05180e0c0460c847b079e054a070c22b04a2307c1248c0d049e304c07080c5040e00c45f380e50276185c0398c1104fa3b1a09dc07f040e00c45f38059009619b434c86b10daa1fcc2a981990322301c2fb82ab1836301423d846b041615e420480150e363062072c251183e093c609803117ce0dac1b68c1718360c5c60a8e690c3e19ec38f882881c300c45f3820700fe01642878511183213dc60a803900de185c30f86a50cf6038438f8c11180e09f460181950daa0db40fc40e18b0a151c2a18c1d063a37fc60b409d80ca012c6c48c1901c2027460b40e180ca012c1b880c70302155a04ec06500960cb404e8c1b06e642bc0638c0d0302004460f851103020044293878a813b0d8c040806500d2081c0188be7013a004460f823302d218446e484b7006e3ba4604409d80d200c45f3804b0302031c1ba8c1f097208cc6bd8c110b22065c6014069981e01a47698c1c80d300c45f3818100d212dc0708c0b02c23bb404e8c09006e0dc460b84b9183e01bc1bd83810c2e306460d86a5215a30441eb87e281c301a40c0804b097612f460f8c17048e3772034c0690f0a01a4033806509d23cdc2704069829e307c0c084e900622f9c02581af01c2302c27080691b06031c606813b048a198460986671aea1b3c30b80e481c306bc0a78c1f0302012c6eb83610622305c1b78373106a306460d803117ce0b1c6c386af0c4202040c0804b0bae05a4070861100e203440988e49180d06be0c0804b0392302c0b082431dda302404e81d3035d02760188be70fae02720eccd4b0401074e0188be7006e0d84737806f1832185c1bc86a518361a1c3f241c9829e307c0c0803117ce012c11e80691b06031c606813b048a198460986671aea1b3c30b81c9182e0dac30741c980622f9c072c073026203947634069847a06040188be7009603141b080690c1e06be37c8c1680d300c45f380690139053e0c0804b001903860188be7000200e401b8c151812037e0ed87ea8063012c0308329183a06040708c1f035e038c0188c0f048e07242b180c68063038c0d784b7063e305c0708c1f065230740c08031180e0184000804b040e0dd419280c7182a08ac128824d04a60b0c6058c0d182601fc0ec86610316358433580df0d5e300c18283cf029d06be0718329183a06bc0708c1f0302018402581d303e2003460741f19816038460f8329183a0604030804b1b3a0ca460e831f182e12f40708c1f0062301c1268253181a304c33086770e3d074e18f8c17065230740d78c0b097a038460f81810062301c030804b0b0607246078375018e094c60982b9136d07260709041183d06be0708c1f065230740c08061009609440718d9c81c30ca460e80e109721c9a070c31f064a03840d78c35181106be18f8c1706d60c9460a82c306061ab46b180e11816038c030804b03e2303c0d78661181906be6c18241035d03860708787063e305c1b58329183a0c9460a82c306061abc071805f030200c4603804b1de6303411c88230c66081c0e48c0e81c3) (ReplayFast.packedGroup 6 0x241a226c3b107d10d061a0844d083d195e6958410845b01fc1168d948ca7146c6ec90ac8ca3194458d853f1509194629e853b14a119368148a850a662f1a158c3a702c60ac2322c5d3089e1822321d0ef0b5e3a42140c5b50a6a0a02320c5b50d2518de29a871482fb1a540be4297854e0a5a319c02f092e3ca2318c4ff1e9118ae15382bc8c532d7c2988af88c2310f414b460f86f60d0a2c5c6cb0d921a14392858a857b0af43488da481ff16bc09580fe8c170c7415045f78bee197214bc16308560a5a300c3ed05aa0faa2fcc0df049e0f7203ec07d081a0d9481145f78c8610422e2c3671b2d168e86a81c708f916462188fd08b1734fc83a458987623adc22589508ae706ec82b456d98be2fdc636455d95ee14b457c45578762116c7c485d112a108ee11d88e10a5e23aa11dc5350a5a237a11bc23b046e32d22aad04d0399154e2ad8df48a9f2b4c5d64113821a044c0174443830e110a2a3c539201500460738010853f061c14f433d867a4442290c1a11c7511b62368d4e8a370d8c70a451381d2135227ac48f21d513ce0658e3c89b704dc83144cf87a242ca235c5db08d511862e88460899b0ea478744c5804e3b32209c5ed082512fe1c08d4881af109c06b44a38bd23f0223bc5390b1511b679c902688d716ec2e2444985e63aca1d2c4270749047620c811c888f014c6a14443819a445a208c18f21990f8e10d90ce842f093428f821687bb16b4147437f8b6a21221bec5370b0d0dde0fe81e686c310ac0b186c286a30c4c2ea83a907c90d362d98fa680230dd4008434787563fbc707433f8baa0faa19bc52f0a7a28f2190ce4f083d08a6046843719e608a2184c56b1cc90c1629f910e86070bc474e42e396720ffc46542b980fe35ba045c08b0eee308a0ecc28d051e093c0ec429b996a0a6c65c42b78b5a3aaa158c3330d8e144a157c2a502a50ab62f78a30855706ac23642a9854e1722151c1411c090a7e09f907c853b0eac19f8f1107950a660698f21009e36ca14bcd470e4219fc3628411053d000e1b380028117022c3bb8c6f044631d2142c01b00520462140c5ef0dd109fe1b4847507a20c04885840281431a9c30c8301014201b2135c49d00e20a64170426186de0d0a12bc0ef0c6d092606180af0b2a0e82121c0ab016a0732035c20500d5090627484af09d508f638a85a5093d08be75d902e844303d45cc40d981b2025e0268096843b0ee41db8d02843314fc29d8a6e84172b4c5df4207805200640f741f98ab6181a0fbd0e5185a0fb474141f58abe15720f9c2db1ee507c62d28cf683a70a4c088827682a70a4c746414f93de16fc0a9814f1b8627820e4c16903fe070e1498e8d21fe0ada0d7c0530092056a0cac4370a6e1c520b4c2931a49053e0a7815282c30c4c7624157a09a38fa0a9c5bb13f5053e0ab816102a615840a78169172a14b42a0859f032a162437a86e50a2a2acc1028a6c832b29b412c8ae082d315d42b9816908a638e418983e721aa1dec71f41698b7e27820a9c1570b7a2e4c0a98ba282cb38e415a84530539054e2de85bf16d22adc71c82a5128a2cf42d185b302a505860ab85bf0b7a168c2d98161029e15845c98b691746251471c8b3d054a2adc0a9c1531df229c20b0c5bf0b7a05844f785b909d213c40b481650307116415a860882d33c5440a41658aea0604676416183022e4c5b484531c72094c1a641578ad616f44f94153886a256a0a7c17f172d04ee5a7813b07fe1004596414d91aa2d22003c007188e30e410c8c4482772d3c5ba8b4f07fa2cda091c43b1719047e5cb8b6b1755038607088db11720fbc464411d834e406a072c0e5189a050c5f740e5827a04dc5f440e181c239e445740e187f622b206fc5ad051902ee0608200816710a4298833306a23c1a054c73d1ced028e03280de813b3d043aa40738a7e3f62037c53f011a10dc7ed406b8a5a401a034c2f3079216bc74e404b8b563a22018c541214900860d6846c803f06d412c8ca1194e144464e40158b560a2a008c2531da9002e07a8d50800f001c664821f1965001e111821b1961000e16283368003001c601803117ce005460381390016000c06480010022303c1188c1300e63a0430b8dcf1809005607380028017002c00a8c0b014a001c6018003019200c43dd8be6802b000c0188be701ce03a46038cf900d5002e00a8c0b0fa2002a00ac00700622f9c76380071806000c00f801503120dfa00ac0150005007e0038c03000603240188be7014635b200ac0c900622f9c02c86d50239002e609800b00fa3014000804b02d9002e0038c03032a000c064803117ce01646ca8643000e300c001803117ce000402580e7180e36dc3f84007800603a40188be7181e1f5c605814d0cba001c0058c1707be306c607803117ce000c06480e7180e05140c684750386304415c84a28017303c3eb8c0b045e001c1e7801f0c2e1a946ba800b03ea0054182401f80622f9c60787d71816001c1e78003019202b405580010bb2007c60d83db02ae01bc60480391a461fac60a401f845e000c1b4801f031a0dfa00fc00301920082003c7ed000e305c0058011181e08bc0188be7000e305c000804b025e0a5c00180c90c1d00460748002800f0004025812f052e04c400180c9016600c45f380e701d2301c0af8c0f04fa09ec1408c0b1826))))) (q (q (q (ReplayFast.packedGroup 6 0x133463582e5025600bc3c087208f9721bc1ff89d48d6b04ac35a47c9889621023e3c129030213a467d83130b5e146483c845503fe1cf2114c53f04511ef6087802e852f282414b87bd13c90a5e14b829d0f0e06041f4c3e90e79114623e84510e791f061fc83f111610a5e4f282970f7b0fe44374297942226d448287bd13e2110414b89a08f7b06043dc83f113a91ee61d58ea51d5a3fec17281128e4307f483c46d3877208ba14ec9fd053a283448285b30f7226842f783f513ca26d42c88401054a054c437468f824a056a308c0f3051d0c16828905e853b1c843dd89fd053a0c1430884ef0b662f0c5748a7f0da62b02308c48f0a561ef2182c5b315862bb45e68973150617bc2b982a70d1e18441828b9d1d5e2c623dfc31321c11b4e29c82590da51eee4fe83fb13a91c864fe87c1053a176c2d984e90f7e1eec58a87c709de2b0429b8ae912de1c8453f47c78b662b0c5768973150617bc0dd853f1b960fd41528b7d0802054c470429d962210c421282ef053a25623e0c9fd09d21efc3e085db09de2d4a3e0c3fb16a91efe27a8cf921f51eee71087bb09de0fd45bc47bd87ea27923ddc3f516f91ee62968a0a8f6f03d408c47b58266359a226c44b08991e5e775821488f316d436d4459886219a21f4c45908f107e60fc83e90c091e4e86c86068ceb045433a4011802218123c7c3ab1d4a43142278e948f1b173c3c085b0874f04542fe4361874e0d823c5c0b11a191e1e159908e8dbb16fc334406180c21b723c2c061163d199603086648cfb018433e46b580c21ad234ac0610d290ee603083b880230184008413b80c204ea319c0610c65111e030844682270184089421d80c208723c0c0611ef11df60309032845f018411740a980c202a20fac06103e91dee0308d888ef301843f5477780c242e2006c06100191d6e030875a8eeb0184742476f80c2422a3b6c06120c91da603090128ec7018482e438580c20e122cdc0610b351d760308a8e85f7018417d475980c23c723abc0611e451d560308d82898b0184262474f80c23b0a3a5c0611dad1d1e0308e248e870184713473f80c2340a063c061018d1cf60308cec805f0184017473b80c2339215fc1b5057d1cb624a900e883f113c8629043083d1c9e2e984e28e4309644244711a0e2165a386c21121ae092c30343e987d2092c0f285df21910fa671783e921411bc6030855b21463bfc3a785231c4e16ac0fc46ef80c2174c5448e270c091b860148fdc8bbf16b416a86c31c6516362b8820e8a1716f433445018b6213960308df289c701842278c510022106e227860487d3125481e4031840600c2174c56b1e5509a6227847c839f116c1f440cf8bda33fa05fc2e9078902f60fe9036816703cc09740ada09e04ba033c2c305b901962a1854680c714f46d04061839e018427480ad0f0a1b84152872080c302cc033806300ca09a40e780bd0b9e138c7a386ef1e2a20b4270854100c202fc20d88030ffe1c44195858705b21bd436b80ce88371bc403380610b7e0fe43a1873b065613c467a40bf8de21d1c1fc88068167019c031806504d2073c05e85cf09c63d1c2d786ef0bbe1bc4030874b1016211419582d909ee019c03183f70efa0e343f380bf0836207c059833307a20f4c63d40bf8872113c059881e817b02f4033806509c202fc2eb8c8084d302b43c241cf815a1bc438681cf1e72177c39f87551075073e05681cf07321df405686f104d21cb43be840107fa0fdc27242698de21cfc200883a839f140441e8399039d02b605685e10e4e1e4a056c7270f2613a439e850b0f021da43c68535017a02b413486f10e5a1dbc03180611eaa2fb42c6473d8e4e1cf428487928e7b1c9c3c9806700c20cac17986f118ba1cb43ba83f30ef1073e3be8d3b039e10fc3bc47278de21cb43938f530b7a1e3427785dd0e121a5c3b4876f00c6018412c8bed1ec91c9e393873d00ce018419585070f011cf639386f10e5a1e0417983ff0ee91c9e393873d0f1a1d561cc84010ef91cf6378872c8e4f0d5438086d7090213b47cc82d90b06126c2ed84b700ce0184286832a8de30a4c37847258bda4242390c76f0f1a117c3b4471385b23ab2388c4e909e23c543ff470d8a061e12378cf3d0ba63cd2260c48109811bbe0338065091e15ac7d546eb9e8616bc74546e180ca018c87e46df822a3a9236ed0490786111a368c48d03b612ba231c2b508c51b2e8158a6307e2295a364c957129a11044b6467d810a3ea20f0c4ad03dd003e33e800f03c11b1e07a8c768d8710541bc82d48d6b3d1c09d46918b6a16dc5ab413b95be43b2070c13b01c11a3619280490d220ca435a868d03b601240308201024a07bc05b8e8509591ad619486910d6a076c82c8325009207bc149907f09591ad619280490d191ace1df827e8d5b4164354cb6d15110b861df804305c11a562d883b987720edc017469387f6276a348c0491ae602c477483250d1b3c4c6f5446f8c0e11ba345c92b126e0fc4496468987e20fec4f14685831e1a12343ca1f132609644dd468587aa1f72242c3c31a35103e21484850a86103a008c609002211f233cc5ed0852440a33bc42f1fe119c62f485ef1599001609e80048cdf33e46af828a8cd70fc481f46698b66369a333c37b213519960438e608cc70f4c208466196de2ed232dc90b09da) (q (ReplayFast.packedGroup 6 0x53427783888f17094414841659c720acc0b24569856615a4544468f9caa3f1c3e4456591d614cc4454389a14e2d3420088b6809700842748e230aca012c1c487c707fe1f921c4c04b00421ef483b85650fbd012e3478021009615942748f4903d607b434487d70f160e22347c02109d2121c25781ed03d60a4c2eb84ad0d120c6c085868e8713175c27483131a3a3b141c48f7a8fcb275c27789da8fbf1f7427789d707e2279a3eec9db07e227a23ebc7d7139e0fe443347d787e20ffc43447d5937e10dc47e4693886623ea0aac2730f09012e010815505e615f40f6818103d61cec85f804b01c635ca0aac56502aa182a025c56502aa00840c084e90c160bcc025832b06e212d43e890168c171a4c277860a8d271a4c50147d19d32043c17d4265818202bc13247c790e213bc43a47c182560bea32dc4e90cb612b2305c4dd13fd15f627484b48aab0a4c842873e82ab00842b285db1f6a121c2eb818109d23d2425690950c160c6c17b82e71a3a3b141ba81fd03fe15f41d086890f1602bc070873f024a0a4c0858dbd0aaa05522b2c3990ac91e2e2448fae8acb00840c084e90aca0bcc84c82ed0b5e123422a4689830213a43c545658042159435b818109d20a4c3de81ed03d6196c2568759024a042c34447bd852613a425781d30cb51e2e3ac877509591ade35b89d30802219a35bc3fb20591a260ac86b70f16056482282888cb706042748689024a1dd22b2c5db00423f3c2b290950cb603822b2c4e90042121c2b28f1305ce3f3c2eb818105261cfc085812502b241146de45658bae15940ff84de86370c6c3468ec48f772d441fa8b388f733f1449f479d83da074a35bc2010d1a1e2c0aa46898b56198217dc73f09161d8a175c18109d212d417582fa8cc30a3c330828c870f0e5c1c380c68cc31b4482c465b890e06043b145fb9a7241220c1c5d3030516a63e0904b165d117622e8b3107f222ca22ec3ff07e2230a19fc68d06550c4629d909c852f3a947bf90e71cb239440ae4021852e0e6401085a903020a5c188808b06220a940108297071e0cfc2f4845d13fa0fd44f28ecb0ac511762ed85b309da409432d845d0b2226da188c021062216a62d484ed204a100443845a990de10044fe45638f7613b481284dd87f6275a188c15300420c42262c02d003a07ba22ec4ed0a76271a1e5c43715e90cfe19f8a1086230c441e4c9e507ea27f2188d02507ea0c421cec66117210e2e7bf837902590cfe2768a16862313b44f341578f3a21ba096c3ab1e2102f6214893c814710041fa88688043175c14b818109d200840968115052617f4103846d0ac60f1c1e68779014602f4188828b07ba15940ab412d8042175c14b8181025a0e7408b810f0f0208441e4838b06260ea419f839917810f260c08117021e1e042748561098a02f43be439d825a008414b8181073a353c045c2b501150e762eb83c904220e721e4c1810b5e0f2c18b82f51d4a1e04844838a873b3a4c1c5c39908c904b601085d7052e0604274812d073a0e2c08b8d7308ba0d4419583c90ea237dc268c271051d11760c08117021e1e0427482e5062e1c843be438b80420f342eb818109d20c5c17a838b0b6241e40fe873a8717124c3de4211875616c2096c021052e04b479683510fae15041cc838b0816084222ac77d079504b60c085d7004204b40fe84e90fa20f260c085d7025a07f418683170efa0f32096c18109d2137c27085af092612443be812c87170a5c6a789ed07ea281a155c1630d6d0846108903519c226ba108c99d07ea267a096c3170791022e15981f680430a5c010808b025907de1c587de825b0e6406bc689139e0fd44e9408b8bae13a418981290f8e1ee2010c29707161f542ed80e1062600840fe81ff0fba10e43ea85d7052e16cc0c084e9071e0e7429080c708c604b422e81ad051a07dc579821117520aac26e85410b262c5c7c7827104de1c3c674887f0bf6022c42e80d7026e00046308c5685570a5c26885a880431f743ea829703021154155839d004206b415980c68557175c6a782ab05211156274829703020c4c27085610aca11543ef47dd8fba1f542ed80e08fc7081c1dd47dd852e0e2c3ee829703fe1f8a06bc8bb11ca23bc468888f01ae22aa3f1c31303020f9c09687df873a031a3eec31309d23edc83c47db803a13123ebc5bb17091f561cc82968fa313743dec5af09220f1c3bec1170f7916a62748fe08ac7124c2b14421834e10822b1c5af0922044c1e343d98b5e0f6426e44bf89b20f9a22ac45508ba12fa171c2e307e20fe445d43118ac60c44270429d853a2ddc20088ca853b0fd42d442978bb613ac14e82970fa21f1c2ec84f1030221d418983ff13b60ea42668c6b02561df23e8c29709e2280c3e8840110e91f4614e83130bb213a409487b999f614647a383b109ba3e2c0a9429d8bb613ac14b84f113d20a741fc887486c337ac182429d852e13c44f4829d0b66060448483f113b61ee408a87cf13ee425c4d28361088228823e7c78707d11f3607a817082ff05fc81d429d852e13c414e87cd052e13c42d98a0313d20fbc4ed8115134a3a942f78361087627da1b0ceb51d4a27244fb853b06c11f3614b84f112111f2e2f78fea853b0a745b983f911b10a7620083f5118d0a5e2ed84eb053a0a5c3e385d9030213a418987cb1c82) (ReplayFast.packedGroup 6 0x236a035c06b15b10aee38187150bda17bc4738a9d057628a2190c6450306113c40b82b31cea0c824a0c26909c609dc2d68e53218924fe29a88bb0a7a0fec52e4553976214e453a41f98ab617442a981f89277156c0fc4937836a245a49ac9350a7214f45764935947e14d451d49318a7614f452449258a7e28ea0dbc1b7124a06f44b5492f963a14fc543492d84322c2a495c53b0a7a28d2494c5e90b21249644e81b7124d1bce37985468f8f1f1c2ee48db884e258a460c66b1715153e2a78a950a6a2a1225ec8db10b504fe09f84bd17d522ee29e853514f1222e45d88c11115248e23f8912923b109c21a894a92372b141028a84915b14d429e891c8a3b139428e8087116d15fe7228d29202d15de5b088ad155914762bb84e50a3a02dc2bf4919923214ec29e8a429233296429f8af4888311045a1842b128d241e2d589068f4714f43d141b7836e06d4572482f8e7620ba46dc8db0376227248ac4311611244e2da8fbe920f373429148f18bda17bc55e48c18a7214d44428a5907fa29d245dc8bb1181222e4458a5d07fa29e2475c5ed0bde2ad2473c5ed0bde2aea46cc3fb16b123566d68ba08cab19543fd882b07de203239bc40107f61cda2bfc495116e34a42bf48d391ce2d6c1fe8bb682732ffc655813918f123462f78ac69197232c29c85370a6a292a465c8cb150614fc58c48cb8a7614f452748c796ca23c41fe8bba8a9f14e429e8bca84172b4c105854f08762e3a460c5390a7a238245dc5390a7a2ec41fe8b5485db0bb439f456d9166286a09fc56d027e04e4627410981da0422295c48f0a5512f65fb8bf2827b04f463944bb917612ec25e8cd6917732f425c8cc4845316dc114424d849a083a45bc5250a4e0224272488980aa1f9a10fccad1876087c65a415591d614e4444402b8056007408c412383d607b40aa411f8246047a459c9cb066627e2456c20514bd110621a842712c1047e5b98bbd0882047a091cb6b0246047a453ccd7198a12f466e444d8bb204a4226489f95fe10ac496489b885e3ae244cc94908562d12347c913086e290a20fceaf0d1d106e5bf83f911c90dee1bd8437085224521bdc9110856291a1a2c1830ba6113c20d832106f60d1420f802b02d92256480842711f9205e2e9841a870b060c3c383848ebf32243af842b102d224e215842912612246481842b13dd215e42b840107fe2b521cac395012921f643e8b16911b177438087030dae08f20e7c3b10ba2073a443c0210cd121fe1f88a6a90fb0e4c5404863822a3ad2430c1eb03da1e1240ac5eb102914c6299853110f92176283842290af22541fd8898909b014c7c04849836e28e237dc4870a55152e102854b0df517ee2fd8118908b10ac214893880d728dc56d8ad700d62a6a420c1650172202a40ac533221d1ee640a892e8ed31ee4469889b15c51756065876887b317541ec43e381960f8a0f8c59d03e11f2627f8b3a890b141c3e4416189fe0582165c2cb0909148607385208d2316cc348423d8b6a08f2135c5e91b9500de01b826a80e710dc039483d86d621323b4c03f1c6d17c62d7876884af00d46ea41f18be207c20a1c14304ad1fce06a87f2907711745c147b9924a215c0de896487171ee41fd83f5127504b609683f107fe224a096c89107f22aa2061c12d068a030c747838a906b0b34419c05505f920be17a83c489231244807482d97361094215896c905324ec2158b2a85771c2434b87070c2a096415d8546904b09646d54823904625742148934904710ac21b8b0c85eb0bd4172877d103f1cec1e3478f95961e3c16946618bde17ac3308bdd12460234552481d878a0f341d6877c90330eb439f4813875e0f1a3decead1d5e0eac86190f305ca0d1235cc7bd0c1710dc305444b8762112c35c466b8cd62cd41ff88c6817b2f4c05e843708562bc2345c68b102623ea40ac4251261204e21489008d1710dc21589c0817b2f4c05e868a901f241421b89c4901738e473f8dc2900f2c142988b8689c3057c079815c89bf138426f831720710e76589839c90070fec1fa8b328f771eec1fd90308fbf13b446043cb8fbe0f2a400c7591d391ffe443840114ed1ff67e384f706551fe65ae83ff11d10f2e1e589408fe32d741fd8bb88fdb06b40d483e68fcb1f944a4843312711f9621a843715f919de33b89c3086223ea3efc435086624ca19bc3371f962baa3ebca0707f6277a3eac91912351a4e3ea84350d2505862ea816089f72b3c21b8924885b10b427d89d28fa7241c21b89c68003023400047bd92b210a4499460b88562c2a000c103000110b621a842d120511563c084de809703cc3f040218042012c30587df05e6174c0c081eb03da1cec2d8848b08a902a62b485d3030602a2330c5ef0bd628b232dc2b50fa5182e025860b0fca00843de87d703d6174c0c084e90526196c2558779209e198232dc1ed0cb51ef63f280210c161ef43eb47e5809606043f281830f0e1cf23f5c56f0685196e149865a867f0cfc76247e7a09204623f2c60b01ad18a607d828c8abb157429b86288fa323e44cb816313611bbe0c084e90dde165a305c0210c1606043e887df89d21f2617984b48c17060402587c90fbe0594305478b8ba61e4c3c586068fbf012c0c084630ad207da3e4c04b0ba600840c084e9090e0c4c7d78ec503fa1d643b184b08f8f))) (q (ReplayFast.packedGroup 6 0xe8c08b892f0306168c21c812f015a12c4139873f015606043e281c70b6604e439a87451a021ce2056c4ff003f004408b892f0306168c22b810f025e1c9c2e99017003e143409682cb0655007e00f80ad21dd007e2e981830b460044087812f0e4e354c2d782cb075a1b0c102857b0f160a94159820d149a1e3c2d1857d08f61cf400f83530b661d2422f87a706f63bd2106c2731aaa0c12102c9710e7e034a096c5d304e20762008c011025a038209fc5d301820ad43c940278046009c1dd4011871a0042056c5d30b5e060c056893b1f5904b675a8011802204b41cc80e0825b08340088d4f056a3cb42b482e90ba60eac3268399002304fc0708011041a43ec09f812d0ae904fe05182e9025a16bc2e983cd027e09bc02b8360827f0f347c785d305d216bc0c180ad04c600441068377064a0bd442580ab0302071c003813f0e6104b6051801105d2083487d85af0ba61c9c0c1839905a602b41318e970c6207a444b88c114aa096427f812d1e260c6c102826f01c9081645c885b045222a2096c021116a04b41028cc8841b083405142b191024012106c3990e4e0ba410682b10cf21f8e26287e28cf30ac410680111f1e2442158c5d305d216bc0c180ad00220ebc2d186c30a521e2c47181830b460ba42d780110d8614a41e682d91f1e0834275850d04c61c9c00382b1130626444c58987131a16cc33c420d8ba60ba439381a500223a5c10685df8bbe385a4b6c56b2149238e6aa88e2927707ac13785af060a17e4100401d8a4a00743f548438dca20c2174c2e9078e0e34070475b8ba6352c5b6883085d30f1c17480e08c9b210c23380b90eb50ba61e385d30b62193424782e9073215d639382d3017a060c3488b17112e230452a8c59054a15d454448e384de417a326c64d05d2174c2d88727078e24ec69187a9898a07bc385849900921ea4471493b878e0ba40088f8f0732244628684eb04c6001c52a489980421ef2421c0af200520c613b827915111b9626b8b6c85d30ba4326c3c701c10ba62e985b11b620f1c174445d96da105682c860685d30e642e98727034a1224008838d041b1ef401082d3149a02f4285845c802300440f2c5d30af500462b8864d002100b617484150611004667c85710b5e174c488802d00520eec10680871d6a177c0f280a30ba6060c00880ad17e119361d588988ae3174c86490cb0ae22a22051c0a3106221da133c64d1436277448589bb140a17ac13345cf943617ac49d4599821604440174527974e149a2b6c075018d149e4218526811b27744c9890b139615b4507808d05b6312a2bbcd231c95145637286e90b6e16645b085770a29103e5a18b6516b62bec2078b6081b7013c06d44838b9e15ac1748607090643da4b5cb0f142a269c4e58a0f132615b450d85b518fd25964e189ef1402324c4c4470d9dd61c324b0c02113ba28141fe887692bb240c47ec3fb11f9256e1d484891f79255e29c85351315254e2438210906328141fb89ea8f7b098c4c98a1b134e242c34389f9040a058c646448386f20c22158c831143628544d389eb1216283c50f89cb0906150c15887bd13f125460e5840b190924de4ec8937137d25367e18b4a929314f429f8b00900307ac40048f191e2264429f89c8928f045c087877521312506003876a84d3314413489411ca60874862493b93ba272c34389930452242a440c93b08020fd4440493b91060fe453140a38146278c1fc886c926f266c64389d0912b2254215843513a124be1cd8d728c83286c5028a0f121610c432040d781ae28144f583ef13b920063ba8800924f156c24490a51246141c11349239a664034107437f940a283c4dd890b134e1a1c1bf48eb8bda17bc51445a58bba19a438085ed0b4a17bc47586d7155607cc550437d85e642fa156c907055a0df4568491b81a60c8c73d4907920e294429b8a9491af2dc41fc88d691e314e429b89828f0b0bcc3c248ed97021312471c50d1bf522ee02b83cc902f09dc2d881e912450e166288817070a15ac1a242d1891e15ac70d8fab05a20eea44eca9117aa23b44be8259178915d62a085750e7a060478245539176154a418c8310a5e3e9232dc5d30cb51fd647384b28db3251c4a983ef12d51106348854f11e21104463862f11a61b6438a462f8c5e238a0e2c39b0389104e58b8b1b178e2b144ba8b9f0fea058c19984128feb246c5e342ad9e0a151c15647c5908e1d943e287b10fd21fd441047eb916e1fac294484b86460f32000c0011139099e2db8590803f02ac05b8267003d0006520892715a2000456e47d9839616d43b48bde8c5f2d5c1fe8bb28af718bc6af8606803f02dc05c87650e9a1f643d88847109615ec00f4911841e34dc06080c50ae211bc306401d803a006c2b8856f041e0d0c294460987b609ec30441a582de06940d38608920f14fc29c8b2891cf0b347b64015a226005246dc1f50a4920ee3d0892e906f14f448847a992760984483474990120fe43a447a799c6161c3d485430f4d114637a8064838b031c0e284508de7042c41b82768cd7176c171812d112e2954335883b0b82152437947c78306114c2d142bb8ba60084792814d11160aec2de87c69133174c271855701c120de09290850d1a056a2c6c4e5005e20dc291858d0a5106f60de8936857716cc15d46458b3e244a227c899086a) (q (ReplayFast.packedGroup 6 0x40fe801109223ca43be81a5098e022a056c5d3090e1bec3f3888903da12ca031c0110aae083407f801d00c6081c67c80ad0d2200040b8888b1e4a258487d82d3027d03fe00e8cf9015a018c00081fd0022210c41883b1076a15042b5817115021f1c4b081ce80c702b400e8001002236c41d88cf912da0b4c03185f1015602d40c08efd038e1d8407f8f250f923ed42a087c506a616cc37b876a81ff370c71c845309b20a0c1f34063906213247a4401d802200040968063000200440d2801d040e1ecc106801d0022000407f8a8100c6419c0d282070ba6155c137817105a63c944b081cf0a82139c2d7881702ae18ba0e7c7671e4a0b4c10287bc834b174c37d83a9099a383a031c0010022018c096c5612041018e00885570022000400e80ff05a604b43e68063050a08545408691041a3c940c1c961027f1d9c3de83891d52215a096c001003e174c0088557034a018c00e87c7025a25840fc412d8022000413b8313025a16bc2618a8904f633ea096c011000209dc2e98f2709ce1824107860307cd03fe247856b09cd018e008894500023ca424983a90a5612442e98797015a043c08b877d1a5241c404585031c42018a045c1810259018e05583a0803b00040b08010800300442e98001011600740f481db1dd235545b680b7018215a471c8e7308b605bc07f8063088103fe17d87630256371c07f401d81160004008801d027e118c2b484611e62080405581e3050a41bc13b82791c720e1c0e7413f803a022c0008ef30022098c28684eb027e0a141009059016238e46ac8254827f0074045800100221d6c13b83b104f238e409f401d800200742b480d3a01a080200ec08b000200442e9801d050a117200ecef30ba61d6c41882770b5e0ec41d983b504a209e47d6801d0f25022e00080110ba63ca41d481e30dca1052000c00104ea00040f282850056060c06980110ba609cc2fd8499002e3c9c045820e84e7079400080d30022174c138828f0256046402a82678a0e12d212cc53110e507960f2818301a600042e98271051600441d48f29078a022c16680250931079624280d2830700440f280d2829b3ca424b877c81a7000413a8263000200442e980d31082155c0a6850d09d6060c14285fb042a013412ac0070ecd060e0088e210002034c00888410aae05342e983a90e1a13ac28687d915020b4c13190f1000e0dec37486f5030608a654a8a911516150c15641838cd216f43ff414d81a600040c180111082053421187cd050a085444c8228829b034c16980111082060c79280010f9a0a1410a84e90ece1ef41c48539029908a61698f250f9a0a1410a8a4d0f7a0536285814c83073c0c00840d38022155c00880010e5a034c0c187c709d614343e681f98ece222c0e58263081625441bf8ca50fa209641c4418389d61434131810f022e18cc043812d81062502069c0110ba6256c0694001815a00442e98001025a07a40c184c5041a07e42bb820f054a018c133420f8ba64374304829083f300440f2c4630ad207940fc40638ece055c031814c841b1f1c0084183802200042ab812d015a060c1cc820d0e9a1fec1fe882a841b1cdc3bf412d802200040568557025a1f1c1c781ce83cb3bfc1c341cf8ad2004423181f9039e00844b541cf962e3c940e787c503ed073e0a685bd0b4904b6000885d002200042ab900d039e13a40c084b5095e04b43ac41cf8022155c00080ad0f8e15a4491900d0ece3f5c2838f8f000e04b425a90710eb10006056801104c600040f481cf0a1a13ac2ab87c711161104792876702ae0e240a6885704b212045f28912839f000400881cf0306206c0f241cf839e3c043e041e5800202b40088183015602d405c81810f2225c437387a506a6071c40581e50ec216cc38b86150ece053439b8065104d07963e2818385f604b43b14001815a00442ab80010f8e04fe44582bb06fd0006008855704c602b40008fad025a1224175884103ca0b4c09f8f2510361d9c2cd82b304aa15040c18b25118e14547d941838b660e2423b88568003174c0088557034a098c0568139025a122442081e505a63c940c184b509d2000415287670f7a16cc1c48c5910ad000679281cb149a0b4c0d287930c0e02c42a080990ece081446388d300021454228889c840b16cc1c486f710ad060e24682631e36129c3b382f70d12001a09cc4b3064612ba096c5d301fe04ac0b782b5052102b67498010803f140c2b0871108d9004600883990145004600f80e1071a007c07085d3025a02b467c90fb0022007c01583451a3616c46d884d3098e20cc1958047125d02b60968011003e0a142e980ad21f603842e9802b03060d140598d1b05a60a446d882a50d2202f444b88c118b22952056c20f1a6e02b2096c011003e0a143568011003e03842e9818301661342056c0ad0521034e244888901a502b606080b2803f007c051409da1de190c17c8818803f0e3439380110ba6060c087812f003e1e1c3ed80ad025a16bc08b892f0b46098c09c857b04e209d41bb877d08f6027439a87310e561ce4613873282731c9c00887db0306168c22b8343061104b68788117125e098c08783c51c1e1d7486580ab0302071c1918271000e04e439840ad8022007c3ed8727022e043c6d882cb040a02b41ca8fb8815b0044087801f0fb61c9c6d882cb040a) (ReplayFast.packedGroup 6 0x26a200ec39901ad00461fc8b8c800f159429681548003001c00f80010022001c2308169052615a432d8f31072e0004149800700223b2c0b4846120b641dc32d81290ba607642fe802902da009477981e321420ec441c8165201a006c04d8835011a1a4458b8f2505a6257438786e3003a0fec4b2899e803b261449b89d48023001c00f80270ba6004400e8727068e035a013c0010bfa174c00e84e3004d007600880070ba600b410384c5003a0eec2d88d23071e1ea200ec001000e0044016801d0ba60a4c2b4865b022a19341e686050ace015c0f78025018e01d41e6805703de00943b7815e803b15a40548017003900b600380010bfa0e64013c11501ad00460088007004e174c00082930ad23ba4842802d03da1954400402d822a01a2013c007000215a400880d30bfa042c08a81d30526174c01389270cde19543ba81e70d29009e2e987f50caa1dd2008c399000f0004003801102d204a40fe8293005a009c0d781ee804f001c000801102d20a4c094802703fa12440a985fd0b32090c0ae8cfb062616bc28c860306523f22016c007000200440b48129004e0a4c6d886310d1a17c412185e4804f370c22984be802300442e98007004e00b41c280d6805b254c1a34027802209d400880270d1a001c000802d09ae01ac3f18027000e000400885d30526013c03586f300c501ae74b88bb1bd5013e00880270d1a001c00084c904ea00b61498a890506056a013c02704ea0042013c0010526174c8428011000e009c0168063098a0eec02780171c1d013e00380010526174c842802d0022009c03184c507763fe427a8a8105a607a43c68779009e3ee444a85cf004201ac40b83c880d7000414985d305160acc1f44063890e02b4256402d802200b401280171d2e07ba016c00105260044003802709ea0b4c2e9828b056634cc842865b02de07a41768a8107d23ad41e682d9113200b2013c011000e018c0358025002e009c6d881ee80d7001c00082931e3e174c145908500c60b4416984e9002201ac2628a8107761f3c7fc878d1e4a1de402788171f720f24209406b89fe001a031c011000e018c012801709fe07ba031c001002223b427485d303d2001c2aa87cf1d6a120c1e688cb05a60b64016c6770c82349c1e44011800e00042fe81d30216098c008802d03fa33e4031808b0da5018e000800703a617f408a8011005a07f41c285d3098e195434a402d80020e1414985fd021604540e985d3051600b432a8781045e079c1dc402d9abe00b42b84011800217f408a80d70002004467c80070bfa0454131806301160004003801103fe0fa2031c5d3098e16c401387ce80230004149800703a617f408a810b0c62174c1458f1f028e0b4406b82b30426098c2e9847d0c060044045845480230b4c540869109d21f3c1c687c506a61e4438b861500c6338c3b5400780020a4c0088ecb20ee05a477985d3025207641d8905b004a078c12085fd0202054c152806b02ca3c94348850d04c617e432d830f1e6201d42f281b11b3e001c3b9811111d6372a088c54f0aa624fc062c3fb14b101ae1d883a303c63bcc3688fad0966177c52682d9064e0c6416988410bca146479281b1087201ac20785b71d4d01ae2d9870f0e321b8c35e83c11b9601aa008c011018a35540ed86a8818b004400082930cb617f47478111018a0cf419d812d1e6202ac2cd40c580020044088872704c603142fe81150d2213ac2868ef3119643c47ea8007024a198438b86150d9608a2092c0c5000217f42e98115106a0044149810b03a61434779865b116e09445b687510ade00942b6832a822317f408a85d302220a0c3038b6d0dc2352a088c2931b7a07643709058818b004400082930cb6174c0888d5503d63ba40f68dbd16da02dc06281250c1a1cfc3ba846f076e16c2088c001052600442e985fd03a6045408580ff02221fd2096c0b703f6166207fc1e30eea02dc10040118002004407f82750a1a174c149811505160acc131812d07d2035a096c087011503fe00082930022045407f811184d2035a07fc0010526174c14780110292044408a908501fe07ac056857f0656000400882930ba603fc08a828b0566196c25485b1004e1cf406b40ff80020a4c13185d30022044408a828b056642143fa85af09121dd424590cb05a6020c0c08efd0116129c7dc87c50f220d4c2d987170c2a1e9c031c80907e21fda008c0010526174c145865b210a05b4008806301ae0acc190834118a20712031c0010bfa018c262850d00220a4c2e9828b056634cc84283bb1c1e15dc02480570a4e0caa031c01100020a4c2fe85d3210a07ac0f6806301fe0c8432a87750d2903fe2e98001052642142fe81eb03da018c2bf801105160acc14780ad025a03fc06b412d85a617f40f681eb03c21dd40c08efd06be1f141a987910b661c5c30a832b1a3e1e9c3b040ff8ba612a42d8802707d102b625588e680c725c42c64011800217f42e9801104220d1c2558ea0802300042fe88bb1d2e000414985fd0ba60a2c159865b003a0044302837308cd004600082930ba60a2c15980111cb500760f7802507d1004600085fd1d2e07bc0ef85d3052623b414582b31a66421475a87ea8003000400f80110aae018c0088001003a33e487d80ad150203fc34882d3041a3c943e6818281ff098c00e8cf900c6)))) (q (q (ReplayFast.packedGroup 6 0xc5c65d834b1cc60b7c01e821b093632b44268cb480f7185c3528061198a038c5fc805901ba30ec03d80e7193603a465b80af06c642b483587f3079e0f4425b8cb91982381c301839f20e507fe7478c8a81f3038c5fc80e7028a326a030c0e9196e08cc0718bf900b2037461d803300f6039c64d80c904be185c0308cc106da063436a4061819203a407180dd1876039c64d806119762fe4019825f01f218643128cb7016207fc645817707c6088e6998cb483ff185c0748cb70466038c5fc805901ba30ec03d80e7193603240ff87f30daa32e40c487c318e507fe1b58367197a32fc1c8868281f3187c33d86190c4a186c65b823317f201646568edb007a37bc1118c63069605dc12d8cbf191606cc07a8a731f420db4660406181d232dc11980e317f2016406e8c3b006601ec0738c9b01920c5c65e836b04be185c30c861f0d4a1fcc36a86250cf632e40c68187031233046458c7300c232b46f782230366096a030c0f901c6039c055806102be2ebc2ec81ff0ef1018607c80ab00c20f3c1f083db06020b04223406181f202ac1438779059a077c6918061082e1b82114c1870312322c72c8c72844f1cfc0034045808a0e3404d421d883240f2109c5bd09820d5203fc07f1c55084679d82a8841f09bc00342078a5a008476441f787161b620b5c08906de083c2448e7b1c622ac40b5821d0b6105ae10784891c6239ec10381eb0b5a0dbc55880890eee10740b581f6841f3f3427b82d6840f081c244808903ef089c0fb42079cf603040d582070b2e15640608ee904de0a22106c9bb134e0a9c51142079cf612242c98d330a49081674e848b09123f32101c021015107ee0fd839d16fd080601085bb0cd107fe1ed83e11a4507f631f86a507ae0da428b8f6a83f70e7446a41f988ea22fa0f9c84f086a219a0f8c05900be2ff20e7ccbd06d2330209dc0210df902ee80c88468167060404480871f0e211a017c1eb03da00bc09d40698b9a02ec05981ce805f16bc245802e80c710f4031402f8bb201a40174113a1c20c2c08941e78bb2421a0f2c6290b61078e50f85391325078650c85390a5a263a06fc4e901be13aa0edc5b506210766153843d035e058c2c541d399e23fda09fc5e9027d02ee05d81cf84ee081c097d05f1aaa3ba414680c1025d02ce059810f056e352c82f40bb850a02ce05990590c22417a059c28d051602ec05941c78bd21524782410b9136042a088c84f085621aa085c1110216245206fc129062633ec28c83b101be3e2c1ec41c58a6a15142c341c3900625320d7c1630749053644884311fe904e609c8425085625a209ccb970862257a046c3ab1e863a2c2a08f6080c710fc4a54027800e009c4e28025800e009c4078021000e009c2ed8001004a018c1a68b7f0b7e054c33440258bb6000429f8063000e20ec2dd80270042001c53283f9011a0e9c2fe81010049022e19682030a51018e0318139029a001c013808b0d72107c588414d804e001c1e5808b027306bc031c027000e018c09c808b1e5212543af814c8273009c00383cb011700842ed8001069a2842031c5db000204e4013800701160e9c0e18769004214fc2ed8001000e018c54341c387523c9c24b852b1d26133408783990a39018e31580628117070c29f8027000e022a0e1c53f004e001c092891907fe22120a9c5e911a104e600380270bb6000457785bb0bd213ec01089250cd104960a98125049e05a2013c5db000204e447d89cd004e0e9c09c80211356266431581b510c905360a68e92804f009c7ea85db000204e401081c3069a27320e1c5db0002001c41d80271faa070c0108da50e121a5c0138139125614f451385731261070e2ed80010272008449c8837069906be0038b16804f04e40d785db000200840138afd0fca2a9c2f7866907e20ffc5918b07039222aa0d7c00703070e644654139830604e421b85db000224340108da50e021b5c21484370a7624043898f2f093e11fc10885d70fa504e60c185db000214ec010813905b239041a68ead212e06965c286688307176c000853b0042060c7ea834d0fad060e0c181a5086e10a4219893c834b176c000853b00420d3409c82db13bd060e2ed80010d2614ec010834d02720b6c55785ef0cd216fc2de8b3908962d720abc48f0411055621b80a8827f17bc51941398b6622342cf859d0db504b6060824b11b504ae34784332181049607f81c28223226c3dc410b884a224a05fc3ad017d03fe2e3800081a713fc19f407d832601f2062c327063502b646b83f508022312008c01111e502a60f886450cd102363d787a30f3d022e0628a7480eb0eac104406982560762027c04f07e21572027c04f0a5a14dc581404f8aba0fc44034015a1e63a9475682c90185001e31885db0002001c00a8138800f176c000891b00d20084027826700ea19ac2ec8007085a162444a4007869a001c1ff8f84809f246c034802105e21a4c03a834d009e296a03ac5db000201ae4ef83ff10f10056246848b052617f40e9810b0b3203fc00a406985e63d141798e41074e0bcc7af8117021e176c00084b30b561dd407f80b522263cca031caa30a7e28aa027c3ff04b100b60008a22804b369438086bb0be6246401283f10b4e252452283c105b62992013c693069900962ee83f10e02252436b8a6503e6291200fc5e90bde) (q (ReplayFast.packedGroup 6 0x1ec01e404b809a32ec001847100820f5470f86ab09961b3c2088c8b01ea3e84660819700961112026c00308e2010418b8cbd00a230ec0268cbf064a2fe427980e30c3a0f441ea865f198231cc23d81ab1936110c0ff404d864a2fe4164835909ee02240288c3b062e32f402a804109e6185c30e863f0cbe1b0402683bd05fa0c8c73d873f01e603d46398c8b07aa1042026c00308e20104863840318e60f3c1e880f30f5a33047d08c8b0886326a015c4f30055012e2048170808f0c945fc403f996a0f8c65b403d991600fc0018471008200142ea84f3069232fc30e836f0cbe110c64d847b0f5a17648748eb707da0f92002c4f3019638d2001c003006600141ad8096800b00f45fc80331b72054464d831f197a01dc63983d50652330c0258005008e23fc4f181bb135d011e2e58f47095a037a002c03d17f20c7c65e8033000a01dc63983d5009632ec16183291986000c1b780890082160c1c785e701ae43a41f383eb0ba215e464584110c8e192433d86af1b0e33143a38593197232dc38f8c9b02a2072a01ec04718760104279861f0cf61864312800306de00cc13a8cad009a0e841a4803c809b160c2ca858f196e3314119825c808f000c1b7804b197609d46618c3b008213cc30c8625006632b424e804706920e3c01ec6ed007a087c65b82650ea9011e1d080270b0613e2001c0030057030461d4003808e330c0c08033000a00ac03b804b06562fe465d8cbf058a01042ea84f301960d2c30b86ed0bc61a6424d849d195a014c0e88f81193632d40bb821b0006322c65b8cc50346091c37c4047806600ac03b8bf9009632ec65f82c500820c7465e8363018230ec279834b01c6185c1e783d10d32330419a837303563dba015ccbf009632ec020803318e600ac18e8329197a2fe41ea803901c642b461d86ab0d5e025c26586210692104412f8653191602c464d402b997e012c65d8cc300560134023805318762fe4656849d05bd00ae639800501920f3c1e983d5198232f41b9831f0056057482385e7000100ae01580e11a2a0c52064cc73197e0324020831f197a42b435584cb0822322c00287b702a2075464d40f986920d2c72f8c3a819331cc0258cbb000a01045fc803900e2185c31f841119161edc729815c80e32fe40208070809700140208055064a0c5c1918bf9197a032463983d5009632fc07180d980a230ea025cbf9197a31cc1ea804b198600cc27b82c906de0bf41d0816b0bce03a40cf87ed02ba0382064c3231986060402a8005006603cc06484f706b20b241b784e507420bf40b5812d1c7d032672c8cbf000a0c8c0648c9b01e60c5c65e832517f201540208c8b00a2046461d80e302ee0f3c11281f6819301540e840c180663562058c4090441026e2218d591875012e020835d06b230ec0718cbe801f025c61d4005822a001404d8cbf1c823ab465d80c9077a0104060800f1a1e012c0588c3b069622941fa88a88163032401980968097228445e400f997e010401980c11a1e02c4194831d17f232f406c836319820dcc68c846700960e8464d8185049231cc2ad80d1196e0f546628233001d02c60208033198638c437884f5074202c41b983711982039e1e88cbc8183010423288cd1981026e064836f000a3ab416a83c4800b0324020803307860c5c65e832506460b94661809b08d213dc1b783a101ce03a4060800519823dfc33e81a3052e326c68381f8800b06145fc821d191606840d58c9b18e60344078800481d3160c2878181197a00cc06381f50456331425d836b2211039e0c08033079e0f541e88c73198206ac83981f50ddd026e191832517f203240198317197a0f0c02a83bd197e039c06c8cc106e60e84378809b079e1194210907281370104071809b18750366163804107a209fc0718c9b01b230ea073c0c906460f0c6618021197e01042f38a1b10ee22cc0868da88193032465e82ef06e202fc01983c50b5e0ea418a831d1986137c0c083dd1bee4372064c3bd0082032464d82ef19760f1475682c3075209fc660838308ce06b40d5828881930bbc06440e3a20e13ca064c04119760f1475683a91a3208843d68cc1191631cc1e98657099d02c646187df1191010601981310162326c02080c917f101060588c9b01c611ec6608131064a32ec194831f198632f426786a70d3a37047018c63008232b2071c0b11936038c6e08c6281c702c464d81371a2631ca06ec0331be103266f8813c816304c4019814517f202c463981331b72318a058c0b10282318a058c14517f200cc03b407b82f601ea057c29f191501ee1258c62801705dc204800b19150186645840902e631ca019c0c901ba038c61d8bf9006603e403680e7193608a430c862501c62fe40738c9b01ba30ec0748cb701620184631817b1db60f8c1118cac80c3186431286170d4a03e40308cc501c62fe406e8c3b01ce326c0748cb7019202bc03d816d197a09041a4822d064632ec2678cc1049637bc1f18216849705dc3638c8a845b1864312861b17f2016419587fd08d2147c65a822d07c6073c0bb84191915090e7d08c8a84831bb401e821b042f32b410b8cb482db0b3c30c862500c233140718bf901ce326c06e8c3b01d232dc057839b0722199c65a83e302ee102c64584e102d901ee30c862501c62fe406e8c3b01d232dc65f807b197a) (ReplayFast.packedGroup 6 0xae0028cbf0102004c65c818b047e003c5fc802b019a035461d8cb70652330c01e869b0d4a1d4c029403d800a32fc162800318c60efc02182e105ba12741a480db195900ae0028cbf0102062c11f800f17f20b140018c63077e010c6ca869f01f20b72007c05901a2356c00740139982001465f800318c600cc0d683730e9e32d40098cbb00860efc162802b17f20164068800f0c2e186430d86990d3a0b741a58c3b01061d1c662807f0e36061c0c480608057000c631801319760efc6608005197e0104019802b198a024c3a38c3b010a0d2c66980ef191500ae0018c63002632ec0218cc1035a00cc1b9874f196a06c40028cbf047200ac3a180850106322c3cd8c3b0e520d2c311402b865200aa01cc3491cbd00ae65b8cb50472001465f85111976330c2c280530ea612e47f44013808e03440018c63006a33040d6803306e61d3c65a825f0c3218940288c3b02f6023c1f1821f196e004c1228db5198500160028c3b06b6001461d8033013100160018c63008200ec0028c9b019a05ec03d8cc106de00ac645841908d232ec1df90ab18e603b43da8cd308e20d242bc811d0ba21802015c005193601ec660800318c605ec01581ab007218e401e40398cba012a002c0890006318c020809117f2032c2798005191605e40a1803f007232ea002c09117f201040338cbd09e6187436086190d3a185c352832d000a33040018c63083211a468c8cbb079e0efc1618e1f1f221014170836b09da084a033c32d0122001466081a117f2019c645841902dd019e167800318c605e40334091863e32f40018c6300820c941948cbb19860efc0488c73012e33041e884cf0d561b040108404812f052c2904091997a0b0c0018c63077e06c401d804117c22f8c1ea8091012e387c0528108812f0efc01d86a70d561a7436082dd080610bc1a78d408123136c69584ce80f70cb4002800318c60104066818d02f611d40e083250cba32ec6c984cf00a500165fc80cb000a32fa03bc00318c606740d180af1935001621c800318c62fe401a804100660dbc03b8005074201b430b861d0d4a18fc35886c109b631cc03d84f7062e0c8c65e81cf19860f440748307030a06a425d862d1972147c11b407b86de00cc1d0800318c6010465d8205077e133c65e8fc707da0c74752807b1936057c23a88ae80f7330c2878583011201040198ded0456157c662836d0aa212dc5d383cf0ac61012002c00318c600d4020803306920d6c61d800502f605e464d8f77191501de238800318c62fe401a804100da185c30e86a50c7e1b3436084db18e601dc65d83bf099e101c65e831d0042330a03bc47117f211a420484390112000c6318035008200cc1918cc3062e32f40e783d1107a111466281991bee32e2009c0470006318c01d8041000a13cc38283490c2e18643528d6500ee004c7088c8a802732dc0c0800318c6010403d8091198a025c18b8cbd1b0e0b040098f630e15025e66290a509ee32fc04b809b862e32f204bc2c71b0d024601984d480f732dc02b800318c601047c08fe503ba12ac082800318c603ac076876d18e6148c0d1800c80ef015c0018c630076010410d8cb51f0207742558105049a0854075876d0a45019e044800318c600ec02084f3000a0d241f6821d0812322c01fc00318c605e407786170c32192c31281670006318c0bc8033032606446608cb906f21d5c3a5803e809b31cc02686390006318c076817b00820c947028cba809b000c631862701220d2c0264055808201b201ec00318c605d40778041007a38145fc804d864a32ea025c0330ef60dbc0018c630c9e17fc0258cb70eaa091414d404b8006318c07781870c9e059c20480330ef6012c662804101aa070423884691976000c63180ef06de01040158e0508ea18d466086a508ce34b41e78cbd06d6387a025c041048e094c65b800b197100f60018c6301a2050c65d846908120a7a015c1870006318c0778c7300562fe406882570286193c65d816700731024234402b800631cc63180ef00820c9465d8e050c6a18fc7f38052801703540df4003801632f40268cbb00060c7c5fc803900e1000e0198003071a025c61d861d0cbe00ac6398471008200f464d84431cb2322a01ec19d028e11ec2d1402b807a322c015804b17f2002c029c31f1979012e64d804d1976000c23880410066003c30e865f013500ae001802b08f63302015c03d191601040198663099618740158dbf17f100ae020802a807b394c7be8cc1032e0f4c0058cbd009a32ec0208c9b063e2fe400786170c7e0482007c03904bd002e026800308e2010400583bd078a03dc0078c7307aa431c35f86a50c7e07f485684111982090c65f400f8006002c02683c501ee3ab472083bd19760b0c238804100661eb40b98c9b191609fc66087e102922fe401c80d100da186430e869d0cbe019c2218349001d002e005838d0005002e0268cbb008200cc04b8c3b007a32fc1a5804b18e63e0c5fc85d509e6038c30b83cf07a21a643d68cc10a36326c0d5800a809700f465f83630066025c61d804d19760d2c02083d51c3e194c3558409099610443e68c8a807b00cc04b8c3b05fe000c2388041007a31cc1ea804b039e11ec64d805321f2322a029c5f7088500f60268cbb000601047c18bf909e6185c35284cf198211ec0d590ab1936))) (q (q (ReplayFast.packedGroup 6 0x842ee40158756353400a40498a5a00846d2854518fa1c1a01cc04b0a0a01240f9804510de21dc0008879004200e2025c04903e601144378871009621dc00084ed10f200e601c834c8097012c02488671a7621a41cc83ef10d9012e02481f30032012c6a288768097011443785350bb613c4000834d10f101266a2887700420124427843702223abc43240498bb6000443c8da50e0217a4022886f1fd6217a022c72f009221dc025804510d201241f888768097219c74b82f3078a03dc1d68226809314242f040459e060112023c5e904010116024887700420114023804b10f207cc1a6404b8e5e0592023c0450732011c00c404990ce16dc0228399003207cc023804518ba13f443884e9073200640e388790e4e370c43585410bda3c12022c86d0092219c02283ef10d1011680880448093112402240478a72217a022c0451e06028a022c6b710ed00e629e885e806f0a540344019806e27a400c8a1f052a37e201bc019143e00e450183f719ce21d200cc01913d200e41fa8a02803326e401085db0002288401c8a03121200dc0dd8875055e0af2005c0190015010e2498720808303fc0e4403f83da200201ec0d31e8900e601c803d10ea339c50f844d0dbe1f7201ecd45006d00e601c8a21007735140004039921227dc21589b9134a058c1538da313d200ec0be8101007a00e201dc909137206d401d403d9212040c01dc12510e900e674989da806f00045108a1f121200844dc81b50c56269201acda50e0e18547cd403380423692018c5dd0e021c1c339861519be00c42a3402f80de022c039402b85ce3c4a012c349004900a62449098804716b41d7812e802741a4257400f8a660d32006c4370a7e1c52004c2a70275001601086dc8007004c0b0800f005e004c0018005079e02140438079010602240c08c4917fe332c66c8c97019608d4004800d18f233740c780f10b8900260948005002605843c48003010e0604665823517fe020c62480cb010a325c0448cd912e2017462e83cf001a00240598f8707be1d1466d840100f900364b880b9016e004c0b08c5d0019004e00283cf002612dc18981f1004602140438083011206046248bff1996336466a8c97019641ac1b186ab1b26132c4bb8c79050633440c887ee8047004c2438763001d004e0078ee9016e00ba007c4b518ba108c0038e7b143617ac4c989cb05b20bcc4ee85b706ae242a002c325000a12d2006c0010b010016002868d02d1001600280491ae602ac3ba84ad000a01246b980ab05ce1cfa005c02300521ad2004d0b5114d0016346826f03cd000e004800d0006318c0058bf9006a001430c8070800b000c63183bf0082002c5fc8005197e0b140048035063a330c01b8cad00661a7416e834906963f4c61d400b863e0026009800b197a002464d8005197e000c6318041005611c4007814b17f2038c61d90ad00a21aac65d86c11d8100ae00980091936002c0028cbf197a0b1c0018c63008200cc6898bf9006a038c61d90ad01420144355869d19761b0446e83bf069210147e980248027002464d800b033a00cc0e68cbd07a23304004847b1935003e00480dd1935002e65e8c7307aa001465f8cbd18e642b40018c6300821aac265910c8013001465f8081001632ec0048365031a004c0078bf90006318c1df82c500820c7c13f8cbc80270024015801317f20c7c0734013805608ac004801301ce000c631803306e20c7466184db030231cc0638005197e068c85b80768057027c0158bf90006318c0058cbb00860024020806d0c3a1b0423a8ec08057001465f800b19760b14004800318c6010418f86b31979004e265861d013e000c631800b1976010c02a400b8016004c64580850056068c0238005197e00241b2818d0006318c020803300b200d4068806d0c2e18743528699014e197c11581c1018e0dd41b88cc5197a0b1c856906b0876153419c402b8012000c631804118e600ac5fc803501a201b430b81fd013500ae0028cbf009a0362009c009000a32fc0018c63081a0a7c023400b8006318c0bd80d88013001465f800906c632f4005800d862e32ea005ccc1000a32fc0048367198a000c631800b17f200d412f86190d3a185c3368033077e0b1416e834906960cc41978c3b053e020c64581a70cca003465a8cb703ae3f4c656400b800a32fc004836300a500260048cc5002632e40c58cc1000a32fc040800318c600cc01c8bf9006a034412f803d0c3a08dc32f86650016069c61d8c8b02ea050c0154039801233140098cb91982001465f800318c600cc01d803f007208c411b8cb70cca3b3c0d38cad191603bc0ba819b064a330c65d849d058a0a8c17086a30c7900fe02f8052807733041c081b10006318c02080cd01aa30ec65b8083001a164c19481ab1986363c0ac8325008a32b425a8cbb1dca127475a83bf116100e60048cc5002632e40c58005197e020401986d50cb2002c3098c3a8017062c0018c63008205ec0058513196d00260098cb90316001465f80810006318c11f8009197600e461d803b019a011c01ec0591ab6097a01cc0090057014465d4009802632e411f818b000a32fc040800318c601041df800f17f200ac02d800918e600f461d8039000a32fc162800318c6010c02082dd0d361a8434c863b066a041c204817502e6322a01ec34b19a5) (ReplayFast.packedGroup 6 0x20dc499402b925a086429e8a46803b17b485d4005800a1b2403189548007083c001401380161c0401085b30dd20d3455f400b80760084005804b1b4a2e12005c04b0b7a00846d2801d00162514009883f1c82133474983a90b7216842d9810f1c420b94280897901862b244fd8b2305562f42009c01d1c42007400589450042369422589fb06a210e4422801d001625140108da50026112c4fd883b1c820b641d4804b0b4216742cf85b308f2033c58e833302ae2f22009cf030039002e0108da5007600ac01e800b002500f6015803b003a00846d28401007a1efc447803311c900f6005802b807600741d48021009616f42dc8da5107e2a345dc803308022f0c47480071d32348c089401d8042012c2de8da50bb600ec00e803b0056012c2de80211b4a04943fc402b807600846d2804100d500763f88783001600cc46c8013976a00cc53e4003890e13fc25685d70c6203141738003030236c4243803d0e7d000e27f8487095e004c27f8487003a41e40018cd500aa00047da84b70d1a2ffc1ba8f5b05e63ff468a8cd920d61abc310802b010620343fd8c4907e613ca015c4ff003a335425b805506ea004c7da8f5b1ffa336483586ab0996121c83c868d17fe010c2eb875900560822009c01d09fe004c73d401d9e2613fc00082f31a2a0c4c00e8d1504c61a1c667405589fe121c1508d1c807b03ec82480e502b600e2000c055000100ae07580fb01fa412463c8c9718ce063c09a811a802713fc24380431f6a175c4b88e31002600ac3ac869503ca3e7c01e400189fe121c83c8003000e1a3466a80431f6a175c000832b12e20b9c17b82090eb21a5407580fb01fa098463c8c970d0a336202ac4ff0006015424380070bae0c3426c9051000225c439f405589fe347418b8e3100010046008805380a600cc3b440498092322417c87b10eca25c441087e901761d02024c2f300aa045c0878d530eea0eb4024405585e621847af404f8022072c34382631945012639f84b2806700cc01d8049121900ce29e85bb004217a4334804911f200cc37f8ce90092240c47b84731cd9012629e8049004207a4027834d00aa00ec1fd89df074e015e200803880ab00ec503404f804210b4218803b074e281c20589b30c56267a024c49b0092008429e80a9086200ec013804f0e021b5c7a584a108fe10b4010814d140e0234500404f8076369450340498a7a00840548431085610b46d080490bba16e41a3814e809310c429e87010dae128423f842d029a01d44ff4025804a07a4024853b004205540248903004a07a429d842f040501264c5803b02a614fc1a48b110b6617d437486970e02241401d804900662bba024c03b13fa26842b98a10808b043c409403d8a4a183c29440159376242c5118929140900460db84bc80171764189803d09fe05842438fb50f92002c17382f70086000c694875904f209f405580b520de0f9c1d08d4f1b3500161e786c9087e0152000c0490022000401d8005008a005400381150f3a07ac40f4015802a013c5bd8535170d013e297852d16f900560248011002a00841a68b8916fe19d480a404587320112002c045002a00844088805069a14cc296839914cd00060248011002a176c00086df1752001408a8fb11d6a2c5a024c057009201141cc804f002a00842ed8001069a27b202bc3f1008a01641cc8049009e015a02ccb630e4e402202bc5bf002a221a024c38d008b176c0008011002a011408a8fb105260e9c1e381e903a616b41e680571bd64374147904d024e073404a879b179e1f5410140458bb6000400a802103861eec00786ca8023005401085db009200ec008829d001e0ac2008c04500b20e6401d80490bd60054010805b002214b4334909508d5016e022805907320054010834d05e60f141d7809d1499016601d804900b20054010841b069a14b41cc88e107f22df2024c04500b2012417983c5075e0eb4003805d07f2016a02ec7450e7d016e402873e80b300540108059015a00ec02d83f917120d3429a8399170d016e24d802111de0d341cc823a80b3016429785eb002a008401d805b0946069202dc021002a00ec29785eb069a19a42df8a6a80b3016c297801500420d3402c405b8a5e17ac00a80210cd20e640bf4045802a008445a80450b5214bc02d404580ba011202dc34d00b501761ff83f9139d016e01d82e280b300ec14e404996f60fe446f40158092008400a805900b601741f8805f007601742df85dd0e0e18542ed80bd089e0e4c0e2868080bf2cfc215894280b7016400a80490042016c1fc85bf0bba1c0436b806100be208c431885880c30fe421580611046218c4674061804216fc2ee87010dae017e7a581e9071a009a02dc0150092016c21b842b071a2bfa02dc0150092252c214838d113d016600a805b00ba017c4a5894f0852016444f405f80ba10dc2158aff00b22d9a02ec91d1051016e00a804907f20fc402d8895071a10ac21b860b1f62228a02dc05b10aa25647d8893c80b72254214838d0d723ec44294059817e0be487783af044d0056024838d002a1a4a024c0590076012202cc01508590126024882d00421c8c4b3810b0a8a0e3c09c4049821620b44b38049071e047a02ac43b12c5014e029885110f606ec4414053837a2124487405185ea2072026c53b0dae10cc16d823c8097)) (q (ReplayFast.packedGroup 6 0x5c00a802c800b00140044017805a0a9c00b4019803217a401b804f000216d400480070e1e33a400789af0b920e64018400f805e013c01b80010082002400381b50072003c02780010b6a00247dd8003211900662f48037009e00042da8009000e007c00880291b96170c2c881b10e3a41ec0104015803217a402785b518b2002a009c2bf00710026004800b007616dc00a8013008e013c01d803f00a1005601d80090b6e004c02383990029004e012803b008600dc0198399002614fc00e801b004e0044244801f004600ac79340278732009c0104013804a004a013c01f009a0842006c0010a7a0032012c38f0089008e011801b0042076401440079e06351400083a91d26045c6a28005006e043c01d804b000e00d4012822f004d012e1d48e93022e351408780531e4d009e02585b5009e1c3c371803b004e00342a5801680a700942724051807a3412015c3b1005501262248048809f013c21b802e809f004c002802f086a0022026c0290376007a000c001141d00b6000802c80930004024401580020052025c0011429011e000820c808b00040f140438002241a01fc0010ce100f60008686806f0004328403580022f5a019c001164d00c60008ae4805f000448540298002247a013c0011445009600087948047000452f4021800229ea00fc001148100760008a988037000451840178002269a009c001139500460008a68801f00044f5400d8002264a005c0011375002600089dc800f000450d4003875600aa000c0090006000401d8007002207ac00587990e760df402b400b800a000423886770042001c1a687a511e2011401f4009800600042388009000a00944e24003800623f400040038002000c1fd899a800700ec00f8001000600641fd800108e210b401d80090b6627544ef80070a0e07a44c2838f001e26fc4ec8489005e38c2001c03b000200242c18003001627544ef85bb1f6a23c4010845880170fec0004003800213742c180010b7a13bc22c853911e226142de84ef0bba1c0436289570a72160c01d800105e207844ca8299035e00aa000c0130526008401d8009000626d44de89b300020e644c089b7003214e401a40038012000c4fe800b07320062005c009120a00ec50885e900161c0c38085b3032a271400289d512ae384a001c003000e07a401d800b0e0600842d98a07120626242f4801b001a00641c789c2802700ec004801313fa281c3bf800703da07ac0f489890042006c00c8017140214cc023842d128e1e1200dc9890b7600244fe89b3200200c41038a00802f00244fe848900520c0c21689c30a7e011a009c0130732006400381eb03da00ec2d9800b0e02007c0018771130220bc29c89ad0dd210cc1c689aa8007002c38486970732006400381e90076005c001803b131a285c41289a2802f002c37f8ce90e0e185401080170b8215242a3897e802f16f400587070c2a00844ca804300ca2872009c009120a00ec0048a11136a00e40da80210c562682008c1ed000d00260048471006625fc00484710076002c37f8ce900660084008890f124218ac23a8e6c80230024238803b00161c2434b80330bb6004c00880050ee5004e2b98994802300cc51c800b027e28d40ed87008013008c24d803b0022005c002801b004e3e040f481df0026007429d8008803b002c38086d7004216cc25282d91d5a00740154009893614f44958b170f42149451385410011004e00880050936004c29d803c802716cc010800b0e061c0436b8011000a009c0f484a5009623ea008c01111ea002c38088f700261f2a008c03b00161c040088013003e3faa009c38d0d2500460098011071a04aa008c03b027e00dc00587030e02126c2d980110dd214bc0268a6110762a4c751887e809b21f40268399145d013600586ff19d20024736854108721bac0c1403780161c044d68435006e28941408399147d00de01d800b0e02008429e834d0f962a7a009c03b0042126c0159097002610ac01b804d066e0d344de404d885600ec00587030e0216cc7f58011003a14bc516804d1525004e01d889500260e6445640378056126c0278399006d013e015842b0076425c00587010e06126c7f58011002614ec027883b07262a5a027c02b0a1e01345178393144d013600587090d2e1bfc67487010cfe00840b180090c5639b46d590751d3e0db411981b3037209b41cc87ab0571008e00587010e060084019899f009a10b40118281071e29e2026c033122e002c38085b3009a00ac00e80051261013624d802100661b7c51c899f00a618ac01d8a7c806f24d401b89ac80970b643928ead005500de01d8409084e004a011c9d3009a292200bc00500a2005c0f78026802316d431b40059d5e008c4318e21000a141401b4005871a0e3c01d8e2108ca218c0e5802b0046004402585b30016013c3808ca903f6001408f85350039013e1388eb480971194025402385de0be401181230c85008e7da886305de38841e280230c85012e105804e808700640188994808316d429e826a805735144fc802b071e010401d8019130e14e4009404180560e340a6402b8d1600ac01d8012805f0b64017402b91e2002c380802b0b0616cc02089010032261c4fa8399102a27ba020c00703d2122401d89fb0b6617a474e830305b224044c3802f1381003e010800e807b) (ReplayFast.packedGroup 2 0x1a8a00040248008800300ec023804f001a000c005802d000a00042da8009000e3eec00780108007001401b802d000a000c00c803b008d000e01680010b6a17a402785f50d2e002400180150052002c004908d007a004a00ac00b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24936 : (runProg 6 (evenMask 217) (s24936,get4 s24936 0) p24936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h64 h84 h90 h91 h94 h100 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s24936 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4600,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z5174 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z2261 44),Z6866,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3254⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4775 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1377 91),(R Z5299 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 Z2509 57),(R Z7297 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩,⟨⟨Z440,(R (R (R Z4913 u20 20) u78 78) u84 84),Z440,Z440⟩,⟨(R Z1787 u36 36),Z5719,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2697,Z3859⟩,⟨⟨(R Z677 u30 30),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u71 Z2023 71),Z5808,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2877,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1083,(R (R Z5191 u20 20) u84 84),Z1083,Z1083⟩,⟨(R (R Z2346 u110 110) u125 125),Z6903,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3359⟩,⟨⟨(R u7 Z306 7),Z4850,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1471 u30 30),(R Z5534 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2582,Z7438,Z2582,Z2582⟩,Z3637⟩,⟨⟨(R Z518 u27 27),(R (R Z4936 u78 78) u86 86),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u100 Z1854 100),Z5745,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2764,Z3882⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z2080 104),Z5827,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u57 Z2940 57),(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),(R (R Z5245 u86 86) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2413,Z6973,Z2413,Z2413⟩,Z3424⟩,⟨⟨(R u71 Z330 71),Z4870,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1659,(R Z5572 u93 93),Z1659,Z1659⟩,⟨Z2635,(R Z7594 u28 28),Z2635,Z2635⟩,Z3729⟩,⟨⟨(R u44 Z559 44),(R Z5015 u78 78),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1911,Z5765,Z1911,Z1911⟩,Z2825,Z4032⟩,⟨⟨Z780,(R (R Z5140 u20 20) u84 84),Z780,Z780⟩,⟨Z2161,Z5855,Z2161,Z2161⟩,(R u57 Z3029 57),(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5276 u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2444,Z7084,Z2444,Z2444⟩,Z3498⟩,⟨⟨(R u71 Z366 71),Z4891,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1736 u36 36),(R Z5625 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2662,Z3800⟩,⟨⟨Z599,(R Z5034 u78 78),Z599,Z599⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,Z2856,(R Z4108 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5157 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2234,(R Z6409 u28 28),Z2234,Z2234⟩,(R (R Z3119 u122 122) u128 128),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4612,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1046,(R (R Z5178 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2295,Z6887,Z2295,Z2295⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4780 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5304 u86 86),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u121 Z2538 121),Z7309,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3610⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4918 u20 20) u78 78) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1791,Z5725,Z1791,Z1791⟩,(R u100 Z2706 100),Z3864⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5813,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R Z2900 u64 64),(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4664,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),(R (R Z5227 u86 86) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u62 Z2356 62),Z6920,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3382⟩,⟨⟨(R u7 Z317 7),Z4857,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1563,(R Z5542 u93 93),Z1563,Z1563⟩,⟨Z2590,(R Z7450 u28 28),Z2590,Z2590⟩,Z3645⟩,⟨⟨(R u91 Z529 91),(R (R Z4990 u78 78) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5750,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R (R Z2770 u118 118) u125 125),(R Z3898 u78 78)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u121 Z2112 121),Z5834,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2947 57),(R Z4240 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4720,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),(R Z5261 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2427,(R Z6999 u28 28),Z2427,Z2427⟩,Z3430⟩,⟨⟨Z334,Z4874,Z334,Z334⟩,⟨(R u65 Z1692 65),(R Z5580 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z7641,Z2646,Z2646⟩,Z3739⟩,⟨⟨Z574,(R Z5020 u78 78),Z574,Z574⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,Z2830,Z4040⟩,⟨⟨(R Z806 u78 78),(R (R Z5145 u20 20) u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5859,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u121 Z3046 121),(R Z4428 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4759 u20 20) u84 84),Z141,Z141⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5283 u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2450,(R Z7192 u28 28),Z2450,Z2450⟩,Z3505⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4897,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1743,(R Z5638 u96 96),Z1743,Z1743⟩,Z2666,Z3818⟩,⟨⟨Z625,(R Z5039 u78 78),Z625,Z625⟩,⟨(R u7 Z1995 7),Z5791,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2860,(R (R (R Z4122 u20 20) u84 84) u86 86)⟩,⟨⟨Z864,(R (R Z5162 u20 20) u84 84),Z864,Z864⟩,⟨(R Z2238 u108 108),(R Z6738 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u62 (R u57 Z3125 57) 62),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u86 86),(R (R Z5182 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2318,(R Z6891 u28 28),Z2318,Z2318⟩,Z3322⟩,⟨⟨Z269,(R Z4816 u93 93),Z269,Z269⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5308 u86 86),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u121 Z2547 121),Z7334,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨(R u90 Z480 90),(R (R Z4926 u78 78) u86 86),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u100 Z1797 100),Z5732,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2735,Z3874⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5070 u20 20) u84 84) u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5817,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z2911,(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z4682,Z35,Z35⟩,⟨(R u7 Z1137 7),(R (R Z5233 u86 86) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2364 62),Z6934,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3388⟩,⟨⟨(R u71 Z321 71),Z4862,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1579 u27 27),(R Z5556 u93 93),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2610 u122 122),Z7510,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3661⟩,⟨⟨Z546,(R Z5005 u78 78),Z546,Z546⟩,⟨Z1874,Z5756,Z1874,Z1874⟩,(R u62 Z2780 62),(R Z3984 u86 86)⟩,⟨⟨Z758,(R (R (R Z5119 u20 20) u84 84) u96 96),Z758,Z758⟩,⟨(R u121 Z2121 121),Z5840,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4734 u78 78) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R Z5266 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2431,Z7056,Z2431,Z2431⟩,Z3446⟩,⟨⟨(R u7 Z339 7),Z4882,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1700 65),(R Z5606 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,(R Z7739 u28 28),Z2652,Z2652⟩,Z3756⟩,⟨⟨Z583,(R Z5026 u78 78),Z583,Z583⟩,⟨(R Z1945 u40 40),Z5773,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2848,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5149 u20 20) u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u44 Z2194 44),Z5865,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u121 Z3056 121),(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4763 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5287 u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2454,Z7204,Z2454,Z2454⟩,Z3522⟩,⟨⟨(R u1 Z398 1),Z4901,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1750 100),Z5709,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2677,Z3825⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5043 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5798,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z2866,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨Z917,(R (R Z5166 u20 20) u84 84),Z917,Z917⟩,⟨(R u44 Z2245 44),Z6761,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u62 Z3181 62),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R Z5187 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3352⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4831 u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u90 Z1436 90),(R Z5312 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2556,(R Z7361 u28 28),Z2556,Z2556⟩,Z3620⟩,⟨⟨(R Z488 u78 78),(R (R Z4931 u78 78) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u100 Z1847 100),Z5740,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2744,Z3878⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5821,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u57 Z2935 57),(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4700,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),(R (R Z5240 u86 86) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2401,Z6957,Z2401,Z2401⟩,Z3415⟩,⟨⟨(R u71 Z326 71),Z4866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1614,(R Z5562 u93 93),Z1614,Z1614⟩,⟨Z2619,(R Z7588 u28 28),Z2619,Z2619⟩,Z3677⟩,⟨⟨Z551,(R Z5011 u78 78),Z551,Z551⟩,⟨Z1897,Z5760,Z1897,Z1897⟩,(R u62 Z2787 62),Z4020⟩,⟨⟨Z772,(R (R (R Z5124 u20 20) u84 84) u96 96),Z772,Z772⟩,⟨(R u121 Z2128 121),Z5846,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3018,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4747 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,(R Z5271 u86 86),Z1197,Z1197⟩,⟨Z2437,Z7071,Z2437,Z2437⟩,Z3469⟩,⟨⟨(R u71 Z362 71),Z4886,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1712,(R Z5613 u96 96),Z1712,Z1712⟩,⟨Z2658,(R Z7757 u28 28),Z2658,Z2658⟩,Z3778⟩,⟨⟨(R Z595 u108 108),(R Z5030 u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u104 Z1951 104),Z5778,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2852,(R Z4084 u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5153 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2226,Z6029,Z2226,Z2226⟩,(R u121 (R u91 Z3060 91) 121),(R Z4464 u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z4767 u20 20) u84 84),Z194,Z194⟩,⟨(R u91 Z1372 91),(R Z5295 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z7255 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3547⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1755,Z5714,Z1755,Z1755⟩,(R (R Z2692 u20 20) u36 36),Z3830⟩,⟨⟨Z657,(R Z5050 u78 78),Z657,Z657⟩,⟨(R u71 Z2018 71),Z5802,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2873,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R Z943 u27 27),(R (R Z5170 u20 20) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u44 Z2252 44),(R Z6808 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3231,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4606,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5175 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6884,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3257⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4777 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1384 91),(R Z5300 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2512 57),Z7301,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595⟩,⟨⟨Z453,(R (R (R Z4914 u20 20) u78 78) u84 84),Z453,Z453⟩,⟨(R Z1788 u36 36),Z5721,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u100 Z2698 100),Z3860⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5062 u20 20) u84 84) u86 86),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5809,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z2878,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R (R Z5192 u20 20) u84 84),Z1088,Z1088⟩,⟨(R Z2347 u125 125),Z6905,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3372⟩,⟨⟨(R u7 Z308 7),Z4851,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1472 u30 30),(R Z5536 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2585,Z7441,Z2585,Z2585⟩,Z3641⟩,⟨⟨(R Z519 u27 27),(R (R Z4975 u78 78) u93 93),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5746,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R (R Z2766 u118 118) u125 125),Z3883⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,(R u57 Z2941 57),(R Z4228 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),(R Z5258 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2420,Z6976,Z2420,Z2420⟩,Z3425⟩,⟨⟨(R u71 Z331 71),Z4871,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1663 1),(R Z5574 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,(R Z7595 u28 28),Z2640,Z2640⟩,Z3733⟩,⟨⟨(R u44 Z561 44),(R Z5017 u78 78),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,Z2826,Z4034⟩,⟨⟨Z783,(R (R Z5141 u20 20) u84 84),Z783,Z783⟩,⟨Z2171,Z5856,Z2171,Z2171⟩,(R u57 Z3030 57),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5278 u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2446,(R Z7097 u28 28),Z2446,Z2446⟩,Z3500⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4892,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1738 u36 36),(R Z5632 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2663,Z3801⟩,⟨⟨Z609,(R Z5035 u78 78),Z609,Z609⟩,⟨(R u7 Z1990 7),Z5785,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2857,(R Z4112 u78 78)⟩,⟨⟨(R u65 Z853 65),(R (R Z5158 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2235,(R Z6411 u28 28),Z2235,Z2235⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R (R Z5179 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2304,Z6888,Z2304,Z2304⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z247,(R Z4781 u86 86),Z247,Z247⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5305 u86 86),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u121 Z2541 121),(R Z7322 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩,⟨⟨(R u90 Z469 90),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u100 Z1793 100),Z5726,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u100 Z2709 100),Z3866⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5814,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R (R Z2902 u40 40) u64 64),(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5229 u86 86) u93 93),Z1129,Z1129⟩,⟨(R u62 Z2358 62),Z6921,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3384⟩,⟨⟨(R u71 Z318 71),Z4858,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1569,(R Z5543 u93 93),Z1569,Z1569⟩,⟨Z2596,(R Z7451 u28 28),Z2596,Z2596⟩,Z3647⟩,⟨⟨(R u91 Z535 91),(R Z5002 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5753,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R Z2771 u125 125),(R Z3976 u78 78)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 Z2115 121),Z5836,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121),(R Z4241 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R Z5262 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2428,Z7010,Z2428,Z2428⟩,Z3441⟩,⟨⟨(R u7 Z335 7),Z4875,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1694 65),(R Z5583 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,(R Z7650 u28 28),Z2647,Z2647⟩,Z3741⟩,⟨⟨Z577,(R Z5021 u78 78),Z577,Z577⟩,⟨Z1931,Z5770,Z1931,Z1931⟩,Z2836,Z4042⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5146 u20 20) u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5860,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3047 121),(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4760 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5284 u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2451,Z7199,Z2451,Z2451⟩,Z3506⟩,⟨⟨Z387,Z4898,Z387,Z387⟩,⟨Z1744,(R Z5639 u96 96),Z1744,Z1744⟩,Z2667,Z3821⟩,⟨⟨Z638,(R Z5040 u78 78),Z638,Z638⟩,⟨(R u7 Z1996 7),Z5793,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2862,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩,⟨⟨(R u90 Z899 90),(R (R Z5163 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2239 u108 108),Z6746,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u62 (R u57 Z3129 57) 62),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4624,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5184 u20 20) u84 84),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2320,Z6892,Z2320,Z2320⟩,Z3326⟩,⟨⟨Z270,(R Z4817 u93 93),Z270,Z270⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5309 u86 86),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u121 Z2548 121),Z7337,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩,⟨⟨Z481,(R (R Z4927 u78 78) u86 86),Z481,Z481⟩,⟨(R u100 Z1799 100),Z5736,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2740,Z3875⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5071 u20 20) u84 84) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z2070 104),Z5818,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u104 Z2914 104),(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),(R (R Z5234 u86 86) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2365 62),Z6935,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3390⟩,⟨⟨(R u71 Z322 71),Z4863,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1597 91),(R Z5559 u93 93),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7520,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3663⟩,⟨⟨Z547,(R Z5006 u78 78),Z547,Z547⟩,⟨Z1879,Z5757,Z1879,Z1879⟩,(R u62 Z2781 62),(R Z3996 u93 93)⟩,⟨⟨Z761,(R (R (R Z5120 u20 20) u84 84) u96 96),Z761,Z761⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4252 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4740 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),(R Z5267 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2433,(R Z7058 u28 28),Z2433,Z2433⟩,Z3447⟩,⟨⟨(R u7 Z340 7),Z4883,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1701 65),(R Z5608 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z7751 u28 28),Z2655,Z2655⟩,Z3759⟩,⟨⟨Z589,(R Z5027 u78 78),Z589,Z589⟩,⟨(R Z1948 u40 40),Z5774,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2849,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨Z811,(R (R Z5150 u20 20) u84 84),Z811,Z811⟩,⟨(R u44 Z2196 44),Z5868,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u121 (R u91 Z3057 91) 121),(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4764 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u90 Z1328 90),(R Z5289 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2455 44),(R Z7217 u28 28),(R u44 Z2455 44),(R u44 Z2455 44)⟩,Z3528⟩,⟨⟨(R u65 Z415 65),Z4902,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1752 100),Z5710,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2689 u20 20) u36 36),Z3826⟩,⟨⟨(R Z651 u93 93),(R Z5044 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5799,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z2868,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5167 u20 20) u84 84),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u44 Z2246 44),Z6762,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u62 Z3191 62),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4636,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5188 u20 20) u84 84),Z1079,Z1079⟩,⟨(R (R Z2342 u110 110) u125 125),Z6898,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3353⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4832 u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1461,(R (R Z5511 u93 93) u96 96),Z1461,Z1461⟩,⟨Z2560,(R Z7413 u28 28),Z2560,Z2560⟩,Z3632⟩,⟨⟨(R Z514 u27 27),(R (R Z4933 u78 78) u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u100 Z1848 100),Z5741,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2757,Z3879⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5822,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u57 Z2936 57),(R (R Z4200 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4702,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),(R (R Z5241 u86 86) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2402,(R Z6961 u28 28),Z2402,Z2402⟩,Z3417⟩,⟨⟨(R u71 Z327 71),Z4867,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5563 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z7589 u28 28),Z2620,Z2620⟩,Z3708⟩,⟨⟨(R u44 Z553 44),(R Z5012 u78 78),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1899,Z5761,Z1899,Z1899⟩,(R u62 Z2789 62),Z4026⟩,⟨⟨Z774,(R (R (R Z5125 u20 20) u84 84) u96 96),Z774,Z774⟩,⟨Z2131,Z5850,Z2131,Z2131⟩,(R u57 Z3019 57),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4749 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5273 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2439,(R Z7072 u28 28),Z2439,Z2439⟩,Z3470⟩,⟨⟨(R u71 Z363 71),Z4887,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1729,(R Z5614 u96 96),Z1729,Z1729⟩,⟨Z2659,(R Z7766 u28 28),Z2659,Z2659⟩,Z3780⟩,⟨⟨(R Z596 u108 108),(R Z5031 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u104 Z1954 104),Z5781,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2853,(R Z4092 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5154 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2228,Z6031,Z2228,Z2228⟩,Z3071,Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4771 u86 86) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1373 91),(R Z5296 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u104 Z2489 104),Z7272,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3550⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1757,Z5715,Z1757,Z1757⟩,Z2693,Z3832⟩,⟨⟨Z663,(R Z5051 u78 78),Z663,Z663⟩,⟨(R u71 Z2019 71),Z5803,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2874,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u91 Z954 91),(R (R Z5171 u20 20) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u44 Z2254 44),Z6823,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3232 u64 64),Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4608,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,(R (R Z5176 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6885,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4778 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1385 91),(R Z5301 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2518 57),Z7305,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4915 u20 20) u78 78) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1789 u36 36),Z5722,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u100 Z2700 100),Z3861⟩,⟨⟨Z705,(R (R (R Z5063 u20 20) u84 84) u86 86),Z705,Z705⟩,⟨(R u104 Z2058 104),Z5810,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2885,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5222 u86 86) u93 93) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u62 Z2351 62),Z6906,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3373⟩,⟨⟨(R u7 Z315 7),Z4852,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1553,(R Z5538 u93 93),Z1553,Z1553⟩,⟨Z2586,Z7442,Z2586,Z2586⟩,Z3642⟩,⟨⟨(R u91 Z522 91),(R (R Z4985 u78 78) u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5747,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R (R Z2767 u118 118) u125 125),Z3885⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2089 57),Z5829,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2942 57),(R Z4232 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4714,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),(R Z5259 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2423,Z6980,Z2423,Z2423⟩,Z3427⟩,⟨⟨(R u71 Z332 71),Z4872,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1666 1),(R Z5575 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R Z7596 u28 28),Z2642,Z2642⟩,Z3735⟩,⟨⟨(R u44 Z564 44),(R Z5018 u78 78),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1920,Z5767,Z1920,Z1920⟩,Z2827,Z4036⟩,⟨⟨Z791,(R (R Z5142 u20 20) u84 84),Z791,Z791⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5857,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u57 Z3032 57),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4757 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5279 u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2448,Z7112,Z2448,Z2448⟩,Z3501⟩,⟨⟨(R u71 Z368 71),Z4893,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u100 Z1740 100),(R Z5636 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2664,Z3803⟩,⟨⟨Z620,(R Z5036 u78 78),Z620,Z620⟩,⟨(R u7 Z1992 7),Z5786,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2858,(R Z4116 u78 78)⟩,⟨⟨(R u65 Z856 65),(R (R Z5159 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2236 u108 108),Z6527,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3121 u108 108) u122 122),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4616,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1062,(R (R Z5180 u20 20) u84 84),Z1062,Z1062⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,(R Z3263 u125 125)⟩,⟨⟨Z267,(R Z4782 u86 86),Z267,Z267⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5306 u86 86),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u121 Z2542 121),Z7332,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨Z470,(R (R (R Z4920 u20 20) u78 78) u84 84),Z470,Z470⟩,⟨(R u100 Z1794 100),Z5728,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2714 u84 84),Z3868⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5815,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R (R Z2904 u40 40) u64 64),(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4678,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R (R Z5231 u86 86) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2360 62),(R Z6922 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3385⟩,⟨⟨(R u71 Z319 71),Z4859,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1574 u27 27),(R Z5549 u93 93),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7491 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3649⟩,⟨⟨(R u91 Z538 91),(R Z5003 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,(R u62 Z2774 62),(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z2117 121),Z5837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121),(R Z4242 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4728,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),(R Z5264 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2429,(R Z7043 u28 28),Z2429,Z2429⟩,Z3443⟩,⟨⟨(R u7 Z336 7),Z4876,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1695 65),(R Z5586 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,Z7654,Z2649,Z2649⟩,Z3750⟩,⟨⟨Z578,(R Z5022 u78 78),Z578,Z578⟩,⟨Z1934,Z5771,Z1934,Z1934⟩,Z2838,Z4044⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5147 u20 20) u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5861,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u121 (R u91 Z3048 91) 121),(R Z4436 u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4761 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1253 57),(R Z5285 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2452,Z7200,Z2452,Z2452⟩,Z3517⟩,⟨⟨(R u1 Z389 1),Z4899,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1746,(R Z5640 u96 96),Z1746,Z1746⟩,Z2668,Z3823⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5041 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u7 Z1997 7),Z5794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2863,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u90 Z910 90),(R (R Z5164 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2240 u108 108),Z6753,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u62 (R u57 Z3130 57) 62),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4626,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5185 u20 20) u84 84),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,Z3335⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4828 u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5310 u86 86),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u121 Z2550 121),(R Z7356 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3618⟩,⟨⟨(R u90 Z482 90),(R (R Z4929 u78 78) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,Z2741,Z3876⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5072 u20 20) u84 84) u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z2071 104),Z5819,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u104 Z2923 104),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),(R (R Z5236 u86 86) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2367 62),(R Z6936 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3412⟩,⟨⟨(R u71 Z324 71),Z4864,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1598 91),(R Z5560 u93 93),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7568 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3670⟩,⟨⟨Z548,(R Z5008 u78 78),Z548,Z548⟩,⟨Z1893,Z5758,Z1893,Z1893⟩,(R u62 Z2783 62),Z4008⟩,⟨⟨Z770,(R (R (R Z5121 u20 20) u84 84) u96 96),Z770,Z770⟩,⟨(R u121 Z2125 121),Z5842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4372 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4743 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,(R Z5268 u86 86),Z1177,Z1177⟩,⟨Z2434,Z7062,Z2434,Z2434⟩,Z3456⟩,⟨⟨(R u7 Z342 7),Z4884,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1703 65),(R Z5610 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z7752 u28 28),Z2656,Z2656⟩,Z3763⟩,⟨⟨Z593,(R Z5028 u78 78),Z593,Z593⟩,⟨Z1949,Z5776,Z1949,Z1949⟩,Z2850,(R (R Z4072 u78 78) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z5151 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z2198 44),Z5869,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u121 Z3058 121),(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4765 u20 20) u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5292 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u44 Z2461 44),Z7227,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3531⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1753 100),Z5711,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2690 u20 20) u36 36),Z3827⟩,⟨⟨Z653,(R Z5045 u78 78),Z653,Z653⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5800,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2869,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),(R (R Z5168 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z2248 44),(R Z6783 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4640,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1080,(R (R Z5189 u20 20) u84 84),Z1080,Z1080⟩,⟨(R (R Z2344 u110 110) u125 125),Z6899,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3355⟩,⟨⟨(R u7 Z304 7),(R Z4836 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1469 u30 30),(R (R Z5513 u93 93) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2576,Z7423,Z2576,Z2576⟩,Z3633⟩,⟨⟨Z515,(R (R Z4934 u78 78) u86 86),Z515,Z515⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5742,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z2758,Z3880⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5825,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u57 Z2938 57),(R (R Z4204 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4706,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),(R (R Z5243 u86 86) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2404,Z6971,Z2404,Z2404⟩,Z3420⟩,⟨⟨(R u71 Z328 71),Z4868,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5564 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z7590 u28 28),Z2623,Z2623⟩,Z3713⟩,⟨⟨(R u44 Z555 44),(R Z5013 u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1902,Z5763,Z1902,Z1902⟩,(R u62 Z2790 62),Z4028⟩,⟨⟨Z777,(R (R (R Z5126 u20 20) u84 84) u96 96),Z777,Z777⟩,⟨Z2136,Z5851,Z2136,Z2136⟩,(R u57 Z3020 57),(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4750 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5274 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2440,Z7076,Z2440,Z2440⟩,Z3471⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4888,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1734 u36 36),(R Z5615 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2660,(R Z7768 u28 28),Z2660,Z2660⟩,Z3789⟩,⟨⟨(R Z597 u108 108),(R Z5032 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u104 Z1963 104),Z5782,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2854,(R Z4096 u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R Z5155 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2232,Z6095,Z2232,Z2232⟩,(R (R Z3093 u28 28) u64 64),Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4773 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1375 91),(R Z5297 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7295,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3589⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1763,Z5716,Z1763,Z1763⟩,Z2694,Z3854⟩,⟨⟨(R Z675 u30 30),(R Z5052 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u71 Z2021 71),Z5804,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2875,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u91 Z958 91),(R (R Z5172 u20 20) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u44 Z2255 44),(R Z6841 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R Z3233 u64 64),Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R (R Z5177 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6886,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4779 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1386 91),(R Z5302 u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 Z2535 121),Z7308,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨Z462,(R (R (R Z4916 u20 20) u78 78) u84 84),Z462,Z462⟩,⟨(R Z1790 u36 36),Z5724,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u100 Z2704 100),Z3862⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z2059 104),Z5811,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R (R Z2899 u40 40) u64 64),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4660,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R (R Z5224 u86 86) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u62 Z2354 62),Z6918,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3375⟩,⟨⟨(R u7 Z316 7),Z4853,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1557,(R Z5541 u93 93),Z1557,Z1557⟩,⟨Z2589,Z7443,Z2589,Z2589⟩,Z3644⟩,⟨⟨(R u91 Z525 91),(R (R Z4989 u78 78) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u100 Z1860 100),Z5748,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R Z2769 u118 118) u125 125),Z3886⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2095 57),Z5832,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57),(R Z4236 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),(R Z5260 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2426,Z6990,Z2426,Z2426⟩,Z3428⟩,⟨⟨(R u71 Z333 71),Z4873,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1672 1),(R Z5576 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R Z7633 u28 28),Z2643,Z2643⟩,Z3738⟩,⟨⟨Z573,(R Z5019 u78 78),Z573,Z573⟩,⟨Z1923,Z5768,Z1923,Z1923⟩,Z2828,Z4038⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5143 u20 20) u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5858,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R u121 Z3045 121),(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4758 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5282 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2449,(R Z7135 u28 28),Z2449,Z2449⟩,Z3503⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4896,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u100 Z1741 100),(R Z5637 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2665,Z3806⟩,⟨⟨Z621,(R Z5038 u78 78),Z621,Z621⟩,⟨(R u7 Z1993 7),Z5790,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2859,(R Z4120 u78 78)⟩,⟨⟨(R Z859 u89 89),(R (R Z5160 u20 20) u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z2237 u108 108),Z6713,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5181 u20 20) u84 84),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2316,Z6890,Z2316,Z2316⟩,Z3318⟩,⟨⟨Z268,(R Z4783 u86 86),Z268,Z268⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5307 u86 86),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u121 Z2544 121),(R Z7333 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u100 Z1796 100),Z5730,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2719,Z3873⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5069 u20 20) u84 84) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5816,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u104 Z2910 104),(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),(R (R Z5232 u86 86) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2362 62),Z6926,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3386⟩,⟨⟨(R u71 Z320 71),Z4861,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1578 u27 27),(R Z5550 u93 93),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7502 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3651⟩,⟨⟨Z541,(R Z5004 u78 78),Z541,Z541⟩,⟨Z1873,Z5755,Z1873,Z1873⟩,(R u62 Z2777 62),(R (R Z3980 u20 20) u84 84)⟩,⟨⟨Z754,(R (R (R Z5118 u20 20) u84 84) u96 96),Z754,Z754⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2961 121),(R Z4244 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4733 u20 20) u78 78) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),(R Z5265 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2430,Z7051,Z2430,Z2430⟩,Z3445⟩,⟨⟨(R u7 Z337 7),Z4879,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1698 65),(R Z5602 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z7695 u28 28),Z2651,Z2651⟩,Z3754⟩,⟨⟨Z580,(R Z5023 u78 78),Z580,Z580⟩,⟨Z1943,Z5772,Z1943,Z1943⟩,Z2847,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨(R Z809 u96 96),(R (R Z5148 u20 20) u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,(R u121 Z3055 121),(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4762 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5286 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2453,Z7203,Z2453,Z2453⟩,Z3519⟩,⟨⟨(R u1 Z392 1),Z4900,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1749 100),(R Z5642 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2671,Z3824⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5042 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5796,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z2865,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5165 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u44 Z2243 44),(R Z6754 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u62 (R u57 Z3131 57) 62),Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u93 93),(R (R Z5186 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2334,Z6894,Z2334,Z2334⟩,Z3351⟩,⟨⟨(R Z295 u78 78),(R Z4829 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1430 91),(R Z5311 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2551 121),(R Z7360 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩,⟨⟨(R u90 Z486 90),(R (R Z4930 u78 78) u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5739,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2743,Z3877⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z2072 104),Z5820,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4698,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R (R Z5237 u86 86) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2368 62),Z6940,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3413⟩,⟨⟨(R u71 Z325 71),Z4865,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5561 u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2613,(R Z7578 u28 28),Z2613,Z2613⟩,Z3675⟩,⟨⟨(R u44 Z550 44),(R Z5010 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,(R u62 Z2786 62),Z4012⟩,⟨⟨Z771,(R (R (R Z5122 u20 20) u84 84) u96 96),Z771,Z771⟩,⟨(R u121 Z2126 121),Z5845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4745 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5270 u86 86),Z1182,Z1182⟩,⟨Z2435,Z7070,Z2435,Z2435⟩,Z3458⟩,⟨⟨(R u71 Z361 71),Z4885,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1704 65),(R Z5612 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z7753 u28 28),Z2657,Z2657⟩,Z3776⟩,⟨⟨(R Z594 u108 108),(R Z5029 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1950 u40 40),Z5777,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2851,(R Z4080 u78 78)⟩,⟨⟨(R u1 Z817 1),(R (R Z5152 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2207,Z5871,Z2207,Z2207⟩,(R u121 (R u91 Z3059 91) 121),(R Z4460 u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4766 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5293 u86 86),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u44 Z2467 44),(R Z7254 u28 28),(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3545⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1754 100),Z5713,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2691 u20 20) u36 36),Z3829⟩,⟨⟨Z654,(R Z5048 u78 78),Z654,Z654⟩,⟨(R u71 Z2016 71),Z5801,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2872,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R Z5169 u20 20) u84 84),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u44 Z2249 44),Z6791,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3211,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5190 u20 20) u84 84),Z1082,Z1082⟩,⟨(R (R Z2345 u110 110) u125 125),Z6900,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3357⟩,⟨⟨(R u7 Z305 7),(R Z4837 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1470 u30 30),(R (R Z5520 u93 93) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2581,Z7428,Z2581,Z2581⟩,Z3635⟩,⟨⟨(R Z517 u27 27),(R (R Z4935 u78 78) u86 86),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5744,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2761,Z3881⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 Z2076 104),Z5826,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u57 Z2939 57),(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R (R Z5244 u86 86) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2407,(R Z6972 u28 28),Z2407,Z2407⟩,Z3422⟩,⟨⟨(R u71 Z329 71),Z4869,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5565 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7591 u28 28),Z2632,Z2632⟩,Z3725⟩,⟨⟨Z557,(R Z5014 u78 78),Z557,Z557⟩,⟨Z1905,Z5764,Z1905,Z1905⟩,(R u62 Z2792 62),Z4030⟩,⟨⟨Z779,(R (R Z5138 u20 20) u84 84),Z779,Z779⟩,⟨(R u44 Z2151 44),Z5852,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u57 Z3021 57),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5275 u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2441,Z7080,Z2441,Z2441⟩,Z3472⟩,⟨⟨(R u71 Z365 71),Z4890,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1735 u36 36),(R Z5623 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2661,Z3799⟩,⟨⟨(R Z598 u108 108),(R Z5033 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5783,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2855,(R Z4100 u78 78)⟩,⟨⟨(R u65 Z847 65),(R (R Z5156 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2233,Z6341,Z2233,Z2233⟩,(R (R (R Z3118 u108 108) u122 122) u128 128),Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4774 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1376 91),(R Z5298 u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2507,Z7296,Z2507,Z2507⟩,Z3591⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4912 u20 20) u78 78) u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1765,Z5717,Z1765,Z1765⟩,(R u100 Z2695 100),Z3858⟩,⟨⟨(R Z676 u30 30),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u71 Z2022 71),Z5806,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2876,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R u91 Z961 91),(R (R Z5173 u20 20) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u44 Z2258 44),(R Z6846 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R Z3234 u64 64),Z4598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24936 ok24936)
