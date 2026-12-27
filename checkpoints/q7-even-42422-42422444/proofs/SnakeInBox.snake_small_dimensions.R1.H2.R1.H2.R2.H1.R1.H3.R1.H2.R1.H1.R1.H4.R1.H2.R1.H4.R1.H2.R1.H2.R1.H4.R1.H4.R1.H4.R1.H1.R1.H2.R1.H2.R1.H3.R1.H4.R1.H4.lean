import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s37495 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260783) (lf 90117) (lf 90117)) (node (lf 125355601207458) (lf 1116985074618105896) (lf 125355601207458) (lf 125355601207458)) (node (lf 114912724033677) (lf 9371981917422762115126) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870067985174806694) (lf 7674701293364533772296) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 112155286667275) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 136347495333932) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 1080983764853276744) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 7305766414088694906892) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 112155286781963) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 1144014369366392884) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 8412697198885266473044) (lf 16711885015) (lf 16711885015)) (node (lf 140203706269886) (lf 7674611231267590848538) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10403094669) (lf 1008926172627337306) (lf 10403094669) (lf 10403094669)) (node (lf 125907840311491) (lf 1053968763756265524) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 9371999951612480929882) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 7674728331454972461094) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 954855485617012776) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449862223) (lf 1144026463994478650) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 4832264199) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 963882476215304236) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 1144050653250650184) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 8191093040436098662420) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 117656804573256) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115755) (lf 128649974579252) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060489244826) (lf 8634112170965712289876) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195149) (lf 7231916398394055458848) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1026943869671735392) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 1080963973643714614) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 9150666047623862812768) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7674737340853250474026) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 9060286475) (lf 2483200005) (lf 2483200005)) (node (lf 3288670247) (lf 9150539916047970631720) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418185) (lf 1117018059967332410) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 8781325796003048243212) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 125353386082356) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 1008923970718318636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 8265123241897275113548) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 7010510428015306260502) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429905047) (lf 1008918476045942860) (lf 14429905047) (lf 14429905047)) (node (lf 139650796011694) (lf 1026937269984591924) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825364451359) (lf 9371927891819419615318) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 6494001601647080685604) (lf 3195163) (lf 3195163))) (node (node (lf 1297089471455674384) (lf 1117018061242564708) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 48933166948361) (lf 8412670160794827784246) (lf 48933166948361) (lf 48933166948361)) (node (lf 195719848542244) (lf 9150666053121420951658) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244369) (lf 8191327243009885143088) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 1026913083346157608) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 9371954888128416448552) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1008921229322190992) (lf 1008922871206674504) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203907735783) (lf 6272631652368769122316) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436219409) (lf 139646432870411) (lf 5436219409) (lf 5436219409)) (node (lf 3557187621) (lf 1117019159478976556) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348821) (lf 9150621000632472748108) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130777) (lf 7674737329858134196246) (lf 16712130777) (lf 16712130777))) (node (node (lf 972865490509791368) (lf 1117009265149542484) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161584323) (lf 1035947767908483124) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612375) (lf 9372026971011221946454) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309863) (lf 8781532974780047196196) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 981877083783659560) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 8634058111277509328950) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911075) (lf 7231862342004387381256) (lf 16040911075) (lf 16040911075)) (node (lf 3514795) (lf 8191246189211708604484) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 125355601207428) (lf 7896026211044618059816) (lf 125355601207428) (lf 125355601207428)) (node (lf 112713499443340) (lf 9372026953419035902006) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712081639) (lf 7969876220142187741192) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155211) (lf 119852807585803) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1008906378532012076) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 1035951066443415624) (lf 5704933397) (lf 5704933397)) (node (lf 1657386792661942320) (lf 8191210129628363997196) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 119852807700491) (lf 10403111059) (lf 10403111059)) (node (lf 1107986125593821334) (lf 123151745237044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711950553) (lf 9150566961834990714964) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 7453277323980437848090) (lf 3195139) (lf 3195139))) (node (node (lf 1319061) (lf 1053962168632688730) (lf 1319061) (lf 1319061)) (node (lf 125907840311429) (lf 1080992560946430004) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738332016672) (lf 8486529217773582450784) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359035) (lf 7969885243834116915238) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 1053934678895558696) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040730831) (lf 981902372551442490) (lf 16040730831) (lf 16040730831)) (node (lf 1630363545429098538) (lf 7010429357724455305228) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 112159246352436) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 1117004865827602476) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 8412670172889455689804) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023603) (lf 7969885233938512265236) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 126452897726536) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371814563866) (lf 954875276826345524) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794715) (lf 8855491114249139077204) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 7231979448788838760480) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1080987063388209163) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 981884780365283382) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772459235) (lf 8855473108646722584676) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 8781587021274110623786) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 92368305291304) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 8855401018067335692328) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843385361) (lf 1144040757645852730) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897103) (lf 6493947545257412608012) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 126450682724363) (lf 1695903) (lf 1695903)) (node (lf 131953275027624) (lf 1008926169741606956) (lf 131953275027624) (lf 131953275027624)) (node (lf 122609976631447) (lf 9150566957436944203852) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800375) (lf 8191102048734865047574) (lf 17114800375) (lf 17114800375))) (node (node (lf 7896026205551422750854) (lf 1144026463994478603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1144019320927797406) (lf 1117009263874179124) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424395685918) (lf 8855446079352376918102) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522847) (lf 7231889378995314442276) (lf 3522847) (lf 3522847))) (node (node (lf 1319057) (lf 1117021359509012586) (lf 1319057) (lf 1319057)) (node (lf 12101460473106039095304) (lf 9150539923744552026166) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 125909316706469) (lf 7010438362724686807048) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 7674737351848366751806) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 1053934680841994280) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 9150666016837537234984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 1080980466318344264) (lf 1728595) (lf 1728595)) (node (lf 131407411994831) (lf 7010510422517748121612) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940557) (lf 963870384875814966) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 100059450884148) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 9371999943915899535436) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 8781587010278994346006) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118757994430600) (lf 981902375839809622) (lf 118757994430600) (lf 118757994430600)) (node (lf 15235342531) (lf 1144034160575987764) (lf 15235342531) (lf 15235342531)) (node (lf 140202699579599) (lf 8634085152666482901082) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244331) (lf 8191327236412815376420) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 819747494782468136) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 8412724203990356328502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 7010510420318724866056) (lf 16040911047) (lf 16040911047)) (node (lf 3457381) (lf 8781650085962545086532) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 8486322021404397453352) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 131948912115770) (lf 5436465223) (lf 5436465223)) (node (lf 16175112361) (lf 8191246156226359771144) (lf 16175112361) (lf 16175112361))) (node (node (lf 1155085) (lf 128649974349835) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 123151745237036) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 1144037459110920264) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507191877809) (lf 7969885229540465754124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 128649974464523) (lf 14161240211) (lf 14161240211)) (node (lf 3691421737) (lf 136347495383092) (lf 3691421737) (lf 3691421737)) (node (lf 6107521051) (lf 8855446078252865290324) (lf 6107521051) (lf 6107521051)) (node (lf 3482023) (lf 8191210137324945391642) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1080983766665396314) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 1144046255204073524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709622460577) (lf 9371972933313251541088) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506491) (lf 8781587019075087368230) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 9150503887250951602216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972615) (lf 1144031961552699450) (lf 14966972615) (lf 14966972615)) (node (lf 131407411962027) (lf 7674512144379207122956) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187979) (lf 116553870114827) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1008922871206674476) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 9150539935839179931724) (lf 65426780905495) (lf 65426780905495)) (node (lf 135255098540210) (lf 8191327227616722354196) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10256777031044682629126) (lf 131950724382792) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341883) (lf 1035940071326974004) (lf 8523341883) (lf 8523341883)) (node (lf 794701) (lf 9372026969911710318676) (lf 794701) (lf 794701)) (node (lf 3195157) (lf 8191210140623480274976) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 1117015862219309152) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1116992771199664182) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007363) (lf 9150639028225121796196) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 8191210149419573297200) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 92368037019688) (lf 13221601413) (lf 13221601413)) (node (lf 11342766245) (lf 8486484150990983086120) (lf 11342766245) (lf 11342766245)) (node (lf 123709085573325) (lf 954875276826345544) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 8191048000041778364428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 128649974415371) (lf 1140957193) (lf 1140957193)) (node (lf 131953274978448) (lf 1026943867054456876) (lf 131953274978448) (lf 131953274978448)) (node (lf 135804653068439) (lf 8634085144969901506636) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 7305766419586253045782) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805764233) (lf 1008922874092453972) (lf 10805764233) (lf 10805764233)) (node (lf 401441) (lf 1026938369496236084) (lf 401441) (lf 401441)) (node (lf 140202833862875) (lf 9371972927815693402198) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 7231916400593078714404) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 1144046255204073483) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 8412679167994082541622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808365607) (lf 7969669054559328321544) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 7969903271426765963326) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 1116985075625295912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95668988559498) (lf 116553870114860) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 1008923970718318664) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452495) (lf 7305676342096147333132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879587985) (lf 1080963975187660854) (lf 11879587985) (lf 11879587985)) (node (lf 3691307031) (lf 963870381587218484) (lf 3691307031) (lf 3691307031)) (node (lf 66526426865737) (lf 8043744303011894837332) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884494345342271550) (lf 7453205266386399789082) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 85232590957989897410068490) (lf 1080981567373705302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 1080987063388209204) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161194654) (lf 8855464095949909688410) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3391789) (lf 7305703377987562766374) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 954855485616848936) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 9150593966940080570422) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 8191102041038283653128) (lf 15503777959) (lf 15503777959)) (node (lf 3424615) (lf 8781587036667273412678) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 954855485616898088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 981896874993221690) (lf 6375989323) (lf 6375989323)) (node (lf 131956832239784) (lf 8191327221019652587528) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 918813498284261508) (lf 100064618266676) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228243495) (lf 116553870278700) (lf 4228243495) (lf 4228243495)) (node (lf 972894631594852500) (lf 1144040757645852744) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974931) (lf 8191291194421656813580) (lf 974931) (lf 974931))) (node (node (lf 1243022085866012676) (lf 139646432919563) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 434217) (lf 119852807815220) (lf 434217) (lf 434217)) (node (lf 122610245066907) (lf 8634103163766457532500) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 8191327230915257237530) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 1144034160575987723) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 981884780365168694) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709957996704) (lf 9371981940512506298464) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473729) (lf 7674701312056231444522) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 8412670153098246389800) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 1035951066443415610) (lf 1712209) (lf 1712209)) (node (lf 130857656139946) (lf 6051207673089068548108) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695889) (lf 119855827861556) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 1080980466318344236) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215052822) (lf 8486466156383682871372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 7010483406417541988374) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 139646433034251) (lf 12282159251) (lf 12282159251)) (node (lf 96114251522628260181950494) (lf 1144026463994478644) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 8486484176279750525014) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7674737335355692335136) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1035953265466703883) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 9150503894947532996662) (lf 44535120453641) (lf 44535120453641)) (node (lf 8634112179769926238370) (lf 9372063007504822370404) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260747) (lf 7674737344151785357360) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7231862348606289805445) (lf 1008898684568207400) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 8486511172588747358248) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085556881) (lf 1080976068271767624) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090855) (lf 6493974566855176880140) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473609) (lf 136348502523956) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 1144037459110920236) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 8486529206778466173004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 8781505945485701529622) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942549) (lf 1053958870097805396) (lf 14563942549) (lf 14563942549)) (node (lf 5033730115) (lf 1117010363385823284) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 8855491115348650704982) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162407) (lf 7969849213937586257956) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 819747494782402600) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 9371909859828724056118) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400242012121219142) (lf 7305631303900850290696) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277151) (lf 8191327250706466537534) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11342520453) (lf 1144006673658003496) (lf 11342520453) (lf 11342520453)) (node (lf 26941055131685) (lf 125351036878892) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 1008926169741606984) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 7305703363693911605260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1035927976698888244) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043093) (lf 8634040113371674230868) (lf 136903762043093) (lf 136903762043093)) (node (lf 140203773386943) (lf 7010528444612839030810) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 981871590588432522) (lf 1117010363385823243) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734143692805) (lf 1053967664244621364) (lf 46734143692805) (lf 46734143692805)) (node (lf 1843297) (lf 9150621008329054142554) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7674701309857208188966) (lf 3178801) (lf 3178801))) (node (node (lf 88255274378863047984037892) (lf 1026913080728518696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167947789) (lf 9150611981338590085174) (lf 5167947789) (lf 5167947789)) (node (lf 135805726941383) (lf 7674638242969750470664) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441003) (lf 8191327257303536304202) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1026913085091496068) (lf 1144006672784982056) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114362968260804) (lf 8855491097756464660534) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175128805) (lf 7969849198544423469064) (lf 16175128805) (lf 16175128805))) (node (node (lf 221195) (lf 116553870049291) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 139646432870444) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8043744303020015894674) (lf 1117012562409111624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856716849) (lf 7453340366678639755276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570256915) (lf 116553870163979) (lf 5570256915) (lf 5570256915)) (node (lf 855784546461073558) (lf 4832313396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930389) (lf 8486484175180238897236) (lf 136904298930389) (lf 136904298930389)) (node (lf 1148553160883421374) (lf 7969759136447480545306) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1269909) (lf 1026940571136852058) (lf 1269909) (lf 1269909)) (node (lf 125908377182403) (lf 1080990361923141684) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332689952801) (lf 9150666044325327929434) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 8191237165519779430438) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 981877083783888936) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448523) (lf 963886874261880890) (lf 14027448523) (lf 14027448523)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253963) (lf 9060286516) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 981896874993221676) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 7896161338824648720460) (lf 52232775720983) (lf 52232775720983)) (node (lf 1666396739890462770) (lf 7305676346494193844244) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220741) (lf 123154362794056) (lf 1220741) (lf 1220741)) (node (lf 34638576050203) (lf 131948912115764) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 8855473099850629562452) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293453) (lf 7305703374689027883040) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1116992771199549494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 9372026976508780085344) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7969885246033140170794) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 92368305225768) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 9371900844932887904296) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 1144039658134208570) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 5903651734897633214476) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 125351036878859) (lf 1433735) (lf 1433735)) (node (lf 132503030849705) (lf 1080981565829988396) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415303) (lf 8486484170782192386124) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 7305658333195195957270) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 1026932874287022156) (lf 100615985488019) (lf 100615985488019)) (node (lf 139650796011678) (lf 1035944469373550644) (lf 139650796011678) (lf 139650796011678)) (node (lf 69825364418591) (lf 8412724221582542372950) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315))) (node (node (lf 1319071) (lf 1080990363466727526) (lf 1319071) (lf 1319071)) (node (lf 48933703852041) (lf 8486457137089800208438) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603336999258325028) (lf 9372063010803357253738) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 7305793463174249873470) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 1035920282332479528) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 9150611973642008690728) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118928) (lf 1026937269984591944) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203907735759) (lf 7305649320498383061004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731940489) (lf 100059450884107) (lf 9731940489) (lf 9731940489)) (node (lf 3557187605) (lf 1117021358502264876) (lf 3557187605) (lf 3557187605)) (node (lf 48934106603593) (lf 9371981929517390020684) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712122584) (lf 7969885235038023893014) (lf 16712122584) (lf 16712122584))) (node (node (lf 118757994446996) (lf 1144030862645379156) (lf 118757994446996) (lf 118757994446996)) (node (lf 15235326147) (lf 1053962166686400564) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099679) (lf 9372062999808240975958) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326247) (lf 7674737337554715590692) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 1008898681950535720) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 8855419040162426601526) (lf 129207314800843) (lf 129207314800843)) (node (lf 15504007367) (lf 7305649318299359805448) (lf 15504007367) (lf 15504007367)) (node (lf 3375461) (lf 7969930296323065118788) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8043600163634562908200) (lf 1368103) (lf 1368103)) (node (lf 114362968211596) (lf 9372062982216054931510) (lf 114362968211596) (lf 114362968211596)) (node (lf 16175128745) (lf 8781532959386884407304) (lf 16175128745) (lf 16175128745))) (node (node (lf 1269899) (lf 119856096297004) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1116992771199516716) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1053965465221333064) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723467824) (lf 8781505939988143390732) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12013723795) (lf 119856096297018) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 125351036928052) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454570708) (lf 8412724220483030745172) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3252619) (lf 7674638252865355120666) (lf 3252619) (lf 3252619))) (node (node (lf 1319053) (lf 1053962168901124186) (lf 1319053) (lf 1319053)) (node (lf 125908377182341) (lf 1117021358502264884) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179345) (lf 8634103170363527299168) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 8191246172719034187814) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 1116985074618269736) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 1008923970718318650) (lf 13893198023) (lf 13893198023)) (node (lf 1630363545428901930) (lf 7231790286609372577804) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 112155286732811) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1144026463994478636) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 8486457149184428113996) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 7674755343157132083220) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 128651921014856) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 981896874993221684) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745557) (lf 9150639019429028773972) (lf 745557) (lf 745557)) (node (lf 3260687) (lf 7305766425083811184672) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 1117015860944044039) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575395639430) (lf 1026920777310076982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369789635) (lf 9150621013826612281444) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7231979457584931782704) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 819747500218302504) (lf 11074084997) (lf 11074084997)) (node (lf 2751766537) (lf 9150548923247225389096) (lf 2751766537) (lf 2751766537)) (node (lf 101553310987325458780586000) (lf 1117021358502264890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826572574767) (lf 7305604284502109274124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695919) (lf 126453166161972) (lf 1695919) (lf 1695919)) (node (lf 1080961229026295952) (lf 1026940568519524396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118211661586583) (lf 9371927886321861476428) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 6494019608349008805910) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764245) (lf 963886877550231636) (lf 10805764245) (lf 10805764245)) (node (lf 516145) (lf 1144030862041055284) (lf 516145) (lf 516145)) (node (lf 105785658223678075989245982) (lf 9150593984532266614870) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 7305676355290286866468) (lf 3178785) (lf 3178785))) (node (node (lf 1843361) (lf 1117021359777448042) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 7231799291609604079624) (lf 15369543845) (lf 15369543845)) (node (lf 3408215) (lf 7969885257028256448574) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 1053934681110429736) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 9372062974519473537064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1117009263874179144) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 7231871351402665394188) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715081) (lf 1008906381149601846) (lf 10805715081) (lf 10805715081)) (node (lf 3691405351) (lf 100060390408244) (lf 3691405351) (lf 3691405351)) (node (lf 66526426882121) (lf 9150666036628746534988) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 8191327228716233981974) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269787) (lf 1008923973335646294) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1026943867054456884) (lf 14161633475) (lf 14161633475)) (node (lf 140202699579551) (lf 8855446081551400173658) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260715) (lf 7305676356389798494246) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 92362869473320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 8486511180285328752694) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911015) (lf 7231871349203642138632) (lf 16040911015) (lf 16040911015)) (node (lf 3506533) (lf 7969903275824812474438) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 8855256902879259574312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 136347495497786) (lf 6376005711) (lf 6376005711)) (node (lf 16711983273) (lf 7674755336560062316552) (lf 16711983273) (lf 16711983273))) (node (node (lf 9887797105876965343236) (lf 131948911886347) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154468903) (lf 126450682773548) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1117018059967332424) (lf 119311307415701) (lf 119311307415701)) (node (lf 16174948529) (lf 8191246158425383026700) (lf 16174948529) (lf 16174948529))) (node (node (lf 7748434236364146507923) (lf 131948912001035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120623157) (lf 112155286896692) (lf 8120623157) (lf 8120623157)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 7969885237237047148570) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 1117012563415990362) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 1144050653250650164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709958062288) (lf 8634112177562782056544) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522875) (lf 8191327237512327004198) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 7896161319033439420456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714439) (lf 1053962166686400570) (lf 16040714439) (lf 16040714439)) (node (lf 131407411765419) (lf 7969660049559096819724) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 116557561364532) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1026937269984591916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 9371900864724097204300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 7010456384819777716246) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 136348502523976) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341879) (lf 1053954470104891444) (lf 8523341879) (lf 8523341879)) (node (lf 696397) (lf 9372062998708729348180) (lf 696397) (lf 696397)) (node (lf 3227925) (lf 8781505950983259668512) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 1144037459715145824) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 1144014369366540342) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007331) (lf 9371999957110039068772) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 8781505959779352690736) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 92368305455144) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 9150566937645734903848) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178595533) (lf 981896874993221704) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332567638062) (lf 8781343810401557757964) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214731789) (lf 128652189450292) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1035951066443415596) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 8855446073854818779212) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 7674701301061115166742) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942551) (lf 1026937272333533268) (lf 14563942551) (lf 14563942551)) (node (lf 175926021586976) (lf 1035945568885194804) (lf 175926021586976) (lf 175926021586976)) (node (lf 123710025195679) (lf 8855473100950141190230) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 7305703376888051138596) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 1144050653854679160) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 8486466144289054965814) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 56631493189671) (lf 8191029983444245594120) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277145) (lf 8191264200311683235902) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605864921497911300) (lf 1116985075893731368) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053937981793255562) (lf 117653515960364) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 1035945568885194824) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 7453250294686092181516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027071633) (lf 1080963973643681803) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 981884780365135924) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 8265105231896812109908) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388959) (lf 7674566195271317061658) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10671579283) (lf 1080981565829988363) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 1117015860944044084) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371954918371161129118) (lf 9150612001129799385178) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440941) (lf 8191147093527231856678) (lf 3440941) (lf 3440941))) (node (node (lf 55528894308389) (lf 963862685005807656) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 9371954895824997842998) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526599) (lf 7674611221371986198536) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 8191327255104513048646) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1008898681950650408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1035940071326974010) (lf 7449731147) (lf 7449731147)) (node (lf 136354878750888) (lf 5534689831825006821388) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 139275) (lf 100059182432267) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 123151745351724) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 1117021358502264904) (lf 117112082825364) (lf 117112082825364)) (node (lf 974899) (lf 8191327223218675843084) (lf 974899) (lf 974899))) (node (node (lf 1243039678052057092) (lf 112159246352456) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 991285) (lf 123151745351732) (lf 991285) (lf 991285)) (node (lf 122610245001371) (lf 8855464092651374805076) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 8781650062872800903194) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 1144034161448697946) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 1008906378532044854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976446263456) (lf 8855491120846208843872) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522881) (lf 7969849217236121141290) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 8486457129393218813992) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 1080987063388209210) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857655943338) (lf 6272568601973985820684) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302667) (lf 119852807651339) (lf 1302667) (lf 1302667)) (node (lf 7583703085) (lf 1117009263874179116) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748167) (lf 8855401037858544992332) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 8191075027137100775446) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 954875280248963148) (lf 14429642899) (lf 14429642899)) (node (lf 140200551833775) (lf 963886874261880884) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701911) (lf 8634058128869695373398) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 7969885240535582031904) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 1080989263955099748) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 7896161326730020814902) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 9150639029324633423974) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 7969885249331675054128) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 1008898684836642856) (lf 73735) (lf 73735)) (node (lf 11879653541) (lf 8634085125178692206632) (lf 11879653541) (lf 11879653541)) (node (lf 132505178579089) (lf 1117004865827602504) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735787) (lf 7231844329804901122060) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435957257) (lf 136347495333899) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 1035953265466703916) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 9150611993433217990732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 7305793441184017317910) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563844233) (lf 1080980467862077524) (lf 14563844233) (lf 14563844233)) (node (lf 5033746499) (lf 1144031961552699444) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 9150639020528540401750) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 7305793448880598712356) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 92363808931880) (lf 11476967587) (lf 11476967587)) (node (lf 129206509478091) (lf 8265123229802647207990) (lf 129206509478091) (lf 129206509478091)) (node (lf 13208400242012121219110) (lf 7674566185375712411656) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 8781650082664010203198) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342585993) (lf 3490021387) (lf 11342585993) (lf 11342585993)) (node (lf 26941055131661) (lf 126450682724396) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1026940568519524424) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762365821102) (lf 7674638245168773726220) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1543675923) (lf 1144014369970962486) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1053942375476805684) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 8855401042256591503444) (lf 14564384981) (lf 14564384981)) (node (lf 140204243271902) (lf 7231889373497756303386) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805797013) (lf 1117010364661170262) (lf 10805797013) (lf 10805797013)) (node (lf 55531042086981) (lf 1080989262411497524) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338129) (lf 9371981937213971415130) (lf 6510338129) (lf 6510338129)) (node (lf 3211569) (lf 7969849215037097885734) (lf 3211569) (lf 3211569))) (node (node (lf 125905424130211) (lf 1035920280117477416) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912724082885) (lf 9371972910223507357750) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941351) (lf 8781442887394336833544) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457387) (lf 8191327260602071187536) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 1026913085091496068) (lf 819747495990444072) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 936861435992506508) (lf 9150639002936354357302) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16711999717) (lf 7305793433487435923464) (lf 16711999717) (lf 16711999717))) (node (node (lf 352267) (lf 117653515894795) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 100060390408236) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 1144034160575987784) (lf 1744981) (lf 1744981)) (node (lf 202317723713616) (lf 7674701295563557027852) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10134659219) (lf 117653516009483) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 116553870164020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 8634058127770183745620) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 8191120065332397817882) (lf 3162371) (lf 3162371))) (node (node (lf 1269901) (lf 1035947770123173978) (lf 1269901) (lf 1269901)) (node (lf 125908377247941) (lf 1117019159478976564) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510223393) (lf 9372026973210245202010) (lf 6510223393) (lf 6510223393)) (node (lf 3473717) (lf 8781532975879558823974) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1008898681950765096) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448519) (lf 1080980466318344250) (lf 14027448519) (lf 14027448519)) (node (lf 58830516477995) (lf 6272559594774731063308) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385035) (lf 4832264203) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 1008918473160097836) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 8043735291414593568844) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 7674611227969055965204) (lf 2023651) (lf 2023651))) (node (node (lf 1745045) (lf 123151745351691) (lf 1745045) (lf 1745045)) (node (lf 1414164371814629418) (lf 136347495497780) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410617757850) (lf 9150621005030519259220) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 7969786161343779700768) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 1053965465221333003) (lf 6375858207) (lf 6375858207)) (node (lf 127008023044291) (lf 954863182198407222) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181492323) (lf 9372063005305799114848) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 7969930282029413957674) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 92368036855848) (lf 4630814725) (lf 4630814725)) (node (lf 2751782921) (lf 8265105207707556298792) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192777) (lf 1080990361923141690) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 6125012663782550487052) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695879) (lf 125353654517812) (lf 1695879) (lf 1695879)) (node (lf 132503030800529) (lf 1117010363385823276) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441649815) (lf 8634058123372137234508) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 7674593214670058078230) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 1117004866834595916) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650795946142) (lf 1053958868151468084) (lf 139650795946142) (lf 139650795946142)) (node (lf 105784551419033653416149022) (lf 8486511197877514797142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 7674593222366639472676) (lf 3277083) (lf 3277083))) (node (node (lf 15100813471) (lf 1080990361923141643) (lf 15100813471) (lf 15100813471)) (node (lf 12101460473106039095364) (lf 8634031089679745056822) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 195719848296484) (lf 9372063014101892137072) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391829) (lf 7674728344649111994430) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 1035920280117379083) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 9150620980841263448104) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670224) (lf 1035944469373550664) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203907735727) (lf 6272640659568023879692) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805715085) (lf 100064618414134) (lf 10805715085) (lf 10805715085)) (node (lf 3557072917) (lf 1117024657037197356) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 8855491109851092566092) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 8191246163922941165590) (lf 2089087) (lf 2089087))) (node (node (lf 118757323341960) (lf 981902375571374166) (lf 118757323341960) (lf 118757323341960)) (node (lf 13624729795) (lf 1080983764853276724) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 8412724223781565628506) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 7969885242734605287460) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 1053934678895329320) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 9150566945342316298294) (lf 129207314768067) (lf 129207314768067)) (node (lf 15504007335) (lf 7674584199774221926408) (lf 15504007335) (lf 15504007335)) (node (lf 3391845) (lf 8191291225207982391364) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 8264961092519480180776) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695823) (lf 116553870278714) (lf 1695823) (lf 1695823)) (node (lf 16711999657) (lf 7674737322161552801800) (lf 16711999657) (lf 16711999657))) (node (node (lf 1400971) (lf 123151745122315) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 112155286781996) (lf 3288719399) (lf 3288719399)) (node (lf 5704818709) (lf 1080987063388209224) (lf 5704818709) (lf 5704818709)) (node (lf 16175194321) (lf 7305793435686459179020) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161207443) (lf 125351036928011) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 126450682773556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 8191147086930162090010) (lf 3318163) (lf 3318163))) (node (node (lf 1220749) (lf 1080983766396960858) (lf 1220749) (lf 1220749)) (node (lf 1026937276964839618) (lf 1144042956669141044) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025179297) (lf 8855464099248444571744) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 7674755353052736733222) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 7822338313941447966760) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 1080981565829988410) (lf 14966972619) (lf 14966972619)) (node (lf 1630361895557480490) (lf 7305577262904345001996) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 112159514787892) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 963886874261880876) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907527) (lf 8634031101774372962380) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859763) (lf 8191264177221939052564) (lf 1859763) (lf 1859763))) (node (node (lf 47830836371475) (lf 128652189450312) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 1008918473160097844) (lf 1564735) (lf 1564735)) (node (lf 745549) (lf 9371999948313946046548) (lf 745549) (lf 745549)) (node (lf 3293455) (lf 7674701306558673305632) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 1117015861950873696) (lf 12819112095) (lf 12819112095)) (node (lf 1035945575865442438) (lf 1035927976699035702) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369789603) (lf 9371981942711529554020) (lf 15369789603) (lf 15369789603)) (node (lf 3424585) (lf 7305766433879904206896) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 819747494782369803) (lf 13221568645) (lf 13221568645)) (node (lf 3288670217) (lf 9371909852132142661672) (lf 3288670217) (lf 3288670217)) (node (lf 101553901283135817486237712) (lf 1117024657037197370) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438324327) (lf 7453178237092054122508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 128649974415367) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 131953275027600) (lf 1117012562409111596) (lf 131953275027600) (lf 131953275027600)) (node (lf 135804653068487) (lf 8412724216084984234060) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 7674611229068567592982) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 981901276059746388) (lf 10134659209) (lf 10134659209)) (node (lf 516129) (lf 981902372551442484) (lf 516129) (lf 516129)) (node (lf 123710025195735) (lf 9371954913417183887446) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 7674611236765148987428) (lf 3211553) (lf 3211553))) (node (node (lf 15100813457) (lf 1117024658043895920) (lf 15100813457) (lf 15100813457)) (node (lf 58829979623499) (lf 8043744286519220420662) (lf 58829979623499) (lf 58829979623499)) (node (lf 125909249589412) (lf 7305586267904576503816) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424599) (lf 8191246185913173721150) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40134926016521) (lf 1080956278606266408) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 4832264236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 1144030862041055304) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485263) (lf 8191102043237306908684) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456905) (lf 1026920779659116598) (lf 11879456905) (lf 11879456905)) (node (lf 4228309031) (lf 918834384642424884) (lf 4228309031) (lf 4228309031)) (node (lf 53332287332425) (lf 9372026965513663807564) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563509310) (lf 8781650060673777647638) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738740763) (lf 1008923970718318603) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 1035951066443415604) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161194702) (lf 9150593986731289870426) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3309867) (lf 7674611237864660615206) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 92363808997416) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 8634085132875273601078) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959)) (node (lf 3539301) (lf 7969930297422576746566) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 9150404808059149271080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 954875276826345530) (lf 7449747535) (lf 7449747535)) (node (lf 16712081577) (lf 7969930263337716285448) (lf 16712081577) (lf 16712081577))) (node (node (lf 13758505101) (lf 136348502523948) (lf 13758505101) (lf 13758505101)) (node (lf 4228243499) (lf 128649974464556) (lf 4228243499) (lf 4228243499)) (node (lf 118761551708356) (lf 1053968763756265544) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507124760752) (lf 8781541968785162420236) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1220629) (lf 136348502523962) (lf 1220629) (lf 1220629)) (node (lf 450601) (lf 116553870278708) (lf 450601) (lf 450601)) (node (lf 12765570287405265141786) (lf 9371954912317672259668) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 8191264180520473935898) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839556) (lf 954863182198292534) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1013431976446263456) (lf 8855473106447699329120) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277119) (lf 7305703380186586021930) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447494) (lf 8043735271623384268840) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16040845519) (lf 1117012562409111610) (lf 16040845519) (lf 16040845519)) (node (lf 129207851638955) (lf 8191020978444014092300) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 117656804573236) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1035944469373550636) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8043744298613848326220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 8191048005539336503318) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777044239291965446) (lf 136348770959432) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341855) (lf 1080976068271767604) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 8265123247394833252438) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7305793446681575456800) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 1144037459110920203) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 7822338321638029361206) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 9150666049822886068324) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 7305793455477668479024) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 954855489039663144) (lf 13221666949) (lf 13221666949)) (node (lf 11879653543) (lf 9371927866530652176424) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353743) (lf 1008918473160097864) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332299202606) (lf 6125039685380314759180) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473613) (lf 131950455947316) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1080987063388209196) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 9150593979034708475980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 7969849206241004863510) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563860617) (lf 1026937272601968724) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 1053959967663112244) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 9150621006130030886998) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178789) (lf 7674638258362913259556) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 1144050654123114616) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 8855401025763917086774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029808136231) (lf 6493974564656153624584) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 7969930293024530235454) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205152082650513412) (lf 1144006673389568040) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128654538793098) (lf 119852807651372) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916739) (lf 1053959967663112264) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762366017742) (lf 8191120057635816423436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14027202705) (lf 1116992772206690358) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 1008906378532012084) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987498056) (lf 8412679184486756958292) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310388927) (lf 6272640667264605274138) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698143899) (lf 1080981567642140758) (lf 14698143899) (lf 14698143899)) (node (lf 55530505183301) (lf 1144037459110920244) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371954918370892693662) (lf 9371972930014716657754) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3457325) (lf 8781442903887011250214) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 981877083783725096) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 8486529194683838267446) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143526567) (lf 7231916385199915925512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359083) (lf 8781650087062056714310) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 1116985074618155048) (lf 96218610196643) (lf 96218610196643)) (node (lf 6375989319) (lf 1053954470104891450) (lf 6375989319) (lf 6375989319)) (node (lf 136355549855912) (lf 5682263784414951669772) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 253969) (lf 9060171828) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 136347495497772) (lf 7449600047) (lf 7449600047)) (node (lf 118761551593620) (lf 1144042956669141064) (lf 118761551593620) (lf 118761551593620)) (node (lf 811091) (lf 8781650055176219508748) (lf 811091) (lf 811091))) (node (node (lf 1220755) (lf 112155286896651) (lf 1220755) (lf 1220755)) (node (lf 8120606761) (lf 125351037042740) (lf 8120606761) (lf 8120606761)) (node (lf 120410684874907) (lf 9150611997831264501844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7010528447911373914144) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1026943869403299936) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 1035927976698921014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709555343520) (lf 9150639026026098540640) (lf 123709555343520) (lf 123709555343520)) (node (lf 3547567) (lf 8191210146121038413866) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 8634031081983163662376) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434569) (lf 1117015860944044090) (lf 62127843434569) (lf 62127843434569)) (node (lf 129207784521898) (lf 6493929530858903093260) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433739) (lf 123154362794036) (lf 1433739) (lf 1433739)) (node (lf 7583703081) (lf 1144030862041055276) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748119) (lf 9150548943038434689100) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 6272631657866327261206) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 954875280517398604) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 981901273039798324) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690001951) (lf 8855419057754612645974) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 8781541979780278698016) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 1080989262411497483) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933703852101) (lf 8043735279319965663286) (lf 48933703852101) (lf 48933703852101)) (node (lf 55531981545509) (lf 9150666050922397696102) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178833) (lf 8781541988576371720240) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 1026913083077722152) (lf 188423) (lf 188423)) (node (lf 11342749833) (lf 8855446054063609479208) (lf 11342749833) (lf 11342749833)) (node (lf 132506252353681) (lf 963886874261880904) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090831) (lf 7305631306099873546252) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288604689) (lf 136348770959412) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 1117018059967332396) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 8634112166567665778764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7674728322658879438870) (lf 2039929) (lf 2039929))) (node (node (lf 14563942537) (lf 1080980468130512980) (lf 14563942537) (lf 14563942537)) (node (lf 13356277955) (lf 1008926169741606964) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862815) (lf 9371999949413457674326) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 7674728330355460833316) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 954855485616783400) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 8412697182392592056374) (lf 120410282221763) (lf 120410282221763)) (node (lf 13208400238163494748198) (lf 6125057697579801018376) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342687) (lf 7674737355146901635140) (lf 3342687) (lf 3342687)))) (node (node (node (lf 756683911430455428) (lf 100059182366731) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 128649974415404) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1035947767908483144) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 7969786150348663422988) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812111379) (lf 1144014369366392843) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 1080963973643681844) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930391) (lf 9150548947436481200212) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204243271870) (lf 7305676349792728727578) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805797005) (lf 1144031962157006934) (lf 10805797005) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 1117018059967332404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338081) (lf 8855491117547673960538) (lf 6510338081) (lf 6510338081)) (node (lf 3309873) (lf 8781505954281794551846) (lf 3309873) (lf 3309873))) (node (node (lf 125905424130181) (lf 1053934678895394856) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912724082829) (lf 8855473083357955145782) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143297191) (lf 7231979435594699227144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162479) (lf 8781650092559614853200) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 7822239234749645635624) (lf 125355399856260) (lf 125355399856260)) (node (lf 114362968260748) (lf 9150666024534118629430) (lf 114362968260748) (lf 114362968260748)) (node (lf 15504023721) (lf 7674728314962298044424) (lf 15504023721) (lf 15504023721))) (node (node (lf 614411) (lf 117657073008684) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 954863182198259756) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933445) (lf 1026943867054456904) (lf 5704933445) (lf 5704933445)) (node (lf 202317723713584) (lf 7969849200743446724620) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10403094675) (lf 119855827861562) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 119852807700532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885013) (lf 8855419056655101018196) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 8781415875692177211418) (lf 3187075) (lf 3187075))) (node (node (lf 10805747853) (lf 1035947770391609434) (lf 10805747853) (lf 10805747853)) (node (lf 117111747289221) (lf 1144040757645852724) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 9372063002007264231514) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 7674737338654227218470) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 1026913080728682536) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966989007) (lf 1117009263874179130) (lf 14966989007) (lf 14966989007)) (node (lf 1630363545429098570) (lf 6493920523659648335884) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647179) (lf 9328721972) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 1026932871938015276) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 8265096220299510841420) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023635) (lf 8191120062033862934548) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 125353386082376) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371814629402) (lf 139646433034292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999919527894007962) (lf 9371981933915436531796) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 8191147090228696973344) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798358) (lf 1080987064931844192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 963883583311200390) (lf 963870381587365942) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504023779) (lf 8634112179761805312100) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 8191291210914331230250) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 92362466721803) (lf 9463472261) (lf 9463472261)) (node (lf 3288670245) (lf 8486466136592473571368) (lf 3288670245) (lf 3288670245)) (node (lf 53331750363153) (lf 1117019159478976570) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574823) (lf 6272586616372495335436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433759) (lf 126452897726516) (lf 1433759) (lf 1433759)) (node (lf 97318457376912) (lf 1144031961552699436) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609976631495) (lf 8855419052257054507084) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 7969741119849947774998) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 1117004867103031372) (lf 118209782210711) (lf 118209782210711)) (node (lf 1144019320927797406) (lf 1080980466318344244) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424664121374) (lf 8634085150467459645526) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293467) (lf 8191102056431446442020) (lf 3293467) (lf 3293467))) (node (node (lf 15100813471) (lf 1117019160754192486) (lf 15100813471) (lf 15100813471)) (node (lf 12101460469257547055112) (lf 8855392018564662329398) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369789637) (lf 5460866824533992112136) (lf 15369789637) (lf 15369789637)) (node (lf 3490133) (lf 7969876249829001691198) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 1035920282600914984) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 9150638995239772962856) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898653840) (lf 1053958868151468104) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203773485287) (lf 6494001588452941152268) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879456909) (lf 954863185621057590) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 1144050653250650156) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348809) (lf 9150639015030982262860) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 8191291199919214952470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118757994446984) (lf 981902372551442443) (lf 118757994446984) (lf 118757994446984)) (node (lf 14161600707) (lf 1117012562409111604) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 8486511200076538052698) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 7674755351953225105444) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 1116985074618040360) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 9371927874227233570870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577847527) (lf 6494001586253917896712) (lf 16577847527) (lf 16577847527)) (node (lf 3424613) (lf 8781587035567761784900) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 8412535045109425029160) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 123151745351738) (lf 5436465227) (lf 5436465227)) (node (lf 16712081637) (lf 7969885227341442498568) (lf 16712081637) (lf 16712081637))) (node (node (lf 1663115) (lf 126450682658827) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 116553870164012) (lf 4228259887) (lf 4228259887)) (node (lf 12544182333624451366932) (lf 1117015860944044104) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175194289) (lf 8781532961585907662860) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013756563) (lf 126450682773515) (lf 12013756563) (lf 12013756563)) (node (lf 450613) (lf 128649974464564) (lf 450613) (lf 450613)) (node (lf 6376087627) (lf 8634085149367948017748) (lf 6376087627) (lf 6376087627)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 87971266199692) (lf 1080983764853276683) (lf 87971266199692) (lf 87971266199692)) (node (lf 954875284410613892) (lf 1117024657037197364) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025113761) (lf 9150612004428334268512) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 8191291208715307974694) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 8265060171711282511912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714443) (lf 1117010363385823290) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962059) (lf 7453151215494289850380) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81605370723245044590002182) (lf 116557292929076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 981901273039798316) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 8855392030659290234956) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8191291198819703324692) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 131950455947336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341815) (lf 1026932871938015284) (lf 4228341815) (lf 4228341815)) (node (lf 794709) (lf 9150666041026793046100) (lf 794709) (lf 794709)) (node (lf 3326223) (lf 7969849211738563002400) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 1117015860944044043) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489704943750) (lf 1080963973643829302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 8855491123045232099428) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 7969849220534656024624) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 92368305340456) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 8265123222106065813544) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298454544) (lf 1144050653250650170) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438324303) (lf 7674539165976971395084) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 128651921014836) (lf 1187857) (lf 1187857)) (node (lf 1080961229026295952) (lf 1144034160575987756) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976533143) (lf 8486511192379956658252) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 7010555464011580047382) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860629) (lf 1008922873824018516) (lf 14563860629) (lf 14563860629)) (node (lf 4228259873) (lf 1008923970718318644) (lf 4228259873) (lf 4228259873)) (node (lf 123710025195727) (lf 9150611998930776129622) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 7010555471708161441828) (lf 3244321) (lf 3244321))) (node (node (lf 15100813457) (lf 1117024658312331376) (lf 15100813457) (lf 15100813457)) (node (lf 99739700883462732043010058) (lf 8265105215404137693238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455)) (node (lf 3473751) (lf 8781541996272953114686) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740061023700435124228) (lf 1080956278874701864) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361715875) (lf 112155286732844) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107619411) (lf 981902372551442504) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485231) (lf 7010528436916257636364) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940553) (lf 1035927978913873974) (lf 14026940553) (lf 14026940553)) (node (lf 4228309015) (lf 954863182198259764) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769429) (lf 9372062994310682837068) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884026638398) (lf 6272613645666841002010) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10404368998033136959498) (lf 1035945571099918422) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8338874188302428700867) (lf 1053965465221333044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8265145767599913156766) (lf 9371954915616207143002) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375405) (lf 7231916401692590342182) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 918826688061014056) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 8855446061760190873654) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 7674593206973476683784) (lf 16577781927) (lf 16577781927)) (node (lf 3359079) (lf 8191291226307494019142) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 9371765736944066543656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 963882476215304250) (lf 5302214727) (lf 5302214727)) (node (lf 136355549855972) (lf 8191291192222633558024) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 13758472325) (lf 139646432804875) (lf 13758472325) (lf 13758472325)) (node (lf 7449468971) (lf 136347495383084) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708308) (lf 1117019159478976584) (lf 118761551708308) (lf 118761551708308)) (node (lf 974947) (lf 8191264172823892541452) (lf 974947) (lf 974947))) (node (node (lf 46732801122309) (lf 136348770959418) (lf 46732801122309) (lf 46732801122309)) (node (lf 991287) (lf 117653516124212) (lf 991287) (lf 991287)) (node (lf 122610245066955) (lf 8486529211176512684116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 8191291202118238208026) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 1144034161180262490) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 963870381587251254) (lf 1630279) (lf 1630279)) (node (lf 123709958062240) (lf 9150621011627589025888) (lf 123709958062240) (lf 123709958062240)) (node (lf 3350935) (lf 8191147095726255112234) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8265096200508301541416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 1026943867054456890) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130857656139978) (lf 8781316788803793485836) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433745) (lf 117657073008692) (lf 1433745) (lf 1433745)) (node (lf 3288703017) (lf 1053958868151468076) (lf 3288703017) (lf 3288703017)) (node (lf 103367511405016791359471638) (lf 8265105227498765598796) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 6493974572352735019030) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 139647037456456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 1117004865827602484) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 8412697199984778100822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 7674728328156437577760) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 1035953267681312868) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 8265060179407863906358) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442787) (lf 9372026978707803340900) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 7674728336952530599984) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 963862688294420520) (lf 13221798021) (lf 13221798021)) (node (lf 11342766217) (lf 8412724196293774934056) (lf 11342766217) (lf 11342766217)) (node (lf 132506252353741) (lf 1035940071326974024) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361574202983892762670) (lf 6272613637970259607564) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214731785) (lf 131948911951883) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1117015860944044076) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 9371954907919625748556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 8191210135125922136086) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747849) (lf 1035944471588290644) (lf 10805747849) (lf 10805747849)) (node (lf 4765294659) (lf 1080981565829988404) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 9371981935014948159574) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195173) (lf 8191147092427720228900) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 92362466754600) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 9150548930943806783542) (lf 113813212455107) (lf 113813212455107)) (node (lf 65427854647335) (lf 7231844327605877866504) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162463) (lf 8191291221909447508030) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205152083120300038) (lf 1144006672784883723) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128654337392778) (lf 123151745187884) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916691) (lf 1117010363385823304) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 8781415867995595816972) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7674638256168252833928) (lf 1116992771199516683) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 1026920777309929524) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 8486466160781729382484) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310257855) (lf 6494019610548032061466) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698111123) (lf 1117010364392734806) (lf 14698111123) (lf 14698111123)) (node (lf 55531042054213) (lf 1035953265466703924) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371950412022486253726) (lf 8855473103149164445786) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522861) (lf 7305766428382346068006) (lf 3522861) (lf 3522861))) (node (node (lf 88253503491431971867082756) (lf 1008898681950601256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 8855464076158700388406) (lf 44535388872717) (lf 44535388872717)) (node (lf 127008828350631) (lf 7305703361494888349704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391851) (lf 8191291228506517274698) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 918826688061177896) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449731143) (lf 1117004865827602490) (lf 7449731143) (lf 7449731143)) (node (lf 136355549839528) (lf 5903624713299868942348) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 385041) (lf 3892740107) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 954875276826345516) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 1117024657037197384) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 6272586620770541846548) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 116557292929096) (lf 14295408787) (lf 14295408787)) (node (lf 991273) (lf 126450682888244) (lf 991273) (lf 991273)) (node (lf 122060489244874) (lf 9371972926716181774420) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178765) (lf 7674611234566125731872) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 1026943867054456843) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 1053942375476838454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 9371999954911015813216) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 7674728333653995716650) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 8855392010868080934952) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 1144037459110920250) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071985919098699946) (lf 7010438364923710062604) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695883) (lf 123154631229492) (lf 1695883) (lf 1695883)) (node (lf 7583703057) (lf 981902372551442476) (lf 7583703057) (lf 7583703057)) (node (lf 122610110881991) (lf 9371909871923351961676) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 6493992586751244533782) (lf 8523800663) (lf 8523800663))) (node (node (lf 14429708439) (lf 981896878281670732) (lf 14429708439) (lf 14429708439)) (node (lf 105015575691422) (lf 1008922871206674484) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825364451415) (lf 9150566962934502342742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 8191327234213792120864) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 1117018060974129252) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 8265096208204882935862) (lf 44535120437257) (lf 44535120437257)) (node (lf 195719848542276) (lf 9372063008604333998182) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211601) (lf 7969930285327948841008) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 1026913080728420363) (lf 319495) (lf 319495)) (node (lf 11879653513) (lf 9150593959243499175976) (lf 11879653513) (lf 11879653513)) (node (lf 1080987069898670284) (lf 981901273039798344) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192090799) (lf 8781370831999322030092) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436088337) (lf 139647037456436) (lf 5436088337) (lf 5436088337)) (node (lf 100067571941522) (lf 1144039658134208556) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 8855473095452583051340) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 8191237156723686408214) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 87970997764232) (lf 1117009264881107028) (lf 87970997764232) (lf 87970997764232)) (node (lf 13624713411) (lf 1026940568519524404) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 9150666042126304673878) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260711) (lf 8191237164420267802660) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 963862685005742120) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 8486484158687564480566) (lf 129206375243971) (lf 129206375243971)) (node (lf 13208400242012120989734) (lf 6493992579054663139336) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490145) (lf 7969885260326791331908) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 3892674571) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 131948911951916) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1053962166686400584) (lf 14698569923) (lf 14698569923)) (node (lf 9372022478413690945710) (lf 8191147079233580695564) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1812127763) (lf 4832313355) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1116992771199516724) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 8265123246295321624660) (lf 15101272279) (lf 15101272279)) (node (lf 140204243140798) (lf 7453250302382673575962) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1319067) (lf 1144031961552699403) (lf 1319067) (lf 1319067)) (node (lf 117111747289283) (lf 1144039658134208564) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018385) (lf 9150639022727563657306) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 7305793449980110340134) (lf 3375413) (lf 3375413))) (node (node (lf 92370051022980) (lf 1080956277062271016) (lf 92370051022980) (lf 92370051022980)) (node (lf 112713566560397) (lf 9150620988537844842550) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805189808295) (lf 7305766411889671651336) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244399) (lf 8781650096957661364312) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p37495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c8af51658ae615d48b1c4790a49458632d8700a2bf036485b50e785e242da3ddc53b157d1d2e3cb87ba8e4b037404390e70b0e1d2c392515d811606d48a9407d80c601f281dc04b2075456e53a831b159945660d580cca27f04e408947678ece09b2810c08d20411cae02f913e815f1cac05750e7881e439a8abc0f522ab1094066515381ea453e21380cc8e73097c03e472980b602bc02d87250e5220b440f87150e7201bc8a7812ea2a31a0c226514f84720ba4117514d810a43a28a5c7a10e291c3e02d80870e1e44a28a4c35b2241451e6c08d690a7634ea861d0c3015d429e14990a6a28b03d48a051438f461ed641787b4a283023414f80cc87d7023c1f5513f85da086a89ec2452277016c0578725105a1c54039800521514326373854aa06b02bc86481308f4b02bc3928729105a207c38a87a500e2001c1cd4c2181ce44e21f6c08f07d9307681a844e98373074610864d183544e603382a1019944ce0ce8083226544de2bc844ea26b0bcc85b513381fe44c617990e8a25f190c64e512d8af21522894c40f00b60d6c894512b80b644a61dc839ca24b449405751278f7a1132892c7290e2e01ca397c72f015d448e02d8130a243188c1ea50338b0640ca88fc7170f811c2e02d870a93cb188c4f251038e4a02ba854d0a90429205e41888170d451d868818760a23b016c11f803b00dd446e06b8243051a42da88cc681059d42de02d90d10fb61d84109800f000a42da868c05b0e361cf486850c3a18608623cac8030f29445e34982ca8edb1f6c3b6479f903e1e7a3d5c7970f55445634782cea227013c0ed81fe8e4f1c9c0575033815e113c8198724a223039c163510f816a0b1a886c0ff025d09a61918268a143019c850510b85460d12884c08504d1441e41b878b90621e2a882c1b3055a0d12881c7db0e4544062788b208e1b1c343e150ff854208ba850c2a121411cb639680aea1fb1f443f0883c8f8b20c43e250fb84460c1287cc227060943de22b8694a1eb1afc29d86eca1e706cc1a44833906a20cc84250f1959a14fc56250ef8852033285cc4350ae51d9e05790b90ecd1d964168764a1db162c26c50eb83ae175410d475d903e1d723a7c74f0e2f207c38b50e980ba02bc8648136a1cf03840574789906a1e223bdc7670ef60b02390c82f0e411c4e3f1871310661bb2872d0130fc5438e2e090af8d4642bc3f150d9810a017c0eb90d904d61d6c863c82f0ecd430e863875c8eb3017c86c470f8f561c36057870f0e5d1c1e3ac87610e0e1c3438a87a92185438639480ae8e1702bc39287290e0e1c2c38a87a52187430c03950df86ae02bc1ce872921bb207c3d250db8ec21f6c3d450d983ae085286bc35b095e0e8a86ac0ff2189434e02e80d9049a02bc39287290e0e1c2c38a873921a301bc001812ea073012c81c477b905e1dea867c08f08460332866d0c9015d431686280aea197207c39c50c98e72431e40f8728a18b1cac82b812e8efb1c343be50c3800e0e7239ac82d0e69430602e803b01ae429603780af214a1c523a2c8030e8942ce8598758a17f066c09750bd905a1d623a0c82f0e811e8641687a0a17702bc3a090b9905e1c9a3a5c7070e96070239dc73b10061d7a85bc12f00de42d639a90b3905a1c52858c74d0e6320bc39850af906a2052104c08d04114136047904ca15b1c343b050ab906e1fde41887f6a1531d84057870d0e59082615482748403080400e820882f3022c0bc50a783ae084a0bcc10902f142964168724a147019c15690a183b208ba407c83b0d0e1c46388880ea13f1ad4375909da02a1b7a84dc01f006207fa84cc04d2051425e0458178a12b10c42bb43438862164a1a0c343018e0d02849c0c90689424633086fca11f078c0f286b0a11b0504184508b812a102a844c09506e2102a843c6b70dbd421635a86ec8f0320c43c050838d860e64259508183760d1483fc0cb0ae941f616d8032a0f71b3c3714a79863629e283cc6c10dd941de23884fb20eb049424b481990321a8a839c6c90df941c608786b0a0df03c416347c9906a1f223c1c8250f0541b60f482ab04e541ae1548270a0d30a9c1395067870a100a832c3e10805119e3748685106620d4404445f88be02e42335063803600bc1c7506183b609c282fc4cf098e044a817c365205d4176047842b06ca0fb23bcc759105a1de282dc06907521b5c1d350598f4e415e401873aa0ab0ea42f6c5e30bda1ac2829c0bf018a00ca828c1dd03be1ac226ac6d709aa01a421583a8a09f01a421583a6a09b10b41f6504b886a0332824c6a50d56135a823c1af0add1f5e41687d6a08b1b2437150438b1e41062138464a07f187c30c903d8d961b8a81dc06301da096403e503980c6097403e503781e20b3281ac7a1206720b43de5031854a19f2817c08f08560f9a26dc4db0d4e1352812c08f06be4092816c4250ae301a41ae83a88adb15c4064856ca0571094232502980c603bc03e5027835e163c2138572a04b0fec21183e6a04710941d35021855609d280fc1e104e1407641187e590621f9280dc6af0d4e089c18450198d5e1a9c0d881b3060d405e2fe9008a02b2084809c8351065404628486e2a01f11d423b8032a01b0aec345500b85b20cbc192500983c20a9c11b500789ce10fc800500585760a02801c441088a3352800c3990789) (ReplayFast.packedGroup 6 0x1b8a926c473092d492e1f091dea4931b7430b524788e6126a922c331065148ee35a85a907c2147c91d8636a48719043745241828248fe36d84dca47b1b6c183449988e2126291dc6410a6a1ba291cc471092d48de35a86dea46b0f84292523389be1b7a2cac14b0b2948c61c285cca45f115c2ce522d8db60504183522b8a6a1482914c6450c55489e2d48636a44b0f8428f52238db6050427d84d6a4430aa41a2521f8252126a90ec5ad0b5600ca90dc4730a3d4866353851ea42f07142cc5215839e0332909c6650cc603340e2845d0b31073633280cc838b07340e280cc938b0aec14149b98eea1e3a487c2b10cf123260668459111f07342cc48658106020404288c9111e243c16b832b0f1e1dd4142828303de07d415d8865137218444e2521185ae0caa907c087010a482a906c42708ba0332905c5a30c5943ce15490f2a413017c3d490dd215a43840058214a40f021c20d87e0a40b022407280cca407176c900c7f30e910ce619183389e230fac1f6835f08153ace759819b24013ace9018eb303463c42901c1a1033a069475a5201833e067476b51ff873a47f68a58072a3f710c40d484c70a3207342b751f9835e03cc8a751f780ba12bc40c9059026d47d62d78636a3e700f41da839d23e3452c03851ef854a1a448f6c4290cf1157e2af91eb88f2147a8f4c6d30df9445e12d9116a3cf0bbc09751e58d1e0b328dac0ed009a46d28f1c1a105e604ba8f0c5cb0721477e23c854d0a3d45a60a484c102d11dee13c81d50ef517e62db91688be717cc2fc86b0a3bb0a8c16651db8daa1bea8ecc36906ce1ac23b3c085052a0c8c3b351d785e6443439d8212a3ab1f642a451d3848a429a8e8c4250751473e2388494a39b198c37d51cb83a644748598212a39310cc1d451c781ea445a8bac29322e9471621883aea38701940db80cca3831b4c2ab86fea37f1c743e1844ea37b19b437d51bb85e204ba8dcc01900f946de32d863aa2e70a4c0eb808500be43843ae9172a36b097c03e51b385da429a8acc06522b146c62d085c2a35f032c23051ad8d2611928d5c1bb067d46a615181bb22a5412e0dd904aa34f19f433d85af0c7946962c3844aa347197406651a18f2e1d8a082c105029145ae0db806522d51d362e783a88e43070404987210e990466025807c808301041728118a33f10d48c9519d86ba0e9a8cdc2ff05ee1ac2825c2b1209546562189194a33316a431e51978e76086288fd11f0895465626783ac8e9f1d3c0e051938df245ea8c8c2f1217d463e16b8324a31b1a0430c518b899e0e9a8c4c5870381461e2128460a30b0d7425f83a6a30700c41c8517f8fc21cbc38a87ab22fd46061e18076a2ff01cc003839aa2fb12bc09b51278fc2449a8bdc2b10cf9122e245811aa2af455c19f51798c7a16a42db8206a2ef0d741d7517583ae42f48b9d11b042545c68288206a2df1c5c039515785621bea8a4c357073944ce36986fa8ef70a2c3bd826aa257429c39d90bea247172c1c946a38fa21a8a890c0e300f9446e174833ea2071c5c03b50eb81d2100404c50db86ba0e4a1b1c36306c21ac286cc06f216a42fa86bc71700dd432636985570df5430e856871b00dd4306079846086070c0c354830aa153436c1ce472980ce1ca282ac05f215120d602f90c2906301a482a470f882e1c3a383c0610e0d20be0ca90c089ab135426b4269810a09a2416c087224120960439148903f1084864481d853244ca40dc06121d5206620c90d68e7301a439c481580d2455a408c1952245201e0ca911a900b1044895480385264362039c05b00e501be02d806e80eb016c03a407180b601c203bc05b00ed084e02f821284d70214135416f810605ba0b8c08302e10e7e030839e873b01841ce43d1810e0f421cdc06107350e8e03083a2874301841d0421780be085a10dc05f0435085602f82148433017c10c413780ba04da098c05d026104ce02e8132826b017409a412f80ba04ba1e7c087079d0f4e04383d281270204049426d810a09b21eac08707a91ff641288188fe320943f847cd904a1f323d6c8250f591f9e41287e68ee320c43b84733903e1cca3f0c82d22051c1641687048f6720b43fe479d905a1eca0d3c79d034d1e6e3ce879a8f271e743c947878f3a1e1a3bbc79d0eed1f7e3f087de8fab1f843ea47d18fc21f423e3c7e10f8d1ec63f087b08ff720443fd47f390221fca3d7c8110f5d1fa640887e88e1320d438447f5906a1fd23f7c8350fdd1e5e3cb88068fbb1e5c3ee47c38f2e1f0a3edc7db10091f6640187d88fa7200c3e9475190061d4200ac82f00291d5e41787568d472074351474990361a8a384c8150d45069e3a481a6802b1c2400a47058e0a0052853c05f214d42fe07f805d217d43fe03390fea0db02348365069811a41a2835c08d20d541860469060a04701a4811502b81de40aa821c0f320850f9e04783e68133022404c501780ce405a117c067045d0fa604783e8846f019c11b423380ce08ca118c067046108d6033823484e302341384273811a09ca13ac08d04e9407e046901e84ef023413b43a980d20ea20a4c06502910eae03483aa875b01a41d643a780d20e9a827c365209d45b60779038a013019c804516b856243ba8b4c5b500651dd64088774a21b067402f82f32219459e010802f07510ebe03483aea2bf)) (q (ReplayFast.packedGroup 6 0x248a2e8c9590ba2268c297895692b325ac297894a8ba301a41cc8ff11fba1744351846b12b6254c321837512b2419449d46a38d861a8c8414f799ef23e4642c852f10a93de606180b300c6005c011823d048a3794994860f04093d160338f911ef23d14428831911453d1603380631bde01a47c38025002e3d12774c06900ce018c01280171dd23e447c38def1ef24d547a2c3b51f020e4c2e58f450496215c1cc8ed2a6ab0c544284f7980ce018c6f780691f0e009400b860d0c2a184c1c98f81076a24a448f892f1236190c832892a9dd301a40328063004a005c1788dcf1dc23ba412285d51da60e4c76e83b510a218344944ed38c0a184c4314ec580c6009400b88e511d2239c7698ec5073223bc3068605109623b41c9824506ee381a762c8e711ca01a40318025002e3834122884b0c2623b41c9935486171b24034806700ca009400b86f906163b1447288e911ce3b4c7bc860d0c2623bc476839326af0e649aac3771fb93de676280c30166018c4258241048a44546fc4ed391ca01a40338063004a005c7c38def07320ed44778f810c0a0e4a762c0671d8a0bbc1788f789d8b019c0328ec505da3b4a773cf8f05e23b9a979c0c501664bca9a9c01d045d4d4638c87a707720e6c9a7c00700e14d3603b934ba16a04d29a4c28d20a91c1e3838214a68f1aac35781eaa68b0d5c1d9839aa687074c9a0c29b04294cfe1ce80ad042945be8b787c08f3f1e7c3db533da0a60ea299dc5f125694ce61ff933786be0f9a99ac56106914cce07e816ea6631b5437e532f8a32425a996d08f045d4cae2898170a65308e412082cf1bf14bc60cd80ff026d40be02e81a30e5935de23d8d5986da1ac26a9c0b301620d7c02a80329323146c817498d8526086a4bac055072123260d081368f230f642af45158a2a43248e085570d6e1aec0a5879125c6477c21784ff11912576217862f06da0fa2464d1c121920ac42ab92cb252607120a5c4f725d24b2c0a592f08f230ac43c8852d0a5632bc5e3895d12b6348c19e867111911e461588be31aee26346838991067a19c429980cd0f22331a3eac4792615145635b86b90d761acc5ea897112ea354c28a8d3d0aa21bfc37d832d06760cf432086710cce30b40668d59261611cc67d85330fa94c2e34d86970a42147c0b583cb064e4b6c313469982d60f2c29145158d6e1ae46a986bb17aa1a6c359869926560cec19e851518591f5665d879188b2485a28ac97512e2145437d867126511456196897512e214d42ad86f9019a4c2c2d791f50c720f2c13183250f221f5428a816b0a5a14ac65d8cfb038a02540c784590b3a124c205532b8d721acc35b8d5312ea25c437f86fd0aba156c33993298cce4c2c066532786362d5a985c52d261632ea992cf11080d4c2e22c850d012a3c44985532380ce08c401480cca643198498fc6d10df54c7623886db0d614c6e1bb93198b4616fa98bc1410db64c5623c851f24b61372989c3750b7d4c460d69288a4bf16a48cc925f0c6d4c3e1f08408a4b319142d192590c4d4c3632185a50c4d4c2e22c8095080d4c26282924ca60f1f9c40653058a0e1b8a981c7c909694c0676c8f7d85e23df297fc52913294bf64d892fb8a5e2582848c6d121214be60f885c4a5ef110434252f5811e022c29152f38d1a119227ec4fd249d4bc623885570da6135a977d0130dd54bae047808d23320224015801925d54bb632086eaa5d70e4c20447858fd21e12974c4f724714b9e047808908ae101a972c5a30b814b8e047808b0aa2148a970c08f011611cc29252df88e213ec24b52dd8bc21ac296dc7fb0f1d4b6627f92caa5af023c04584790ac2149a96ac08f011a46da969c465080d458e047808b22c54b46044808b029e054c0c752cf8ffa20e2966c08f0112101a965c5570b2d4b2632d8694a58f1b3428086e2a58b0a9c0f08230a58742d409752c1854207641278230a57f014404c52bd8d2e1a7425952bb828211c424a84d709b210c42b852b983ce07a435852b7810a0a2c39652b583b209441185143882e0d6c1d1914307a94ace2c68574a563106c1ad85d507454abe2ea83a0a55b03fc81a52aba4ca0fb2954c08708321f82953c57f0a914a9635e86eaa54703c4950c1ad01994a7e07881af01994a7621983aca5371a4c2128462906720cc410529988f613341b486b0a527019494949438b46170a48dd29912360ddc4a1529986f60dcc49343f387e60fc471552978d0e4a563888826a3e347c41cd529380d2136a948c4330df54a3e07980e51c6147f620883b923fa0e82946c3b907414a2e2fe823689170a8c19f40438086122a944c08d05520332943c63920b94a1607d80ff1c394a0e0879096a06b017481a528180ae00ca93fc5b10db21ac233dc0b9016e1be433d426b8516075413c826aa4fb032c05c927b846249e600e807ca4ef06c40848148a4eb12fc939c4310759496e215925aa19b06548668134a4e306cc154833e85a31a5c37442c985a202dc1645015a02a1bb2937c4630b313b1e1778ec6a4db16842e0526b8bb649a63f787e2a1c7168487152678a12165a932c4790a41498e32286eaa4c311cc24a525f8556418292ec5032499496e1b283a8a4b316fc1cac7e70ff10e361c6801f0729495e1fe845ea4ab1dc4405525381d20262928c05107fe0d7c1c7524f8d9a) (q (ReplayFast.packedGroup 6 0x304752815f01f600e403a87150e6a42f4097813326ca02a424f8fa704324acc2ea86f91f514e8e0338f6d00c609146f9492180d23e8403380651d9a3e9425289210db613649d0c6af0611428612790a0a73f04140b4539d885e0aac31986788e0f3b94383539b83a608f4109498d83ae26329ccc56124c94e5e272846b096d44be36186b90d7e36fa64cd397225e32629cbc6470c8a325284ac4c721294e562e293070d0d4cbe088932ea72702b4055821327231cec09a538f83a60a64109538d84b6172c0ed8202a71711cc29053898d620d8c9c3c5b30065427635a909d0dd14e161ae9022a7070d641f883cea70317a48e4506983c241a29bfc29905da20d29bec1110a3a425a9bdc0d700dd476e1a291db067d4de6216851b0ae54dde2da83df0c6d4dd60db83468cef076411b46758cea032c33b526b8b4249b4323926aa6e71a943558255211e4dc61508230a6df007c1d35341a682253c274894aa68313bc272896a9dbb17549a04dcb80ca372c1da83b91db91c8601f87209277074c49d536d8b1614342b7536b832a037481a5109a2121db495b536985d249c29b3d0590745120e24186b0a6cb068c9b1c4af02614d863558638a6bf1b6c186535d807e046a6edc7330e853766355849a9baf375c6ed83b11bb1373e06180b30599372e03280631b960ec46e7535ba52a1a129acc2f3100d1d3e3a7806e8d134a5434452bb84ce402a956c6470bb147fe323833325493f967f283c4a3e70364121828d0fc240d438a800300dd46b60eb90548eb30a4c3ac5123847e472a79bc6db2575254e00883a2927708ec9a4491b923624ec1ba89529e6b3cd41dc8f36a10b1e9c86e905721c200240984fef8d561a9426c4fe58f6220a27c8c61f0c3a169c2e64f8f8f6a1d6a7c5c5a10b7d3de614c91349ee7387c0ca8e1a9edf009400b91228d4300341d1469b8d421a6c2594f5f8e6a04ba7a2c6b50dd13bb61f086369d930bcc14c90cc9d8b0cc48424e118baa195246ac19b2559230644a88d903ea26fa42ec1f50b890c2e708885d09be0c2c460860d0c2a184c46a8e170a0e14044dd8445129e25ac4ce89a308d60ddc2d090830b7e1f943e549bb804a005c1c9806900ce01944ad89bb138625c41bb83991db60bc47bf4e179c2e23aa46ac85d0a02141c46086130c1a384437084df00ce019418482d311aa253c4b5899d134611ac7a248d590ba141c1858e111182185476448c190ba141c7c8885d1dda14042838e11061601a40338063004a005c18c88c111d6239c474844511e2182430788ef11da0e4c1cc83771d8a3812460c85d0a02141c70886e109be0c2c0338065061222f445788b505a6111423588d50c1e182446088c71e8b16843514eed90ba141c18a8f909c23217449185071c213b96009800523fd3b7e23590829d9311144ad852f134d3b161228f7e9c2f11144784e118a5e247a42ece11061601a4033806500c6217470c8eeb1f263fcc17883b920f62392708c06900ca384470b885910ba136c42b84e710a1385e185885d0dc6019403484db018a030c36586cf0d92185433e8e17136e3b141e1892f1252191c49b4e1791d224841db8ee49c230c2c034806700ca217426d8e111dbe3e2c70b8ec89c23019403484db00c6091470889b7076e2482773c35723e5374e3668dd29dbf01a40338063076e0f0c6f64df1857a23c26e9c06900ca11c426c49b780d201940318e191ba61294708430b861601a4033806500c6217426d89b71c32374c6f88e1105e2129483d88e8936f0c2c4db86e29d8b01a40328fff1fea12947764e17894a24824dbc30b10ba019403484db018a02cc36586cf0d9226dc70b861508ca3b1477388ee9c2f215c428884b10c60e6477249b7818a02cc0338245049a3e3c8d68f7290bb031406086e3249e1b242ba45d184361cec09b430b8a0226dc18580c5018201a403380630aea3b1430a85d11f1e37c47c586931ee6093442e45d1861626dc06080c50aea3b1430786150b9e137c70b92f30d26141c2e84e1780d2018c70b8fef048a2172762c5cf018a030c059806900ce119433e8f8f1fde17547fe49b78616031406180c10166019c03285070a0215d476f89b708ca3b14774c345060526de012801700461854304860f10c624a44ab89b707260ddc10288c703e63d7a76fc0c50166019c0328025002e3b9c23286090c1e24a44ab89b707260ddc7c182f11dbd3b9e03380651dcd3b96034806700ca3b941788f8a92b31f7c2c4430b8d92137c0348063004a005c283850106161bec9798e171fde3ba430983931fca0ed44ac4ee980ce3de47c7485d90ae0e64428430b818a02cc0348067004a005c185846525e6185434986090c1e0e4c2e88ee91e8a3dbc42b885110aa21741cc932986ee3dfa7b7c0671ede09341258f409edf019c0318de7048e37727a2c01700460812774c025002e0e4c03380631252255c4db886306ee37ac1268f6e8ba3009400b839300c617447748957136e218c1bb8241048a37d2774c0631dd217541cc8857048237ee1228dfa9dd33ba442b885510ba11ac1bb9083078a1ebc3e74ee980d2018c12082451bed1746034806310a224a412082451bf617546fb430b8d920314060856f00d2019c0328025002e0c2c7748ec506120b4c35686011e8a3de430a8613072617444acc91f0a5e) (ReplayFast.packedGroup 6 0x2efa557caaf0a522ac2a3cc1ef147151de2968cb0a8eb34242948d12a8e714a459e5471a88a42aca35546f8a56320aa36c46b1a7d51a62959468a8d7193435e86e8a8d314cc59554678632294aa32c52b0a5e2d72a31c31f13e9518629585330a5e3302a2fc31f1405517600e90fea8b714ec3745459904e1fcc2ec54578b4a19349e1545589e62c52a29c6d90611514636d814109ad513e22b8598a89b115c2c9544b858a0b0c06654498d921beaa23c4390c821a526acc36b1ab1510e018801f288551162d2864d0c4d510e1b6835f0b9a18440ff543386362ca2a01d40328662d22a01c31b280551063c282e6a87f0c3c5f85431863650c2a1ec30f177150ee18c8a30a87305ac9325437863e27ba9e5c423279550d621183e898eb13942788c74a7e34fc45c65433861e2f22a18c31914bd50be1878be4a85b280418a8afea8570ac434a5429803a0e4aa13c6d30d6150963658600a7f302dc05c93f8a847055413054218dae1802a0fc4230b254f6e9ed909ea83b0fb4211840aa76b0c6c9da541b81920d1aa0cc02f07d9487e1c3921e8ff31fe43f39318a82f141c24a53c78b424f0a9a6d3c7269918b62d2862ca82b00b4017827301960fb2a09c0c701924fe2a08c2a9281f06cc1a2540d863229a2a05c31f13e150260169096a80f111434254058d820ccc3755403862e2bbaa00c31715e54ffe0e180cca7fb10e434253fb8da218029fcc27300620fb29fbc4ef09e232429fac4ef09e2322a9f9c647213d4fc61998afaa7df03cc23253ed862e2bd26bbcd7707d94fae3fb93e990161a129f3c6bd0c8e1ba29f1d3e31a514f962228b20a7c7191c6904a1386320c3c5094a1786320c3c50b53e18532439a9efc6450c9a36529eec6450c9a348a9edc6450c9a2e0a9ecc4e909e631729ebc47d0d614f5680990f4a7a7015c1c953d1861e2fa29e7c30f17ad4f3618c831b14cd4f2e2178694a73f4e7c0b353c98046030c13953c786364f1618788f49a4f190c69353c3873217629e0c645213918b63fe87f90c594efe1988c40a77b48dc36f86b916b54eee1d38600a773137c37153b78c8a427a9dac30f17f14ece91486450ff620ec37553b1862e2bda9d7c31f13fd4eb632392a4a7570e2420553a986363672866c05d21994e9e3c5900aa74b0194031815ea7470c6451c539789da138458b538d8d921bfa9c1c4ed09de138463b5379862e2bea9b9cafd062e2e3a9aec3dd07254d4688386eaa69b236499fc31711314cbe18b8b00a65713b42778b24a59f2bac18b8b248e9f035c3a751e180ae47828b4c1b922d11d9e0ce87668ba70ed42e9472181a61c82956c6bd25594ace06d9350a1cf091487352a788264a9a8fec0db23f93cde27d8f36a3ef068c8fb4339852a0ce28ebc29923ad457e146915e8e1f036c38752af8d724e5a07ec0fd26b94a8e0cf932aa4cf072c933529b883e4aba945c0f52535484615192a2a3cf06bc959511781ea445a8e5c1a123cd09a614a8268905b106c4164825882e209240fc1a5103d206e14b881a9033018440c519380ae4e328c2c40f270544860da9378a1a30abc94550c3866641e239cc0ed0e7141b62ea8864a03f06d49974fa58bca4dca7d0c2a920c1374e27c8dd29f3f011c8904f6f8c6241b27b6c2a7203d3d3602782069e3f182c1d44ee58baa1c1a769c083010a4842766c43505560332752c431230937ce0fa828492df140c37149378d721b7a438c1f124d91e9615082348de31e94000800d23e11a26178939a89633b9410b4101818a12c408045d781b21c1a2e9c357007a091417880750e2a1e8485e839d015a0862258c0691f42019c7b680651d9a018c6f980c5004a005c1da83bb09623e7c1228fa50ba61bc4752849307262114769831b10e1174e03380651d9a3db40318df3048a0bc400b8025018a12c44258303065a01a47d083bb1f4a17541cc8fa910ae1b6c280830910e21abc84f923f0df221d2258c06700ca3b347b680691f42018c6f983bb076a3e7c1228fa50962174c1cc85d68ba7019476680671eda0bc40318df3048a3e7c34486f11d4a124c0ac83931ede3c7c3038f4d01ae174c8e5829b1f511bc6178824501f600e4378812f01520274490d0c304311bc601c82450e7a415c85687190432027c03746899f3e14140328ecd00ce3db417880631be609140348fa107263dbc3038f4d03a600ec27f821712de42f425787151f4e4dec2c68f1e8baf018c6f980691f420eec7d283b51f3e019c7b685d70baa1bc4282850909fe0e4c7b789770c2209844b882b50d121b7a378c0691f42019c7b685d51f52173c0328ecd00c637cc1dd83b51f3e09147d284b105e2174c24284931d4a03ec01c81330e6e1cc408d45d380ce0194181806907261844309917b2326142c36a93a109b912c6178806700c6212c25888e90a0213ec47a83931ede181c308826111de23c415a85d50d12421a258c06500c60e6425784b111de183430388f507261b7c24985051052057c47587df037e1622080c0671eda0194766810105e22392255d0b500e1040649082e900d23e840338f6d00ca3b340318df327460c0c19693a502b23c7c06b819500ee43449a690b70e2a42b425784b109560a6c3d087351f4e3ea409786f90022003c0808937267e1bc42e992cea74b01a47d080671eda019476680631be6)))) (q (q (ReplayFast.packedGroup 6 0x54a456b4ac795b22b3c29b8ac694d756b4535867f0192414c09c8ee894d7030c1588a6b006556c616e8032ab5f109c23055ad855e08c2ad5c43522ca031c33f418182fa06040b455a98dd21bbc35e95a78662311a8f9c05f23e5523618d948cab4b0c24ace8304ab4714ec69f55a181b6448a4f5c31b063e27aaacfc3310dda441c194559d855206dc1a25575989619346235431a86255d2ab3c5390a76534418d8d3e9ff33ffc7b48fc11ff23fcc7c98e191ff6106c2ea823b2acd566e29785311965559e06c956694d704e4181497d92c613844be4a17942e0c6c18c8a6aa9ff070c0c75397a72e53fc59d558f88de14fc841532b86364caaa6ed32b06364cacac19431063213b451553f7ab1e4fdca6e447b8282514426d847b075156661988b08ab2f050418155958d5e0c12ac9d2410a155646198935106512e5e1988333172d563e6508d3309da3692ac6c1cb0b3555fea02957f0dd5562e22090009e4b0d2c1a68f249f630cc41924f319f620d2c1a88f309f633ec41a68f26ab1334446a484e319191bc603086f0ab0f120429255858636427418f89f109ca27caac1ca4106322d22ac0c3332aff0cc45d1557d82ea1492abdc331064a441c377554b8d6a552aabcc1af0ae94ffe0e493fea8bf06b41a24a17a8be2e4a501ca17140555de0dc8302aaeb2dcc18f89f68ecf075c3b3557386624eb2ab8c06501823ba2ab7c4810a41355e35b8d56942b538c50a556d888a530c629542d89da3f8a50aca152859538e18d94e2aad711fc1f44f118c8a119a536c31b14d933e61bb8c9e87af101c78883d720992eee5dd8b3a98eb31d463384eb19f155a635a86b91ac1559e1dc8706aacb1af46aa5563816e02d41a353cda79a2e2aab0c1f503e6279aaafc35d075555762d18626aab70aec9ca55598a5614cc6625557862e0c6c57d55558a562da2aa9c31b168d341e683852d195d4a5e3229297246d55161bd9544a787190c9e14bcb96960c3c5e5555195ca07d45c753e98fca4fa2aa7c3772729553641c86ecaa235444143554b8d7e1b045eb5549817215daa3bd5490a5651daaa4cd090a663322aa3d0af24d955161bb8c5aa427484c37d446d88da11bc67e554388b2114406653b186364ec2aa0c52b17b554fe38894cca70f16c49c3553d969e13ac58d553b86fe126aa9cd0fd096954de83b8b44aa6b04ac1815303a6062082997c31b265d54ce18d8b4aaa632e4c1878c0aaa5f1b6c846552d86362daaa95c31b168154a618d8a76aa2b5454802543fa87e2dcaa00c31b280150f6a1e8b36aa2f50bc5b347f98ff2545a884c28b2211407636f901d25c9549e3e48820aa4b0dec1bb8c58aa470c6452b52efa5de2022a76c0af0fb215129efc439080d1dfe2d1846b0e121f8c3bf8943091a0b9a6d1d3df29da368a4f0c1f313c154863d887eaa60b4c14353951885a30b44314551f8a7214ec69e551da1ea2afaa8dc52f155d1eee29c87baaa3304942838496aa2f168c314428583ea0a14a8ad51125c9544e0fa885d050a54463bb87ecaa1f14bc2948d069a0314bc2948d00a8e714bca39550d861e2f8aa85d3070d1554260e480f6aa0f15941ec8522aa0b10b42b7550383ea49b25d4c30f17512eee1878bbaaa0347641d754ff89ce2c52a7ec0b90ae91e663888798a9f70ae434354f988f61ac2a7bc53b27cd53d61878be6a9e71af463954f185761a1aa77c7ef1011334e2998cd2a9db190c6cc54eb86322982a74c5310a5e2ca2a73c42d07d14a56a5e9295210d518632086fa994b5184652535f82824d7a67fc01d00620e3a652ccff0a6214a46524cff994e14b467f54e598a214c463054e3862e0c7c4f454e18b5a07ec2e653ab812e4eaaa6ecd1509e631b2a2ac52f0a5635b2995d32b164a2dcc2768b48a65753749959454a9bb2c6c2788b3ea9b70c6c50ac30f14294f662168574a5a7022404780b1017e4b4a21bc09524a2100421b80cca70753749c193d929b55376a7194e129b9538e6798d1309d63182a70c4e509e231c2a6fc06500c60592a6ecc8f09c6352aa6dccfd09ce31aaa6cc4e9162d0fae1f594d7885a10bca2454d58b4a190c31454d3824a126aa68d4d116d214dc5ad54d18a7614e45a64b2b8a6214a45954fd7817215ba796cf2d1fae161c7984f2d8b0215fc79654cf9e5e3f542c18fd8a99b11148064a1586322852a0ed41d0811532e35c86bb179d5326065856ea98f0d7c1f450d580ba4352a62d0771a7d530e221843f1901530635a94bf8c8e119a87cc6d921f152f63238684a9770c6ca1f54b988660e9aa5bc53b09d24272a5ad05103fd52a628394a8a967191431386970dd552c622294af90ba4c1c80654ad87324ab2a55c5310a523312a54c1250939529e1618260a94b07d40f989e2a9470c3c5f954a18d9e4c12a4fd49f0a5a14a466a549f9ada14c4664549d8d3e0b9aa4dcb670a522dcaa4cc6d9292f16cc35854958a7e14e46a554939ae614a46c75491965a14b45ae54878d561a9ca43548f8a522d82a46c31f13e5522e5af852916d5506e065941aa913407436f49e183ea2782a43c22b0c011e0e3c187e705ce51fc2e1548586e2126a4bac47312e9520e0938032a9030c3c5454975892a49341af8974a8ff0dc408a849aa8fb11cc02b8053093551ee681852d195542ae326944521564a925decbbd0a52) (ReplayFast.packedGroup 6 0x4002adfc53313dd56f61c18475093556ee32c8638ab7356e46898531196156e6297853319a95026a048270ab37566c68a853319ad51c60479470ab3b098c9225585884e15d2ab7c1772add559e14f8274aa53032ca945565853e0a9431c5549853e09c2887c0c7221d54a605c82c6a98b06cc84b547186be00ca889c0fb026106068498a8081cb0dac1f3404f83020394027818d086f141424e404f8302039402785cd0d56534a027c18101ca049424d86af009e2854ab88a172862060407286030112126c24e84690d4e11c4239900f09be0764184830502560cb488984371ffe1bb441c87cd096a14a469f51138d6a5672563c47329a510dea4a94c50a7635b20c0c1811f3e2b1c26f81cb0b3a05a40918436958f03943018f9f0112285c50a957103162b1c2e686ab0b5616b42d48185031a057c09c8033012e3d64889907d07961494a3b51138a6a1484a3b4ac781ca180c0c0818b142a55c4044804f03fe444c21b80310b5a076456385990b3a13fc77480990806413421686392a5215da774c0b52a912b1e02781ff086e444c50b8a15030a062c2cc85350a9a2b1c35386b30a4a0f2c83e86390c825614ac195a9106e20e43e68ee92aca0c64a388a4b14ca28ac1cc92bcaacb2d645928edf170951c618c82d7149611ac40b507d942e3d649e6947114ca0c645c24fffa25e5592563c1d903ba013c82883050a2e2b1a774cc2f188e3b7c6094ac788064d7c04c443788ae494a0c0d4dd1ffe03947cf8089142a55c4ab385a90b9a013c56381ff222656c40ec86390cba197c0c0907d012a03340c6818b1dd21b6c0a3830883030f8404c935f060a10dc35386db0301559e30195668303060429095b927b34f642925567a862285c7ac946d8a5e560a33fc2b10cfd4f5e21883a8a02b4054573531d895e2352928cc4f065e302a83ec09901720f9a563c5a9244e18f40ed8ac69fff0394018801f0b5607fc2e64fb787ba100a6fccdf91f6e0ed47dc4ff9890205dc7fc94e70a493fe628f852107d205dc829446d88da51b46844f9b82ea14827acc31b13d60c7c4fe864d13f506f609e81bc81cb180c0724f318db256c435849eb93d60cc484f4a6b863228aa4f2c31b13d9039687580510112171c2e580e501ce026416383ff070a0e0406180c701960a7c15082a3030a06340c58fff00a23e7c0448a152b6210dc0b442298fea18a2072d0eb0452279492883ff257e039470149e5a1d608a434a85cb0b8e01440448185031a062c2cc843514d64664ad9867f0132030c06382af07022792535d0eb0b3a166421a80511f3e022479882ab004600c4282838f012a03340dc815e8453171c114925106be0ffc95f80b92672285423992bf017202d40598051011256c498e8a6a845308a450a4f3184ee2b1c91342298b8e01440448229070a0e0c95f80b3016a02e4072935f2b6241f498e9431142e486cab38f30845343ac7fc8f6d233208a41568345019219fc34a422984523fe49eb8f6d0b96285ca188f9b2706142c7ac95930a5e55daadacb592b570c6452555938a5e502e18d940a9f37022402880672b6248b27accfaf1eb209e47cd55778662309a9ebc031070208c405b92be9ff3172c2e380511f3e02247fc935f01320e049eb95712b6255dc0f580332b260bfc08e8164ab3b1b7c410901321ea5232ac9c3092b0f04343585577a44256740d68166a7af01449af80990702022428586db02820c24ab895b0a6bf02dc05a83449ff3172c2e390eb00a23e7c044935f27ae0e0404a957707564e0c50b9431060655c4ad883050d4e561c7fc81eb027200ca7fcc275018e032c14482ab0aea3fe428f9566ab0f0224913865d0cbe04f4066557781121b6cab895b106094f5e02892bf071e02d405c83612b2e15d428f8ca4a6bf565c28550939622099c5c550159b86099c6274437a6be142a114c051086e039c04c83ff058e0a8414f919905460a9406580c701860e041c290eb0112171c2e58185031608a47ffc59913cb2854ad881eb0066561c3ddc6db27ad08a61ff8f9f22ca148c50b8a15286208a43dd93830a1627947ff4fd18636275a563c63d0cbe09c221bd0eb00a202242e3843724a20d7c1ff92bf016602d405c80e526722854ad8931d158e380e282859c958f11cc535c575030a148221bd577158e172c2e390eb00a20224add923107022854ab895b1086e1a540c58599086a19fc53582af03d510de0448051142a55c4ad88a171f3e50c421b91c9030a06340c595ab0a46456c29c81690a16380cac94437a1d61a52114c08900a255c4ad891eb0db6456c358853908fa00cc0f582291c0610dc26d923d21260ea221bc0890996051c21b4e0389be12f4ada923d152b1ad491b832d2029279654a83311eb23f447018f9b04962792ad8c2db2b6155c603380c32ae156ee56390eb257e56cc34a507d8ae615d48b2817720fa4c72875c05121d556e60e195b78372059a54aca930c9a2a52ac3d5870aed56d6a8d8ad6ab6702dc05c867eaaef2b1c0288275016e0aac04c84010d292b1e2e585c71f3e0224913863d0d1a197432f92c504e2008c0f38ac724620254066818d03162854ad286db1dd21664a94d04b2aed3ba62858168958f09c40f38031258a01447cf92bf071e02d40728345030a063450a8305263a1a9c0b485250a0a15b47988ac70f76)) (q (ReplayFast.packedGroup 6 0x21560d1917c908b3c9c79184af1d6d04062d4863881a3247c068884510aa22a44be84a900ce019418788f506060c2419686af126623ac4e493c9122a040421f8945112a099c092918f09361e341b883850fce26fc46089428203019403185290a62264c4a2812502be126c44a817f04ce14941fd810091d7019c03283090d5e23ac25480c30046248c4e682711235248e48a88eb00ce01941818933088a0cb4491878f1eee463c0b582630c721be429485211325248e388900d1129247e18d88449237196c31c48a990aa2114254831b12d52156254897d01a2211418590450a0e14d4a2492f30a5e14d4a2480c5018601a403380651296247c29b894d1246239c18486af063222a442a86150c1a184c4ad86791236255a491c91f129603140618069004a005c18888550c1a184c30a895713760e4c33c891b87321114832891b1fb921160688923115e21144a7c50720892116422934c924714bc25448a3841e177a422c0d10952228c422831f12462362454c0c50186009400b83932b46147c302860f07c219e2451c8b50952034449188d90d7213a444e897d00ce019418482d30d5e0c0c19686df104620a4415878b0fbe1e6c193816b129e228c254806700c6005c0118963087e22a4092849b274a0e140df82071d820d4a4b1c96300ca018c2c481bf2651258e29a85371b95248e8228507124525664ac882889c3036403940d181a222d4187957111d1061e29d830a81a33ebc06884a90616141c29d896281a301940318165024a3b8406280c10aea12a409289770a7626dc18584e100ca3bac0338f9300c6059c12282f102f6061c78c8e9b01a200dc86c4977895225f445a89770636268a4bbc30b063625da4d1c6e3134d25f63538a952a322a5436686c9061612a436789a313a625f429d9606952b274c54a86a7267e137c83a9340a67f12a44e98a9509de1b6c18b907711cd2a564e986a7278a137c83a84e093a7274c54a830b11b24cfc54a830b1f5d2a564e984a9152a4f1436486cf0d9a268cb03c30f11694f1646c89770db64f1254ac9d30952127c54a88d9134e4cfe36a93c4952b12a429d86c90d9e237c18788fa93a70c6c54a84a9267e1b6c36a89d311692a56033806506360c5c44c86d506062a5446f5603883e074c8545329824a057a7bbc2d7064d3b8625489638a5e258a76cc6210cf13b0615a82609b97148445c49d38a76237a4d9c2ef1eed26b6034806700ca3b6476085d51da1269e4e9853b12ed268e474853b11f526763c5832492d714bc4af494f8952248e29788ae89bb1b4c034806508f2158426e48eb80ce019445ec6ad0d4a0c22384c2d70e11216693485dc895312a44d6831b117912a618585351b9612a44b58501252512a6254830b2c0621640348067095e128c7c485070c26253c491806900ce009400b899d07264ca2254c30b0a6a580c42c806900ce01946e58ee111d61b3c30a8309134e183430986af05a6268c4ce8923247e16844b586c3073212a43a487f30bb24ab4320944913653b861788dcbac06216406280b300d201940318025002e18543098dcb124611947708dcd077e0f0c76d8ee30a0e0e4a6e5d60310b2185406280b308ca248c30689a30c26009400b8dcb07320e4c6e9896aac0b12bc4085603863222f2270c49f2682257c27089acac030aacaffd2b904e549ae35e926a8673067419c515f85e2457aafec6cf20213b2602f8ec8a18b017486251e5854a4792842c05d210957ee176938ea15317548548edca227065488952b3877e00f403851f18ebe1c6403780050429204695983b920ae2044008800323e157e604188d4abef02541eb55f58d921bec158938cabe71b4433986fc871f01541c755f18d924042af7c55d0b3157b607990eeabd7141424b466385760d4a0e6c663039957a61ec851eabcf0a9494f53f58aa2166263acc750a9a4fd463384f31a1d20ce4199236abcb18e47b68600abc702240478408abc3022c0478524abbf503c18355db828a13649eb84d6a92356c43dd51658116023c05d916525e951a609c830881c71a9c3548112809f1844027409981c602627d7d57126992cae59594909e5f0c6ca344f259e4a3ebc1a88f2eab87099c8c753eda9764fb2ad2c1cb031e05a40af84ff24ed3ffe35a8ffe8bf717ec35855a3802e00941c754e583760d1262ad4e50a5e14cc62a54f988e611dc84b54dda92a568c6b6546d835a063aa21c6db29f1355e08e913e93d744bc6ab404f8c0627ac0278a1528da0e14204944329a60e1420586a70d561abc239941d0d1a18e496295a4a8db27ac027907d009e27aca3694310a6250eaa36c9ef286241f609281cb0a0a165c0c7901f092d27be18f831b0a6227ba4f5c60313d6137ca6e907d2b06072c2ce84572bb541f6a0584f113cb0c7c4f249eb942a285c027946d2ae2577c22b840713d6072c2cc85352b060f2c83e83e11eb314acaec49eb88ae3d644f586412b861a52aefd5bf2bbb560caedc533287750ec59b55bfa8160c7c18d95bea8db50c4aea946cabb3519c5b355d783fe0764a9755d5ab2650c2acec16b2b39574e1339244aba3060c29255cf8cbe559434a55cd84ce0a02ae5cb3d0a5a2ca2ae4c4730a4a060c24d55c7824a4c22ae2c3991ac5570e22b840707b60f8497585a9221e55940e285990b3a13fc2bb55c18f5a) (q (ReplayFast.packedGroup 6 0x20c1748e2524e2387228cc057032206640cb8195032638d47148e1b1c3a109c2c584c100ca022c08485750ade49dc37b851905ee4144b3556918fc2415438a800526f55a3e04280871c4a38bc2119288ad1b086441a90bd000258e2b45c23b048638846e39689ad0e45b47185687ad0a371c81c80eb2ce15a16070829b04865a0e1dc8ee4a78b0fec9e24803847609e440151a78376109c03180ef25120ac437c904b011e1a348d35681882e10447178e31011e23aab3fc3fb1c5559f60a88e1aacf7146c82e567985d20d1a7d0c28d20aa24ec0eb8e211f4238928afd15f1c3544d689a8e1aaceb06440ca81932ce959ceb398e1ca6eb06449ba8e29033a0684b3ace1d1c3659ce28d8178a6eb06448d0c6f906891ffe20893750ffe1ecc86e87bd073a25141aa801306ae0fbc8d08e2aa6eb0a4434180e10822194432a86210dca59cc1ce90dd0f82113c2bc91211c3a06740cd8e291c360ab417d9374ace706441aa904d0a3638740ce819b1c52386c15682fb068d4686216808f05221a0c20894c729ce146c3108e1d23c206740c9819b1c4238a470f8e1b2ce6388c2ea823b0ca2468410a567380ca064434180e1055a0bec06680eb1b8e0934b3a877b23d63892893c00d05221a0c070841100c21cbc89387c32ce559de71396758522038411c83b91dca388c341841104a2388401d80730e3a1f0c4a296738a62113ab38c3511c3d171e0b585c71b8e05540a88e331c3e0eccb37ce2b236a59b61a88e268b8f06dc03583bb076a0ee47198e2b1c62054c26084270b1645a42ba856f003600bc085810d0dee1ac42e3839107f61492b35c363006559a681d9667847a3882b32c29d082a0e9c1d4849f099e13142e78e351c661b9c0d28655254e1f64400512d8baa0d5c20f83a29e3f127c2678f1f1c6a119421086e7034a44b28dfc41501b6093434191bf00ed4b7682585928bcf179c96e5663a1323e4270ac0cd039a473421386949c13385470483b91fc538561d883b51c294946521833114313126624832f18012e76199833117393afe26184bb0d613aae26384cd211d38f6ac092509c7338e413e82791c7938e671c827b1d7d0fde26986b0828f051c36d84d687eb0fc475583f51c610fc61fb83f11c5d45be06d916f1dd559860ca84a50269597e2088587076e113ab2ec01f075103ee07d90c4acb7156c8e65659863627e23dfc3f11dd6188c3df87b507a13bae1f88eeaa9e7013403e5425884220ba618c5af284915ce2b9916501992546618832f17b1250635f94f290930c6c42448ad863622b2459c31b1165229e18d88a6927b25044a885311279250629785331281595e42786ab2bc15956435964910c126061c295e2927f26044a08529127d260629685311301459605f91648453573413382290edd21ce439831911b9594e05e80bb067d59464d085291305593e05891b8909f023c046863c908721ac4218267109d0b7e018802f05bd37661c28dd92461525e3689496ac9b1ae4a44d4892631592e1ec854f0a3d5926046808f2331591e2b09132ac8b18048278636ac8749b42ed81ed04160982b20cb57088a2c5ab1fc30f176156ae18d95aaac7b146c82354a583a608fc10b4a5793ee2dac0f88a7683df529456881ef14ad42be85785beac770c6c58a56398e2a01ba45bc31b116d58de0e690c8ac6b15a48e6430d8db20c32b19c2d704ce0caa986c5af0c71273632189cd261954561339514ac6312fc827436b86d6145c1f65183803a460ab17c38509295246a488032abcf10d4af3550baa161712b16c435085a47d2b15c47901c958a623895398db6050426c479fa89246a4839437d8d7e54e4376409986b20f443cf837c808f011c04c522388e2488ab13d31b09e25222b12c0550929588e19b82d9064958863228628ab7716bcadd561f8d1e4e72b0ec6470d7a119ab0dc4570805586632c91f4ac2f0bb4b0ac2990431565635395949dcb107c77256138cea19e421a86feac230aac139560f884a0eb2b06c59301e6165ab04c41f2c11582e7158e231c5a107c0e9960986ae0ecc854492d8c4624b29f4c03b27d1581e01d8070ab47090c8f854cfa57209c2a63c42d266d507e2f58230a7d74ae483553e9849201ba9e5c0b50192118a9e4c10d02914f1621194c6a74b0f2c28f532980364ca29a0c2d9064d391e04280831c8d4cfe2e48ee0a65300bc1c852f383a608524d9c2f11365480607784651f3e117c2118408a313037c8c44f2d9e5a533a8f5c1e1054e08ba8e9c0ed234b0a84167517d88560d941d75151a4120e748a7c00d00264152892c3b723493f9621086569f5f15442904f938a9e507c28f4f27862e0c6c5764f198282059a775c40f08993b8602b82069d831adc32686e89d371aac290852506da539a6e5c42d07cd2a5632293e925c9280e220837513a71a1498385be939b0fc434249c9a91217124dfd2010bb126ee205846507b610224dbd3cb0cba18da4d3c32d04160c124d1c7f3107525de7f286de92d70f9428f4963a75a43949364627a7d6189a4adc05728e1255e2b091ea8baf0a342eb494d94060c6418a8b0092972ffc1878b84928b03848a8493380b64492491c5f10ae1247e17891d2922b10749a248f5882212949a248eb81de018c0dd914e9183023415380cc9153105c1ad839a912b09d413881e90c6d) (ReplayFast.packedGroup 6 0x38d43eb84a11c66054cb5c47d79c6a028402d80cf0fae5a541dc8e31251e03d470f881f1c4e066471780872552584c14693711c511f5e71a87d70f4215e40e78e1f0332151428696bb073622a41ab8e2f1c5640942cc56bb839e5ae670f83b92d71207e3d987d7014202e4b4a83b5077238ac718835f01ea40941fd845f0d1a389c28683e90d0238dc310881f052238a432882fb0baa388ab4ac1410392387cb4a96b99c6203d4b3656958b0631c28c2c0f51c6203c470f80cf017202d471583f325660efc38a871d0f3a1f0c8c2844b0a1a15e42c1856f1c69584e0cb828f0fc10816713824d037e01ac07b8169019e4dec9f48035000a388428c85cb2692388c0ec82510409452e8a58076845b021414a90e0814304f403282e9081a5b046e380a11c665af41168e2d082e107cb5c8e2f1c6e388c04782af019908b60a0840d075a01940a096c1014205a4b5d8e311b8e17a471b841b084238bc71a808f2d2a47e41168e2281435b046e380a1015a10340a082e92c2638c4208840f082a38b47178e37233a45f471585cf0bfa4acc7118715048a42f410c5613ad82371c05080ad081a050409e8065124238b4b61841d082e107c71a8e2f1c6e162cb63808f0aea15bc71186d50a2e0be415786b1019a257431785f508b6584a490c2e9233a583c1d38e2b0b9e1b648ec803d05f2388c1228920ad2b0504b4a96c7887204f417496c31c525ac40328153251e5ae47195145851a0a4c71391451c495b1621486f90b1615d2b61c141027a01942068417083a107c7178e351c6e023c37c904b0aea162cb5e56c182820544b608e312d6238a417b82ff2d8638b420f91d3056238dab61d1d920455b060a096baad7b0504b5e816901de5aec71856bfa09e38bab5ed28f2d77104420784151c5a38bc71b85e922f95ae605080ad081a0eec20b841f1c5e38dc04780cd05560a947128e2703ae090cb5bc213216601dab58c34d1c3d4a061b19280acdf019c9f4806f1c4200d40ec803d00660d8c7154eebacde3baa892c19502aa386a775d66d01be0d6c207806301da46d41f996b11c6a3bac0cb8195032638a470d8e1d02aa022c719904b224a38dc3e090dd11520e7424f85d524ee4dc617d8e229dd746d471580ed04be037c1ad8061081e021c9b8839d21ba1f048708eeb051244629b8c439079646d420283f301da097c2e7903900fa287c710801d047a4dc471156b1a36a0fcc06f840f0b06112c3e090dd2d615abeb578e34ad6b0a24145828d052238947118e3703c2095ca0f56b3a24e387cb37c3b12cdd5a7e14680e1086a10bc71a8e2f2d3e59c2b58c8a92d5f12bc2508e1b2d5b0554719569f810e104403091272d3e437487081a32cf9598689380611c4e0384124803b00e61c543d090bd2cc2388c14681d32d0a084c71b82e9086a10bc71a8e2f255222a40d1819f093e386c93b8e1cacc3449c71380e1049200ec039871d0f861c6c3be87150f4259842e796811c6e10d42178e351c5e22a425796ab8942386cb54c1531c655a06713824901c20a44b3b8683258a0b0413c8e24acc3103407091291c5e10bc71b86830a7b14f422753938292386a93cd279017200c42f883a892a7091c4a951d3883a5a0471a495392a6388c8e996a9013e02a4056828b052204d47128e3720ae1c649f48dc7272638c41db88a91c5e18cc83451d38f4e1eac82b871d2cc204cc09a8e1f0006027403791d31b8d5aa64a98e232d52371c06c83bb27d21c5439a8133026a0044055839aad535aa420883b701c20e6c00690cd23a6387ab54ce312726107c20e8e371c6a0abcb4096a7869638a29c9d3451c56095c84c4953851a0bc44a981d3273638dc9c9875f0ec642f482b87ab0e2a4bc4b308133026a387470f8011000602740d081a301160e6c0378e291c6a449c6e382b111d638c2916d1d31c4603ac0ae94f31c6638ac146824105e248b4710916d1c6223d43d387a920ae42b4099800f042548b617881d327364e4c3b187ab2689474e1f88e3701d6018c1cb82af0bd6095c9628231046a4ad40ae8e2500520b6c7108e3302a209e470d8247094a277c26d904b24590fc63ff81511c36474c71389531c46095c3ff81511c36474c71389531c460574719841f01d653cc71583b3268a1e9c86e90570f820fc417482ef1c520ab49a943f180c604cc09a9285032206840d1808b1c5238d415688eb019a38c421683f11289254e148841f2d16175417882190ebe1d8c82b87ab12a604ca8e9c7ff083e46d4715815d1c660ecc9a287a70f52437482b90ad0f82474c711829b0baa0bc410d800f0265474e8da8e2b04be03ac8e982e928b9474e07592f1026a38740c8809d0346022c89c8e35085a109c8e98e2f1c621a0477556a58c4209ac71256a3a2725a8671196692c155a7e45487ffacfa12943ff569d81b601cab4dc2e90265449e1dc83b71b8e1ffe0ae8e32847709e411d82c08a7b0ee420f880522520e848938e2f0a7a1ffc71a5353a6a601f2a2ec25328ba01f2b4cc42d06d55a5e09e8306ad2b413c716569386b253cc715566ba35a3894046966b1b8e0d4471382a301da5a4c70e8083106a415417881d31c3638848e182592a515a4e07682a3235a3894031808b03660334938940f05d21b5441a80871c5e10b48e6825f059d46b604291acacd7017cb48968d010a))))) (q (q (q (ReplayFast.packedGroup 6 0xee4208969d0e2a1d943d087350f3a0544b30967082a3389c15786790c4209ac7129009273a0ba4717835b11520f5428681511c36594e17d96a682a3127c713806702a212bc85f8e331c6a38740da88c10ade163407b51a7807617ac21c84330ae2469c7158621077e5a7438a87650f3a09ac712939d1c5e0fd4207835907a148b612a8e26a34f0abc219867891ab03ac70f80df00c6469c2e785d51c6e3bac71788d501da59b246ac42f011e0ac482580cd1c6a06cc2578e1d010644ac46a8e25051a587c71351a783a603ac70f80df032a018c10b875f20ae04d4097966b06a212bc942829b1c4e38d40458e3701da412a708c3f11c5203ac70f819500c603bc9168e232ca61d7c3b190570f2e04d4097849f095e4a1471a81b5234e162c21390410aea38dc8a286810dca3842b29d39b05120a34713936784be471a916c25711d70ab407780eb1c3e0654b27909900fa23ac715801d1c6a0d5c11884af0b9e48b293ec3f11c5208e411e82471c4640bc713522da6ce04d2817c2ad01da0b1a4a9c2ef03a608f414c8213110f1d7c3ae905721c21ffe004812e87e303acb5841f985de386a0a8c4a512a503ae07581511c5a0fc40fc8e371c521ffc713825f09330a9488a415181d60544711825726e2007c03e4151910e38a424c88871c52082c075815d29e601f47198e2b02a2007cb4a8e1b06064e0417981a11c6e28141de8e310d12408a3ffc4990ffe48b20fcc3f11c6e40bc711927d04be389c0fc84292d3e38c293ec3f11c6e1ffc075927d1c4e48b6916967cac0f4e6c710527d85624452817c0eb205e465e12b807ca05f095c00e82ad046217c42f58e2d07e238da4edd1970269221e81781f88eaf496c717449984be0d2c71341f981d640e471081d30416018c0d693111c4a0a4c0fc823904be389cb03827904261d7c82b84991c5a0fc471b82b1019a1ffc0459653110e38740a096c28933018c07593111c4a40e471081f904be389c14981d30472082c0d6960704261d6c863826b0c42599471b86231c5e413c82e8479093e496c2e7836502a2386c63a8e1d2cf6057426a41f980c603ac9888e25052606b481c8e2103a6082c0ae94f300fa05447198e2b0032007c01a8e1b019a4844178823d0562389c1098e3704f21d6cb0589db0eae0e9c0fc849906ee2772817d02f1c46095c2f8927ca05f10ac71784251c6210c4206806301d606b4b328e37205e389c39c91b504be5a54b5c502f853603ac81c8e2f010e38d4718824101c238840e9820b02a2581c70d8213215a40bab32c2b1270210cc01580ccac0f388c178967ca7ef0c8c0b852879c6e1a0c20a80e10b9e0a24065849f2c0e386c02e81a10ef2388c15385f71c4a4adc3ed86510caa188c3738e2f1c6a4fdc94347798342017417985d121c243a43ae800f04351746004800b0ba108ee34180e105120ab41548e231c4a5a1cb458e210eb21de411d5607874a59929a4c08503ae24ec9a48e210472090c08c8dc6a7ef127c2678e1b0a3638740cd92850a1a04c439b874102dd4c3614482a10546388c71481d705e631d610d873b25e113b671b80b7082a107c210841b1c6238b471a8e2f097e38cc98684bf20ba48e42a68561208218249fb864f18ea326c6ce84ed1a55200e70d81a31c6a066c70e85cf093e075cb6a8e290546389c1588e370dae032c06180bd09b20e94b03967b1c5e188c4018e2120a200cc0878830adab0a240d082f32722086ab03c2630cd64c32979c5cf1c660a2402680571b8e388406d83c32c0e1c5485e96d51c4a0a9c711823f25e55b5671085cf03aa388c15082251c4e09e412489daada706540cb96d19c365b3617d8e28ab0f0bec0a4810b2b0d07560ea8293047e08529a5c0f51c62103c2088413082a38bc7168e351c6e0d9426794b8a16742cc039513781da371c01d80f11c3e03d471880cf016e0654b668e23226e103c20896cf1c5e38b4118823722fa08e4174849f269601ba89bc0cf01da371c0788e1f2d9a388c0ca803b010a02e405b91371c5a5b44118823704720ba4037882f0e2a0a5439a8e29026a0bd417e849f2a0144de0788e1f01da371c0ca808500b603d471880cf017202d41dc8811095e581c24f8e350e2a1c7438b87e10f8608b414b8e291c6e467c37c8681226e15d2b68c03101720ea2b67c40f0822104c7178e2d1c6a3aac8be56cd832a0a4c8735393893e12bc9c956cb8346066470d8e1f02a259846e356c98e6a5b1c17482fb026a386ab63c5eb20115b0e9788e1aad7b133c71a5033882640ca9fcc5250aed1c9603481bb08624a2406787251c4e03b46e38f6d20e3439c7114725a03e10c40dd92890e4a38bc827851b27f2133484b863520e11c9621881bb2512033c154805d010e103c397874b0e4a38cc75284bf1c560fcc1d3835907a200c4b5dc62104e51c9602e8724ad730574715840507e638cc50fc3bd143d1a2624f829b2d7245b43448e20ad731d7c82b82f10269599e11c80ef0232599ab4ac04b2ccd584e11c903900fa388400f9371047a388a9b8c5f124fa0ea2954c5cf0d1e19f240fc06301da03323ebc3b9077638c42c58e328ea3207c71a87d7094238cc0a98e1f033242f405082e900b6033c1a68e2905f6388c12280770e321d4495487e10016084a954c199019e02e405a80b3228a38c42c181c0903f) (ReplayFast.packedGroup 6 0x207685f8e31082200447118191103a387c06f88d5095e38d40dd81b51c523874942829905e65b6246ad0bf1c62207470f80df082246ec71481b31c3a57e40088e23051a389c8dd8e29217e38c440e8e1f0822037c4088dc70022388c81d8e21047a0bc446a51bba17e38c440e8e1f0822037c40883f11b8d207685f8e310822004471180eb035206bc0d68dc71c3a38d471480db095e2072886d03b1c4142fe85f8dc701d6387c0088e232376389c14680dd221946ee0639366a21b0044711910d1c6a4e3c93c8083001238740d881b31c3638a48dd82f326c9443688681b91c3544360da8e1d037638a40088e2305e644349b2c73b26c94e3e20e938f1c594d960088e23217e371c8b69606a4f342fc6e3916d1c420044711805f032202bc3969057215a4d9493c8e1aa6cb004471181b71c520bb49cd5279a17e371c8b68e210022388c02f819123764a140d989531c5146ee0088e23032246ea85fc0111c4642fc71481b70366386c70e927920ae464293cd0bf1c5206ec71a81b3035a387c06b93651c5a4e3c70e80830022388c02f81910e3244747109279015d4e3e210841926df38dc9b78e2ea4f3004471180c7051a49e29b2d0bf1c5206cc70e8083035a387c06b81bb1c6a06dc70d92850022388c0c880c7083a12bc9b291f320ae389c38c911d222e388285fd0bf1c3606acb58536f86ca4e0293dc34f1c3d42fe0088e2305e60a640c8927b217e387c06b90e6a4f70044711873d215a09140088e2305e606440638f79271e03647109279a22e389a48ac69108c9094e85a807680db1c5403b401180da245439a927b1c4e094c0088e2924f25ac29b1c0c9016a119293cc1ab03f242fa098c0dd01b2008e70f80eb1b8d004648a8735002201b40c881b7036649e470d92851c5a008c0988e372d8a434293dc3510696387c0d68e28a4f306440db81b30376386c94293631c69245638a9279122a371a93cc06d04aa09447138e2101b24fa2008c06d04a201b47108011245942fe0d581a9217d004648a8dc700760ba400880d900de1c5439a96a7239706dc0d990bfa17e386a48ac06d01d6094c0a1d66d1c3d03fe1d68e2c80db03fc0a18dc7027a01b20a1c14301fe06ac70f80d700b606e471a81b71c5200440c880b5018e01bc38b891523d638941a7822d1c4e108420982cb1c6e1a447184915827a03fa0a1c0ff018e030405d803b007a388471581d9046208bc36c82f902864a0207fc91500da472c71b8e1b016a031c93c8e2d01fe173c93d5279818e49e49a9c5f10461472ea0f80b5003a01f448ac9152c72386a48ace1f0192031c06080bb27fd23ae01d8e208573032405a936f00f901b605a80c726a500460c880b5018e08e40368e1b036e06e40d58e291c6a387c00882b9046a055471991cb0b0238dc21086e729e617c471589151c590ae6036813d1c3501b611c82b900da004215cc239018e08bc00e80b500fa0042036c06d0b9e08e42f585f11c6e38b407fc41f016a53cc71582e901d6387c07f8e3111d60fc471440ff883e0d5c06f83b12db60e7471487a7036606ec82b928510aa38d2036c239016a031c93d4011818e371c00892b52cc900466e3805b032202d406385cf0bd617c42f78e371c5a107c0088e1b036e06c40dc81ab1c52387471a8e1f053a1b9c04180d71dce1c9c3968e2b218e1f6c32a868100da08bc8f581d11c4a09a415c82cb1c4d01b606080bb0456092c17c814325023882008c5eb1c6e17c4716841f1b8e01b40088e35035e5092036cdc7018e08bc0ec9664802338b42578e370b9e064417481350e7e1eac07f83a300da003400890c50522443c713541f818e507aa12d6391c3d472e063813d0bd608d248ac4a1122a15243ec87a681ff12bc1d04023847203fc0d680231c3d03fe12b8e290472371c07f80010012026c037824f8e2a1cd48e540ff9b8e38a414e96391c3e06a40d78e1d1c6a1084a12803b1c42093c07f80d91c4d50960d78e3508420a7411c805d0322429482ac0d92459008e0d98e1d0106095c6e3942520aa008cb615055837638d421081b31c3a020c94281910192031c6e380d7284a4c7482a8e2cadb7064414e841f2dae12bc71a81b51c3a4a14b6cc08321895b5e84290cd010a003471283a30b9e4b1285fd0bf1c395b0e0ec8e20ac7306fca4bc12b02bd03fe07f808303220bbc8625425819202d40608297053a38947149311036e057a82ac0832bf21ca424f803d0f4746747154221a0aa01ae3f080052c71008e0d681bb1c3e509471a401583c2389404281d91c42088470d96c3055a12bc71a81bb03a2173c03596c51c6e107c01187a31c5e0054718928f01ea387c7138249105d1e8e05c822b03c2078c15681bb0b661c3ca4b83468e1f18e41b540239c42386c2578e3503a200a4011801d019a109c2168e311c5e0054096c07d1b8d00561ad8061007644a438787a3025a0052b62c5eb03c238940ec8e21093e00c401480232daa38b425784a51c6a38cc21a904b0df206ec89b91e72d8a03dab61c1e11c4a0764710849f006200a401182971c6e5b0c8258e35095e38b42fe96d588660ebab61c2971c6e0a2c71385eb226d5ae60758e1f2cfb0becb3dc34d1c5159ae9609665849638828acc0f122b1469e289816e82a308e421c825704aa09442f58dc71c4e388401d91a71c5a)) (q (ReplayFast.packedGroup 6 0x18bc95541e5a2763aac71a81e303ca3afc71981e1006200741d48e371c4a0a5c0428023017210ac717863f0c4615048cb8dc68a8315fc20a805b0786322c86491df1932327463f844f0a821c3289dc0310755449616d9487293131d614d84af0baa31d288fc415083e106c7188e2d1c5e023c40a5117852a3892877c023256638ac1b1807107720f0c7168e331f4a17c475f83aaa1bf105414e90e0a1b7017c011824505da429c3ae822d032e068470f8e1b02a643368c08e32a17f0a7c88b44e184861382815c023087238bc1fa840f08953b262198011054a207c00c87388fff388c0e98e2d1dba1d8c3ae90ad0f563b24b578e231c5a074c76e875f20ae1d7420f829b00be03ac70f82b91c62008c8158e3302aa449470d90e105e21ffa815c0231c4638b40e98edd0ec61f0c0758e1f2c16597c34191b51c4d3b2620f829b0baa017c0758e1f225a0e8c1d08e2b001a01347648e35057238c401183b70e5a44947194ec981d6387c0cc90e1019e037403e825f1c4d38460758e1f01ea097c15c8e3503320044031964f18a638dc210807d003e46d4715916d1c421a4c2e78e111c46074c14d8ec91c5a2054212902b074e5a541518579093e0854714875f0dce4752764c2b91c6a599cb048edd1c661d8c0aa87ab1c3612bc8964e118022018c07a825f2c9e314c71b82b91c6a108403e801f22da388434985ef28ba4dc4b3182e92d7238b43718e111c35314e15290ee983b035c03848d581d6371c71182451c46173c0758dc70776107c40e9617268638a471082a3222d20763b190bd0f561c541ce800700e91ef61dc8023083e0a5c3de81a5034606647148e1b1c3e0a8c40e85cf11a9207615183b90046107c40e88d591aa08e477282551c4523560788023059e054c3408e33094215fc60e83a0903b1754711825505f61e923dec3b90046107c0308297010a1f8438a881d0f7a175471192c11c4200ecb3580728f7b021414b841f00c2008c39787ab0fc21c541dc87bc903b0184011872f0f561f8438a83b90b9e1ef69a788048e4b008c03080eb236a387c71581990762437a344c01101d6097c70f964f1dd638bc2169139103e388c15285d51c6d12ae05b842d0c6656cc1b586f32bfd0ae621380ef057238cc2c584650d26094a15cc0ef084e06447168063002245b471082171c4e097c8da964f1c56033489c835707660a947118e372cce580a0c8c191003e1ce4129ce27042f03acb384191a7ae0644106c5f11c45064621883a7099e386c263849f27ae173c0758e1f00c600440c88e31042e008c2f185e9106238dc14d95f90ef2083470e8e2904725a54045810f00fa3cc484b80b7266908369eb85cf08620e9c24f84cf1c3606541068e29004646b4afc8e250e4a387210bc1911c62105409f420d85e64e44b0a419188620e9c26780a5027f4e0471b40dba15a2632052c0eb1c3e386c0ca86888023036c6e380eb1c3e004471a81bb2cf5004606d8dc701d6387c0088e1b036e59ea008d0bf1c62104c06d8dc701d6387c01187bd1c5a004471180c9027e06cc714829905e602942e783ad24b6127c7178087219904fe0088e2301b6371c09f828d1c4e40ec71081d31c3a42fc71880eb1c3e160c20987bd1c5a064406482f1232208f439e873f215a1f7410b85cf075a496c24f8e2f0a26151209fce1d01064a1485f8e310826008c0088e2303220bc486240db81b642fc71880230f7a38b40088e2301920f0c1df8e331c5615c48ce8ea50b9e17a424f84c51c6a38dc70d938f05361de4afc8e290366387206dd0bf1c62036c2098e35037638a40d796b081b742fc7188023027e036c70f820d1b8e094c71481b71c3606cc70e80111c460bc48c8873d06a242b4713903b1c42074c11e821684a7036cb5840a58022388c85f8e31004602940c882990f7a38b41798779106a127c11c82b8814b42fc71880230f7a38b40088e230192021c04180a51c5e38741b281b10366386c7148779093e0e9a106d0bf1c62008c0088e23041a020c00080091c3a06c40d98e1b1c5212ac8f1420d81b6387c85f8e3100461ef471680111c4603241068e370bd215c4715825305320a4c1468e291c4a389c0dd961f1c6a4acc1fa8583223d094e85f8e31004604fc0088e23032244f2106d0bf1c62008c09f87bd1c5a0044711805f0322032414d90e122761c5c11f92b300e23884715803500060d742e583a721b6127c91c9035098a386a06dd0bf1c62008c0088e23032203ac0d581ad1b8e386c9f08e288047036c06f8022827f173c1068dc701d6387c3de8e2d217e38c40088e2301920ea41d6925b06ba0d9c24f8e2f080a021c1f9813f1c363b2471481b3037638742938e350a26314a106c5cf0f7a38b40088e230322032410683a924b60d747178e2b010e00f41228932841b0044711829904220834714825323951ef60088e23103a386c0db8e29053242fc71881ab1c3e037c46a8dc70772104481985d50f7a38da819c2450e0d1ef685f8e31103a386c0d58e1f01be10440d88e1d010606440088e2300be06dc71482990fc21ef40dc8e350b0623546e383b908960fbc8198681015e1f6406480c70b9e19f4372938d0a8e18742868513047238bc4999337007a38aa46ac81d1c36055485f8e31103a386c0d58e1f037238d42c18e330b360edc250813f18e1) (q (ReplayFast.packedGroup 6 0x388c0118e31084a38b42ea8a5104b21ffc7104511ad16389c12296691b8d0e4620683011c46042470e809f0722067c0c98e351c3e10d4218842701d638dc7168e311b8e175489390328723103405c83011c46017c0848e1d0106027c39690e10e5e42b43ed90dd0e96144471b83910856108c7168e310baa1cac0098edd04725a2c71387670c4244643284767805a09ca395c40d073a20141db96ad1b8d0e460848e1d0106027c20683011c46017c397874b0a2200b41398e2f1c6e1034041809f00be1cbc3a590e121ba1cb43ed8621244e0e442898e350862109c7168e310baa0d6c328839d08820f421c8c40d005e006c1ea83d306b20fbc1c88e2a8a2310340168433086a10bc7168e351c5e144c1ad90d886730c04711805f02123874041809f01f200b40ce83390c9e1e543a28511081a10cc21a842f0e5e38b471a8e2f0e96144c951835b06461cac1ea45118672043408585e7004e008400880cd0f2a1d1419c864f021238740ce83011c46043408580f9005e00b42a08b9f0a2238bc3dc8273209a389428693f68a2300bc19c8b9f100238b432781091c3a020c04f819d0602388c02f810b021a009c0108011019a1504397874b0f2a1d1407c802d06b61d9c1398e25064614440b8476780be004431083d50a1a310c35886310ecd310e37984d10aed2e7e19c864f02123874041809f033a0c04711805f005e042c08680270042004406685410e5e1d2c3ca874501f200b471a8b9f1c5e144c95183231c4a09cc31886210d620f541ad8e2d09a65b525cfce1d0f72257629083ec8f73017c31086330ecf1d9c71245418f7238d420e84191c5a38bc1fbd6d50a820fda3dcc011100238b42088e310f72105c71747b98f72116c22e94e712ba196c35884d10ae9200626796d48f2b0ce432781091c3a06741808e2300be020c086810b013e00bc05787951c6a2004208840f1c5a38bc26785f322f92006017810b021a0ce40848e1d033a020c04f83011c46017c32780af004e0084008840d019a1e5471a8e31251e454c70f834f1c4d1ee633c867d0c5e1bcc3584795883a38b42f991c88c9f00840138011019e008c06684291c610ce60848e1d033a0c04711809f01f20084013802d002238dc19c80cf004603347188425084e108c7168e351c5e175437385130c9e20043dc8fe5104a1cae31082731c49193e0118e31084e38d42118e2f0a2605be3a2816e867338dc0848e1d033a0c04711805f0106027c32787950e5a02bc87090ad0fb2437419c849f173e38b42ea83a300261caa5cfc49f021238740ce802f099e131471a8e330dce4a9c8e88e308673042470e8083013e06741808e2300be1e5439687db215a00bc5cf8e35067217541d58e2c86731b9c1808e23013e00b47f2862104e638944c682e906712e7e1808e2300be042470e8083013e06743ca872d215a00bc8e28e2d0baa0bb49bf939b2d1609147108e272076371a3cac10b0212108420f841b1c6a38b4717905f22f9193e71b83011c46017c084802f0b9e193c36b86d10db20ce43ca8415083e38c48118e2c8f2b18842e78e371c3a0674041809f0e5a02bc3ed87450cae1b9c71a962d033a03e400885770a1a0cc40b84339821238741808e23013e00b41398e2505da0ce2327c5cf1c6e042470e819d065a0c04711805f01060434085809f01f200bc00d802d0d6216bc2d382731c4a075c191864f04d209b43118e2f0ed602bc8d68745047205c4101850d1c4241340f88e350e061b9c621476b821604240178421082a107c71a8e311c5a417c811464f8106027c07c876b218e1d143938171083e106c2868e2d20ba38ba19cc19d00be020c191898d173e1d7c3ae879521c2193c19c430182720c0264cc2571b8e17fe12a967686030434085802d046e0c0471685f78bee17fc3584301821a042c01682370bea38dc11781091c3a027c18082571b8e415464c819f1c6a109c7188ebf2ced4366b5d83d4993317d412b8dc71c6e107c030823901063262180c02d045e445c013802100220334067810d021600b411b85f51c6e107c030822f0472042470e8083013e0c0464cd0a500761c361288e208603009c0108011019a067c0c98e351c3e4a3c94f9676813f0a2464c8e37005a1c3404f85eb046d027e64c8e370e1a17ac16e82e9193238dc180870d013e0a24016823104720954713828b051e3894714863105f60bf43588e1b0222387486c911784ae371a86cd0d921a300ec95a8e20a0b309541184ebf84aa08ba3ddc02f005a43442fe862f05ba1eea64cc289005a0a5c1388e248f771eecb6a4c8b8042009c077915486031c341808e37052e41a471243018e1a0a2407c802d191610a42198435085e38c47168e351c5e326411b82e9193a0c0470d84af10aa41644544301805a1c341448c99046e043418082fb1c52580488b4c9d87725acc6e34c998bd61c32645c70d05120084013802d002203341398e250516389c2f585fb8cf20b1411845f58bea17ea386ce23051a389c00880270512326440f8dc7053238a401092111c3e322c71882931c4a0a6c71b80ad013e00bc01682730c620cfc91082dd0f761be438686671c6a0434b6a8e1b2c0a38b264cce23053238a41448011068a0a6c71b82931c4a0a24016866d04e5322e14d8e37002210a48a2470d8dea18c43584541885e) (ReplayFast.packedGroup 6 0x3e4017812d05420a8c14f8e231c5238941d383a9093e173c46481458e762632096c05f1c36027c07c802f0042009c00880cd019e03c470f8195218a020c70e810f022220c2086c40f1c6e38bc2fe87bb0bf5042602f81f881bb08dc1d782e9093e4bc2035c7470eda1d0c3ae81d705e609a415b821280bf027c07c802f0212042c0868e1d010603740b7806b1c6e0a9415882ab055e389c7148e251c4604c4191805f028a04b471688011c6a0fdc71792a3083242ea096c0dd00d638dc1528e27055e388c12082b11c520aac71291b301ba01ac71b82af1c46017c0848e1d056238a41558e250646075c1528e27026205bc0658083013e03e4017875b0eba431c3a090e104da05c420b8621025905160358e37021a042c2f3406b81ba01ac71382a3053e0a847148e251c4605143ad82590b9e0bb44c64259828a1d6c06e806b1c4e0a8471182a31c520a7c71282591c5a0bb440d425981ba032c8b341458212387406e806b1c4e0a8c714829f1c4a0c8c1508e2303ae05bc065809f01f200bc863874104da05c43108623025b14341f68e2e80d703740358e23055a5a9a035c0dd016e006c0358239048604b2035c13102de037406581091c3a020c04f802f028a38d4210806b1b8e04ec716874d026246b471282a926fe38a209dc1310baa24ecb448e2080d705bc02f81091c3a020c04f872d215a04ec716806b1db904ee06e80cb005e04ec1d34145805e051420a841f1c621504716414580be04c40b780dd02123874041810d0216027c017872d215a0514714816f0212387404180dd019600bc8c58e2d0baa4dfa0a2c0cb055238940eb8edd028a38b20b7c0dd019602dc0848e1d021a042c04f802f0042009c04e819f0326067471a8e1f1c52412c0759211055a38dc6e38e271c46090c0a28e2d1dca0eecb544145899e17b41d740dd8212387401780dd028a38b40b7819f231638d20b7c0270042004406e80cd05fe387c94782591c6e4564713841502de033c19c8e290602388c0848e1d0106144c7d042ff84b238dc3b582fe8a83133c81142ff821238740c9851304b238dc0b780270042004406e80cd019e0c04711805f0106027c016872d0fb60bfc8d685408a27051471680dd005e1d3217fc1091c3a064c06e81451c5a00bc372874d0602388c0848e1d0106027c01380210022037406680cf02de0ce437a8e28828b051471782591c6e05bc01380210022037406680cf067238a41808e2300be042470e8083021a027c01785d5083e144c70f81930e5a171c41a87db12ba0ba431086570dca0d220a2c2591c6e05bc01380210022037406680cf0602388c02f81091c3a020c04f802d0836051437282ff1c5a17542898e1f03261cb48d687db0a833894b5d86568a27033c075928f0a23449c7728dc685ff037401783a7028a1b9412c8e370836009c010801101ba033406783011c46017c0848e1d0106042c04f849f20be38d40cf8513015e1f642a5414580220ce471482ff028a0d2217fc2ff1c5a096471b841b079605bc01380210022037406680cf067238a41808e2302123874086809f005e0ebc2e7872b27f238d217fc2591c6e0c0471185d50e8909660b780270042004406e80cd019e0ce471483011c46017c0848e1d01060434085809f005e14443b386210f2a38bc2f982590a821ac431883471c4a0ba40a281d7214e1d6c3ae90c70f6a4384136816d05fd0966008833904b238a22f9c0110216043419c8e290ece1e5471785110b9e17cc3a28e2c8f2b18bc12c86b08ecf144406e83391c52043408585e70cfd1d160b780270042004406e80cd019e0ce471483011c46042470e809f082e1cac71a85c70326387c075928f224e1c1c6e345c7810620d48a882e90b8d1cae041819f0deb59e441a451182de009c010801101ba033406783391c520c04711805f02123874041810d0216027c017802d0dca1bd437c86b11c6a067c1c88e2f0832144c057872d0e5e1f64856874b0a96127c17f82731c4a446c85342ff8c4216bc1ea96d506b638b20b7c0dd021a042c017816f106238b20b7c027002203741808e2302de38dcb458e27103e149a0b7c02f0212042c08680dd004e008400880cd0602388c2f38541019e0ce4714805f1c3a020c04f80f904b21ac417f86f91c6a067c057874502de38bc1c8c62f12b90bfe33e868f0482389a12cc6f505fe0d1a0b7c19f234d03761808e2300be042470e8083013e03e420680dd04b20e44716851102dd0e4612c82390602388c06e83911c4a103405c805f02123874041809f086210ac2198e351c5e38dc0cf85130e5e1d2c41696930a4f09146e342598602388c06e83911c4a103419c8e290212387400882591c5a10c471a819f22e5096612c8e310602388c06e83911c4a103402f81091c3a020c04f80f90a4e05be71b8435085e38d4717819f0a2605bc057452783ae10340848e1d013e3b742ea8763235a1eac0cf872b1c6a0d6c2168e2e84b303741c88e25081a02e419c8e290602388c0848e1d013e009c212916b084e38b471b8e350baa067c8d640dd8602388c0848e1d021a008c3278e311c6e109421384231c5a38d42938e2f0baa144c28880dd1b8e036406b8e271c3e054c71983bb11aa31f206ece1d004638c42118e2f084e38d42898e3701d6387c06e8e271c2203ac70f80dd1c4e)))) (q (q (ReplayFast.packedGroup 6 0x27c07c802f0042009c01680111c6247e42138e1f019a06540778dc70602127c2528e330b1615bc286851b1c5e021c1ad87270e521ed401e803b079e38ac71083ef23c10c060848e3500d638740868e2d00be386c04f80f9206a1bc404383b51c5e38ac28d9024826700840138011019e008c06684271c61042601681331c460424156830105d208bc1fb813124590fde0358e1d0a6a042418082e9005a04cc71182ad046e044408785f507ee3894042805f1c36068c0868e2d095e144e04f80f920690fde98f90f2860304cc7118109055a017c70d81a3021a38b4257806b1c3a0444087809f01f200b442a873f0f560c048748085010e00347128e2f0746173c83482370c6a0bf43584301805a04c418085131c4d04260998e23005a38a408483f70262389c15083010a27173c82c43f79c52043471680f900be386c08488550e7e1eac86581331c46068c257806b1c3a043c02e809f005a43a4116800d1c4a0e8c15385cf027608dc71b8307247a1b54373897e828b173c350413382660fdc713810d1c5a144c71b85d5028a017c70d81a3095e027c07c83010ba243a20a2c10d1c5a017c70d80f9053e0a8c7128e2905e6051442a451387ee389c02f8e1b0346043471684af013e03e4152864f206a04ee0168085010e389409d8e2e87ef017c70d81a3021a38b4257809f01f204c41fb8e37206a00b404280871c4a38bc319961087ef04c402f8e1b0346043471684af013e08962ea968b015d04ee319827281c7068c87340afa412453c1d1406b821a38b402f8e1b013e020c2898e27026201ac71a841d263901ae0718e29004e144c713806b004200440988225019a04ec71b80af1c46017c0868e2d1c361be41fb841123a64a3c6e38e1f2cf2201a1fbc13b1c6e038c71486f90a26389c03580112cf2144c713813107ed038e2898e27015e388c02f8e1b05e6038a289c13b1c6e02bc711805f1c36066c04f802700220a943278225103e439c6e34225827638dc02f8e1b0336020c0868e2d00ba027c206842f086a10a43978e2f1c6a38c43d5835b095e32741cd40e380d604c40578e2307ee0434716805f1c3600840138011081a10440668e3101de4a3c6e393591c3d01ae098813b1c6e02bc711805f02d6038c70d819b021a38b404f80f9005e004406582b1055638a471282f3064601ac1fb8171083a105c208850d1c6a38bc71883ed0cde15dc85c847d21d904ee0578e2300be386c0cd8083021a38b404f85d5083e15042a58e27026204ec2898dc705e60894714454b8a82032c0868e2d015e388c2ea805f1c36066c07c8011053e0a8c7128e2903ae4c3419182f318ea127c252881b0a2638d4719875b00461d04718936d02e115060868e2d015e388c2ea805f1c36150417883008a83017c70d80af1c460bc42894301821a38b402f8e1b01f200840138011019e008c0668e31084e108c71a91f71c5d02be0168541015e04c471382a120b102be2a5805f1c3602bc15683011c5102be2e38e370106017c70d819b013e01740b585410a9602bc82b810d1c5a03e40168011046e08c417482dd193243a442a81131c62127c2528e35090238cc213858b0add171e041805f1c36066c04f805d0a82152c057905701f200b4157823705d204ba2a5c10d1c5a00840138011083e10742088e371c6a38c415795ed22a6050a2a0c16b021a38b402f8021004e00b40088541055a152c2e3822f05d20b74089848108fa0fdc206841f083a033471b8e350df23ba22e3c5c71c4e1504156854b00be386c0cd8083021a38b402e809f0bd638dc12b841f04a2371c3f08e210e2a4fa22e3c02d0b8e095487f45c78106017c70d819b013e1504156854b021a38b42e38e31082203e417490c48b8f15041568255238d152e2e7810d1c5a017c70d80f90042009c0168011019e008c09880cd1c62389c213842304aa43fc71a8e2f05d247da2a0c05f02d6038c01685410262389c12a90ff05ba0c1a2a0ce290bd638dc0848513821a38b420f83f780be386c041819b067303e404f90c48603066c041805d013e03e40579057021204ba17fc4251c6104ce02f82f11c350436086805f1c3604cc096422585460aa47138e250262090c8d641338be204ca106c05f1c3600840138011041904ce0178133075108368d480f51c5244e41798e2283f31a04341919f1c6d064601e802322de113471783ef132104ce08682e900be386c01680cb046e04b61788e22821b04342188e3500be386c20681a3084a38c401180f9013e10ac71780872189043602f8e1b013e00bc00d8011074e0ea424f85cf021a38c40968dc701d6322c0778e1f00fa065411c822513b6388a096c12d1c4e04c401783a90b9e0e9c04f813320ae568c106412d821a38c401783a9074e00840138011025a03d440a8c53228213b2086c02f0752173c1d3809f00460bfc71a84bf1c6606446e381f902660f0c713873d20ae043485687191c4601c4002821a83f300bc1d382ff1c6a12fc719809f02661cf482b90ad07861c6413481f91c450bfe011802f0752173c1d3847d093e017c70d809f01f2068c20990e90106174470e8e23021e17da134c131256609664918e2a821b009c0168011025a0a8489c8815223e0434718416f82de01ca0fcc24309c205be00282128267017c70d80f9093e04ca096c05f1c36) (q (ReplayFast.packedGroup 6 0x19e4822813a8673090471983cf02621a3421483f7217a1c541a88e1f01d60ce21fbc759214e173c17682f10cfa19e47148e1b208a04ec8e143cf85625a9a19ccdc700ee0f041dd8e2b1c5a0d749c042958d1a10a42328e270b2259c211dd15f1b8d08363468429002203d410685cf1c2217ac2f48dc71c4638b402d846308ca091414a8e330b16164471a8e1f271e066406b8ee71c560fec717823b010e386cb48806522890a5612283bb052a38ac1fd8e2f082e0d6c1ce881d0f561d6438e8e2500ea42fc4754295807a0d5c00882450ba601d470d871500ca1e84035805f07390836008842901ea0a941808e2323de1a34106846308ca162c2c88e351c3e066414a8dc70476386c032806b2c924bac2818616860309549914295903e097c8dc423b8022035c8738dcf22890836a6f84290d1a40c482291ef002201ac09dd6490c2d04de25096a88267016c80486771c4a3884042829500764292086c2a1021a38b411885cf002217ac71b911f1dce008c087d1c71c610436150935281b71d943208011055a0424712862301b638b42f8933b1c4209ac7138255046200a40f288151c6104260f0906a81b70d6c3ce841b104a188c29683d0813f425c70e406b81ea314a02fc02100520064015808f1c5e105c71685e9267900860088027004200bc02f8e1b021a38b40358e1d021e044404f840d083e107420b84111c6e38d47178e310a360fb41f3862f0d621bcc81391211c3e550c15782a50562388c7138e2905724d646e3409f80d6387402f8e1b013e03e401080270022042471a833901b604dc71b813b086a03340998e31251e457470f936b1c4d04ce06d81091c6a04dc71b813b02660ce402f8e1b013e03e411d820d1c3d08ee11d80db021238d4099810d1c5a03ac8938dc7229604347169127026e38dc0848e35047603ac6e3805f1c36027c02e833901b604cc09d917f11524dd4717423b826e38dc1808e23021238d401080270476387c07595e71b8e090c713423b81b604dc71b813b021238d4099833900be386c04f80f9041b065481a4137821238d406d8133067201ac70e810d1c5a017c70d809f01f200840138011026e389c8ae8e31041a387c0ca88111b8e207c2168e2f010e40d2106c20d0472036c0848e35004204dc71380272a524a7a106c0db021238d4010806b1c3a04dc713915d1c62043471683011c461754099833900be386c04f80af032a387c0758510826f043471683011c4617540848e3501b604cc19c805f1c36027c01080272d1602bc0ca8e1f01d647e46e396851c61036e19c83011c460434716805f1c36027c1e780db07ee38dc2ea87791c520a8c1548e271c4a5a2c11d87591c621d8c3d592b1225a38bc8128e2a81b7032c19c83011c46042471a810d1c5a017c70d80f9013a008c0988e311c4e0834152829f026e38dc712873d0baa036a1fbc3390602388c02f8e1b013e03e415882ab1c5238940d082f322990f3e19c83011c46042471a806b1c3a017c70d809f01f2146c7178087079e0fdc71b82b11c52068489843f7879e01ac70e81091c6a146c717850d06720c04711810d1c5a017c70d809f0baa1de48a18e290c460aa471243cf81960ce40848e3500be386c07c809d004604c47188e27041a0a9414f81371c6e389439b87b507ed0ce61808e23021238d40868e2d00be386c008849f094a38cc19c8023026204cc7188e270196162c10682a5053e15bc71b8e250baa26347c783f686730434716805f1c361294719849f0602388c0848e3500d6387404f8021004e0ce40ca81a11c3e38a4075854b1b8e38dc1e791f91c62449c1228ee4879f16340658177208d0ce602f8e1b0602388c178805f1c36127c04f80f906720f3c71b813b21890f3e19c805f1c36027c07c90c5021a38b41808e230baa19040848e3500d638740178021004e0044042808710ca3894717842d0a360fb40668ee90c6a4fea19cc3011c46042471a806b1c3a0434716802f0022032c19c8085010e389471782ab0a360fb471b85770c6a17549fd88648673017c19c8e1a86030c041508e27055a38a41e7927a87ef01ac70e810d1c5a143428d88251c5d0f3e18082a71c4a021404f82a11c4e04c402f8e1b00ba0ab471481a10e5e1d2c1578e370196042471a806b1c3a043471683cf093e1294719858d0a82411c717850d10490f3e18082a11c4e04c402f8e1b055a38a40d082a71c4a02142894301821238d40358e1d0222043c02f8e1b013e03e4016801102660f3c1808e370bea04ec11b82e921d206848d08e2886030f3c18081091c6a04cc0868e2d00be386c07c802d07ee371c1dc85c70b9e0e843d387ab20ae1c742f2969b045d17960868e2d0772174611c80768b8f0fdc6e3810d1c5a00b42e343cf879e371c1fbc06b1c3a0444017801b0042009c0168257045e08c42f28f30879f0434716805f1c361294719849f0602042471a8133013e03e4016801107ee0f3c0ca81a11c3e38a42a583451c6e042471a830100d63874088810f021a38b401686f70d6217942e3c5ff0461152e21a86f923cd1506216963c87ef043471683b9021238d40358e1d005e004404380011c5e01c4216851b07ce1c742b783ef0f8615e422543cf80ba4314397872905d21eac00382370b9e2012180c1091c6a04cc0358e1d021a38b402f8e1b00ba) (ReplayFast.packedGroup 6 0x5aac958410f87725a72071c0a51b8e00ec0108011027610d47188e35004647f41dc939305d208ca04cc10f1c46026471685d523ca38da04cc5cf013238c4945902d24b6102204cc0a51b8e026412d8e21007608e40878e230b9e008c13c840d086210ac2198e351c5e38dc14d82a71c560d741d5855f05720f0c71984c501c6386a15cc087004602946e38021002224cc0cf809e854f10e41df83f522de0d64b4e86430e2a1e741e84279814a371c04c825b1c4200ec0878e230472173c00885711c560efcb4e8715217a57ec71482a304a502660878e230b9e126471b85d51c5a496c04c8e31251640b4204409981320a7c16340998046126471b810f1c46175471685cf24b638bc0528dc71c4a026471595290ae102663118439083600f41df83f506b202643df85bb2319094e03480cd00560ea2087c2550542043c2e78255258a389400882791c6e0a8499182531c5a02946e38fa507721ef471a842d0c7a38bc31180a51b8e4b047108255049628a213cc25505424452129c2a1014a371c06e82fe8467529401d90b2842f423c1184193ab0e38a209bd6bd1c3503ae13c82c0814b03ac70f80a504be59b2052c25301d6387cb2780a51c62008c0c98e1b032a017407682171c6e105481d807d1c42007c09b8e2d26e2388c178829b110e4e6a09bc397026e49f43ff4217814a38c40758e1f00223b241908e2d1dd638ba052c19301d6058c0c98e1b057238d40528e27060238b4257825f2c9e018c09d8e110d2618743cf8e3722da3884280927d149a291c3238a48814b04ec71b81931c3603ac70f80ef057238d4210916d1c42065402e8063002204c4b5a8217014a095c71182f12736254c3ae8e292d1e4382052c13b1c6e064c077807d003e408c9b880a4842f5ad4098813b1c6e064c70d80eb1c3e0ae471a8421032a38b415384af003a01348428e2b225a0d5c71183a304ae173cb6b82e90465064eb5682171c6203ac70f81932cda0c062128e112cba1ce20c9c0eb1c3e064c10b8e31057238d42c0813b1c6e108424f8e2d054e0134715934507661e9c3e9835109ea389c36e825f1c221a4c30e42a7827638dc8b68e2101de01f411c82570ffd085e0c980eb1c3e085c0cc8e35099e38b477596751c5d085e0c98011042e389c12f91b501da593c1808321054e38dc71a84c1085a133c71996a322190c060c980eb1c3e38bc7758e2d098a0c0471942a78a6a085c71391b51c5603ac12f964f054e10e40c98011064238dc1ce84c50e720d94719859b26e20ef451296951c450e762098535042e389c8da8e2b054e008c21c8193093e03ac71683b106ae0e6c3d390dd0fb21f042a4844f0c8e192c39281550b362492190c42f054a207a0c9c0eb02aa38cc190839d1c5a38c415383b7032638d42cd84a118e1064e010801102920e7471880eb064238b470f8eeb1c5e064c10b8e272d72388c8da8e2b01da023c01196c10d1210b40b79669103e0a2490441939c3e00440cc81932ce638d21cec321004200440a481551c6603ac70f966d027638dc8b68e21236a5ae4b50432182aa38cc0758e1f209e0c04718960f06a2384471343019c5e10e410b8e2704be46d40768e2b080a0fccb098a1e854f03ac70f85872d5905be20883b1229104de12b82171c4e0fc48178e2880c338b471180611c420a9c71b9685042e371a030c28d00c2008c20680b900420044b438e37085e10d47178e35010e0d6c64e81370e5a1f8487090ad0e2a43741cd939305d205bc81c8dc6826f06640d18e1f1c3603ac09b8dc7229622a2153c28d056a10bc71784351c6a32740438023081a5a7c6e3803b2cc224cc134c1991c3d096615a8e37085e38bc21a8e35193a0d6c04381d100c2008c20680210022082c0ec81e11c42389414582792d961cb487091090eda4374135839b073a18949c984ad094e12bc9018e1b06425b3209ac1a3034a5b4206ec0dd086609540f2935281bb12ac008830080e700442188073054212ac1804073a4ea38cc1e1843100b6389c03983af093e133c7558e1b04d21c5438e87170e6a1f0c1e78239054e08dc06e82e91c3a04d405581a11c5207e40c88258854f008c15682a7055e38a47128e370342021486f43cf846608c417482ad026a06847144073a4ea38cc1e1802300620d541ae83651c5638bc207807304724b14ad68e251c6e1a0c3df407386ba38ac01e83651c5e49d471983c30862008c039916f0d0638dc15783ce895712ac12a87a48b8f45a471a44aba582388401d80f11c3e03d4718805b019e02dcb69824b00de095438b8231258a5b3c712822d226e5b421f4ce21017202dc71383e90cf24e74b5243e99c4e388406780b90d02113c226857f07de38d41f484ab2d49163601d80cf183a01cc70f824901e2389a2a0c0210022127c2528e1b05f60522289c2430262440a09fc35d0262113c341813e8a2317a471b45039c5600f41e1824303f245bc3ab43f79c36068489a43cf8e3a1f0c38a879d081e15c471583f3007a45bc1ac894507a21a0476c8e3686d3496c8e883690c6d02960528e22867316a42e6429580760a440988ee500e6388c38a80670eca0044148826b1dca38944608e22841b0abc2f5932282874a3c0a1413b841a389c21c813b251e59c209dce270d1a10a40088295079e537c066808d1c4a0ce471185eb0cfa))) (q (ReplayFast.packedGroup 6 0x17e0368e35004601d4711828d026202946e3824300c20fdc71480071c5a01a402f904a80db008c03a8e23051a04c40528dc7048601841fb8e29000e38b403480110826108420c8e311c6e38bc15890ce80c3001c7168021002202840a484cf271e38d2003c0210022001c055806d01ba127c0508148800f01d471180611c62036c011828d014a371c12181310042004438383bb1c6603ac00382e9021e386c0a484c102a609a471a410f800e01d4096400780ea388c0308e3101b602946e3802304860a3410c90bd0e2a1d8c3cb87ab01d604c409d8e370e0e0ed471583bb1c66448c0378e21000e14641d18e1f093e054c70d81a31c6a109c82191e70d021b9432a40eb80ea388c0308e3101b6008c14680a51b8e090c0988021002201b406e849f02920ba4b4640db8baa036a06ec0eb082e107471780dd1c6903ae0308e31004601d4711828d0262089406d40dd80c238c421380a51b8e03741da87d72cfe118206ec0611c62008c03a8e23051a02946e3824302623b9406dc13b1c6d01b601180751c46029411d4061872e008c03a8e23051a02946e3824302620044b4280610772104471b80db1c4a023415580cd00ca386c075884100d9036e03a8e23014a371c0118243051a104409883b90e0e173cb428e37072e01840eb80db1c520ac406e80eb1c36470c045808f1c3a38bc0cf835b1c6a1be433f85130c421da43db826d02da0f52075c19b032a038e70e817f1c3d037603a8e23010a10440528dc70772008c1468243026201b602d806c81b701d471181d701b501b63f0806c81b702946e383b9004601d4711828d048604c4b5b807505da388a03ac075055a38a4057c34b0045026606b95bb278901d60338023014a371c00880751c62433c71780af1c5a093404c40af80ea38c40338011084a033401585f123a1026603a8e3100ce008c00883cb013238d421388c1019a389409d8e370c4602bc09d8e37084e008c0528dc708ca1f5c14a870d10a502be09d8e2502621a043bd863b1c420944435409980ea38c401180a51b8e02641dd813b1c6638dc05781990346387c0a98e1a815f0a441ad8417010e04c40528dc700b6008400890e121ba02bc40c83a31c36594c9c940af852204c40528dc700b6481c38a85cf256a4fa47104099882e021c03a8e31004604c40528dc7027638dc14880990e1624cc2e790d0813302946e381a51c52036c036407580460ad40528dc700ea38b404c85cf0bd638dcb3b80af049a02946e3810f006a00f401d8e2b1c42172c0ec8202815f1a0c20880a51b8e0ee409887150e3a1e843e1853c813301d47168023056a02946e38011256a388401d8249021e1c6c3be9681013208c412c9322813301d47168023056a4ad471080a51b8e092401d810f0e361df4b408e3702620544340809d0132389204ec28b01d502660338023056a02946e38011118259b4b308e1e80eb008c09880a51b8e016c2f8933b00e6388471a803b0492104c03a8e3703ca0a4411b813524b638bc04390a480eb17c4008843304a5008e0528dc71c4e02bc03a8e310046388c15085f101b9008e0528dc7048a01d47188e27015e01a404c80a51b8e00440118e2101c638943ac90bd0e2a075404e8e2f011e033415282a31c6e38a420a90da813b008c71080e31c4a389c04c8759217a1c540ea809d00ea38c40578069014a371c00883cb081e436c71482a3019a219c2f185e90c7e38dc311886a83ab027471380cb058d038e04e80751c62389c0578069014a371c00891410582464c21586811c5638bc01e83bf22dd008e03a8e311c4e02bc0348099014a371c0088022813b01d47188e27015e01a404c80a51b8e004411c825b04aa3884711802380461c5485e81d52686389471b84332281008e0528dc70046447203ace27015e01a404c80a51b8e004409d8693084a4a2c71b914108ca38942bc829701c6388c0eb820d0472096c10a8e210ebe42f401d87d90e2a4dec70f90430b2238d4719938f00ea44741e0809d1c564e141fd849f1c5e143c2a2420d8d260b22071c255054217c499140af841a1a4c0578e2304aa4692057c20d0d26038c71680a51b8e02bc71780d71c560ed471680e3041a1a4c0578e2f01ae38ac1ab813b1c6e08cc15c40d787f6118a057ce2d041a04ec71b869301c602946e3835b015e035c70f8279057208e416442b9883e42a4b0181d71c4242fc7124279814a371c1dd84650b2238ca057c087041a04ec71b829b1c5a107c34980e3013202946e38021002208cc38383bb08ca38cc3eb85911c6a387c0cc8835015e0ba49c9420d81c638b404c80a51b8e004471880230772104415c8e2f225243743e0820d1c4a023489c8e2306021a04347844d1c6e0fcc14d8279232608fc710420d84c60ae47178e2d014a371c71883b901c6004417f8e2304aa3e9410691390c7e24b471b42ff813202946e391290f5242b41228758857338b47188411014a371c1dc802301c60264008808f2272388c15c830105fe3892180c29f05990bfe149903285830a7c16542b981c6004404791391c4638c471680a51b8e1a3c71b829b048a09e60528dc700465a0a119c0a50a4d038e04c8e2d2a52032c06280bf014a371c008823904b609547108e230076038c71b93430ec642f43d5871526f6387c0878e3122a6108c71a8e2f1032) (q (ReplayFast.packedGroup 6 0x1b438a8e27006a388c14680a50016127c00384c11c6a003406d815301ed01d603687151c4e00d4711828d0016127c0528dc707720eec7188e3301b613040068e3480db02946e38e27006a388c1218007019e01dc1dc8142806b002c00380b7028200d471684cb09a6423c2f88236806b002c0a08e27000e033c05b80a51b8e00d438a93e91c42076402fc251045d00d63d0800b0282389c24f80351c6a017c148828b1c6e5b1c712405f814a371c713824d000e02dc008805f067e38a2006c41d0f42001c06780a51b8e016c1d083a30772003494782690fc1017e20e87a1000e033c05b80a51b8e016c0d287e1028a04ca01ac00b093e001c05b80a5004213242689169211e4a3c89382370822173c1d0400b804200440a480351c4e002cb298e22801700d40058e2d000e029402f80db2a11017e01a8e27051a02946e38243001638b40108011029202841748007019e3b9c38382192d1a38ac1dc90bd01464a3c38a82051c3d00d60058e2d004200440a480a105d2001c06780a51b8e03d471883b9004638a417d8e23048a01dc38a90bd0ea212c400380b9016e175471b86f92551008e00380f12d61002e01080110292028400380b9014a371c0058153233a008c07b91852d7d008e01080110292001c06780b9016602946e380f51242389c811960f228a0a3c2d886d90326388a005c007014a002c94781688017001c052800b0046389a005c00b1c6e02946e38e33078610e401080110292028400380cf01720ad407b81cf049a01dc38e87c3006a15fc71a85750df25a9a01ac13f1c5617a48be902a801738cc01a8e270522002a01ac0a5000e008e0788168801702946e383c30872008400881490142001c06780b9056a1a0c07b81cf049a46fc03b857f0e2a38d43d985750dca1b541a586551c52173c17b9500800f02946e38023000e38b401a8e310016017c21884331c6a38dc0cc81a31c3e386c0a98e33078615fc8df405f800e38b40528dc700ea388c005805f1c360684714801100d24a2471280990e2a42f448f405f80da00d4718805f000e38b4034802300ea388c14680a51b8e090c010801102920ba404c8715217a429c10982191c4a00142e7808d22fa45dc0668e2f1c560aac1538e36813301b401a8e31000e38b40528dc7004601d4711824300c21e8a036c0351c62001c7168069014a371c01180751c46090c098801100da38a49448e250132173c3ac90bd0e2a027c26290cc813f02946e3802300ea388c12180351c6200440038e2d00d201b471492891c4a02642e78759217a1c540308e2b0016386c0cd81a31c3a38d404584c7097e03349798802813301b4714800b006a38c40038e2d014a371c01180751c46026470d81a31c6a12fc71985710a05026601a8e3100be001c71680751c46008c09880a51b8e13142678e331c6a0f0c2bf925b0a2638bc3e0844b027e0fca036c00b000e38b40d081a5026d002e01a8e3100be001c7168069004601d4711828d014a371c121813100220264712806d1c5600f41df806112661c54043800b217a38bc109842b25120bb4714406d800e38b41ae80991c4a023401a8e31000e38b40348023002201b41d49289019a0e9c71482ab250d01b60038e2d085638bc043809f0756173c036409f8132389400880af1c52027c3729220813f127c01180751c460a3409880a51b8e016c02f80071c5a10ac71780870e5e1e5c3ee80351c6210cc71b8683086238d406580991c4a4a9c3298e330c4212ec26195fe813300d4718805f000e38b401180751c460a340528dc7048604c402d8011010a075c8d692b721c2173c3b687db0e2e0184715835d24b647241d48e2f1c6e032c311868304da194c19891731c51018601e83bf2d3900d609d80071c5a02946e3802300ea388c1218131013e173c8168e2b007a00d486b87b6806b001c7168425013e173c1d483552c1e00d47178e37002201a404c806125123894311805f07a20fbc8c380eb1c6a06640cf80e281d7133c2c78f7281bb065470f409f806a38bc71b80071c5a10940088069013201849448e250c4601d471181d700be008c14680a51b8e090c01087590eb61d8c86387b50f2e09b4328868108c60fbc1e9850d02da027a04cc0351c5e021c036802300ea388c1468131006a38bc04380a51b8e016c02f80071c5a090c2e7902d1c5600f4852406d80be008c03a8e23051a02946e382430262016c11040619c52109400881a1034a065c70d8e351c3e465426790430b1e42442ba4035800e38b492d85cf00ea00440038e2d00d2433c01182b51c6e01841598e2906ca023c212805f1c460a340988021209e416c24f87791c36132c26792b90e0600cc01a80611c52001c716904f00be008c09880751c460a3424f87791c36133c71a86e7034a0d9421280a51b8e090c02d90a523e221dc3ec8f1e80c3001c7168365084a017c03480a51b8e008c03a8e23048604c400892891c4a408c92d85cf01321d649a48e2b217a00f438a84e1078238cc26296311c36068c71a405f800e38b40308e3100be037471b841b0ead01860368e35004601d4711828d026202946e3824300c20fdc71480071c5a01a420a840f1c6e38bc047904a81bb00440038e2d00d2017c71b841b1c5e433c206802300ea388c1468131014a371c121806107ee38a494484ed209d) (ReplayFast.packedGroup 6 0x2a40058e1b000a38b400787152d92127c2a084af1c66152c71a400f800e4a3c0528dc701e2389c0028e2d0772033c03b400580020a3c714828b1c4a0a4471b828d1c4602a400380cf017202c40528dc7004217f480b82f505fa540424f966f2d921c52000c00b1c36001c06780a51b8e0004055800f000a4a3a007c00b1c360294a124005a0e2001471680a51b8e104c20a8e351c6e17f403940058016386c00380a508224a3ca124003800e02dc0ec823904621b6405980b1014a371c01082f525020934715810d1c4d000600380b3016202946e380210002001471180030472003417a82fd049a092c7138e2103b2004c0868e2a801b08e40058e1b000e033c05b80a51b8e08bc11a90a31c42092471380f501e217c47188e1f1c5a005440840038016386c00180dd0006017c38d877d0e2a1e843b2800b1c36068c71a8001000a388c01a800d1c4e001c947801105ea0bf40118e2d007a38840078007019e09ac04e86210d021a0c33d8e36807b001c947800b1c3602dc05980b1014a371c01081d9002638ac1df816f06ae23d42e7839b1c6608c424f96770a9638da011c007251e002c70d81a31c6a066c70e80a51b8e01cc8fd85f68023001c00080b700220cfa001c001000a388c01a800b1c36001c06780a51b8e016c85280030076431471082e9004500d6042800f82123892002c00b1c3608cc0028e2103a6003c38a90bd05e2084a007c0051c4202946e3803b0466001c067806e800b003c71382330002002c70d8007016e02946e38011006a00140d181951c6a387c947805f0e2a1c7485e87c3007a38b4b4291a11c6d00f6003800b1c36065470f928f034638d40cd8e1d0466000405c80b3016202946e3802123f600f402b8e2b03221a0c28881f880af015c1ae803303a2414410a84cd0b9e45da01ec0070016386c0ca8e1f251e068c71a80a51b8e0efc1e1803d1c55017e003800b1c36065470f928f034638d406780a51b8e4acc03b8e2b224e0f0c716803d9d4a38ca002c00f1c4e08cc0058e1b000e033c05c80a51b8e016c3f090e1214a47cc38a875d000a127c03b82150732173c07f40358016386c00380cf014a371c04280830146389470e9369216d003e0058e1b000e033c0528dc701e2387c0ca90e6801b002c70d800701e2387c0ca80f51c62033c05c80a51b8e016c3f090a50e2a000c01e8077206a38ac1dc849f233a38b2000c00b1c36001c06780b9014a371c02d8e290342000471380f51c62003471182f32246003c710400d8016386c0528dc7000e000471380f11c3e003471480cf2142388401d8035105e01bc004824e806b02946e390a11c4200ec00384ab0016386c07a8e310342033c02d823921fe47ac0f18e250bde08b438b90ee800300340528dc70002092412180611c4207647114001800e033c0528dc70016386c71481a100023de47114001801a02946e3800100763884011c1d9000e02dc02f40018016386c71481a1014a371c02d8007019e42940068e290016386c0428001001238940118e2103b60184127803480c3001c05b80a51b8e08e4121822f1c4500d600380cf014a01bc6e340239c5202946e380090016386c0d08007019e0bbc036400d9c5200347118023006a38ac01080851c4a07840438e2f000e02cc4ad8e2100120ba40058e1b0342033c0528dc700c2389c036c12f216a4fa2030c00b000e0294078815e806b008c004800105d2002c70d81a1000e033c0528dc7006a389c07a8e31077e4b0c0384035804600240058e1b0342001c01a928f24f500d6174800b1c363d7c0528dc70e2a093403040238016386c0d080a51b8e0ba401190d31c4d004e0ec9280801f004c3f090e1218a1c543ae8003001e4acc038821b1c560ee42e785711c59004e00380f51c62002c70d80cf014a371c04280091c4a04bc8c990571c561c64959400d8016082c181400b80160504006800b000e02946e380131c4612ac36b806c8027001c00680f10016029401a80130f42001c00680f11c3e03d4718800b093e033c0528dc700420ee4208929b11520e8471b8e2f0b9e587c71282930de206642e3406d80261e84003800d01ea38c4005849f016e02946e384ab2142173c710803b00da4cb42658e2d26964a32036c007014a371c00684ab0b9e03d471880f10016127c11c91fd006b05a42628e2c8027001c00680f51c62002c06780a51b8e1c540098e2309561b5c01a8e33098a12f4716908f077201b42e890fe80db001c00680f11c3e004cb3e8e22806b002c00380a51b8e00340098e2309561b5c38a80f51c62033c05980b100420f0c2c692b31c4238ac85081d905f24a02009c715014a371c1228007001a03d4718800b019e02946e391811c66131471683b900ed0036005800d1c5a131471980a51b8e00d41e180131c6100d6005800d1c5a133c71a84c51c6602946e38e27006a388c00380cf0a261f040098e31082615fc225844f027e0fcc341936e8027389c00380f32ce1003671380351c460a340528dc70486002c24f806d0e2a1e8485e8075001a036c10a8013073d00360068e330016127c03687150f4201d44548e2f1c4e00d4711828d014a371c00380cf04863b9471b871d0f8642f43b280b7016600840088e3108224d142eb839b1c56173c1aa801304260fa44ad81db1c4a0bb48ba8e28801b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf636e80d9119e234c2ae855b054e0c5c57d81cb06aa0cec066807b05fa2d14282812502d10bf606c855105f90d5618b8afb0dba0a9c06c855116c6155c5aa846f0d72156c29a82f326620d54aca830302560dac5a284e506f34c0c36f436b8a0a41d21aac223044e19e206cc36b05e62e2406c8b8d06aa2ccc1bc8b5509fe164c22883a3170211ec35e864727e2093a1d1d03d17160c5c57d94510282406c153437981b20e8c9f88b8d0d7e0dac1798b89049e191c5c083791716142481e43a3abfa2e2c1bcc379104e1c441798b8906d60e868068a7c86f303645c686bf164213ac36f430186622c3a06cc30101b214245c540d981b20dae21c82918396166206cc30109be036457d86d50df6190427f8b550d721b7c413871106d5036618080d90c820a421b5c2f30d0a2e22148c6bb05e62e2426f935b0dbd036635d82f317121b7418084df119a2344864931f16aa2e04843882710421ebc38887c90a0a2c845a28399200211ac1e484b3255e0de40d1861d04721a1434582910c92036485243018602164c2cb960d119e234c1cf836b28922e2a1b5c8d3119e58342cb859306d60e7e214800e86034e3437f830117150e768228b8a86d70c0437d42f385e60d961aa8b32838f513c22b81c7039e073437d87010d2a1b5424542f385e60d6e0e5944e86b313fc26d43558a5a14c42998b6316de571c5a242fd8a562d8a179c2f308ae2ccc17e853316890c0636a937885fb0bcc22b8b3305fa154c18042fd86aa0bcc22b858b08aa117417e8b8b119e234c9068359039a0c5c57d833b26610d660278577249a11cc4ba95d086ab0bcc22b8b330a9a0c062968b6285e72c8417984df05fa2e2c27584f116aa0c045a242f385fa2e2c17988230fca0d54308860b16f22c845c085a126262ccc2df837106ee586c2058b45085a0dac0c6849a86ab0bf41534321a2024272180c59d03124ba217fc5a10bb10bf630a89fd2bfa0c5457d42f589d62c82179d237171a155c49b8b5480e701cc7f642e7ac1a118c2c942c18726014420342b995b214a456742b38b821e1411a42a7a79a0c6c18f89fc852b4dcc187831b180d0a4e1498dbd0c9a3702149c6450c8e36ea147d32f2a610a2e6df8dc50c86370a13fc429122909e62b18f9a84db199c8fa426b8d9a58ac35842698b424f9c12cc9a32559094e31e8637055619f2127d2ef0d090926323807083ab075471c8e3a848711cc97484f70a9a477c1af93c50b2a135211dc647275a268c2ed423585ae0b9a119c2ad046d08c629a938a83c3191c0f0404b8282426c02595b12bad08962d08224845f158498b422d8ac208a623c9224844b20dc41c87e50fe2590a110c9df158a1854561421b83ea1f943c0949d0b8108662cf869725da18e210ac0350d5648d2106c3712c9908165aa8b0f04070cc487a41f9a9f2063a0f2d52518d20dd465741e1901e1bba0ecc6d10ab619c437d41d78d864af42ee41d5812238e475e827f1d9506868ec83a6833f0ab48d54195832a1d3a0ccc27f04f63d220c9d0e52631064636886fe82df455c37f416d88460f9a021d1892162010a0a8c26729a9052e2aa859b084a136a0a2c4eb0732516484341438c524b6c192413f86362dd209dc6d7044e4234acb81410d5e1ab426b84d926be10c40dd83a5019a3cc415180790096098209bc65b23d104d69f6943e826756046054131aada530c663412fac822d3a096d4dd1b49043e5d8830f164904362a98f9a821300c4138827705564dda07fc6d10d92186a075c3e1236d038e2db803481bb54442e040db8cb61bf2057c65f234502ae1c3849a80a703ac02980ab2192038a029c6b90d6e1aec35a86b3132e35bc6a08be71af6266c5b4814109fe0c7452a82272036514426c952f060615541d295b100f2012c0b3921104c1012e029804b02c902ae05586b506362da2055c0af01b6198405580dd01d70c6c5ae40dd8ce219cc35c86bb01ba262c4c48d3b17c2155c8e0833d019a13fcb0640dd8ce6037407591c101c503ae35c8c290df203ac27f859281e30aec33187990d0d03ae35d8b99120e242c19e95ed25b1037633886410d721a5c06e84390d0a202c3fb862904ce03ac37c8abf25b2164407992931116003a075d1c1157d037606e855701c71ae418d8b4c81bb19c433986b30dfe164c2cc81ad039e1ae427f896512d2033206dc0af0d721adc4c38d67130a34e48e082b101b619e405c842909fe4b7206dc6b70d762f7c35c8d390aae470419e8985130e58dc22e888e815f1ae435b86bb0cce19bc336898717be359c4c28d390aae052c8e08d03067a033444786b708b202b62998cc2815714546b540a98a723522052cd6b2a3e3612050c1f524d5027e0da9504813b06d484b4099a04a531c2c940778d4e1abc18340758732177a039ce09077e383a038c5a113a5004e033801280df0dc4a44406d88e258ba030c6430d09017e133962280af0c4c5ba403d837615d201ac3e10c79008e019900f2a750086a2a9474802b1ab435283048023190c2d28228801f0ac4950400d836651b2005c2a50d220b32003c3fd24a6007ca1a40058cea19f4217863c80070ffc95f40018016386c0529497000202b400380a51b8e03c4713828d051e388c7148005001a09240018e20800b000400380f11c4e0a3c714828b1c4a0a4471b828d1c46) (ReplayFast.packedGroup 6 0xfcc05283ab05ea04c4b0c83d5083e103406480cb0d5e12141cb80fd093602ac1b88033069209cc94180f902163acc41986df053a209c3d783c5078e111c01c8f051e2a3ad40428623218a0cdc619403980b6020c87087270e661d040b8803906463a9a01cc039023503f690d961907e6137c357848504e60fa494183f7084256c420d840f01fa06744194421a436500220dc05109350fa67578ea707d23ab2207ce971d320fa473a43f79e0a3c5478b83e98c4610fc66243d5a4361abc1ea83e90156527a1f4cd7f019602fcad8834904e630d45f283371fa6188c7ce43d5817e1abc7fe843f199202acad88349186a2f9419b8fda8263413c1d38431243652e48118419026235fc6c184450c8a3ff2098d04f074e10c490d94b920461abc1cb841f0262419c24d837107aa35f469e964d1ae10f5622289768263486c0988ffd295619142988cc685eb1abc1cb8d411b0e35bc35c82f51b0a111420d42f589be1abcb0c8d8109360dc4b2686031ae9029603484fb074e02fc1f9904f0862486c1d594b92046141c28286a9072e0fc41f487030832105c20f82f509be1abc20780a508420f54665843f1add0f5617a842b07ee013c1ea43f78c060fda215c53b087e32d2210c41f0835103e207841a883f1ae435a8d408837137ca42897688331ab431b4417a9ba361a207c445088233021f4c06909f60e9c05f83f32972413c356863700d213ec82783a70862486c283850509be1abc1fa834907d2126a1fbcd6506ea33021f4c37107160fa21a4c0c9019602fcad8834887d3451c1ea83e91a8234fc69b86b529110fd627d83a708620eaca5c931e87e7047ca4143f1a436141c27d850509be1aa4357906723ea0e7c24d80ab06e256c437d914707aa0fa46a08bcd1a7e34dc360948887d314ec6ba964d1b0d0f566b2812d1a6a59346b4439f8926100a079c0f3073d0f4e35f945a874300b41d0427f81ea09fa005c0f500150f460448c2083bf077c99f43cf89f658a21e4c6e51ffd0d9636e836487871b4cb1a41b18102391a0bcc1b102f10e967a295a887471b2c9dd43a180363fe21b2c6b513d50d862bc951a86ab0b6ca4c430186ba0d9c24d42f598de321429d8c7883135004a8b40fda666376c07e409f8a36027a06bc42301ad05ee35393a080e701cc70483bb076e0ecc703407380e605ec1e083bd1c1905ee7ee83c31c0901ce0398fde81b30d545c580d916de0d845aa84e902f62e3429d82f482f703645b7835517160d845aa84e90d721b7c2948b6310461f941d08b890a6214bc5998b4508e605ec53e818309360dc41c28b7925f216fc4fe85a1074a0d545c580d916de0d845aa84e90d721b7c415879b07422e2419683651642209c3f98189119e234c18b835315f60ad436a833d0676385422d86110d2a2de43208661278e2e0217ac35517160c04419418983120bd45bc83c901b22dbc1d08b8906aa2e2c83b812516aa1ae459086df1046209c3f287af14fa14a42c28b6308e6126c1b892f9200227f43058b8085eb03645b782f5168a0494590836116aa0e845c483c90c062e041d1882710421ebc3e483cf09360dc41c2900716650f3e06c8b6f08d211cc841853716c50f2606c8b6f06aa2e2c27484ef2a6e2d521d1c3a117120d545c590870c062e021d0c3a301b22dbc1aa8b8b09d21ae41aa8b8b0dbe209c38883c907410e76a90900686ab03641aa8b6e840b14940c28406839315948e641af8c8e093a0c4c2f5168905ee239852501b22dbc2988b3302f6534c1ff8125031d05ee06c8b6f0a522d8c2978b4508e614c459988cf11a605ec5c4817f271614940d7842d040a4e645aa818914fa1ae41ce849b06e20e149e28b79039227240e681f10d2a512c4fe4205971a1ad4102417b81b22dbc2978b450a522d8c0bd853502fe4e2a0bdc3c901b22dbc2978b450a622ccc2948b6308e6487c46788d3079e2e3435a94c1040a2e0490d938b2ade4e1c1ee817b161e3cc49268afb09be0cdc41943cf879206fc1d180d916de1ae41ce89590dbd0f2606c93e516dd0e968488b80873b03645b784df09d20e721aad30506a9081606c83a3093e15b424f8b8d01b22dbc1d283c917161b7c102882087930bd45a284732a3108168098204875f410421380b50ae90e9606c8b6f09ce2c821d1cb5506c303645b7852f2a6d0d562978b4485fb08ac0f542f581b214bc5b740d981b20bf2179c46f210509a636383991145036617a8b8b01b214d41798b890d661b3c36486cd0d962bec5c68b5517024f9c32388390fe22c841348399114627f2190c1cb0a121672134cb2105ea2e2c06c853505e62e2436486cb171a2e041cc82690c262de217ec2f520222e2a082d3c9020a125a17ac2fd171a1ad436e80d90a6a0bcc5c482f5168a0c8426f923309fe20845aa901308d620cc15383a327ce0cb49f8812b06c10c8617a8b4505fa2e341798b890dba036429a88cf11a60d545aa82a7062e2bec09d8b810c8e0c821aac1cb05ea2d14272846b05fa2e3436e80d90a6a0a9c1d1831702560d5457d43a385fa2e3406c853506020df217ac1cb05e90d86181822717010bd609282f486ab20cc1968f2504aa0c0a17ac50505fa2e3406c853505e62e2446788d3249a4ba424e849702d2058c5aa836108ee01340dc93c9006615dc84a8435290e2e0432382f52139)) (q (ReplayFast.packedGroup 6 0x1ae436f88230f160c9c295816b1f5e22e2012c01706360094282895f0166019c032817b00c63ebc0e5818302bd02ce2958992804b005c18d806901a20f3c26e8020802f161c06180c106160d1c00b80250c12185405983330b2902ce1679355062a218c1cc92c710ad0096059801700c6061c3608025125e249c062940510761c4434382b5057a214430682251251031603480670c82191c3228929186224aa012c0c301820c2c1a38017030e0ccc16786c1004a0c542c8860d0d960ee443680c50c82093a167c06900ce01942c940c580d2019c03286010b5e21a43229300804b030c060830b068e005c0c383330b22031403480670cfa00944e189ad05e226cc1dd83991ef614044b8402586660c3c46380670049061e00b830b061e237a059c017018603041858347018a184c30786050b3619f42ca833300ce0c5443180258c8e3df44d6401781860c2c06280b300ce018c47d80170c26183c302884b059e166c477867d0b61005e18588fb030e2394012801711da174c1c988e706ee175c2e3903d11dd061e280850911d2061c25445d78c2a212c18c88988b8f23b4472806900c623c42e38249087201ca2e9c8fb0a0e374c474889906321b8c42586a70d96185424a88ef11e20dc42e8c5a1073216fc93492ac8b8f239447680c5016601a401280170a02141c28488e90726239c2328e1726ad0c2e364904501821424185853502dd16c63238df11bf63dd22cdc8f1062a21b22cac31510e9164e4d98ed08b23019c03280631bd20bc46e4458d80ca019c0bd80692482155cab84587abfa4b1c06845818482377a2bbc9b31da20bb476145719dda1aac912456989463b522b1c6c718ed157e31b863d0556533a2acc375139115564f1831914ed152e8cd923e872b0e54aae41ef83de295a262d4d1098a2d722a4c7772b99151684b818e8a8314bc2948d028a7b36842948d828a4f149c18d8a6a8a4f2c9418f89ec8a3302040438e4c8a27020c86a45118a2e10b407244f98db613647f786af09f1140e807849a89f3510ca4844a389f212bc2518fca89f33f342528fd889eb0d341a88ece89df1ac4240c48108fe00ca276c6fd0aed13a62d484e187d2094a079c6ff0b2e03cc2c940f780f6073c07b44db816a02dc2a891db0e01135618d8b2289a7368c6cd44d18902044a267c08d1d99133605b80cb24dd132662b8cab06ee3362262cb750a7e2d3a261c5b50b6e0fca1f8c3f12091047608e818e897f0bec11944bd88f2135a25dc1f512c50a4e2da83e50c7d0a2e149828a896302140408e70895b0adc0f880dc895712842518ed0894f168498944998daa154437f44938d7e1bb2237c3e123e911560d08600889f139c23785370d4511361cc86c30fc61fac3f787b105fe511c800444b85ba44fa219c6411dd910c62db81ea8857196c37d442589f201b2210c47106aa107e23892df09f60f3c1f9835d0929106e84c9200883306b40b741478ab2051a207c345054650aa1fbc2b106890d0e212834287eb55545a543f1a7ae3fba1f4c66b23e909ce13983d595d20c6c5d143c7817a0d121d3c33115d10e7e1979340872f50345c7434986362cba191ca63063b0c645be4311863650da17acd971b3a51ac6d2429d8a9a5132139c30f062e2c4211fcf272879078e8048237055e04020eec787046905c658e831b1925042e0b5922a81fb196cb2340f986623dda02bc569252100e6356839709be141427d904f074e52e4218921b0072079c16d863f021605c407c94cb01fa015c5ed8bf3033a549c91b40578a0a13ec82783a7086200e416d86ad2972079c31f810b02e203e402b84df0a0a13ec82783a70862486c01c82db0d5a52e40f3863f021605c407c80fd29960e5c91b88210f9206741898b5c833b11bc29f84b281f3137c82783a70862486c1d58397033a1ae407c86df1042404c0ee81e317ce2bcc18e853b14164f043058be283c7078c1898b0683c7404c0f1831316d1078e19b90f483bb451c6c08be118660cdc83c419da09e0e9c218921b0a522f341898b4c82e31aa437d40f98d7211bc29b80f8821701a427d904f204652e41d583a7017e02e4218803903ce0b6c35681e3243600740ee863f021614a428386ad0c7e486c2828be51afe320c5b3831114a6182c6c18445293e0fc47fb8ffd0c463e9a085c50709f614146b68d9d1a96323c5f8846f0d8e042c6c790670c06181c66a8da114be01f41e690031f1a3d9c11f8e12821714142838c8f05a61abc2d187490fd216fc989837119aa0e7c24d40fd979e0c4c5a740398072141427d850700d20e9c05f83f307ea0e9c05f86af00d203f405595b1021504c62948d4a8237552c3638c0a821714a409a40fd8a5203f42968cd481fb03f418d8b4e81fb137c1cb86b908de14b466b853f01f312cc3e888290dbd0296a9083c480730fd405284fb074e413c218921b075652e428384df007232146378c830d7203e4b0c8c7f0c0631ec305901d144607cc58c40f9a436106464093c118fd00e6052806909f60e9c05f83f3209e10c490d83ab2972141c28284df05ea00e469a8d6d23ea486c3578d6901f2180c9e08d6a81f33594a42964c8073141427d8507209e408ca5c83ab074e02fc218921b00d20fcc05282f509be04c4b0c83d5213a13ec82783a70862486c03484df0a0a141c81194b9017e) (q (ReplayFast.packedGroup 6 0x1b442d785ef2c31018e0378c930d52061c2008c8f00c62a746098b2505ae0c64515860b192e168429485311906316c23980eb0f06326c3b9878d04ce57341a5918e80df05c40c386a908020c6c0929077162e1a8435c85030d2211cc075849b00de0362167c0db0df6176c16747178b3e1c56131803484db199c2d7826d0da217ba079c0f30df51c36133920a88ff4f2c2cc410f88fe043a385d4c5212e1bd62ae86fe8d53061c98286a88de30cecaf946a98d52229c49a46a98802061c0b886a9030e11cc20086f48d5341dc09290750936137c1b886a91826327c647853118b6018c54e85c5057614a43f687e50a92320c3bb880b19360a1c80683e101224f7a354c49b06e21aa490f953b08fe1b542fd86b10b3e16fc3f4882706361bc2383d21f00451bd6281831b191e14a464146f1964a24dc58b46a98d220c6c62d8531191d1a86a6c8b1a8a07140c58d4691963614c4589468fa0420824381406380c62c9222ac16f001a1bfa200c051030d0dae35586af08a9018e0fa8a9c80a341f41b581250a0a072c24e859d0b2e0144200901f00c5140e2948b18802f005c28144cf802e133a27cc01709f113be00b84ee8903005c24040f3802e03ca261c0170985107e00b841e8843005c21043f3802e0fca025c01700951a2600b944a8cff005c90b467b802e4e1a09dc017027502be00b80ae8cef005c867406b802e01aa007c017001d008e00b80228cc7005c70a4661802e3cc232ac017243915ce00b8572839b005c0e64653802e4ffa324c01728e1189600b92128bfb005caa145fb802e56c22fbc017271117ce00b93108bdb005c94445e9802e48120e2c0170389179e00b91f8819b005c0664033802e00ca2ebc017201d11fe18d92ce8833096c34a41c78aa23ebcab58522830f061c0e385fb0bce061c0e384190a5e18542fc4419802e1b240e4855125c6081437f92132bea08b40d9810d242e1064291847f2869071e2f685e70bae061c0e386490c4503ae32d83e101d63bb444a86a50bc30aa406d41c7802e154497181c68ac71b541dd454b8cb6458437d86a70d4a1b54290927112350b9e90c830a845b005c36a86ff067a484a102c65b0aa20c2c2c391610d4e1b5448d92711f5d061e0c38c6305ce17cc2f38c6915320aec1028c67162a07d42a4420595320f84116826d18ba319458a85a105ae07d432885c108d21f94102880b087240320c3c5e70ac60b9c31285f7030e14bc638418788f2158411687912c8e061cafa938d0cf217a42f0854a8bef17cc2b186250bfa11ac2978a9b16360b5c0fa8651191218342fb46518b421b0caa346258bce17fc2b145c784ce050a173c5630bce315428482e68ac717cc2f381710bae171c63585630c4714bc6474563802e154463589350c4a2ec416c832f153a188c64d85a304ce158c0a1846b0c82432463b46238aa20f842c392250a4600d435392710dfd158e2d182670ac5171e2e38c690bce188c2a8864e8c47171c63485e70bae188c327c52f1919188e00b8931062e2ebc36a830b0dfe0ac431145c78b8e192eb1d86498a5e136231fc59f1dd9171e2f385f30c7e192c32484df07761b542e3464b8aa21acc35b86b906161bfc6328c5d0c820cb433384792616319a324c6df104e1c4418b8ba50daa0c2c32094f1153118fe2f3863f09be13941dd86d50da60c5c5d3463f8bce175c0b8863f002e4b8c2a886b30d6e1aec35c830b0dfe0ac4324833d2a86192c0ec92168c97005c6398791242d19262a8816f174e11e4086463f8dbe209c3888649062e18fa324c01725c6154436a830b0dfe0ac419e954327ea19240ec92148c93005c97186d50616154437f82b1067a550c9fa86df10461f94324837129123e2c64a866d242d1926832867907b2541c0be84048c7f15441488439201a2a12173c55105cd175e2eb85ec85cf0eec17386a71f25175e31485330bad18a62998c5a8c4b1b5437f833b0c470cf4aa182908bfb14bc64345f38be630342f385fd0bff1b2428483ba8be717cc60945fd8a5e303a2fdcb150c2a0c6451045f98bee2c6a20cc6c9271a1064a2745f7863228922fac5af2bc917ce18d8b028bcf179c2f98c5f162a14a4630830f2bfa2e922f9c5e70a562c645d4852f2bfa31e22f7d04f2bc915262a492e48ac70b6419281430f1a19043fe90c90ac5179e2f385edac7631aa2f3c52b19060c6c58c45e586362c7a2f1c87103e20adc2a4c5490fd9176e154889501ca4faa167d1b7059e246a2ebc31b1625174e00b86d1263e076437f864105624ff490b45c7862e2e92072c6a701ca14448de45b18a5a317a2cdd5650b2b039c166459387c200d431d85af233d164663595451925163600b848112d600ca2c3c5510d561a9428f862f0615137618d8b1c89b30c6c58d44a98d62128e00b85f88777005c2a892e301e60c2a1a3c1cf27e90c2e2a886fa859f16d46e542c18cce4c7a112c2c120c9061e3648f9b02dd034634f8628818b0ed47c040c38b4a4f0a060d30724d902ce1da8f3880d3190ca7840678cf21bea032c46b091d018e929818e804b128c76b4017802e01a40338065269a05ec012806301a225f426c406380c601940e58166804b005c9a6957100d2009405980d1079e1374a3288ae8167005c46c889d00ce019436a830905a60c0c196817b09be163428288b5115e) (ReplayFast.packedGroup 6 0xa94166493f80f605a249dd59b0eb242ac27b4937972e2542039c25d00e524ce6988d271a59059e03d81cf02cd24c679983511f650dce49883731a390aae31e82ab0c6d0dce1b9837719b524c61ba8377196123b680188ec925f0ce4324855e925b36fc6cb853b1aa90ea61d491c924b6032c3a6492b818e02d416649299b3a14ec6ad49278c8e364a492c271000906be35e81ae924716d446c90530cf924861ef863c8f53190c3d44417a7b21482096d4dd025a105c29b8d62923f159428f49158a5e34ba487c4450b1123ee47d8d8c92170dd41bb8a9e920f0dd41bb8ca691f714bc68d48f58562470a475c8f511d60ed41df8fc891eb3f146fe83b91f8523c61df83b91f6923be04a846491db327c62d8443191d17d632c85f491d737fc1d88e0091d317ac13048e7a09e4a7491348e5a1e22b9a46fc3390c924662002c0050c710aae155827091b318e431d808f09450bb646c82f105da3b5246ccec71ef5233e94e836e818b031446748d58b4a190c4df44ed819613b2469c24d049609147a048d19bc637941d88de0919f233c6f74395872a4b92467cdeb076237b2062c0c5077e0ee47bf40c5818a3e1a466cdf5076237da127c645049d23262208445196d231e356836e918349cc94e94489173099c55d443f887e33aa2edc6db09fe05042ed48b58aae08b2457c7691a0d04a61c58129248d16c62d88c5091531b5418543478dea076437885fd068e03321ebc45707ae513244cd27f111f19ec330484b92ae4e641ee817700651e1635c884a8c4f018c593420d841a555a2d1c34b0d0d08363c2862709fe072c965820d0b461b74a018295021e0a3c32284f1213e1e8e1a592968f0319143268bfc841b1e14313820d0dba13fc0e592cb009d189e2d1820d062e1b7450a878128061ae4272810f0dbe209c30887f3052a030c30387a28b4701443c2429d8e224032106d3b10f0a1b742d1820d09fe41dca0185330a563c9ca00854d23be0a748b1958d07960a540798439051e1914313420d8f0a0c5c36e87810d72083444742af855e1bf2106c6dd0a0a41dc0928781093a083408747858dba225444c8785070a26040938a15114707f40fd85d729a52276543852f1511049e4c08dd92462047c093865491330c5c36e8785026a4ec4294940120ee04940878781041a491a44ac6dd026a14c4793482b8696573240fd559103d13de41585330a5e3342121c24309ed223ea019627021d09e63698278911713fc436488789fe03ca3e0c7c11a0214ac6b24877a5c224fa43ac87509e213ac59d4875962e139458a486d839648ba435c533154921a6538852f14ed218e582852f1611215e344869490ab0dc492348518c8a4bda39dc3852c5e538439d484b8b4a0512420c551263d20d62d190ae90630e047db482f8aa2174a416d24713e920ae65685311a1d20a62228aa4904b1114030481f995a14b4682481d80c631b240dc069154120661d58367092919fe971867e87e3169c1f840f38da603ca08dc6b90235067635f819c8e1f10b4387436d8d560db240ac2a3206d015e3698056874300bc1d04519810614621c8c4752a75016e02d90a486db0db41c848118f46252a061c6c30185203e220900c900f0ddc1ba8c14900b025c02c480386e20f12106c4eb041920065f7852f178d1ffe6cf852f1a591f6668f852f1b211f5e5e0852f17d11f4e19893b68f872ef429795408f83340468547bf8c8a0f4a3dec74b146e14c451647bb96da14bc5a147b9966214cc5a1467f8aa2076498f86730cfd1ede9cf81b702cd1ed636883ba8f57470448790c88f5319146d647a7866627a22b5c56b22651e965ce8c4884f309e42b0816e8d771adc35d474f8e4a1d3c66647a3862e0c6c57c479fa9d22cfc2998b2c8f331e645db8533177d1e765f6852f17891e66298852f17691e163c294028d771ae435d8bd28f2f267441b470b8e1605d42a8816e8f2b14ac5b247858a5e04d23c0c31b15e11df629789f68ebb031ca6445c98b921d723bdc361155e14ac564475f867a5a5a34cc101233219b41f3435982820d6223ec47d0ebd199619d8665266118ae13396330d3218aa3b5c76b28d51de6240851e8eb31d6466785331a191dce3b98d110a6232ba3b9c52f19a50d761ae84f88edb07f40fd80328ed7511429a93a48ed314ac2998cc68ecf29642978a3a8ecb29742978a3e8ec7175c1f995ea8ebf1b6caed475d89221ac23adc1b307ed16b62978a208b5716b41f9406d89f601b21f8c5ab07e1114e22d845301991bd636a833d0de91d66297853119551d5e18d8b528ea30c6c5c3474f8a66342a13cc47904f11d3644a863a8093058c0b3804920511d2e2978533145d1d264f089f48e8f02d4a7e474588e61ac23a1c15306111d0609e83028e7f0cec066473d892e12541bf83f28e7711d42eb83f3070e127239cc575036a1492091c6530246057a39ad625092d0d561aa8707824a1c1a393c4730e4d145628a95688e670c6c5b8472f84063092079c55701e51cb616e94688e570c6c5bd44d182ee1342394c6730ce20332393d47d22e11c96298852f19511c7618d8b508e370c6c5bf471986362dda354cb150a562c62350c3e12c3517be9b0852089ef13dc8e745db8a9a12f2121d24b04851006334866b0199061e95c827680c7018c4a7818682e30c6458e406f8cb6)))) (q (q (ReplayFast.packedGroup 6 0x2122002c371043a013483b800506be014426686d50742139618d8b2a899b1d5c36f88270e221fcc27284cc86bf0dc42d8821d009a41dc3ab800500a21b7c413871106be139418d8a6f167113963ab86df104e1ebc1c5c31b0a621a445b68b712b162d3a1afc1252b7a0e2cb2485fb0b521b544c886b109ca087c1af45b1809a1b7402bc05100ad087602680510c2202b636e805793de50c2026c057009a001443a8703153d015e33788df009a0ce400281cb0e061d5c10e8aa100ae3cbc36f8823104e207c45780ad0fee1fcc38885b10186273440d421d809a0ce43ab86df104e1c443f984cd0a660c6c10e80d8899b1d5c25fca93150e0c6c537404d897e001446f804d0cdd0d7618d8b42809b0d7443a81cb00990d761b8835d00af072c02b8aa10eae1b7c4118827015a1fdc3d78a5506361da4594435d839601343ab86df1046209c41087f70e22404c1ae88af0ed225f21aec1cb009a0d7429a86dd0dbe209c38887f30f5e19d41b88291099a10e49e2847f0a3e1de4aca85330c3a09544998a8912620cc4546477995262a1ca5e86850c8a33721c7c6490ef10d7636f88270e220d742998933213a2a221aec6df1042404c41387110fe62a4c5428ec5150d013667f84ff02823c640b1804d071e00ac1ae48df8c2256fa25fc4bf0cdf0c6c3cf44bfac92001436e906319fe24fc30e89c90daa1bd446f830b09321544337866d147e0a442c6807b01ea048c25f826093931b74002893f0b52272249fcaaf009d195619d82232b2d0e861c1838b25c217ec1d086550e89139624886d5060a1d7c27291db0cda28fc329893e955f16a436a8665151e196c31b86fb15571444a674aa38df647b42cc4aa1915212649fa833b23d9189697185510c491da6295853315461da4056955902a23062549ccbb19da339462c945719bd2a36546868b252a0aec5494a8d985a31148008c108f571eac65f49c98c3a33fc83189c9124a032cab28a8d04a52956299852d1a0e16c4ac58cf090930c6c52a45ab863e212227dc6b10b56125a1f8c4fb07e129be5378b3513122cc24cec31b01b11eae65c9573182d0d664ce90c880af1eac2ab805706b11d5e35c86b70ead2a7e36e932a8e0701542e6468d8dba57521afc5a92c9209c4277835e89cb467c2888636899718dc288870281cb039431b4471a8161394a4643f188e2488c1e793d706d70e0c24a42fd85b60bf2186c6d9041241a413b82752042061c0f380cb224a0c34265836a80ab050427f83f0800b2254106868d2c920ce4a7181cb00a233fc831800511be15449fa858d21d6015402695a4800b0ce42d48607000a418c67f8925019655942748a8d951a1922346c6dd041a0ce402782050d191e563ca8b46843b2c5410e8b46951f196c080421d90a22d2a0f1c535210500162d4900903c608740024a8d809a098252ad53d09e6536243ac31b10e91a36308865b0d1926b66918cfb073231a246fc3390b5233fc8318a550cde26b413888de8b47191c2d192a4951334c455e8cb3101e31b2543caab19c601a46744a85951a306ca784a7d84560bf4a29959514d704f49104a57aa521a52346d2270d1a1a54a9493368d1b1a3481292268beb413c2fa4a558202489c13880cb266d1a3e4f1852f13b9071ea2781c686f31ae41bc44eda04209d4104868f018e13b2528d649147d162e2c585fd06761bfa331ca4d0ade0b1c05f8662949b02d47eb4a498cb61b444c34a3f8cde19b406648598a6214bc54f420f8d8a083c42c8870945f28bc5eb86c317fd28be36286c71aa928b62988cea9453196c8db86370d4a178250fc3e124bd27f64668351016523c605b8464919b37e447888cc93d741ac2c949e98bfa101a4f0d5c51941215e32d92d508a6215a3afc6d50ebd277e1c485cc8bc3270c2f089a293b733f4692839918d516461018d5a86e70dcc2c8447fa8be539423f834493a74efc6dc49c9843e088c49249a38cb6268c06d40f78daa1bd4b2d8689019a117407b495792ae36c234cc63d0c6e19bc830435f8d320d7c8cc456b955214cc55d42af8ad61a22119c23704660aba4e1d02104121bf24ddc1ad0dfd26cea629097036a1c024d6c01f003a19bc336827107ce18f22dac6390c7616d41f349a78ace3e6a4d1d1ab0df5120e1b18482933700644cd499d8dea073223dc55709fe11ea057c0af0c71266e01583932bc5042625181090065265ea0794e50a41264e4b189a724d5019e2b7806693231b5419d90fa931b0dc47c540ada8f614ac056484ba5ae212a4c5c43504a5262632394f0930f16bcb22497d926653c45478ab52ae62af21cfc39f12fa402a167c65b0da603f416749858cb60b3a4bec26302d608521dfd25b24364f5c94c92728167375c79a83bf016525de3c883e104a525d60bb84a292e314d4320857092cb03d44b2496b997a14cc67e49699e520d447d541ab83560412318c5b70c612596ab282cc86870d0c1d6495f8b2e256eadb939e92b33cac1a88fac92af31041338adc91b302dc4dd4631894618c404688d8876b0d2c1a68dd51e460ed479049539b0e14ac69949519a5e14ac6c149278b42176493485c089a724cc29784d31b46249c3ff48b99a5622e4613493392664f749f1494b93464eb2463c6af118d24862da810982122482491c0b7017219f2318c675094618c405e8922928b) (ReplayFast.packedGroup 6 0x3621e9c2fd00720f4c18088750eae1b7c41184c50dba142c18d85bb00c61f943dd8503127e3e2a281c6d50f7614bca398b3b14e207241cc80eb160a0eb44e180d904ce3e8a262c8750eae1b7c41090131046192c18d87e50f763e2c1bb8b3b167e0c6c2978863040654ca1e9c60b044e131436c83d309af0c6c54644c590ea16ec031826d063603642628b3b0a5e2d3a262c31b0d721b7cb1388272aa62cfca9f8a7087a721d446788212026209c38888230fca0c6c15286b907a611d406c8863098a25f4a4444c584061ffa23ac98720ca4c3c54288ee87a716ec1b894890b7e03642cf892107c250a415542fd80720bf423a83d28923186c23fc6d90bea58621e9c0511092523435c86df10461f9436e9431024a0c6c18f83d308fe17142948371105911fe35c80510dba50c4092847f06e2491c294874888ff1b7c41187e50dba52242df82a70b3e14a432c8eed0e9111d601c82fd0c160f4e02888490eae1b7c41187e5024a0c6c1e9926d0b8a2db41b89247291d0f4e18d805110921d5c36f88210f920f4c18d8051109204941b885bd29a6491c23486a70a0611fc2948b4f08ea2db223fcb4d16c211d684181450a6a518426243d38dbe208c3c587e529123e2c2df80d916da167c2948b610de611cc91a8035170e567458642fd85fa1ca2186c31b063e27fca6689d685fb01444248051007204941c882fd061a171497285c124da0dc42cf869729a61b7c4138711133a0e2c0b485e487171abc3538227203643e43338379827a231c1a2430d807207b405683018b76492217ec7e90fca209c40586df0d720a96993831b025e4034539416986362db453d94cd170502b609283910db211d411383870e5a008c2fd82fd21f20c2409e830d00af0bf41548667068900e601c806b2b7e19bc43a8ac3015a015c0f685c50fd21f94413880b119e1b7c305882f0a2902b656188750eae1b7c41187e51f160c6c3dc4057807201acadf866f0db2015c37a86f10c16076433f830b019a03d423188e880d73cbc18d95ca80af00e456188750b760e34adf866f119e208c3f293190b7e167c18d8abf01b2089c36c81cb130e182c334866b08fe0c0caca813d0abe0334827807b04c201ac059834d11d500e602880390eae212409286df00ae2154272405790461f947c585c5159e14c456981f516d900e6056860b0dba015c092838b0db215642dd82270e5a11d48c1803900f6011c03c867b0066175c18090750c0205740aa818f060606cc15884d680731564092838b08ea0dc411388490b76098415a80390d2e1ae42df93270fd21f94413880b119e1a2c464806280731564092838b08ea089c1308169092216ec8c19549056a0dc436c872d10921b7ca448823104e20843f284e50e22404c2df859f0d3a1d142ca801f007218043208945054a1a1c05c9327024604ac8cd83790a6a0644399853107a633b22cac6490c7a267223ac2270db20494a69849d0d561abc23a901b2b2a1d0c09e8155118e07e42ca8260871721243ab86df1046209c3f287af09ca491c1b88f8b07162b3a2acc8490b7607b42ac86d90e4e13922acc7570ab105a6092907502d22054aca45598dbe208c3f285590bc92c1e25c8b03841654d208ccf9f023203bc2054afb86360c7c4fd470f8b7a0ddca99835d0e1e554a2f2d26d0bc9162e37a86d50b15156636f88230fca49b42ac8ace8953047c25482230e592b3e18d8b30959314cc266405780ae1332394c6dd0aaf16ec30f44d78e520d121fbc32d2b290f1e36c9453060a180409e83f6828f089c36d84ff0282565c80d84d7028e155c1e3813a95872b0c1bb837528652b0e18d8abf962614cc58a48cf86364ef2463c0cb05624eea1efc37f26ee0f7c467411f8bae12a416e8139023e577c22544a98bae00cc254837f26ee0f7c94e88c68e7b175c39e815b02aa0e4418188bd00661a44a07844a8e830cf43a04aaf868a01da4bad5e12c9603322f0c6a70d5617821e1d65707c211ccabe855f12ea105a157d2c90cb60f0c96a82ae93bb081c0ed9178880327742a9840095271aac25181772469262e4c586368de711cc1f0921f246a48940bb84a31dda1bcc2af4a8da8ca51cc59f4a89aade144a2b2c4730ac92a1e06583db150a1d322b2c5652bd12a161ed8429080529be133828494ab506484b47ff8fca1ffc29792e5157a07d45a54a4988464fba4f7c5d7095119c62b28671263d27761f08eed12e21004129497187c205d429145e18bc2246a419d09f12e220ca4e6d40512e2430a4e4ca710a5629d2112c3e1044925f658d893f86ee2cfa072c6ab01c9237e10f952e915f196c864481f8676088c99882a504c1156e37a86d5147e1bec998855b0e7d199e36a8667044e261a40ec5af0cc1206eadd91eb14911de61318fb08ed30c6c18b8af08e1f52f41d892ac8e0728eca8189dc8d23031c15480ae8b670dd463245b18c82261a23ec5a12959118e077846286bf16ec1af420f8b42083a017c02f08f90bf62d982fc8237127c08d458d8d561c3a1b6c42f06d9048e00c81228a274bd42c6419b8336144a274c0cb09d11336188943a828b1ae40a243a18c8e4bda1afc37b06ea207210ec2df1ab1015e2989430800b001436e821d0c0e015a10ec0050c0e56fa026c0c301b100160268125000a491c02884e4800b013483b800500a2)) (q (ReplayFast.packedGroup 6 0xcb480982b903862b544c98ad2838714a4a8e407780ee2b5a098c12520ee4934923850706e22a5c56b8ac515ce1714071d0e50405008e01c930515ae008c03bc5291599008e83b9305158a2b5c573853b024a0e440b985fb153a16ec23983d90412226457283bf15c1003698280390462038c01181d108ee11a4092839120ee16ec0068077093a137c0de821f2b2a05ec196812b025a02b41be81311a7d06f67a6941c815f1abc35586a7044e406c1bc90f880ef04b435786ab0d4e07b41b880130b8a56540bd80ad0fc60cb409e90130dda0d1446383c8801b1aac1098a870502003410f81db2b2a07ac0bd400d950e049424e84770d5641dc2b68f4d08160a3422d800d212e02bc2f6807703f100360e1800d203206f2146c8d912490a063558125072241dc1c5421388ee1abc35586a7070e3b8400989dd03b656540bd83db03d718e49af88f483a307b483b8125072216ec24d951901560dc40ef8ee1025a171401681db0fc6404c05681d1111e0f2432e41d1903a18e432083a4815b36942948d86804705cc011803f0bad008e83b80ad0c164c1409681250936008c1b8844b05fa20dc17a8529186a361c1018d3e82e7049403c8387100900fe10f93472b2a29ac0bd4023a0ee02b43059305025a15b4092839107de08e4174849b01560dc42fd82fb0d4a008c0e8821f03d6098c01f949a81ab14a45b3403f83ea2174a898f471d421fb401f87770502035414680930ec2084a011d0770c16049405583910bf60bec352849b00460aac6ab817307b640941ff868907860334111873d294d0f0e03d950885f70bec35840ada60a02b21dfc4452c39038e0928231072241dc11c80390b764934923847309be141c1b883870bf612a430583bf07b2008c0e8821f0412076c07181ed0e4e112c2e286b305fa1f8c3e588370f121fd41e182f50b22196432ec6e90dda0cc4aba4659989e358c6df901513c258cc8c78f6b23ae12e22c8cdc30b22312a1e1c4730a6a24b49c5816b07861dacb198c4e878724a46e14209824a491c1c383910bf60f64011821f20ee182c239924d07861a942b98209210207ac181956728450f6609c84d0841304941c89247070e17ec239924d2ade486c7cd802307b2087c34481eb04c208240aa830288972e4c06c8b852126112a2b9ceed246a489432e865f02ea1d1c2b943c3824a491c1c38473249a0e4483b83c30d6216e410f83050612265c0aa94a6895304949268507046216ec25487270db2185a254c125249a141c056d0770b7602b430b4363a44a0f844c542fb8b6e12a2118c0390462253c33480390462253ca4f82310daa049401c85bb0e4e493492384732306141c33382f9934e1b54332860b03920334329868900f6057c13082f905f60d8c35880db0b7108c601c82310cb2049492685070cd32b5c2988aa88cb34c14a4f4231807219a430a949f0c2a049483b924706e217d432c847305fa217441b87e30f1219ac61e8d4b01f20cc435f816b04621bb2335c531197a080c60f4669a60a527c092924d08e6141c333c64b10160bf432ccb730a622cda325c64b1b4223b4806464b8a62316ca668cea8beb36942988cee807300e42fa8051116616ec4cd8533115917d601c86010bea192629788b28beb17d401c4601863622fa2fad077109241dc45b86b90dbe21dc41195e30fca0dc42df93190b3e213c4ce45e588de0362225c64d0ff101de0ac815307220c0c03b8223043e02ac2259053019916f61ed874c8b2b2b642978abc87a71174afb42fd8fca086ca3f885c80730bf41e980390bb641dca05831b063e14ac4fa43d3807241dc34682fd80720bf42dd86dd07a615660a3888b0c2d0f4e01c82fd20ee2a7c180814106360f4c32a8a8d08e31e44425807902450f4e18d864b151a0f1c91b88212026208c3c586b510c60cc476288330a6a0364932962702d6574c53843c796ea14bc5a542fd807241dc17e85db00d50c0616d88de85fb0c6c01c90770f3d014e44c867b14f900e617e803900a65234238940b0d721b7c41187e506022bec7c5837713c90c0635c831b063e1b7c413871110461f9435c940b0dba16ec4f2962706ee14ac15385c50e9216bc1f089211dda5864112864127fa27fa0a2c01504c1039e18d835d2a6629c44c49552802b039c2cd91dd0029014e17e80390b7621d41e980530eae1b7c41187e506360c0437a8063028a0ddc98d852b1f1603645b0855b05e70f8405b809513d1051636a87570dbe20843e4835d167616840a286410df622a429a82f316790c0643a87570dbe208c41090130fca16ec18d83c70c4e2c7c7c586a906e2072c1808457289e419429a8ec101b114562dd8616878f0c6c3ab86df10421f2441387110fe6208c3f283c706ee4c6c2958f8b01b22d843a8883306622c321e3c75706ba2ceca99958f1f1649b4a2b8b3d06e21c3c35080d880a70f4c17e887500720f1c37a83470de2076406685fd04da0c6c2bc80d90a2a208c36f86b900a614ac59d45158fca422498c43c790ea233c4138711044e16ec18d860b078e29b426a86270576403494b84390d520364281c92104490f1e43a88cf104e1c4441187e506361b642818377263616fc06c859f130e19041e389c929e21e521e3c6d9130e24841f094b905560b6c1e345038636554ca998a7129e213163208645130e) (q (ReplayFast.packedGroup 6 0x11c09d80a50c1a4b1c0a9852b0a5e16ec0ae87e30fd61fb43f287c90f8e1ddc405815500c6063c2d081e5208a137c03281e283cb14bc4348ac108d61b0c3848a9083c714ac297900529e201a41318641289241cc29a8edf1a6a164c6a34065a08a137c29781e310d22b04172806483c753c40fa8641169e51240cdc46b03c5063e3dd8ad31ace07d4a7882bb200a30e432095cd04c6512483985931b25055680981550b460554809852f0f76351456981f529e211ac35f90051872134c131833104321c220aecf8b0b8a1eec0fa8ad282ab14bc2ca8d9916ea35340fa846b0d8630fc16b90e282a714bc56a8d491b2a2dc4ac4814f88d61b0c7c581f521c61fac17187c7091d029609d8047001a054c05240b3a9ee43947c540a5829e029459f8d0d156202cc0fa82bb0fda4e543bb86410c8e190c8028d151a1e098c822944920e6164c28081bb0c760f6c2b740a5a58e05549cb8b4316762c547c58399088a02920aac5bb01661fac3f287df10160554822806309be111434586850c82512429a8351121d055605987e3202605540ae84450af64f9c632415d849252bc55a415598da52c455e40b39f1602ca0a7cb47258e31a46918ab910ba1fac3d887e30fde1f243c485a11a221b3c17489ad19f6139c361814f20020bfc2ee84470876190414d86fb20e614d41968c250972066c7bb41538c1a04ea0a7cd112a1e2ae40fa8d111a62309416b8203106e1f943c585c312863ec42cf87151a5104ee2dd86170276011c0068039029e14bc0a98227028222f4acb830116e6008461e8ad720d607d401a81ea82a74e0c6a58c8f16e6173c1f78ad708d626ac4d781f505762174a5793950fc61fac3f6843d0892404c3e38777091e0a1c802811701260a5c38f8c3d0f661f84ae68657066a150c249414f9692344c6358445295e2aea09dc0391b42003448a40a1a9de030a02cc4452859011e01c800d008e016482295b880b316ec02c80a0818b111429d961c814316ec83d861680b3117c1c6813b0c1a0dcc9c1813d1fc5011e01c800d008e07e42dd805900c6089c22f838d0a16230412a825704a2233406285bb00c6117c1c6814f0f3e07d442c886b1561016601c81f9044e082c02c81e504463154485837706ea32cc0508b28829f3d6c7ae83b911a1016662a8059029d02ce42e8ab480b3566c3b9879f0eb2191c12481f50b42280c4144047801a00e40fc80470b7600341c6850b0c1a230402c807b8e821b5403c807b02aa0c0c0bd88bd06120cec2fd80cd29ae0dba02cc50b0c1a230402c825b016503160f282bb121502ce2dd8063071a117c28588c10daa16ec65289fd0e86054c357830322e20cec09194d7123d016622f85bb00c60e3406286e504c2207c15a9037016601640f2822306be242c1bb89071652328c22281f507323d8a02cc5bb00c60e343b9879f0eb23e2c3f2880b0d161a1c2c284410baa2a940fa8f5a808f003401c805900f2056c023815d02aa063c0fcc5012b71063e181832d031e06cc0bd850b0dc218343968309212e420416d851f0a260f2c49d40598072003402c826103da56e4280860d029e0794111926d0fca202c62a959b1312242a0a7c5c50fca202c3f187ef20263154acd87730eb211f41d087aa80b30034495825b03f2142c370860d00b2442caca4059801a3294118800d125607e4174841722160c0c182814f05a60b6caa480590bf6084c11185a105263154485837706ea201c4998cb3195a0cc42e3423192462512109c45f0b760e3411882cd128a0a2414984d3042508c649187470526147c1e5959b0ee6496427b40598b760e340c28058844716ec264837b0b65084e7b08fe71c1656847c241f9a216565a0efc15708c61672006c051001907462228a94827b23b46d0843f193d047e23984c3015748947768035246a1d1c0da84ce80ef11cc05583910bf6493479b87270e8a01dc10f8223023e16e203bc305061204f40aa8077294e503a0dec9e11b7d05165c98b7316b2080c588407788e6105a009d24708e6077c2b9400d807216ec118800d0daa253c0098ad70a522b3402bc7270045004e00685bb024a08c436a803900ae01dc35789910ebe1c9c0f6894f07220514009849d037a087c3a181f9012202540b981d10a52368461e81eb96e654549d441d188a6073420c4173986a2d9c5378d7e802700e42dd872708ee1abc0f6837100261714aca87e3065a1e240b98529187a2dccae193a882e730d45b395c31afd051683086ab024a1a6431c83db147e194c04a81f880ef02ac8b840578b76008c092839102e617ec4c8875f0daa41dc02b94d3093a005c10f934702f61d0c276815503f22a1c42b814480af253c2dd8023024a0e440b985fb0ebe1b5483b837100ee11a42eb821f268e56542768057038614a461e8b731a9604c46cb41c3986a2d9c69f8d7902630b5c0fa865080ef04941c881730bf641d4358859f0b7e1f8c3f687890eee01dc38384a3043e22f43a181550a8a098404882b505060a1c0fa909280ef04e46ab830702d60cb403b8529187a3ddc5b94077986a3ddc5b34023824a0e440b985fb13221d7c4a786d5248e11cc2b286f30e8a0f642fb80cd0b7201ec10f8261058a185a006c2310072003401181ed026204941c8907703a21a9c3578477015e01dca54861506e2004c2e295950fc6) (ReplayFast.packedGroup 6 0x2bc5a4810b8a562d9a057c0af0a5605cc8ad40af957622e41428d2a814b01ec02395fd001a00e42dd860b014a2c945a48a8106ee112c295853316ce042c59b40a580720034023807b0c160294afe85bb02a61a04057410b88ae140a057c0af1826328463b8c97153a250416b846b03ea438a057c239015e30bc6b182211aaa0b5c1e481f50b42438c24482b2815f0ddc235912f09c614cc0578ae1152e168416b90ae815f14ac0fa885d03861f8c3f587890f8e123c1718835215e438c6dd859f1b7e311c670877900690296afe85bb1a66349455d8c272aee1af40fa82d724da438c3f1846902a6404c3c4846d0dda042c07c407b808e57f400680390b7601ec03180a5110e02bc5a48a8116b211ac29585330386057459b40af801a011c44395fd007202bc09d83772bfa00e42958533039e21743f6878702aa072c08b415583ea14cc29595fd05ae08d42448155038605744b541cfabfa456c554815d8ac615442c5829082ab1bd4afe81f5038619442a8849919c20a4419d85fc827736f4aa88c4d05ae221c6af80cf88d61942057d5fd0b7634946978abb184e16840fa82d70b821f940a9880b19fa53c43288641115211b2052c07b008e57f401c800d014a2d24299852b166e0d1c5b340a5808e051c2dd807b00c657f401c800d014a02bc37a86f103b203340e795fd0072033c08bc377152e52bc295843927ea30d2067c3770dea1bc40ec80cd019e173c37295fd007214cc295809322b60d1c554409383ea217404987ed022e0772049c85d0fca202c3f6877703ea0aeca579515200a53c4143841504ca024c32b87db0e4502beafe85330a5633ac1a38d82814b34bc55d8c2703ea54541368d2a80f7011cafe803900f62e3c5408b9316220cc40528b850c8e1af403940a5abfa1b640a3822716b21afc262807280f700e402395fd0b760034057813b014a01ec0a9c5db2bfa1564a3b407b8af205540a98c47182601ec61741538792063c0a98ac502ba35520c7cc97153a0576198864700e5054e23582d706ee138c85785330b42057457040a5814a37146de9551189a168435e82d705661224857413b9a6634946978abb184e0cc425d40af8072011cafe800d0db2051c113813b02a602bc63b8c2f158a0aec0fa95152a9e16c46ad40af80720034023814702a657f436c8227027605540578c13152e0ddc15d81f5272a14cc29586410c8a307c61a846f189502be01c800d008e57f40a381550d7e089c36c80af153a07d40c740af85ae00e400680472bfa051c23581550d7e15e42dd837709c620d4299852b02ba456c5718aa907c224841f48225015e04342fe418f8662545403985b11935057635f846b03ea21743f187eb0fda404c3e3879b0eee123c19882bb0dda0d4c14385430e4105562dd8ca115ce313c1bb853303ea5454a57895319de370c21c850282a757f436c8227027616ec6e28d5f2aa2313435f82d70a6625443bf8ceb1b8224841f08225015e0fa4abe845912e904ee6998d2f19fa2aec61395770d7e07d4a8a8d2b0b6201ce97794f0808f011c30a800d007201cc305814f008e1854039860b0276003401c80210a5e4c5c5b98c8f1b2e2b5c6d28c3d0a6a0ddc35e885d06621c4a09dc073008e185400680390276182c0a7c22f004104ee0068039008e185468980731a661854abb8b491576182c0fa8d25018249b435e8712818314d429c93171a1101ce0238615007203040a9800d008e03041b885bb0c2a00e41b980390c2a2d246358cfd2706142c55d81f502761b54332860b1a4a0e6436189270c824cc437d833d24e6114c0398f64827700e430a8b49157607d46898d33184e080c41b87e524da182c69240c1801a011c0608615270600e4305852f16e6365c6a5814f15ad030600680470c2a4e0c285803919fa2aec6358b4903ea030436a860b1a4a0e64361926d124e1fac32087b10df60f14939843908323d92060c0391a2633f46998c27040620dc3f2894324da34ac23f8d24808f0574963804680f711f4032c7f30fe220ec40685a2808f0034032813b02ba063c36785bb008e0ddc031852f191231c458d8a9b192211ac36181f513260b4c8714047801a011c032813b02ba063c1b880c118c22cfc6868ab119e60e642d081f505761b0c936892701ba1f8c3f286410c8e190c04887ef1016345468785dd201a4114460944920e64c3c1058439149a0cec03d82cd119903060c7837103c6030462e8b3b02aa2ab2060c0c1162a2a3405080c583ca0362060c5bb018a018c22280a101820d840f28ab68143028441241e5a61e2a1c4779064818b03140fa926d0fc61f94809880b29ee40342228c6c818b2a640628abc83c72ad46328b430a8207d4222900d10161f943b885c125ca40142cf87151a41063e0c783770c9d063e11c8cfb1a4631a45a38d11157226b436185a109ce07d4493926d0c821f8c80987890f921fbc2ee818f05d251248398535065a309434d84b9231e44ac193418f9a221cbc698415d827614520aac445018307d4060900c827718341138065008e003401c813b0282565c80d88bd014a1b649f5815316922aec61381f52a2a008401a8d2a827701941b88047001a00e4052813b02a70ddc311413b844e1b645a48abb18d6344c22285291a1240340fa880b0fca4b9423a8d2a814b33e46974065801a))))) (q (q (q (ReplayFast.packedGroup 6 0x86c30294a1052e4b1c0678319169e1eec36186472b3201ca067c767019e191c03983311435088e12882868437548c5b540fd8d9e4ee422280930d020b2436794a1050a0a5c15d80fd0a0205047df8049208612f207ec52f0436024c302829b04460a0c11280fc853714bc3b38a430d7a03f214bc86906321a3a142c25105090a4e23992610e6a0e0c2fd84fa8437024c006852f294207c69d18b408127003430a8093129e4b1c30988fb0c26018c30a800d0c1a411426f81f116d62b446a18d0b1b120aec23583990d861d3c3e08c3705ae086c29a9449271a190419694f1137e202c2cf85a50f16362c38a8324843711ac76f86a30f9e167c2d287111b1610cc34341f180c611143928d010a5e33d45598d17201a0e64050880d1a321eb440181e48127184c049412385761dea07ec4450c8e1a1423388090a76404cab98c2281274b1c00686152942024c6c88d8d15a2350c35f860d1b12191c0398331186d024e30a800d0fb214bc67a8c631a361afc29d860d088a52fc68b407b87020e242fd40398c8e36ca006c093001a00e443980fd00f6024c006803902461b5437a85bb00a22d2430f852b0c4a2d9a091c07b01fa024c00686f50daa00e42ab80510c4a560c295946680f700e4049800d00f628045928b9301fa16ec54081f10396187c0288b4906ee1714299852b0fca2cdc5b3944f1116115c2a98b59081e11ac091407b8072003404980fd00a2560c56480fd001a024c50b81cb00720a4c0289583052e16ec445922f289e115cad584df08d614aca338553081e048c10d848d00f5048e0e5944f0aa6153c35f8535245e137c22b80510f9620dc25a86e9025619041818695054244e407683d113d2422c091935c828b20fc87a40fd801a024ca188293007203f40a28a0115020adc0f885bb1622152406c82b500b105165008a812862016483b8125028a20dc29487e516ce215497c40fd85260aac006809300720a5cab085bb05660a9c15a829b01fa008215ad07705350ace049800d00724b943f187890632287416b854904ce0d2c19242ab801a024c50b94310072558415582a70a5e0accad590772b050ace97287e320260c641018a1c85570034049803905560c6414642ab8526003404985bb20ee124214dc06f0c350a5e18c89e68527024c2dd800d0c3d0a3652f852f1481024eafe8092850f0a1451b852b149d0a16294852f14690a0e18c8b4285030c6406c425186322a32123d4eb16e905760ae8a3684470c645a5422186322c520e8c319167505ce18c8b7082bb0c6459f40e386322d1a067c6bd0d7e291a062cb710a5e2d1a049c00d0b76088ca5080930c124b1c06280631182038c0ae80ce81c700342dd820101c6057618c8a8d0f3e21a43dd886301d6178c06c40e38a5e14a436787bd0d1e28d451d8a3301d60e6450c8a3d138605ca062c6cf0dc6137c00680c501c60c64546879f10d21eec1e38b1b169e2cfc15b85a110e205741bb80dd01b2113404883e10d26101a071c52f063221a43dd83c7167621c40718b04818b0314067c9f7146e291452c80cf143503162978a43146627c4381925127aa1f8a049c00d0b76080416481d100c64b1c30c85cf0126031418c8a8d0f3e21a45b88b3f044219c41bb954f10c63d443209515233a512483980d9224a27aa062c00d0b7618642e7809300c614bc18c8a8d0f3e21a41108b47088a2c14a85951506e20312049c5bb00c61b943de868f0eca0fbc12389f7146e286c1bb8093089252ba123c7650d1e1ef4294852f088a28d415d8a192a1654541b881e51479074600692c703a1088615e82b714fd07460e8822104a20c64546879f10d22dc458d8b3f056e2c24aa795150c821792110c5bb040227dc5128a3713c629845228a5d048e1ef41bb82bb08d61afc2e2939514361f8c32086450e1218fc52d41d184a20a042978319151a1e7c1e38b47162a2cec0e884450d7e14ec06c822108cd0a0616485bb04021a3c29787651442290c51982bb088a14ec7aa83af1ead0996052926c84a316ec30c42478ada0b244f18a61148a293c52e82bb0a7e3d5a111d4a1001a07ce2dd81ef0a5e07cc0f8822283e71a3c0f98868846b0cb458140cf85ae033a112c6bd0d7e33da111c1f513e10886320846e843f087c46985811bb9087e123823d0496379a109d44124d907e66d2852f1a65073e6ce853119cd070e0e781c3015507ae16d821f20a24ae421841e39b2e14c467041dd945a36820e7c977038748d40bb86308327202c41b85a282e7099c7a5415d8d864c6c934945682ab1bd437885fd03b2033404a932482770dd41ce84a6815f2dcc02cc52f1691003602c800d007202ba08bc4ff02824cf423d8aaf2a7102beafe85bb00a22584299899b128d016600680b1017e016430a8465011e022401580190b7602bc1c98405127902bea5080598072003402c8117001a00e44e3893512f626c446e85a1122e0b5c22780ae822f26c40158027003200a499e83cf25f502be4ca92e125f50166306860b1362089c05e80bb00b2565c1a292d725fd01664e789b1017e02c401580190b7624d42328529132a4b844b083930a160ddc02c40a58fc61f94809880b0b4501ee3f287c50b8a0b9424740478326498a006c0472bfa003401c807b014a1b5437a86652cb603dc34480cd012203a42f492c927ea) (ReplayFast.packedGroup 6 0x49c10b81d1049608f416380ed1bd9049e36a823908e6018410b815d1e861d047a98245019a03b46f141238126035400a8b8f001a04b206ac319002502b604980d5002608e4049852928cd008e049800d0639004e04985290026008c5008a53015a0a32011c00d0126005429781230c22024c009800d002a14bc091812700463472093c00d29260884a4f4123824e14f2009c015012600340098a69009e298a009c00d01260054091852f024e04a4009812d809e2df2094c093001a184409640138126013c298852f012600346dc8d4f1a3a336c4e98c4121ea0b5c0928209106e004c3c589570649049e6da81dd025634ba091c53d009e524a056c015012629a40068a630c06199436a81c908e60184a678f370126279c50e801514d200345318a8f14ce099c3018a6514960eb41cc8f4b05ca049475140238c2211cc36a8727024a534c011918305f101de352807680db0eb47f940178c0e01b400b4015802a0c7c05640e380c2049a056c0150472024ca1880150472024c29795830126005429880ad08e6038c18c80fd166d038e11c86810c3d02b6294823901265762030c47301c500560498061002a50c2010c4211e6d00560308681001a008400a952d0c0e3cdc54f84d70cde08bc98b813f0a6a427432081e509a50056010806101260034a9680ad09ae181c42486810eae1b7c33788270e2205a442487570dbe209c38887f30a160034a96868106360a9453b839901860aec00a80d8815b02b436a800d00c20084a96821b025102b60068061004254b442488cf027e181c41387110d0205a44109013104e1c442d14069843600140fe81252b7a1db42fd813909a21392010c061012600346c78b7315ae01a436d86071e6e0504adc8021029e4c5423c8535015a30f2034cad7057600346c786811a96181c6cb81cf0732048c28593832b72008400a93a9018653bc03440158b52239c01a83e103ca3eec7b6827f002a101a091c6d5024604f4a4f864b052611cc40684df02e2534a091c6d5070a049ca708122839f352c6d286bf15ae365c3238073066230f2056cd971b4a191c35e86810dd252fc41b84390fee4eac0a881c31b39005e2d48385024e53840fe85d7002e0f7c1f940618d02024c00680610a5214bc29880ad09e6502c266965900da523435c81738dbe209c388830c81c751f4a5a40ad94c60a34529812b14610186222852f015a13cc03080c101c605cc0a083010caa19bc23884d682e71b6c0368129800a07ec091c1fd0245038e83b9533252a181c1ae40c1801a41dca954061815a030407186d500c200140fd81fd0cde048e09285d72b7a005c24b85fb0b91018606080ad0436181c279852f088a1d5c1ae86df104e1c44342868b00c2190409181e5299a2ada071c0c1015a13cc298852f088a1a0446788270e22181c0718acf252a53340b940e38436039a060c0ad0a6214bc2948093001a0304067952b06921b5402b40cf8636522a060c00d09e6233c413871101821b64113872d299a038c55940c189e61114a6680ce815b14bc049800d025204b40e78221015a181c11740ad812600342978129025a073c056806d2aee2aec15d86070a5e03040f08d24839f41dcadc412da0ee3472094c5310a5e024c09681f10c0e14bc2988093025a07c409481eb03f2078c0e780a1197907e6095822083d733f469580a11a4904a62978531012604b40f885a90daa07e4adc949f08e61d1409494d303d60b742e5892e83f314a42d4852f088a07e4806880b101a1dc43d68221006a098c80281ed067248c41b8938319fa400469242218042086e1c288a3024d07e68ad86f3157507c636a8093001a524c68e805719b504b60f880ad0c0e04b2056c1f90bea04ac05641f18a6214bc222800d292636e468e8cdb1a9e11cc29d86bf29a6487ca5f812506fe17ec6d583d9113105ce18d8a82825b14c42978529088a0f2409694bf1af2078c0958d24825b04b429d8cbd19fa04ae23980fd870a534a071cacb154e11cc1aa40cf95be2b6c94a8adc8127024c067894f01c617e42d6852f0441038e049800d01fa05cc07e80cf129e0034095852f01c6183c18c8b4083a33d4c125823d1bee3dc47cf92c51cf209f47ca415d848209347a18de3258a3e7c7a5827b1cc504ae07e80cf129e024c00687650a5e183c51c40fd819e4b1c82284df129e024c00680fd0436057430281d10aaa0c645a78b6d08d61b0c1cc879f151a2c240f88edf096e14d409594490c8253ec405880d0fee1fc40a8807501b2082c0bd922483e31f2c3e787f70e220544a7880d90c8207962d48eec83a30574006821b0c0a411426f89f713c6296452286c3073211ac111874b14360b5c0e8853528924e34320832d29e226fc40585a50f16296c38b918e83a311ac76f86a30f9e167c2d2871114b610cca7840fd8d020b2422280fd0c0a23040f2852f050a0a0c0e880a107320a042d48319057a1e7c7dc8035143e106c7b6821e83cb03f430284450d02411426f852f050a1d9c3de868f14660284a668a3d03ca20340b8c3712b81033e04980cf0bf2033c04981710a5214bc0f894a1044107c63678a211446141c1494171819e024c0068171144d033e049800d019e07c40b9c21b0c1e05cc52e41f1819e024ca5080fd0c1e1d9429780e281fb003429781f0819f024c00680fd048e)) (q (ReplayFast.packedGroup 6 0x515c5c140e78636008206ac52b10ea233c4109013104e1c4418d83f516ca168c5b040cf8a0a1d8c2eb836a812721d446788270e22039a03dc5050e75014e0108013001a1cac029807986920144299952a80a7004c0e58021001a033ca95805301c601de295807680a7003438e952b08d6137438d80370e321b64113871d0d72137427586df104e1c4453c8053063603643e98b0a80a7261c32094f0806f1ae427586df10421f2441387f307324fcc32384b7046a177a010c021002657f402895831592008400980372bfa0144ac181cb01c63d6201bc021002600dc27e85db20ee57642959582806f008400995fd006e0144aee40378042004cafe8037009e072c30e809308a211641cb8a1700f2560c29395b5087214acaec80d5054e1afc164824f1e2214d4ab780531f22426c08c90230769014e1c4807b0b96014c1c740d58b4e10040f24093802657f4010803700f2560c027861d0b4e1b649d5852b2bb220c42fd866109de08ac0bd8379060901e60928385086d01a630181411f220e2403d952f045617c427c40378042004c00695fd06450086034860700d218440098069004213fc0a08055005e008c019c1cb1e32058c0a581de80470c0427f802303963c62011c07900660e0412e85cc804301a430880690c0e033c00980690c26008c5c78b49170a008459281cb006e038c0854023819e004c03486130042008c69780d50396038c4a840238042033c00980690c26072c049811d0046184c314803792d61bd411c857908d61b0c27183990a6651dc55488a909324fd4550811f0576190451f866d065a03a423180f529e203c46fb8e79101a00dc0ca87cd096d047636a8abb19fa276c6928c6b19620aec220900d101a1eb43f880c31a56156c473947707764fd426f80e901ea562c1fc8e788127072c30980e3012604742958d78823b184c08881cb01c611b4a37811d0a5634fa08ec6c3073214ac61a8d7f05ae2352088c1cb01c61b542ad85a91242025422c93ab211617ec24186b102220472049c1cb01c6276c6928c6b184e0b5c04940e38daa038a049ccfd0d862aec36a846d024653c44df880d0b3e16943f88d2b00ea156c105845921161cb4049412383961bd436a86410c861bf4695833b0ab616a408085fd012a422ca04811d012701ec2414021819e004c03486130042072c64f8d5f1a5e36f41cc8951012603562998cea8127016401f867505163cf41a8834d1f7a3f3c495910a8043184c0108ae11aaa34946df912f0a6614ac6708d79007e0a2cad380728043184c0108ac51ac60f243238073066230ba010c613012600840e580d50c5231aa06ad12f073251dc08f80d51a6614cc677411fa4e645f41d583670a3d0086309912f004232840c78c128043024c30981cb00b244bc1cc80d512a600fc01040d58576191c039834d1e7a08c479140938c262a7455d84e30732035404985331551024e3098a9d0396016401f809281ab2b9c8ad88e5033a43f49f3409395ce191c1cc867515c63cf4061834d129500fe2d483e1006a0d8c274827120c200fa02cd17d2c1e0162034c01300d20c0420f815280d3004c0678093001a353c68e80d500d2182c6d540699a3a072c08f8db90daa1bd43128068823f1b0c68e8c9309c611ac299852b19b635cc22b944f0a6a154c2a790830d121f4434a883d248503560068d4f15ba36d406a811f0a6614ac66d83471ae5047e0068db90d7e14cc2958cdb1ae6047c039800d13a5047e320864508de36c206ac00d1b6a072c6d586c301aa1b54299852b19b635cc071c3bb0b164fd206ac00d1b72191c4e98072819f01440094093abfa004a034c52b1ae5015e3cb86ea804714cc670402185162e4c6b18dbf1a66313c6e181bd225e11ac16b85a5137d00562d4833907c21a62009c0150126004c29340158042005400984d88043008400a80130a5e01a4b1d4021802a004c00684dc802b004c0498c8f002a004c04985310a5214bc62d8c83025631aa00ac09300260034649401381260084a18802100260054006952d0c221cca010c013002a024c010802300ae01843018afb019e0fc4ac940cf89e6421c41387f30d6e199436a948d0732033c15385a50f0a14bc2ee86412816082c29886fb0e8213340718662819f1b5432d80db151e1bec913833d27d610b428b856e80c30c6c9d740578046004c00680ac8047008c3088013001a008436a852f0a6254ac06780570691008606a806100260084ac940ed863e3f4206ac0d50c22004c03080150a5e41dcaa940d580c2004c29780c080ef0c6c5af4061802613cc049806100ee035430183650dbe209c41087f320261f2450b948d15f643d41cc853b065a2c1c0eb40d5801a01dc00980ad863e596203bc0610c2201843058013001a01dc297952a80ef004c00680770a620d2203bc00d0026018427983650dbe208c4109013015a1c6c38c84730fee01dc3b5899c80ef11cc08f8077015502b6009800d019d018600a8013004613ccab481728047004c00a80230a5e554a011c015002601a40114059aabe100a011c00d0e55004e0098093002a3684a188093001a18446c74013802a024c00980ad0246008c06a8b8f0c0601642b09223029d016600980d50126048c00a8023171e180c5c280ad0daa07243328a8116b20eb41cc82b700b21b5411c847300c2) (q (ReplayFast.packedGroup 6 0x16844b181af014a3e2c0398839107620fc01180450fe21c4417582f103a608440fb92ad0d0e1ff43aa835708220d4415f87a10fc21c141cd85430206069a03bc00d15d60c5c59283150c2627b203ac6130c4d01ae0068baf061e2c8a034c00d0681017e02f833726a1019e0068aea80ab0034a71405393e60c3c504404f8c22183c026c00d1429012e5599479168100fe2038403012e0e4a01bc00d102100ae01b8bc8802b005460380eb07c20054603961917fe013c5fc85a118161af45d18aff05ae2a2c033802b179211cc90d87830a6a04ccaa6402b805600de2978bf080570f8400a8c072c322ffc925961b17ae28bc545837100a22bfc5e48ba301d611ac0278bf900aa168438487e2802b00545fc80370056154401f403780562fc447c852f0de62f2200ac02b002a012c5f8838500ed00ce34f8779043100ae0998c0b17462bfc02680330a6a00dc5f8853b17ae11e4912802a806700cc57f82d72af61bbc13188370f1603e40b58215005700ac545404d977201ac29895c717e1012e2a8804a8057301403a80691772014c5e482670c8a1b940158be504860134aa583cb02664eca029c6450a6614ac5dc8be515fe014c01b407584ce19145d88bf100ea501a03bc52f179101d6322880b10121e2c3fb90132c420b443df869f0a6a14e45eb832b28722f92034c53117e21914133806904ce0f2c1e68be5009a01ae2998bc8809b11cc90d8525009a05ac41b878b0fee03441954069a4521fdc40588511761019e0fa8afe80ab07d48d8405395161544605804d106e2e8c3c582d704ce3ec2026c5350a9a552c374402b8a5200ac5f8404baade2e8c0288bc90d0223e413c8aff17ae0b5c545846b0576012c6028267009a1c2c0b786ff2a0e14840db892b0d5e06844e18f971d9612bc7ca404d8d4e1acc368851f17fe0f2c316404b8ae225c41798a50807f55bc1ad8c07007e30141f092250a461a9c57f870b006e302a01fc051179200fc605804b10160a449fe86410c864c7c5ff404b8fca4c6c5d8403f95fe00de5d18033007e20dc01b957f180a492caa5403f85ae1e2c3fb80f91f6205ac1318215180a18ac545403797465604abf86ef2a9614d43ea40338c8219143238c0508de2ffa015c52b00a22f22014c1f505ae099c4a187e30fda1e243bb882b0649009e05b80b5067d0096255802480433564a1a4019816e46ba009c4290cf90036010800d00264b1c0258147017e02f405d802b004e00640148116801b004c00692c7009a012c3038013258e00cc02992fc806700ac91193d7079d0086009800d006657f4026804b0c22004c01995fd009600340268607002600ccafe805100424b8c01b89610a562652010c051002657f4025823905d2008401bc08f011221d43ab88a7116e22cc36f88270f5e14cc45692cd081210e41b890010636232a010c9cf11ba271c4bd893513aa245c4b084e3004100ce009800d006600dc01f860f009500de009800d0c2a184402640338026003401b803f0096181400980bf001a00dc01f804b0d9e592405e80bb0162023c04593230066411403392d102f61492019c013001a00dc01f96490162006403e8032809716ac439403f918a0c644304037806e181c009800d0c1a013201bc03f002600dcb2486130096014e3248600809b231418d89c0807f004c01f89810099012e02589c6809b21dc009404b939625ec4e789b1014224d201fc01325c20034b284037802600344d085290a5e260c9708954806702c405f8465017a19e405d93230032023401480332caa219c437887910b6214c421864d088a3ea2019c2cb03fe087a017d60f075a4a7452b40238d7a08ea010c46b0732191c35f9573066220dc41c878b0f9a1fc407c918f096e44ac03a4013801a004c01086dd006e13fc01180ad00960014034861d01e6013a011c0370282004c2ed84ff00421b74006816700460d6402780770181008e0098037028213fc0198013006e051c27f80210dba00bc2ac8055004500de0108013007e00dc02895be806f004c01b800d004200fc05686dd08ae072c02780510b32038c36a86f50cca596c08883d3019900de010803f01da0184a4686b90dba149c27586df104e1c4401b880f062100de010803f00c2523435c86dd0a4e13ac36f88270fe6003405680130396014401b811101c60a9c0aa80c315f500dea46940b08d6018435c86dd0a4e13ac36f88212026209c38880ed001a02b450b803715f614ac029804d054e1914a7840538636518a026d23b03ca20cc2f583f6807f00fc30880210026003426e8079007e004c02686d50dea1994b2d80f7012a0332026c021001a00fc009860b0e32115c38e84eb119e20843e480510522066ca95403f80a6008401f800503f607f400981cb009a01ac2a8956f0a26181c550406b807e0084009805100d501360298021007e0014009805110ea233c41387f30e2201ac30387570126013429984be809b07ec0fe84810b522a244c583e50a361db42fd8d56807f0084009805300a221d40e586070eae00fc0718111009a0c6c06c86df104e14ac35487f316ca2d340618b60809b1d5c43a955306ba1b7c41387f306361aa40268b3a807f0084009805300a221d446788270fe6181c04980d5007e039c06c80f10ea22e445ad80c3164d03c641387f30eae4f6c3d1932709aa) (ReplayFast.packedGroup 6 0x1b04acf413f91fe2414041808110ca0d0c1cc8e91030a3c4a030c13f00c2184c4de413f809e185442f41398106020404289c50ede1e2429592451176002c4704133801a23da056c0ad0dba0354006820d0a5e01f4294853101e6046497086f2815b004400686dd20ee040c10680d500ee52dc32081330a62046490f852901e6459405641338dba11cc0994135819616f2099c52901e5043603c810d16f9046eaa5811b1ac504b66e88e19095e383a095c55d137657ba094c1cd019a1bf41518694824f14c407341239f7e0ebc7e040ed81da27fa08fc00d285d01ee4c0807a817b02f4348411d801a0a3a08cc00d1e4d045e0069400822700344a64111801a52ea086c00d2769040e006932e81f31aec51740f7801a536a058c0b1171d03ce006818881e31a9c26540ed801a284a030c1cb009201845344049a58e1424afe859d0b2e256c8148049003606e40a440c5818a4c1400889ed018a57f41878a0480670cc401940238c2a008a073c0e716da0354306808e81cf035400880e716ea03b45b8800d15ea47fc58d883b0e2220e43f8864701e20e845b58b2d084a2d3c309826913ed03c62d08647106e20e441d87e50fe21c447c592ad07621a12076c615011d039e06980d480e71b14323833300e5038e0718b730c2a003457a80e316e629dc4fb860916da4b1c5a78b1b0732083c3078b6a81c71b7406ac00d0269034e0109044811f02340068a0d061e27da046c00d062a0c6457a405d811e0174309808d011f034c61e408d811e023401086cb01aa40fa047c00d011d034e00680d280bb286c006805c81ab30e43098615186e30ec607808d00424b1c35386c9185630fc2e88371092a0042069cb0906262e6a047c08f00ba286a047cb9b161218541898c3c811b0084371405d862a2e6a010c5070021002e005805d108219cc2a8819103b21b44971956f0cfe023c01086af1f5e043438580cd05ee040a010c00b00ba1b44971867f0f6a154404680210b160ff422a4021811a017433f855105821b44010408d80ba1b442a8956f011a148a005c05d001617fc031c6070099002e006855100ba0644368800b01a6148a005c05d0f6a05649fa80630a0a056c2a882c1001a08342ff88410c824c841e5804d01ce002c47481ed041a0a5403e93b5072a0ddcaad8ae281a706cc0b7408d801a1c2a02ec5ff00ba072c9fa80f90aa2023406380d3279625c433c40d3811a072c9fa80f902ea03c2046c05d03964fd497180d525c6072c9fa888701e61544069808d0d4e1b5428f8faf24ee185c0af916d01de035c2e6408d8aa21bfc04680dd801a0cfa069c1cb27ea03e4352858701ed01762a8830b0d4e147c352944903964fd407c92e32ade136c02e804f24de035c1ee804d0eda173202ec5510e020c2c3538faf036603cc0e591db055a0a24454848b261249c486492770a3e45f4352944927ea15e428681130c72083401b8111278a50d41b9801f01ba15ac0ea811701c60174069819901da3ed208bcf210332396a089c30b0d4e06147d74111a89e185a081c0ef02bd03e62a8842308520b9a07bc08d0cf20c2a079c0f30d4e060c7d740f38aa21bfc07981b3001a05ba079c5510dfe03cc006802681e71544291830b039602349fa842901e22a8c1f0926e81e3154410281c681cf039c5c740ed83461074257897929d9039e06c855111ba2a0458880e70f1e4aec06040e78ff61c440a885d3006d038e7468e8f0baa39aa06ecf831fd217547f040d588ba0732068c00d047d03164f28a2a818754a44db40c1801a2bfa00ac01517c902c636e80af801a0a52056ca931dd9007e018801f040d02864fd830f142102464eb830f13b1023e0e2808d8aa20c2c15886fe81171ce42b6404b8c66408201fc7dd0ea60702008c03f00220c3c046861500220c3c18a80d0807f022c01f8011061e023443180c501b20aec95d878f0eea1fecae681510f761814306804a811b0044174803f041a02ba01fc08f007e030c046808b03ca1904008830f29e2218c056880a811f030c047808d01d60244008403f8186023c04680eb002200fc048c30f018900fe061808b011a0f844908011061e218c1cf803f0f1e10e414e408f811a004406180910056023a048c0a10021023e18783c680570e7c88389cc80230034060800d06360c64015808f0022184c3eb4011801a0c64047831b0056022c0fa80110c1a0352008c08b001a038c40082bb01861f0c058926d0b4200443f280dd0f3a202c04883e127be1a2a071c00d01c6023c18c80c081c70034060831b0c2a00aa06ac00d178614bc5f540d18efa27c2061c79f001a0c3c3cc404b83e607bc297804a816b099c05a40c195ea14bc57740b58c8a0c940a187930d2e20fc93140b1972a14bc5cd40ad8f160e7a050c30f10c5024e18789f0811f281c2978a0c811b2a34006830f0f85022e045800d1139022e187886880bf1b0402f408987f6409406b845f23060e349948d5324b901f60069402804b00942b44079801a4ec203bc00d00eb1da49e78b5880d71aac3568112808b14342b6402380d6008c022800d063658fa022c023001a0c3c18c8a050c2618340318bab175a2ecc35e85a104ca02940c98f8b05c20dc440b8469090e505c5d24023801a22844528aeb062a0c5c4f68b2500ea0ccc3608077163a183458f864723fe)))) (q (q (ReplayFast.packedGroup 6 0x6e00e80070082006a007d2c7001d0106199800d007f0cc4471401b800202040428185003601a40aa8e6e8037246404080851cee1d6c0a98e6e801f173c00e8007000245f400d800f007e25fc0c284b1073224e201fc083010a14ec35e95911209006e2e7917d003a001c000804102fa010c0aa80851e3a006c7cc8583007d010e00080688083020404284b10baa39940aa91051cdd0076003800101023db40259411003a09d409c80c702ee14740c386cd0d9e1b2c0a4917d10ca061409f8041008639a42ea8e8080871b9c48c832f11f901067458e951c8212bc49b401d800e0614000804b0c6a010403580430012001ca0880811d123a7474c814f088a110c3418e7f2a920a7c164892b003a18349be940903862472021cf6d01021824ae7804310ca09c409f8031075101ae020863500963db400380810846006c03f860910ca496c09f4041800e000403580950082025c9b1842326fa026c36588f1299d026e9be86352822012c22f8eed02f24a0c35886cd029645f40a84097884618d4000941100963db4040860910ca1a4c1b4809b26fa025c00c8461218209c4a6780ef005a1b3436786e1030605240b040978c12219400080811dda4a0c0bf80970d621754366814b1d01026e7b681a9012e17547408e79069e397204bce671caa0d3c73440418c6a001c02580412b9e1a541388615005a079c061910f20de425c9be857103064ae413586cf0dc205240b14041812a01ac31a804b000e000400480972a920a7c49581e728124df435885710d9a1b2c02088650c8e14c44a4409780020024a088081012e026c2c1809d0d0605fc72c409d80121404020409b8102025c2bf8e7d1d0e1a0c0a74097810239ec74286e7029e0aec44b4095830a001a035c06b000d01fe232845f26c602dc776940880d70204000800f009606140bf857d1cbd01064e8853b12e5001e003804b000e010413a8277019600c44ae83ed08e60042020c0070002020c04080850c6a01047288f1b007e006c78b80430b363c3434189d1028e244c932959f0d7e25ca020c0071eda0104035829f01ea471c30a82cc80d7020c040806b003639241a88e428037108c00d406b8106020452486090316219492d8e451ca617547254041800e18d404180810082393c021859b1e160d440c58ef280871a54ae78615222100fe000803e808300042bd803f8012183c020400981060204042806a800f020c04281b11e0a00fc003804300123c02035c9b500ba22344d4924513722712004c00702020004004804080870ff421185ef0b6900260d88083010a0022020c083010202144da805d111a267c922878f0eea27146f980e31351001e04280831e0e000400389b5134a191432689a90c122192003c083010a06c400380091e0100fe04180851e0a10bc32081b10002020c042818b1dde003c2c18f0100370ff40748460801f020c0408085136a01744469591248a1af43c788650eea18244e289a88013160c0c58eee8003026c05380a300fe020c04286e50d920564a6b800100124e34a24836d003606c4782800d004e08740078eef0082001c1f68f010a1a160c01f8546808306c404180850cb6495c2cd8f011dee160c44682bb1351006e31989c2801300040ac86c9003600248398043001a0102021c08501063be40d880db0c5e062c2cd8eef069e3bda020c21d03625a6402194e6801300040ac801b0362535c364807f03760024020856107d635dc82680950e7e0b7a020c00102b2006c0d880090df216340dd94d70d9215bc0208e9b00870ffc0c6849b002101062c686b1001a02140418f0705be067c77a83a310ca45f42ea8efc80130564000801b0df202140418f070d92002431c8083010a16bc2db886522fa3bf42ea8ef5001a08ca004c01b0362535c00480a300fe020c042856126723bec0c586390b6a3bbc2db809707fa04240c68f0100d63a7c02184c11e05006ea6b86c9010602047b689c30c6a18cc83981bb27d617b42888517012a15bc7228e53098e50848368e4a800305643648001138618cca249073203e4faa000c159030a535c0048081010a037428d809f036a407c0bc809d2506295424f94271c7600b400d81070b52081c000817f1cc2395c88987370e62010206ed38d2bea06cc06e415982b206140ae86c90106021c0428eff13860aa43a680870106021477f815d20d607a436489c302b2196c0c5859b1de20d44784415d82b21b240418087010a41cc0ae8eff1e1e270c7b780db0316166c778834f1e1105760c281598d92021c04080851ce614644e18159271a41cc80f8f6f0abd05660408087010a39cc28c800d24e10556373891902a70cbc00688fc82a302047448e811c7e12bc4b6897f0a72259a0a5c6e7029626d429b8998829f27441988912829725fc1988904828f14a44c741458f26051209fce6d1d3a17547494139a826505484b40618a120184452887b113e04fc455886d11ae04e402888b0827f02040a388c3027e235c30488650b4212b430a8846827f0204042813e828f0204042804f11ae04fe22089c50576495434540618a12020404295fd00a2499c29a84fd028e018448188ff120a138c09f8605121a0ddca89406181020214769878f0eea37cc4e2831900c1051e04180851106221443f887d0d8e567c44b852b001622220a1c87d0283) (q (ReplayFast.packedGroup 6 0x4844f740858052005c2f0803329a602144d1875d0855017602e8072805300cc139804f021a021c07c8079002200a41b880a30a52036207cc30f010f013c0868273010e00dc310803301ce02cc03980dd20161e343c787e70ff60044294870d00360f2c4c695c881ef125424d815b04c103d616b82d507a901d601980d500660044294801b04f211cc03a40e5824e02ea03ac04d0c2204340438037004603e42d0820b29a60dc47c587e30fde17741cc8074810f1824305804c806757c4072800b0066021c07a801b0a56141405640e5abe20202043d5f101ee02ec040c04f000900ce32d800b01f600cc4c2800b01ca1a9404086368067196c02784570066021c35280ff0c6e573c1ed88570aba57bc0d68700810f4b54af8965b010d00ceaf8803281f74b54af880852cb603ec019808681f70214005898481ef002c296801a81eb48bc0c583d681e70c3c1ea40d9958e006a053c60b006d005e00680a7061e0362002c005002d0176002805c802b001400a40e9800a046a071c00503b90376002818081af00142fa40d3800a04f2067c0051c7903360029494818b001446e40c3800a2d62060c005196102fe0028bb88177001459b40b7800a2c42059c00515fd02b60028b48814f001460240a3800a2fc204fc0051ac502760028da481370014605407b800a2e4a03cc005151501ce0028a8080df00145004059800a2e4c04e80b0807300e402c406188e6006a019d2e700650016006800480ab213c96986ab2bd5011e1d5904f2c3100ae28f801a802f072c0288055002d007e29980d10a5600ac00d4017821a01740fa800d068238f408e807d061e2e8c16b80170b3a011c05780b512c60aec60280370b5e25947a7801f00464f4c1bb8968808f48bc29980d0802f003471e811d01ee137c27f8047023601dc00b802280bb0034a40401780fa11ac29980d1289e14d437688390f9a182c00b4047821a011c057405580a201f400ec00b0039011e0068e3d023a141427f807d0236008c299837701a2011c295830f002900d6271802280671b5411688b50dea1994b2d805d0199005e8418036800f002c00d4005841a015400386dd2c9216a400b8033000a00d408c853300f900d60fd8061019d00ce00b8055000e01ec03781030dba008c01984f100f900ce18d831715de14ac00d83a71065005e00880072c92015400b8894803b14ac00d4007803a008c03c806f041a0c5c00384f106ee040c18d9237104620843f2878b202616fc0198ae8803b0144056401b8036007401a401b813603cc007801b003a2d9453a807316c203cc00e803f0c1a27d204ec64501b1026e00e809b007e27d204dc61501e5007618780f3001e006c006803f1416027419092670c2a183421c85350136007204ec011001a00fc50580f3013a003c00d9077295201443068615179a0dc45ed8bdf0166007204ec30f01e6003401f8bdd0c26282a04dd61d17bd02661de8022812f0f0401140958772008a046c3770045020e5fd864717ed00e601c864d0c8636da02ccda70f5236a201cc0391b5d008e02c803f00460312030c1fd00c101be041801080bb199437a800b07a6215c037805c810f22bc32d845721ee04ac09482c510360172041c00b0dba020c03e4085810e0214008808d00161b24085408d802202140058082810f0214008800b01060044364800b010a14ac08f40858d9201f2041c52b022d005600a8c048103141404c849480ff25641a5834d1e4501ae05d80bf0ae9019e5a9800d061e2f4a030c9df0009000600080fa80b7000402d405d8c36013c30e4013924619d4009842901ae138202cc00d021d00f6a0d803c807f0c5401f831900cd00fe11c803f00b2072c02440598472013201fc00d00ba0c6401f80d3160100fe02e8319007e00340468afd0c1e00343048af90dca2bdc9638af109ce0e6409d8aed00b20d0457483310a5e3f2c2838aee807f00fc02ec23901ee0c7c060403f802200fc18c868104720034283894f258e039c5808af1088a14ec15e82c9024500fe18c801101ce137c294803f08e641d2025c145231d010e7b482e51d61010629c853f179d00fe006831506322bca010c509004100d60068af2803b0034a86401b96d20034a7a400fabe2034a004c5af00690006006800900020c6c44d4009862e0002003c6dd00f90006000813300020c3c46d400180c2003400380010106021c0408341001e246447183330011003e00080070682020c0438081001e23f41978008801f000400383410106021c040833100133c3c0c28e82800f003400480070a6a020c042800f113e050444d400f800e14d4004800d001e020c0408085061e0c6401f88e3109a0ca43c787750c2a2714479400f810602140a1887e8013000400688fd061e2382003c085001200740038081030a39d2004c00101060214007886500360104004888d10fe14e492288890f1e1fec02186091125010e04380850a6248a444083e111210026000800f10ca006c020808701020214004805d0a7224243048913138a1dbc80987f5296614c448883e11201002600d800f10ca00740008083010a0ca43c787fb00860024add89a5241e180c4cf40438002007400788650036001c0408085001a18241a08e6f02fa495c78e85831f3101060418081010a225c48c83290f1e1dd44e2860913a1) (ReplayFast.packedGroup 6 0x18403b8031025e00cc02440238116012c83b809500460224038802b025a055c12e809d00ee010a045d07703550226011808500e102060e580108057039c0198b82804f007c0388081011a009a00ec00d00a6015c02c80690056003c04c801d010f072c00cc07501ce013403e830f17d200645f5401d81320074038407d861e2fba038c06700f602047c580a500f900d6033843906e201cc038824904a6190c6ae402b80b2072c9f7401f806a00ac00f408197a20c3c5a8407b80f62f5203ecbd9061e2d6a000c2ed1fe63e247718fbb1d52069414c80e1000101e601f807880f70c3c5ab405d80ba3f2c7ea80231f8d017602e8fc9010e3f1202ec09901463f0a023c05d008d01e60768033011d01de29b853f009901261878bce8007012400140738112000a037d011000501a6822800280cb499c0014063a49e000a02ec6cb0005016630a800280af183400140538c26000a023c6e3000500c60548d60805b00fc0068052801f000c02b800f0062141c028812500ba023a007c00f00ae00b400f80030a0e0144092805d009900b60018615001a00b4199860d00b2017c00890770a0e012c023961d008201860309074808f2f540238bee80bf0c840014059801e00343d2400780ce2fac00380750b1100b6001861500ae003c006860d00b20c3c01681af178e41dc283804b17aa02147f68fc900ea558ca0d917b17de3fc48088e030f021a942f98639180500b60018059061e0c840018057005a41dc0338507001e00345f5800700ea3fec01e8fd480b3000c02b8059005a141c028812501ce0176294809c80b3000c02b81af168e41dc283804b16ae02147f680750642039a02bc003090a0c84008400f801e000a018c03f001a00c2016c00d005901560068bf5061e2dda010c0210005005e06480b90196109c00b404d809a039a025d0772abe2062023c08500ea3fb201bc96f000500c60498a06805b2f0c1878b42805700ac1878b4716862d0404291ff0b420962015cbc717862f0404285a100ca4ab2014c4fd0005009e001800d09fa2eea00fc00d17950076963800280371af435f8066802f19dc01540099b9a0bbc6ff400780ce2fac29d8c00800b01fc0438f248007001c05e8003009e00140698009006e038c06080bd035e035a004c0630005001e003800900c203f400140098a52001c02880d480070014001853101a9000e0688003000b01440034003800a002400b8003000e41dc03d80c3016e039c06e82030a7601d441b88390f161f3434d8fb08013000c003801b000e41dc0018059008a001400480c1002e248402380691f9900260558006800b001400f80088037007400d84350269007e001800720ee003403b805d01aa033c086800721ea14a441b806105f9005e001800720ee003407480cf003e047403b80b10166017402882d901aa039487a8837010a1e2c01b80172015007e0038003001a033c83b80e901ea001408e807701620354025853101a2021401b805d002f099c294801f002d002608e8003801200b400180af0012009c01b810d0052017416b86c3000e02f4042800303ea04c4109892708d2045432195eb002e044402a8030804f001c086907704da002400b805700ba02f4001802725ca1f9440580af022200cc8064057800a002600480b68053001c83b8076803741dc030801b0116007600d802a802b031c83f4007801a01f402f80af000e03d4014801d019e0c3c04d8079016a14ac2998015017d007600e807c805303cc003401d803a0042003c007016d007e00d85af23ea18f4320826300ad001e02f80ad016614ac008800700f601cc00f802880bf004403e8003010201ec05b83310a6602ec295835b0a6a017c061846b0d7e00d437688390f9a12cc01f806f010a029a060c00d019d02f605e853101a102f606a80070a5a14ac02880c08013000c00440b1816e00b600680f2804f000c0fa802c801727e41878a0e8013002400580ba801301cc004802d00a202c2004c073005201ec01380ad00a20022013c07300f600a400f8026816301cc01680070a5602b2055c00900f5027eab1941b08c90276030849680b3033404e8537013d00a602c80288057018401540238762008a051c3b70045021e1d98022810b0e64011407589ce008a00dc3e10035017e2a6801a809b0034a514033888a008a004c0e7001214d429c853b003608a406140098162039c01184452c3a00dc2d786e50a52006c1f0800908e60fa405586d7299d00b601680e7018a00c600885290de6006a016c0b101ba02dc0738023001a533440593a70165002e29685310036002c0734029802e02dc03d805f004f00340594019814a3e2a001c00d001e00cc02680750052005c96a800301d60064352842b01b607242b386892592009cad7401981d600cc48d802d2a9209c400c92c8805b196c31b83e3123603ac96a804f0066076c016916101e200442b38689230603da016c91b04de196c31b80eb0a961bdc55540038052005c32d8003059e2614352891b0c6e00b4018816d1b960f9c34a91610192122a016c03304e241ac3ae9160800700a400b804d0cb64b540198a2907b6021c34a82af058a0b0c34489a30d4a004448d8271005a02144d98003024a53fa043c029002e28a42f092d50066116c81280850da604dc4d180bd0d5a16dc008849b243e))) (q (ReplayFast.packedGroup 5 0x804004802b005e3d947e581f50f4d002e01f80a0801300fc0054007801a0242002c00100d2044a000c00d00d20d040318007001e005c07780572c1e000400c807f1e4a0024029805900d2001429a9041084e01bc35386a50022125424b8073029a262c009801b094a019c01a961d1aa1006e27a834b1d6d004e009960f00fe24c401c8035094a13d475c4011800e003c00b80ef00b20014820805700020064792805300d2009a002c007001e016400080572c1e006403f8f25000a014c034801100e2129425084f51d75004602c8007001e00042cb9363020a004200cc25f002f001c007800100b2005c9b1939e802f00044af40098002014c02b805900d20024014807b002e007c00c8f2504be257a00cc0690681005e028800980b2001c007800100ae01a404f9363002241dc025810500f656149cf8025069a0d2c12f8844800f018c00684390002014c02b805900d2005c2ce80070036006400e80e700fa191c044800900464eb441c87f10bb216849e8400981320022011c34d1e76012c008401d8032001c21c803300f6021403a853b004600ac1a6801c8057506c01e806c80473cec9398f3e803b01749398f2c802f003421c800100a6015c02c80690b3a005c044801980560c3c5f5803317f9005e02c843900a600042ce806900ae00341b880092abe08e479d80df002e00647e58197236a383c4ad825b04aa3fcc7b28f89082600ec14c805a803301a402c805700a600341b8843900021674aaf80091e76005c8da87b6802f0d447dd4009803201c2000c1cb00020042003c04d00662e441878c088003000402b804b20ee0074029805900d20034a0d808b000e055c24b809d093a1a9c1b8803700e2011404287a50049001e006808b024a0592000c05720ee014c02c80690002001c04c800d010e01c2003c00100ae012c83b801d0196014c02c8069001e410c00382e92836022c2bb8257046e002404b8071004a0064177845123063b6a003c01d001e10a402c904300ae012c83b8069001a506c0458007004a3f3c033807b0c8e2f62003c00d00b201a40038c0906622e82003c00d003a003c00b842900b2410c0008057009641dc02980690046001c5e880550a7e020c7fa40078696003400e800f002e41dc0df805700d21a2c40587e5000e00dc353849506e23e2c3d2400790261f7c404901300824f9c0034023801a2f6403a81cb0099000602b804b003a0164000800f2086108c00b8ff30a1e3faa000c06900ae012c006801d0116506c7e59077081a072c0928165013a097c12b8045000100760e580570102012c83b801d001a014c02c806927de55e400780231fe6) (q (ReplayFast.packedGroup 1 0x2c042960f011e01d429d802b1fe6005403591c70bce3c92003c047001e018c002800100d2003401f802d000e002c042805f00f2023c02780750a76) (ReplayFast.packedGroup 0 0x84003804700c60034002800100d2002403280070002163c0014009805a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37495 : (runProg 6 (evenMask 217) (s37495,get4 s37495 0) p37495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h78 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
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
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s37495 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3822,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z5086 u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1963,Z5502,Z1963,Z1963⟩,⟨Z2665,Z6851,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4211 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5206 u86 86) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5684 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z7002,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z401 1),(R Z4379 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1387,(R Z5326 u90 90),Z1387,Z1387⟩,⟨(R u76 Z2278 76),Z5762,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7338,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4624,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1744,(R Z5408 u90 90),Z1744,Z1744⟩,⟨Z2461,Z5834,Z2461,Z2461⟩,⟨Z3564,Z7607,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,(R Z5128 u100 100),Z947,Z947⟩,⟨(R u7 Z1997 7),(R Z5541 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2719,Z6887,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4265 u90 90) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5259 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z5707 u100 100),Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z7092,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4478 u100 100),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1458,(R (R Z5359 u90 90) u100 100),Z1458,Z1458⟩,⟨(R (R Z2344 u110 110) u125 125),Z5779,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3373,Z7436,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4652,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R Z5428 u93 93),Z1790,Z1790⟩,⟨(R u57 Z2509 57),Z5850,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7668,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3927 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z975 28),Z5155,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2042,(R Z5575 u93 93),Z2042,Z2042⟩,⟨Z2825,Z6916,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4290 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,(R Z5278 u86 86),Z1205,Z1205⟩,⟨Z2222,Z5725,Z2222,Z2222⟩,⟨(R u57 Z3031 57),Z7218,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4528,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5376 u90 90),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2417,Z5795,Z2417,Z2417⟩,⟨Z3443,Z7490,Z3443,Z3443⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4688,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1833,Z5467,Z1833,Z1833⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5869,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3691,Z7727,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4168,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1017 u92 92),Z5177,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2078 u100 100),(R Z5665 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2856,Z6947,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z344 7),(R Z4311 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1290 28),(R Z5305 u86 86),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2243,Z5745,Z2243,Z2243⟩,⟨(R u116 Z3105 116),Z7273,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z594 76),Z4584,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1694 65),(R Z5392 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2439,Z5815,Z2439,Z2439⟩,⟨Z3505,Z7545,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z5065 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,Z5484,Z1905,Z1905⟩,⟨(R u116 Z2640 116),Z6798,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3763,Z7800,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z5093,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5507,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u116 Z2697 116),Z6859,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4223 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5215 u86 86),Z1129,Z1129⟩,⟨(R u46 Z2143 46),(R Z5688 u100 100),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7006,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4391 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1391 u92 92),(R (R Z5333 u90 90) u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u76 Z2287 76),Z5766,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3319,Z7347,Z3319,Z3319⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4634,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1757,(R Z5412 u90 90),Z1757,Z1757⟩,⟨(R Z2479 u64 64),Z5838,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3589,Z7614,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,(R Z5134 u100 100),Z954,Z954⟩,⟨(R u71 Z2013 71),(R Z5551 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6892,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4270 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5266 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z5711,Z2202,Z2202⟩,⟨(R u121 Z2957 121),Z7154,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4494 u100 100),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5363 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5783,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,Z7453,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4663,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u100 100),(R Z5446 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2538 121),Z5854,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,Z7681,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4128 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,Z5162,Z982,Z982⟩,⟨Z2049,(R Z5580 u93 93),Z2049,Z2049⟩,⟨Z2831,Z6921,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),(R Z4295 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5285 u86 86),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2228,Z5730,Z2228,Z2228⟩,⟨(R u121 Z3045 121),Z7224,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z545,Z4551,Z545,Z545⟩,⟨(R Z1605 u93 93),(R Z5380 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2426,Z5799,Z2426,Z2426⟩,⟨Z3467,Z7504,Z3467,Z3467⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z4714,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R Z1843 u52 52),Z5471,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2596,Z6755,Z2596,Z2596⟩,⟨Z3716,Z7777,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4174,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5190,Z1044,Z1044⟩,⟨Z2083,(R Z5669 u100 100),Z2083,Z2083⟩,⟨Z2863,Z6962,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z364 71),Z4334,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5313 u90 90) u93 93),Z1341,Z1341⟩,⟨Z2248,Z5749,Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),Z7286,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4592,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1701 65),(R Z5396 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2444,Z5819,Z2444,Z2444⟩,⟨Z3521,Z7561,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R Z5073 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z5488,Z1920,Z1920⟩,⟨(R u116 Z2645 116),Z6809,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3780,Z7816,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z5097,Z935,Z935⟩,⟨(R u7 Z1984 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2705 116),Z6866,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z247,(R Z4239 u86 86),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5228 u86 86) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z5692 u100 100),Z2164,Z2164⟩,⟨Z2914,Z7018,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z431 65),(R Z4407 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1396 28),(R (R Z5338 u90 90) u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u46 Z2304 46),Z5771,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3335,Z7367,Z3335,Z3335⟩⟩,⟨⟨Z705,Z4640,Z705,Z705⟩,⟨(R Z1761 u100 100),(R Z5416 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2498,Z5842,Z2498,Z2498⟩,⟨Z3595,Z7626,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,Z5146,Z966,Z966⟩,⟨(R u71 Z2021 71),(R Z5558 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2758,Z6896,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z318 71),(R Z4275 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5270 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,Z5715,Z2209,Z2209⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7167,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4504 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u32 Z1557 32),(R Z5368 u90 90),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5787,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3413,Z7458,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),Z4668,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z5452 u100 100),Z1819,Z1819⟩,⟨(R u121 Z2547 121),Z5858,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,Z7702,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1000 116),Z5167,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2058,(R Z5653 u100 100),Z2058,Z2058⟩,⟨Z2848,Z6929,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R Z4299 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5292 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2234,Z5734,Z2234,Z2234⟩,⟨(R u121 Z3055 121),Z7258,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4564,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5384 u90 90),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2430,Z5806,Z2430,Z2430⟩,⟨Z3472,Z7514,Z3472,Z3472⟩⟩,⟨⟨Z811,Z4727,Z811,Z811⟩,⟨Z1894,Z5475,Z1894,Z1894⟩,⟨Z2626,Z6760,Z2626,Z2626⟩,⟨Z3722,Z7783,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4182,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5198 u86 86) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2112 121),(R Z5673 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2868,Z6975,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z368 71),Z4358,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1349 28),(R Z5318 u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2256,Z5753,Z2256,Z2256⟩,⟨(R Z3237 u61 61),Z7301,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z625,Z4610,Z625,Z625⟩,⟨Z1712,(R Z5400 u90 90),Z1712,Z1712⟩,⟨Z2450,Z5825,Z2450,Z2450⟩,⟨Z3528,Z7581,Z3528,Z3528⟩⟩,⟨⟨Z877,(R Z5078 u90 90),Z877,Z877⟩,⟨Z1925,Z5492,Z1925,Z1925⟩,⟨(R u116 Z2649 116),Z6815,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3787,Z7826,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R Z5105 u93 93),Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z5534 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6878,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4254 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u7 Z1146 7),(R (R Z5248 u86 86) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u122 122),(R Z5701 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2940 57),Z7028,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4419 u93 93),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5355 u90 90) u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2334,Z5775,Z2334,Z2334⟩,⟨Z3355,Z7392,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),Z4647,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R Z5423 u93 93),Z1773,Z1773⟩,⟨(R (R Z2504 u110 110) u128 128),Z5846,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3617,Z7655,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5151,Z970,Z970⟩,⟨Z2030,(R Z5567 u93 93),Z2030,Z2030⟩,⟨(R (R Z2767 u118 118) u125 125),Z6903,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4282 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R Z5274 u86 86),Z1195,Z1195⟩,⟨Z2214,Z5720,Z2214,Z2214⟩,⟨(R u57 Z3021 57),Z7193,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4511 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1579,(R Z5372 u90 90),Z1579,Z1579⟩,⟨Z2404,Z5791,Z2404,Z2404⟩,⟨Z3425,Z7469,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4675,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z5462,Z1825,Z1825⟩,⟨Z2556,Z5862,Z2556,Z2556⟩,⟨Z3666,Z7713,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z87,Z4162,Z87,Z87⟩,⟨Z1008,Z5173,Z1008,Z1008⟩,⟨Z2071,(R Z5660 u100 100),Z2071,Z2071⟩,⟨Z2852,Z6935,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z340 7),(R Z4306 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5297 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,Z5738,Z2239,Z2239⟩,⟨(R u121 Z3059 121),Z7264,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4574,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1666 1),(R Z5388 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,Z5811,Z2434,Z2434⟩,⟨Z3498,Z7535,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R Z5058 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z5480,Z1899,Z1899⟩,⟨(R Z2634 u52 52),Z6786,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3754,Z7791,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4188,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1077,(R (R Z5202 u86 86) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2121 121),(R Z5680 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2874,Z6985,Z2874,Z2874⟩⟩,⟨⟨Z387,Z4364,Z387,Z387⟩,⟨Z1381,(R Z5322 u90 90),Z1381,Z1381⟩,⟨Z2271,Z5757,Z2271,Z2271⟩,⟨Z3257,Z7334,Z3257,Z3257⟩⟩,⟨⟨(R Z651 u93 93),Z4615,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1727,(R Z5404 u90 90),Z1727,Z1727⟩,⟨Z2454,Z5830,Z2454,Z2454⟩,⟨Z3545,Z7600,Z3545,Z3545⟩⟩,⟨⟨Z887,(R Z5082 u90 90),Z887,Z887⟩,⟨(R u46 Z1942 46),Z5497,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2656,Z6834,Z2656,Z2656⟩,⟨Z3805,Z7837,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u86 86),(R Z5087 u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5503,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u116 Z2693 116),Z6852,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4215 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5207 u86 86) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2131,(R Z5685 u100 100),Z2131,Z2131⟩,⟨Z2888,Z7003,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z405 1),(R Z4383 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1388 u92 92),(R (R (R Z5328 u90 90) u93 93) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2280,Z5763,Z2280,Z2280⟩,⟨(R Z3263 u125 125),Z7339,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4628,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1746,(R Z5409 u90 90),Z1746,Z1746⟩,⟨Z2463,Z5835,Z2463,Z2463⟩,⟨Z3566,Z7609,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R Z5130 u100 100),Z948,Z948⟩,⟨(R u71 Z2007 71),(R Z5542 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2735,Z6888,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4266 u90 90) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R Z5260 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z5708,Z2196,Z2196⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7111,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z4486 u100 100),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1461,(R (R Z5360 u90 90) u100 100),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z5780,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3378,Z7437,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z5429 u93 93),Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z5851,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7669,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z5156,Z976,Z976⟩,⟨Z2044,(R Z5576 u93 93),Z2044,Z2044⟩,⟨Z2826,Z6917,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),(R Z4291 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1215,(R Z5282 u86 86),Z1215,Z1215⟩,⟨Z2223,Z5727,Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z7220,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,Z4530,Z531,Z531⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5377 u90 90),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2420,Z5796,Z2420,Z2420⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z4698,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1836,Z5468,Z1836,Z1836⟩,⟨(R (R Z2585 u54 54) u58 58),Z5871,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,Z7769,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4170,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5181,Z1023,Z1023⟩,⟨(R Z2079 u100 100),(R Z5666 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2859,Z6952,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z361 71),(R Z4315 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1291 28),(R Z5308 u86 86),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2244,Z5746,Z2244,Z2244⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7274,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4586,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1695 65),(R Z5393 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2440,Z5816,Z2440,Z2440⟩,⟨Z3506,Z7547,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),(R Z5066 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z5485,Z1911,Z1911⟩,⟨(R u116 Z2642 116),Z6799,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3775,Z7808,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5094,Z917,Z917⟩,⟨(R (R Z1976 u110 110) u118 118),Z5508,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 Z2699 116),Z6862,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4224 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5220 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z5689 u100 100),Z2151,Z2151⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7008,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u92 92),(R (R Z5334 u90 90) u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2289 u100 100),Z5768,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3322,Z7348,Z3322,Z3322⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4636,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1758,(R Z5413 u90 90),Z1758,Z1758⟩,⟨Z2485,Z5839,Z2485,Z2485⟩,⟨Z3591,Z7615,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5136 u100 100),Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z5552 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6893,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4271 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5267 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z5712,Z2204,Z2204⟩,⟨(R u121 Z2961 121),Z7158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4498 u100 100),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5365 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5784,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3386,Z7454,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z4665,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1815 u100 100),(R Z5448 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2541 121),Z5855,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7697,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z984 28),Z5163,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2052,(R Z5582 u93 93),Z2052,Z2052⟩,⟨Z2834,Z6925,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z332 71),(R Z4296 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1231 u86 86),(R Z5286 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2230,Z5731,Z2230,Z2230⟩,⟨(R u121 Z3046 121),Z7227,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4554,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5381 u90 90),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2427,Z5800,Z2427,Z2427⟩,⟨Z3469,Z7505,Z3469,Z3469⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z4716,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1871,Z5472,Z1871,Z1871⟩,⟨(R u116 Z2602 116),Z6756,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3718,Z7778,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,Z4176,Z141,Z141⟩,⟨Z1046,Z5192,Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R Z5670 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2864,Z6963,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z365 71),Z4342,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1343 28),(R (R Z5315 u90 90) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2250,Z5750,Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),Z7287,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4594,Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z5397 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2446,Z5820,Z2446,Z2446⟩,⟨Z3522,Z7571,Z3522,Z3522⟩⟩,⟨⟨Z859,(R (R Z5074 u90 90) u93 93),Z859,Z859⟩,⟨Z1921,Z5489,Z1921,Z1921⟩,⟨(R u116 Z2646 116),Z6810,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3782,Z7819,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,Z5099,Z938,Z938⟩,⟨(R u7 Z1986 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2707 116),Z6869,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4243 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1141 7),(R (R Z5230 u86 86) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R Z5696 u100 100),Z2177,Z2177⟩,⟨(R u116 Z2923 116),Z7019,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z436,(R Z4411 u93 93),Z436,Z436⟩,⟨(R u28 Z1398 28),(R (R Z5352 u90 90) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3341,Z7379,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),Z4642,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),(R Z5417 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5843,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3596,Z7627,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,Z5148,Z967,Z967⟩,⟨(R u71 Z2022 71),(R Z5562 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2761,Z6897,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),(R Z4276 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,(R Z5271 u86 86),Z1177,Z1177⟩,⟨Z2210,Z5716,Z2210,Z2210⟩,⟨Z3018,Z7179,Z3018,Z3018⟩⟩,⟨⟨(R Z517 u12 12),(R Z4506 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u32 Z1560 32),(R Z5369 u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5788,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3415,Z7460,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),Z4670,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z5453 u100 100),Z1820,Z1820⟩,⟨(R u121 Z2548 121),Z5859,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7704,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4144 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,Z5170,Z1002,Z1002⟩,⟨Z2059,(R Z5655 u100 100),Z2059,Z2059⟩,⟨Z2849,Z6931,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z336 7),(R Z4300 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5293 u86 86),Z1235,Z1235⟩,⟨Z2235,Z5735,Z2235,Z2235⟩,⟨(R u121 Z3056 121),Z7260,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4566,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5385 u90 90),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2431,Z5808,Z2431,Z2431⟩,⟨Z3475,Z7515,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,Z5476,Z1895,Z1895⟩,⟨Z2629,Z6761,Z2629,Z2629⟩,⟨Z3729,Z7784,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z164,Z4184,Z164,Z164⟩,⟨(R Z1072 u86 86),(R (R Z5199 u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2115 121),(R Z5675 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2869,Z6976,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z369 71),Z4359,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R Z5319 u90 90),Z1358,Z1358⟩,⟨Z2259,Z5754,Z2259,Z2259⟩,⟨Z3254,Z7302,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z626 78),Z4611,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1723,(R Z5401 u90 90),Z1723,Z1723⟩,⟨Z2451,Z5826,Z2451,Z2451⟩,⟨Z3530,Z7585,Z3530,Z3530⟩⟩,⟨⟨Z879,(R Z5079 u90 90),Z879,Z879⟩,⟨Z1928,Z5493,Z1928,Z1928⟩,⟨Z2651,Z6824,Z2651,Z2651⟩,⟨Z3789,Z7827,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5108 u93 93),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5537 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6884,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4255 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R (R Z5251 u86 86) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5703 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2941 57),Z7031,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4470 u100 100),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5356 u90 90) u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2336,Z5776,Z2336,Z2336⟩,⟨Z3357,Z7396,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),Z4648,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R Z5424 u93 93),Z1787,Z1787⟩,⟨(R Z2505 u128 128),Z5847,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3619,Z7656,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5152,Z971,Z971⟩,⟨Z2035,(R Z5569 u93 93),Z2035,Z2035⟩,⟨(R (R Z2769 u118 118) u125 125),Z6905,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4283 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u32 Z1197 32),(R Z5275 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2217,Z5722,Z2217,Z2217⟩,⟨(R u57 Z3022 57),Z7199,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4514,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1597,(R Z5373 u90 90),Z1597,Z1597⟩,⟨Z2407,Z5792,Z2407,Z2407⟩,⟨Z3427,Z7470,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z4682,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z5464,Z1827,Z1827⟩,⟨Z2560,Z5864,Z2560,Z2560⟩,⟨Z3670,Z7714,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4164,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z1009 116),Z5174,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2072,(R Z5661 u100 100),Z2072,Z2072⟩,⟨Z2853,Z6938,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z341 7),(R Z4307 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5298 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z5741,Z2240,Z2240⟩,⟨(R u121 Z3060 121),Z7265,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4578,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1672 1),(R Z5389 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,Z5812,Z2435,Z2435⟩,⟨Z3500,Z7539,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5061 u86 86) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1900,Z5481,Z1900,Z1900⟩,⟨(R Z2635 u52 52),Z6788,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,Z7795,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4191 u86 86) u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1079,(R (R Z5203 u86 86) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z5681 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2875,Z6987,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z389 1),Z4366,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5323 u90 90),Z1384,Z1384⟩,⟨(R u76 Z2272 76),Z5758,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7335,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4616,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1729,(R Z5405 u90 90),Z1729,Z1729⟩,⟨(R u46 Z2456 46),Z5831,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3546,Z7601,Z3546,Z3546⟩⟩,⟨⟨Z894,(R Z5083 u90 90),Z894,Z894⟩,⟨Z1951,Z5498,Z1951,Z1951⟩,⟨Z2657,Z6838,Z2657,Z2657⟩,⟨Z3806,Z7843,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u90 90),(R Z5090 u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1973 u118 118),Z5504,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 Z2694 116),Z6856,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4219 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5210 u86 86) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,(R Z5686 u100 100),Z2136,Z2136⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7004,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4387 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1389 u92 92),(R (R Z5330 u90 90) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2281 76),Z5764,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3317,Z7340,Z3317,Z3317⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4630,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1755,(R Z5410 u90 90),Z1755,Z1755⟩,⟨(R u46 Z2469 46),Z5836,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3568,Z7611,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R Z5131 u100 100),Z950,Z950⟩,⟨(R u71 Z2010 71),(R Z5548 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2738,Z6889,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4267 u90 90) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R Z5261 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z5709,Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z7113,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z4487 u100 100),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5361 u90 90) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5781,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,Z7440,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z4659,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1805,(R Z5444 u100 100),Z1805,Z1805⟩,⟨(R u57 Z2518 57),Z5852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z7678,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4126 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z978 28),Z5158,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2047,(R Z5578 u93 93),Z2047,Z2047⟩,⟨Z2827,Z6919,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z329 71),(R Z4292 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1227,(R Z5283 u86 86),Z1227,Z1227⟩,⟨Z2224,Z5728,Z2224,Z2224⟩,⟨(R u57 Z3033 57),Z7222,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,Z4546,Z535,Z535⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5378 u90 90),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2423,Z5797,Z2423,Z2423⟩,⟨Z3446,Z7496,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z788 78),Z4699,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1839 u52 52),Z5469,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5872,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3708,Z7771,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4171,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5185,Z1025,Z1025⟩,⟨(R Z2081 u100 100),(R Z5667 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2860,Z6959,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z362 71),(R Z4322 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1302 28),(R Z5310 u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,Z5747,Z2245,Z2245⟩,⟨Z3211,Z7275,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4590,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1698 65),(R Z5394 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,Z5817,Z2441,Z2441⟩,⟨Z3517,Z7548,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R Z5069 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z5486,Z1914,Z1914⟩,⟨(R u116 Z2643 116),Z6801,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3776,Z7809,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,Z5095,Z924,Z924⟩,⟨Z1977,(R (R Z5522 u93 93) u100 100),Z1977,Z1977⟩,⟨(R u116 Z2701 116),Z6864,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4227 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5224 u86 86) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2154 46),(R Z5690 u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u116 Z2910 116),Z7009,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4399 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R (R Z5335 u90 90) u93 93),Z1393,Z1393⟩,⟨Z2295,Z5769,Z2295,Z2295⟩,⟨Z3326,Z7350,Z3326,Z3326⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4638,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1759 u100 100),(R Z5414 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2487,Z5840,Z2487,Z2487⟩,⟨Z3593,Z7618,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z5138,Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z5556 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6894,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4272 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5268 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2206,Z5713,Z2206,Z2206⟩,⟨(R u121 Z2962 121),Z7160,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z506,(R Z4500 u100 100),Z506,Z506⟩,⟨Z1553,(R Z5366 u90 90),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5785,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3388,Z7456,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z4666,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1816 u100 100),(R Z5449 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2542 121),Z5856,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3654,Z7698,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z987 28),Z5164,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2053,(R Z5584 u93 93),Z2053,Z2053⟩,⟨Z2836,Z6926,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R Z4297 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5290 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2232,Z5732,Z2232,Z2232⟩,⟨(R u121 Z3047 121),Z7233,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4558,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5382 u90 90),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2428,Z5801,Z2428,Z2428⟩,⟨Z3470,Z7507,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z799 78),Z4722,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1879,Z5473,Z1879,Z1879⟩,⟨(R (R Z2611 u118 118) u122 122),Z6757,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3719,Z7779,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z160,Z4178,Z160,Z160⟩,⟨Z1049,(R (R (R Z5196 u86 86) u90 90) u100 100),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z5671 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2865,Z6968,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z366 71),Z4346,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1346 28),(R Z5316 u90 90),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2253,Z5751,Z2253,Z2253⟩,⟨(R (R Z3234 u61 61) u64 64),Z7291,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z615,Z4595,Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5398 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2448,Z5821,Z2448,Z2448⟩,⟨Z3524,Z7573,Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z5076 u90 90) u100 100),Z864,Z864⟩,⟨Z1923,Z5490,Z1923,Z1923⟩,⟨(R u116 Z2647 116),Z6811,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3783,Z7823,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z5100,Z940,Z940⟩,⟨(R u7 Z1987 7),(R Z5532 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2710 116),Z6874,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4246 u86 86),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1143 7),(R (R Z5231 u86 86) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5698 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7021,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z440,(R Z4414 u93 93),Z440,Z440⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5353 u90 90) u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2321 u61 61),Z5773,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u100 100),(R Z5421 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2502 u110 110),Z5844,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3610,Z7636,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z968,Z5149,Z968,Z968⟩,⟨(R u71 Z2023 71),(R Z5564 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2764,Z6898,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),(R Z4278 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5272 u86 86),Z1182,Z1182⟩,⟨Z2212,Z5717,Z2212,Z2212⟩,⟨(R u57 Z3019 57),Z7185,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4508 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u32 Z1563 32),(R Z5370 u90 90),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2401,Z5789,Z2401,Z2401⟩,⟨Z3422,Z7461,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4671,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨(R u121 Z2550 121),Z5860,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,Z7705,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1003 116),Z5171,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2064,(R Z5656 u100 100),Z2064,Z2064⟩,⟨Z2850,Z6933,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z337 7),(R Z4302 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5295 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z5736,Z2237,Z2237⟩,⟨(R u121 Z3057 121),Z7261,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4568,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,(R Z5386 u90 90),Z1659,Z1659⟩,⟨Z2432,Z5809,Z2432,Z2432⟩,⟨Z3488,Z7517,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),Z4732,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5478,Z1897,Z1897⟩,⟨Z2632,Z6782,Z2632,Z2632⟩,⟨Z3739,Z7787,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4186,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5200 u86 86) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),(R Z5676 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2872,Z6979,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z370 71),Z4362,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,(R Z5320 u90 90),Z1378,Z1378⟩,⟨(R Z2267 u12 12),Z5755,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3255,Z7320,Z3255,Z3255⟩⟩,⟨⟨(R u78 Z629 78),Z4612,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1724,(R Z5402 u90 90),Z1724,Z1724⟩,⟨Z2452,Z5827,Z2452,Z2452⟩,⟨Z3531,Z7587,Z3531,Z3531⟩⟩,⟨⟨Z882,(R Z5080 u90 90),Z882,Z882⟩,⟨Z1931,Z5494,Z1931,Z1931⟩,⟨Z2652,Z6831,Z2652,Z2652⟩,⟨Z3801,Z7831,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,(R Z5113 u93 93),Z944,Z944⟩,⟨(R u7 Z1995 7),(R Z5538 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6885,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4258 u90 90) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R Z5256 u86 86) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5704 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2945 57),Z7035,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4471 u100 100),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u28 Z1409 28),(R (R Z5357 u90 90) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2339,Z5777,Z2339,Z2339⟩,⟨Z3359,Z7425,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4650,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R Z5426 u93 93),Z1788,Z1788⟩,⟨(R (R Z2506 u110 110) u128 128),Z5848,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3620,Z7657,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z972 28),Z5153,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2036,(R Z5570 u93 93),Z2036,Z2036⟩,⟨(R (R Z2770 u118 118) u125 125),Z6906,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4286 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u32 Z1200 32),(R Z5276 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2219,Z5723,Z2219,Z2219⟩,⟨(R u57 Z3029 57),Z7203,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4516,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1598,(R Z5374 u90 90),Z1598,Z1598⟩,⟨Z2408,Z5793,Z2408,Z2408⟩,⟨Z3428,Z7473,Z3428,Z3428⟩⟩,⟨⟨Z754,Z4683,Z754,Z754⟩,⟨Z1829,Z5465,Z1829,Z1829⟩,⟨Z2570,Z5866,Z2570,Z2570⟩,⟨Z3689,Z7717,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4166,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1012 116),Z5175,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2076,(R Z5663 u100 100),Z2076,Z2076⟩,⟨Z2854,Z6939,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z342 7),(R Z4308 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5301 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z5743,Z2241,Z2241⟩,⟨Z3071,Z7267,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z590 76),Z4580,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1689 65),(R Z5390 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2437,Z5813,Z2437,Z2437⟩,⟨Z3501,Z7541,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z5063 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z5482,Z1902,Z1902⟩,⟨(R Z2637 u52 52),Z6793,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3757,Z7798,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4195 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1082,(R (R Z5204 u86 86) u90 90),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R Z5682 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2876,Z6988,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z392 1),Z4367,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R Z5324 u90 90),Z1385,Z1385⟩,⟨Z2274,Z5759,Z2274,Z2274⟩,⟨(R (R Z3259 u125 125) u128 128),Z7336,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4618,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1735,(R Z5406 u90 90),Z1735,Z1735⟩,⟨(R u46 Z2458 46),Z5832,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3550,Z7604,Z3550,Z3550⟩⟩,⟨⟨Z906,(R Z5084 u90 90),Z906,Z906⟩,⟨Z1954,Z5500,Z1954,Z1954⟩,⟨Z2658,Z6848,Z2658,Z2658⟩,⟨Z3818,Z7847,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5092,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5506,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u116 Z2696 116),Z6858,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4220 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5212 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2141 46),(R Z5687 u100 100),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7005,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4390 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1390 u92 92),(R (R Z5332 u90 90) u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2284 76),Z5765,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3318,Z7342,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z689 78),Z4632,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1756,(R Z5411 u90 90),Z1756,Z1756⟩,⟨Z2472,Z5837,Z2472,Z2472⟩,⟨Z3570,Z7613,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R Z5132 u100 100),Z952,Z952⟩,⟨(R u71 Z2012 71),(R Z5549 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6890,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4268 u90 90) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R Z5262 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z5710,Z2200,Z2200⟩,⟨(R u121 Z2956 121),Z7115,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4490 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5362 u90 90) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z5782,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7441,Z3384,Z3384⟩⟩,⟨⟨Z728,Z4662,Z728,Z728⟩,⟨(R Z1813 u100 100),(R Z5445 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2535 121),Z5853,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7679,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4127 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z981 28),Z5160,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2048,(R Z5579 u93 93),Z2048,Z2048⟩,⟨Z2830,Z6920,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z330 71),(R Z4294 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5284 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2226,Z5729,Z2226,Z2226⟩,⟨(R u57 Z3034 57),Z7223,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z538,Z4548,Z538,Z538⟩,⟨(R Z1604 u96 96),(R Z5379 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2425,Z5798,Z2425,Z2425⟩,⟨Z3447,Z7498,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z791 76),Z4704,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1842 u52 52),Z5470,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2589 116),Z6713,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3713,Z7772,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4172,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z5188,Z1032,Z1032⟩,⟨(R Z2082 u100 100),(R Z5668 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2862,Z6960,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z363 71),Z4330,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5312 u86 86),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2247,Z5748,Z2247,Z2247⟩,⟨Z3231,Z7284,Z3231,Z3231⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4591,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u65 Z1700 65),(R Z5395 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,Z5818,Z2443,Z2443⟩,⟨Z3519,Z7552,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R Z5071 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z5487,Z1919,Z1919⟩,⟨(R u116 Z2644 116),Z6807,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3778,Z7811,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z5096,Z926,Z926⟩,⟨(R u7 Z1981 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2703 116),Z6865,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4235 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5225 u86 86) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u58 58),(R Z5691 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u116 Z2911 116),Z7015,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4403 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5336 u90 90) u93 93),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u46 Z2297 46),Z5770,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4639,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1760 u100 100),(R Z5415 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2489,Z5841,Z2489,Z2489⟩,⟨Z3594,Z7624,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z5141,Z964,Z964⟩,⟨(R u71 Z2019 71),(R Z5557 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2757,Z6895,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z317 7),(R Z4274 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5269 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z5714,Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z7164,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4502 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u32 Z1554 32),(R Z5367 u90 90),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5786,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3390,Z7457,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),Z4667,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1817,(R Z5451 u100 100),Z1817,Z1817⟩,⟨(R u121 Z2544 121),Z5857,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,Z7701,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4136 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,Z5165,Z997,Z997⟩,⟨Z2055,(R Z5586 u93 93),Z2055,Z2055⟩,⟨Z2839,Z6927,Z2839,Z2839⟩⟩,⟨⟨Z334,(R Z4298 u90 90),Z334,Z334⟩,⟨(R Z1233 u96 96),(R Z5291 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2233,Z5733,Z2233,Z2233⟩,⟨(R u121 Z3048 121),Z7239,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4562,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u32 Z1614 32),(R Z5383 u90 90),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2429,Z5805,Z2429,Z2429⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z802 76),Z4724,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1893,Z5474,Z1893,Z1893⟩,⟨Z2613,Z6759,Z2613,Z2613⟩,⟨Z3721,Z7781,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4180,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1062,(R (R Z5197 u86 86) u90 90),Z1062,Z1062⟩,⟨(R u57 Z2095 57),(R Z5672 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2866,Z6973,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z367 71),Z4350,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1347 28),(R Z5317 u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2254,Z5752,Z2254,Z2254⟩,⟨(R (R Z3235 u61 61) u64 64),Z7295,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4602,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1706,(R Z5399 u90 90),Z1706,Z1706⟩,⟨Z2449,Z5822,Z2449,Z2449⟩,⟨Z3527,Z7580,Z3527,Z3527⟩⟩,⟨⟨Z875,(R Z5077 u90 90),Z875,Z875⟩,⟨Z1924,Z5491,Z1924,Z1924⟩,⟨(R u116 Z2648 116),Z6813,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3784,Z7824,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z5101,Z941,Z941⟩,⟨(R u7 Z1990 7),(R Z5533 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6875,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4251 u86 86),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1145 7),(R (R Z5233 u86 86) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5700 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2939 57),Z7024,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z460,(R Z4416 u93 93),Z460,Z460⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5354 u90 90) u100 100),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2332,Z5774,Z2332,Z2332⟩,⟨Z3353,Z7389,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),Z4646,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z5422 u93 93),Z1765,Z1765⟩,⟨(R (R Z2503 u110 110) u128 128),Z5845,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3613,Z7640,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5150,Z969,Z969⟩,⟨Z2024,(R Z5566 u93 93),Z2024,Z2024⟩,⟨(R (R Z2766 u118 118) u125 125),Z6900,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4280 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1193 32),(R Z5273 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2213,Z5718,Z2213,Z2213⟩,⟨(R u57 Z3020 57),Z7191,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,(R Z4510 u100 100),Z519,Z519⟩,⟨Z1566,(R Z5371 u90 90),Z1566,Z1566⟩,⟨Z2402,Z5790,Z2402,Z2402⟩,⟨Z3424,Z7463,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),Z4674,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z5457,Z1823,Z1823⟩,⟨(R u121 Z2551 121),Z5861,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,Z7707,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4154,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1006 116),Z5172,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2070,(R Z5658 u100 100),Z2070,Z2070⟩,⟨Z2851,Z6934,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z339 7),(R Z4303 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5296 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z5737,Z2238,Z2238⟩,⟨(R u121 Z3058 121),Z7262,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4570,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1663 1),(R Z5387 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,Z5810,Z2433,Z2433⟩,⟨Z3489,Z7519,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5057 u86 86) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z5479,Z1898,Z1898⟩,⟨Z2633,Z6785,Z2633,Z2633⟩,⟨Z3750,Z7788,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4187,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5201 u86 86) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),(R Z5678 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2873,Z6981,Z2873,Z2873⟩⟩,⟨⟨Z386,Z4363,Z386,Z386⟩,⟨Z1379,(R Z5321 u90 90),Z1379,Z1379⟩,⟨Z2269,Z5756,Z2269,Z2269⟩,⟨Z3256,Z7332,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z632 78),Z4614,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1726,(R Z5403 u90 90),Z1726,Z1726⟩,⟨Z2453,Z5829,Z2453,Z2453⟩,⟨Z3534,Z7598,Z3534,Z3534⟩⟩,⟨⟨Z885,(R Z5081 u90 90),Z885,Z885⟩,⟨Z1937,Z5496,Z1937,Z1937⟩,⟨Z2655,Z6832,Z2655,Z2655⟩,⟨Z3803,Z7834,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,(R Z5127 u100 100),Z945,Z945⟩,⟨(R u7 Z1996 7),(R Z5540 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6886,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4259 u90 90) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5258 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z5705 u100 100),Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z7056,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4474 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5358 u90 90) u100 100),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5778,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3372,Z7429,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z4651,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,(R Z5427 u93 93),Z1789,Z1789⟩,⟨Z2507,Z5849,Z2507,Z2507⟩,⟨Z3635,Z7662,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z5154,Z973,Z973⟩,⟨Z2041,(R Z5571 u93 93),Z2041,Z2041⟩,⟨(R Z2771 u125 125),Z6908,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4288 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u32 Z1202 32),(R Z5277 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2220,Z5724,Z2220,Z2220⟩,⟨(R u57 Z3030 57),Z7204,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4524,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5375 u90 90),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2413,Z5794,Z2413,Z2413⟩,⟨Z3430,Z7483,Z3430,Z3430⟩⟩,⟨⟨Z758,Z4686,Z758,Z758⟩,⟨Z1831,Z5466,Z1831,Z1831⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5868,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3690,Z7723,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4167,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1015 116),Z5176,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z2077 u100 100),(R Z5664 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2855,Z6945,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z343 7),(R Z4310 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5302 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2242,Z5744,Z2242,Z2242⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7269,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4582,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1692 65),(R Z5391 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z5814,Z2438,Z2438⟩,⟨Z3503,Z7543,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),(R Z5064 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z5483,Z1903,Z1903⟩,⟨(R Z2638 u52 52),Z6795,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3762,Z7799,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4199 u86 86) u93 93),Z194,Z194⟩,⟨Z1088,(R (R Z5205 u86 86) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5683 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2877,Z6989,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4375 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z5325 u90 90),Z1386,Z1386⟩,⟨(R u76 Z2275 76),Z5761,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7337,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4619,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1743,(R Z5407 u90 90),Z1743,Z1743⟩,⟨Z2459,Z5833,Z2459,Z2459⟩,⟨Z3563,Z7605,Z3563,Z3563⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5085 u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1957,Z5501,Z1957,Z1957⟩,⟨Z2659,Z6849,Z2659,Z2659⟩,⟨Z3821,Z7850,Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37495 ok37495)
