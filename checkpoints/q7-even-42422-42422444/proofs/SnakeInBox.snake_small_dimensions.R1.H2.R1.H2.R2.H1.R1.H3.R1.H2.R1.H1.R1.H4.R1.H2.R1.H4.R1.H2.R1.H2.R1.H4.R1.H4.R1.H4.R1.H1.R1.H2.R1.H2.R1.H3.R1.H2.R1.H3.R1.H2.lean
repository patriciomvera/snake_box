import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s29240 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123157382692875) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1053944579466543162) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 5903624711100845686792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15503777959) (lf 7231979457584931782704) (lf 15503777959) (lf 15503777959))) (node (node (lf 614411) (lf 774704902646890524) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1144042960293183594) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298454544) (lf 7010429357724455305228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 9372026984762366017742)) (node (node (lf 1812127763) (lf 8855401011470265925660) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 1035951066443415624) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106603593) (lf 7969714097152671875092) (lf 48934106603593) (lf 48934106603593)) (lf 3195163)) (node (node (lf 120407194820755) (lf 1026937274548125780) (lf 120407194820755) (lf 120407194820755)) (node (lf 1597507) (lf 8412697199984778100822) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 7969849208440028119066) (lf 140202699612375) (lf 140202699612375)) (lf 3457381))) (node (node (node (lf 1204363) (lf 16644489351) (lf 1204363) (lf 1204363)) (node (lf 99517145063587) (lf 1008918478797406284) (lf 99517145063587) (lf 99517145063587)) (node (lf 8634058123378647646346) (lf 7969687068957837836296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355549855972) (lf 7969885257028256448574) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7527046286980976582794) (lf 1053941279321047068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1026932877441138764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 6051225687487578062860) (lf 14430150867) (lf 14430150867)) (lf 132507124760752)) (node (node (lf 117108525670533) (lf 9371972895929856196636) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517749035156) (lf 7896161338824648720460) (lf 99517749035156) (lf 99517749035156)) (node (lf 136354006221012) (lf 8781505944386189901844) (lf 136354006221012) (lf 136354006221012)) (lf 3326251)) (node (node (lf 10805813403) (lf 100067639132204) (lf 10805813403) (lf 10805813403)) (node (lf 55530505183301) (lf 8486511200076538052698) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 8781415878990712094752) (lf 53332689952801) (lf 53332689952801)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 136353133191244) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 981902378591273046) (lf 1368103) (lf 1368103)) (node (lf 114362968211596) (lf 7674593206973476683784) (lf 114362968211596) (lf 114362968211596)) (node (lf 130857656139946) (lf 8191291226307494019142) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433739) (lf 7527109337371195686940) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 139654621216894) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708356) (lf 7010528436916257636364) (lf 118761551708356) (lf 118761551708356)) (lf 1720444884563640382)) (node (node (lf 819742003734659206) (lf 12080971848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325083) (lf 1117015866581188684) (lf 12819325083) (lf 12819325083)) (node (lf 794715) (lf 7969714098252183502870) (lf 794715) (lf 794715)) (lf 3293511)) (node (node (lf 6375596059) (lf 8043699245025388494892) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1117019166458298464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 7969876233336327274528) (lf 15504023779) (lf 15504023779)) (lf 3219847))) (node (node (node (lf 1237127) (lf 774711505353801756) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 1035951071677956192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198023) (lf 7969876220142187741192) (lf 13893198023) (lf 13893198023)) (lf 110621361574202983892762670)) (node (node (lf 3288604689) (lf 8265060165114212745244) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 136353132675144) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 5903633724897170210836) (lf 119311441748167) (lf 119311441748167)) (lf 3482023)) (node (node (lf 172041) (lf 16644489384) (lf 172041) (lf 172041)) (node (lf 105015911309471) (lf 8486511196778003169364) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451415) (lf 7969885235038023893014) (lf 69825364451415) (lf 69825364451415)) (lf 3359063)) (node (node (lf 270365) (lf 112162401321036) (lf 270365) (lf 270365)) (node (lf 8486466157489704943750) (lf 1144050660230021222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789637) (lf 7674638258362913259556) (lf 15369789637) (lf 15369789637)) (lf 12215189639)))) (node (node (node (node (lf 286731) (lf 128654941151338) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 117659824472136) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 7674512142180183867400) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143297191) (lf 8781505959779352690736) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 8264916049926136627228) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 102266795786298) (lf 102816082649251) (lf 102816082649251)) (node (lf 123709085556881) (lf 7674512144379207122956) (lf 123709085556881) (lf 123709085556881)) (lf 9372026984762097385646)) (node (node (lf 14161191059) (lf 8855419025868775440412) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 1144037459110920264) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 7969741118750436147220) (lf 5973401673) (lf 5973401673)) (lf 3195173)) (node (node (lf 8043492070650799079562) (lf 1144030864859971668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 9371927891819419615318) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 8781623041275036631066) (lf 140202699579599) (lf 140202699579599)) (lf 3408231))) (node (node (node (lf 1597587) (lf 981886982677020730) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 1080976072835465292) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921869) (lf 7305631303900850290696) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355549855912) (lf 8781587032269226901566) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 385035) (lf 837769596718497820) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 136353670414420) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 7231817308207136849932) (lf 14698602707) (lf 14698602707)) (lf 1666396739890462770)) (node (node (lf 954848892909928580) (lf 9371981903129110954012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104465887019174) (lf 8486457149184428113996) (lf 104465887019174) (lf 104465887019174)) (node (lf 6376087627) (lf 7674737328758622568468) (lf 6376087627) (lf 6376087627)) (lf 3211569)) (node (node (lf 88521223348365) (lf 1008905284121002028) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 8855464095949909688410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 7453277327278972731424) (lf 123710025179297) (lf 123710025179297)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 136354072715354) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368627269638) (lf 1053959972629332054) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6376005711) (lf 7674611221371986198536) (lf 6376005711) (lf 6376005711)) (lf 1957999)) (node (node (lf 1695879) (lf 1116994972638724124) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8265123232001670463546) (lf 7449468971) (lf 7449468971)) (node (lf 118761551593620) (lf 7674611223571009454092) (lf 118761551593620) (lf 118761551593620)) (lf 17114710238)) (node (node (lf 7896026205551422750854) (lf 119858848399450) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911276699) (lf 1117019165116121164) (lf 105015911276699) (lf 105015911276699)) (node (lf 794709) (lf 6494019608349008805910) (lf 794709) (lf 794709)) (lf 3490121)) (node (node (lf 10805829787) (lf 8265123224305089069100) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 9371999954911015813216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 8191246169420499304480) (lf 15772475619) (lf 15772475619)) (lf 3408255))) (node (node (node (lf 4899020805) (lf 92369446305820) (lf 4899020805) (lf 4899020805)) (node (lf 11342766245) (lf 1144037462735044704) (lf 11342766245) (lf 11342766245)) (node (lf 16040714439) (lf 8191246156226359771144) (lf 16040714439) (lf 16040714439)) (lf 132507192090799)) (node (node (lf 10805715085) (lf 1117004868243521564) (lf 10805715085) (lf 10805715085)) (node (lf 7583703087) (lf 1080980466318344264) (lf 7583703087) (lf 7583703087)) (node (lf 119311441649815) (lf 7674521155976508391444) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 729121) (lf 112161460944968) (lf 729121) (lf 729121)) (node (lf 140200551833775) (lf 1117018066141347924) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424395685918) (lf 6493974574551758274586) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490135)) (node (node (lf 794657) (lf 123157517598816) (lf 794657) (lf 794657)) (node (lf 48933703852103) (lf 5460866824533992112136) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909249589412) (lf 7231979452087373643814) (lf 125909249589412) (lf 125909249589412)) (lf 126455112622182)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644472971) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 126455917625416) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 7010438362724686807048) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504023721) (lf 7674737344151785357360) (lf 15504023721) (lf 15504023721))) (node (node (lf 112709673787525) (lf 98966516072476) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 1026922981836488762) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322190992) (lf 5903633720499123699724) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 202317723713616)) (node (node (lf 12013756563) (lf 8486511165991677591580) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 1080990361923141704) (lf 12550856883) (lf 12550856883)) (node (lf 6510288969) (lf 7674611227969055965204) (lf 6510288969) (lf 6510288969)) (lf 3227943)) (node (node (lf 1286173) (lf 136354072952922) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1117015867252277334) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194654) (lf 7969732118148251156512) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3359083))) (node (node (node (lf 872488965) (lf 1144016569262653498) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 981901279079645268) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912724082885) (lf 8781370829800298774536) (lf 114912724082885) (lf 114912724082885)) (node (lf 58830516477995) (lf 7969885260326791331908) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647215) (lf 963870386285101084) (lf 647215) (lf 647215)) (node (lf 11611234445) (lf 136354073067610) (lf 11611234445) (lf 11611234445)) (node (lf 14698569875) (lf 6272613637970259607564) (lf 14698569875) (lf 14698569875)) (lf 15168323762)) (node (node (lf 954862087519248516) (lf 1144050655263965212) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 855784546461073558) (lf 8043744298613848326220) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066907) (lf 7969930269934786052116) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 720662262378037388) (lf 136351522848812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 1117021365078933594) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958062240) (lf 7231979448788838760480) (lf 123709958062240) (lf 123709958062240)) (lf 3539313))) (node (node (node (lf 13221666949) (lf 136354475335776) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774371) (lf 1008926175378800730) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449731147) (lf 7231979435594699227144) (lf 7449731147) (lf 7449731147)) (lf 69826572574823)) (node (node (lf 7600842271574581133446) (lf 1008892084880998428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1117021362931449914) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470487) (lf 7231979437793722482700) (lf 52232641470487) (lf 52232641470487)) (lf 140203706269886)) (node (node (lf 2214780937) (lf 128654941421674) (lf 2214780937) (lf 2214780937)) (node (lf 1532077) (lf 8265105231896812109908) (lf 1532077) (lf 1532077)) (node (lf 696349) (lf 7674701301061115166742) (lf 696349) (lf 696349)) (lf 3260747)) (node (node (lf 10671579287) (lf 1117015864433705004) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 8855473108646722584676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 8191291205416773091360) (lf 15772442787) (lf 15772442787)) (lf 9060286475))) (node (node (node (lf 756683911430455428) (lf 981877088213221404) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121808009) (lf 136354744139876) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750395977) (lf 8781623031379431981064) (lf 53331750395977) (lf 53331750395977)) (lf 140203907735727)) (node (node (lf 11879456905) (lf 8265096193911231774748) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 136353803845704) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 7231817312605183361044) (lf 122609976533143) (lf 122609976533143)) (lf 3211535)) (node (node (lf 32437539397651) (lf 125355600674888) (lf 32437539397651) (lf 32437539397651)) (node (lf 1144019321196298398) (lf 9371981933915436531796) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202833862875) (lf 7969714100451206758426) (lf 140202833862875) (lf 140202833862875)) (lf 3318163)) (node (node (lf 1008894837821505680) (lf 131953610621040) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 6272523563778688778248) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 7010555475006696325162) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 12215287947)))) (node (node (node (node (lf 1335429) (lf 123157517230176) (lf 1335429) (lf 1335429)) (node (lf 1315075282931302404) (lf 139650057355336) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129207314768067) (lf 7969669054559328321544) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712081637) (lf 7674728344649111994430) (lf 16712081637) (lf 16712081637))) (node (node (lf 112711552835717) (lf 981883685282988060) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 16644489288) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7231799293808627335180) (lf 1728595) (lf 1728595)) (lf 16175194321)) (node (node (lf 1946329107) (lf 9371954881531346681884) (lf 1946329107) (lf 1946329107)) (node (lf 6863008549520194945170) (lf 1144042956669141064) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930389) (lf 7231979442191768993812) (lf 136904298930389) (lf 136904298930389)) (lf 3162411)) (node (node (lf 18143888187405) (lf 136354878259302) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 1117024663345430614) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 7969741125347505913888) (lf 1843297) (lf 1843297)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 123154631229512) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1053958873117704276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114362968260804) (lf 7305649318299359805448) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411962059) (lf 8191327254005001420868) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 1035927980323160092) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 1144039661892517988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 7305631306099873546252) (lf 119311307530437) (lf 119311307530437)) (lf 2040024)) (node (node (lf 10256777031044682629126) (lf 1008900885806055468) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 8412697194487219961932) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244826) (lf 6493974572352735019030) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 4228128799) (lf 1008900880974020652) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839618) (lf 1117018066946654304) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859683) (lf 8191210140623480274976) (lf 1859683) (lf 1859683)) (lf 3506547))) (node (node (node (lf 188423) (lf 136354878021734) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1080983769416859738) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 8781505937789120135176) (lf 14027448523) (lf 14027448523)) (lf 69826438324303)) (node (node (lf 5435957261) (lf 136349911416860) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 981896874993221704) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 8781532961585907662860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3252619)) (node (node (lf 5972877321) (lf 102266796572730) (lf 5972877321) (lf 5972877321)) (node (lf 1417373) (lf 8855419056655101018196) (lf 1417373) (lf 1417373)) (node (lf 69825498701915) (lf 7305793441184017317910) (lf 69825498701915) (lf 69825498701915)) (lf 3244369)) (node (node (lf 14966579351) (lf 1117024660526858284) (lf 14966579351) (lf 14966579351)) (node (lf 963883583311200390) (lf 1144050660095803492) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 195719848542244) (lf 8781650066171335786528) (lf 195719848542244) (lf 195719848542244)) (lf 85771235688476))) (node (node (node (lf 92368641532038) (lf 1080956280015552540) (lf 92368641532038) (lf 92368641532038)) (node (lf 792726454291169416) (lf 136354878357606) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62127843385361) (lf 6051198665889813790732) (lf 62127843385361) (lf 62127843385361)) (lf 140203773485263)) (node (node (lf 14027202705) (lf 8855392004271011168284) (lf 14027202705) (lf 14027202705)) (node (lf 132503030800529) (lf 1053962166686400584) (lf 132503030800529) (lf 132503030800529)) (node (lf 999917878962077846) (lf 6493974571253223391252) (lf 999917878962077846) (lf 999917878962077846)) (lf 3326223)) (node (node (lf 85232590957989897410068490) (lf 1026932876501614668) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516129) (lf 1117024663211212884) (lf 516129) (lf 516129)) (node (lf 123710025162911) (lf 7305676349792728727578) (lf 123710025162911) (lf 123710025162911)) (lf 3514795)) (node (node (lf 123156108116112) (lf 954865387664212026) (lf 123156108116112) (lf 123156108116112)) (node (lf 12101460469257547055112) (lf 7674476113383164837896) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15504007367) (lf 7674728333653995716650) (lf 15504007367) (lf 15504007367)) (lf 116560313278548))))) (node (node (node (node (node (lf 286725) (lf 125356406268004) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 136351925567546) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 7010429355525432049672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 7305766433879904206896) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 7527046286976412385308) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 136355549446256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573325) (lf 7231790286609372577804) (lf 123709085573325) (lf 123709085573325)) (lf 9372026984762366017710)) (node (node (lf 10134659219) (lf 1117010365801742364) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 1053965465221333064) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973401685) (lf 8191075026037589147668) (lf 5973401685) (lf 5973401685)) (lf 3244315)) (node (node (lf 120409073901723) (lf 1053958872312397908) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 8486484176279750525014) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 7969885237237047148570) (lf 122610245099679) (lf 122610245099679)) (lf 3506533))) (node (node (node (lf 1335435) (lf 16644489355) (lf 1335435) (lf 1335435)) (node (lf 125905424130211) (lf 1026932877306921036) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634058124478159274122) (lf 6493974564656153624584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664420122792) (lf 8781541996272953114686) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 7527046286980775231620) (lf 1080962877085319196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 136353133543500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698586323) (lf 6272586616372495335436) (lf 14698586323) (lf 14698586323)) (lf 974947)) (node (node (lf 117110136348821) (lf 8634112140179386712092) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 8043735291414593568844) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007638) (lf 7305793440084505690132) (lf 136354476007638) (lf 136354476007638)) (lf 3391789)) (node (node (lf 86322065875085) (lf 98967589814316) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 8855446081551400173658) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 7010555469509138186272) (lf 53332287299617) (lf 53332287299617)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 1008923973335646294) (lf 10000343173) (lf 10000343173)) (node (lf 1324083581831888902) (lf 1008923976355545174) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1695823) (lf 6494019600652427411464) (lf 1695823) (lf 1695823)) (node (lf 130857655943338) (lf 7969930299621600002122) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695883) (lf 7822257242551085383708) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 8043699252721969889338) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708308) (lf 7231889365801174908940) (lf 118761551708308) (lf 118761551708308)) (lf 1720444884563509310)) (node (node (lf 963857191810515078) (lf 112162267005004) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824107) (lf 9371954907919625748556) (lf 12550824107) (lf 12550824107)) (node (lf 745557) (lf 8191075027137100775446) (lf 745557) (lf 745557)) (lf 3342663)) (node (node (lf 4228112407) (lf 1117004869317263404) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839556) (lf 9371981940512506298464) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772459235) (lf 8781532972581023940640) (lf 15772459235) (lf 15772459235)) (lf 3416479))) (node (node (node (lf 1368199) (lf 98967322066972) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1053965470187470944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 8191237149027105013768) (lf 14966972619) (lf 14966972619)) (lf 132507192090855)) (node (node (lf 5436088337) (lf 8412634117704157593628) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 963886874261880904) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748119) (lf 7010438369321756573716) (lf 119311441748119) (lf 119311441748119)) (lf 3178761)) (node (node (lf 729109) (lf 139650191917182) (lf 729109) (lf 729109)) (node (lf 140200551866551) (lf 8634085149367948017748) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451359) (lf 7674755344256643710998) (lf 69825364451359) (lf 69825364451359)) (lf 3408215)) (node (node (lf 6509830173) (lf 116560447832148) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453701) (lf 1117024664687607914) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789605) (lf 7969786163542802956324) (lf 15369789605) (lf 15369789605)) (lf 11275427912)))) (node (node (node (node (lf 548875) (lf 128654941184106) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 119858847760456) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 7969660047360073564168) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071983720075411622) (lf 7305793455477668479024) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 8412490002516081475612) (lf 1155085) (lf 1155085)) (node (lf 129204361715875) (lf 954865387798429754) (lf 129204361715875) (lf 129204361715875)) (node (lf 132505178579089) (lf 7969660049559096819724) (lf 132505178579089) (lf 132505178579089)) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 1117012564825030684) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 136354743484488) (lf 12550840499) (lf 12550840499)) (node (lf 53332287332425) (lf 6494019607249497178132) (lf 53332287332425) (lf 53332287332425)) (lf 3227941)) (node (node (lf 8043618172539944263818) (lf 136353804517462) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 8412724221582542372950) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579551) (lf 6125057710773940551712) (lf 140202699579551) (lf 140202699579551)) (lf 3424615))) (node (node (node (lf 1597603) (lf 1008908580441292858) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 136353133527116) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 7674566185375712411656) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549839528) (lf 8191327250706466537534) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 385031) (lf 100066027700252) (lf 385031) (lf 385031)) (node (lf 11879686315) (lf 1144030865799495764) (lf 11879686315) (lf 11879686315)) (node (lf 14430134467) (lf 7305604284502109274124) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 954862087519248530) (lf 1117021360918183964) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 104465887019158) (lf 8855392030659290234956) (lf 104465887019158) (lf 104465887019158)) (node (lf 6107521051) (lf 7969885233938512265236) (lf 6107521051) (lf 6107521051)) (lf 3309873)) (node (node (lf 10805813397) (lf 1026919682630516780) (lf 10805813397) (lf 10805813397)) (node (lf 117111747289283) (lf 1117018066544001114) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 7969786161343779700768) (lf 123710025113761) (lf 123710025113761)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 1026943869403299936) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1080981570393604182) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (lf 62129856929895)) (node (node (lf 1433759) (lf 918820090991411228) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1117012566838296634) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 7969759128750899150860) (lf 1761367) (lf 1761367)) (lf 17114710206)) (node (node (lf 2214780949) (lf 123157383282784) (lf 2214780949) (lf 2214780949)) (node (lf 105015911211163) (lf 1117021364139409484) (lf 105015911211163) (lf 105015911211163)) (node (lf 794701) (lf 7010555464011580047382) (lf 794701) (lf 794701)) (lf 3162443)) (node (node (lf 10805829783) (lf 8412697176895033917484) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 1117024664016519264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 8781541979780278698016) (lf 15504007363) (lf 15504007363)) (lf 3441023))) (node (node (node (lf 4899086345) (lf 918826693429919772) (lf 4899086345) (lf 4899086345)) (node (lf 97318121824393) (lf 1035953270701211748) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 7674755336560062316552) (lf 16040845519) (lf 16040845519)) (lf 140203907735783)) (node (node (lf 11879456909) (lf 9371864809538799108124) (lf 11879456909) (lf 11879456909)) (node (lf 7583703085) (lf 136353669611592) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 7969669061156398088212) (lf 122609976631495) (lf 122609976631495)) (lf 3326217)) (node (node (lf 729097) (lf 116559507521608) (lf 729097) (lf 729097)) (node (lf 140200551833759) (lf 8634112170965712289876) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658223678075989245982) (lf 7010483408616565243930) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211615)) (node (node (lf 123705863954589) (lf 125356540854372) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453641) (lf 5682227753418909384712) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 7305793449980110340134) (lf 1892455) (lf 1892455)) (lf 128654135877738)))) (node (node (node (node (lf 1106053) (lf 12214919240) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 128654940913736) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 7231799291609604079624) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081639) (lf 8781587024572645507120) (lf 16712081639) (lf 16712081639))) (node (node (lf 112710479126669) (lf 918833290499686428) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 1035930181091246138) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1080978823360118928) (lf 6051207673089068548108) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 202317723713584)) (node (node (lf 14161240211) (lf 8634085118581622439964) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1144040757645852744) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 7969759133148945661972) (lf 123709622509781) (lf 123709622509781)) (lf 3260711)) (node (node (lf 18143888236565) (lf 1080987067146436704) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 8855464093750886432854) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 8781388857392947822624) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 112159514787912) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 1008922876843917396) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724082829) (lf 6272631650169745866760) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098570) (lf 8191246189211708604484) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81605370723245044590002182) (lf 981884784794615836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686309) (lf 1035951071812173920) (lf 11879686309) (lf 11879686309)) (node (lf 8043744303020015894674) (lf 6493974566855176880140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800679)) (node (node (lf 1237015) (lf 98967590600748) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8855401037858544992332) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 8191327227616722354196) (lf 122610245001371) (lf 122610245001371)) (lf 3375425)) (node (node (lf 1302559) (lf 136351657066540) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1117024663613866074) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709957996704) (lf 7305766425083811184672) (lf 123709957996704) (lf 123709957996704)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 136354475368544) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 1026940573888315482) (lf 100617059377319) (lf 100617059377319)) (node (lf 6375989319) (lf 7305766411889671651336) (lf 6375989319) (lf 6375989319)) (lf 62129856897103)) (node (node (lf 1187857) (lf 1026906483658915868) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1117024661466382394) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907527) (lf 7969849200743446724620) (lf 65427317907527) (lf 65427317907527)) (lf 3187075)) (node (node (lf 270359) (lf 131953476305008) (lf 270359) (lf 270359)) (node (lf 1532061) (lf 1117010369559838804) (lf 1532061) (lf 1532061)) (node (lf 630813) (lf 7969849206241004863510) (lf 630813) (lf 630813)) (lf 3342667)) (node (node (lf 12819095707) (lf 1117018063456993324) (lf 12819095707) (lf 12819095707)) (node (lf 118211393151171) (lf 1117019166726733924) (lf 118211393151171) (lf 118211393151171)) (node (lf 8634112179769926238370) (lf 8781587015776552484896) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 92369446854684))) (node (node (node (lf 79174032212100) (lf 1008898685977493532) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879653541) (lf 1144039661758300260) (lf 11879653541) (lf 11879653541)) (node (lf 62127843418185) (lf 5534689831825006821388) (lf 62127843418185) (lf 62127843418185)) (lf 140203773485287)) (node (node (lf 14026940553) (lf 8412670146501176623132) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849705) (lf 1144031961552699464) (lf 132503030849705) (lf 132503030849705)) (node (lf 999917878962176198) (lf 7305604288900155785236) (lf 999917878962176198) (lf 999917878962176198)) (lf 3244303)) (node (node (lf 50031738724379) (lf 128654135607368) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019321196232862) (lf 8855491114249139077204) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025195679) (lf 6272631660065350516762) (lf 123710025195679) (lf 123710025195679)) (lf 3342687)) (node (node (lf 123156108132508) (lf 16644489396) (lf 123156108132508) (lf 123156108132508)) (node (lf 48933166948361) (lf 6493884492663606050824) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400238163494748198) (lf 7969786166841337839658) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 12080701512)))) (node (node (node (node (lf 1597573) (lf 125356540485732) (lf 1597573) (lf 1597573)) (node (lf 1315106069726666786) (lf 954875283268862028) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8043708269824413548682) (lf 8191029983444245594120) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175112361) (lf 7969876249829001691198) (lf 16175112361) (lf 16175112361))) (node (node (lf 112711552966797) (lf 1008905283047260188) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 139650191573064) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 7453160222693544607756) (lf 5839167571) (lf 5839167571)) (lf 16175194289)) (node (node (lf 5704491029) (lf 8634103132980131954716) (lf 5704491029) (lf 5704491029)) (node (lf 12148170917) (lf 136355548889160) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454570708) (lf 7305766418486741418004) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195179)) (node (node (lf 2214830093) (lf 136355146694762) (lf 2214830093) (lf 2214830093)) (node (lf 8338874188302428700867) (lf 9372026971011221946454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 6494019613846566944800) (lf 6510338129) (lf 6510338129)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 128652189450312) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 1080980470881976404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 936861435992506508) (lf 7674584199774221926408) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962027) (lf 7674755370644922777670) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 1080963976596946972) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1144040761404145766) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 7969714092754625363980) (lf 119311307530389) (lf 119311307530389)) (lf 2089087)) (node (node (lf 100615985488019) (lf 136350985945132) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814629402) (lf 8855419052257054507084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489179290) (lf 7010483406417541988374) (lf 122060489179290) (lf 122060489179290)) (lf 3227973)) (node (node (lf 6375612447) (lf 1026915279751938092) (lf 6375612447) (lf 6375612447)) (node (lf 954875284410613892) (lf 9371972933313251541088) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913040483) (lf 8781505950983259668512) (lf 6913040483) (lf 6913040483)) (lf 3252619))) (node (node (node (lf 319495) (lf 136355146457194) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 136354073051226) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448519) (lf 7305793433487435923464) (lf 14027448519) (lf 14027448519)) (lf 110620845065368920025317422)) (node (node (lf 2214731785) (lf 7822338307344378200092) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 1008918473160097864) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 7674737324360576057356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293443)) (node (node (lf 729111) (lf 116560447733844) (lf 729111) (lf 729111)) (node (lf 102266662387868) (lf 1117012568583127124) (lf 102266662387868) (lf 102266662387868)) (node (lf 53332690034719) (lf 7453367393773962166294) (lf 53332690034719) (lf 53332690034719)) (lf 3342673)) (node (node (lf 14966841503) (lf 1144050656337707052) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 8855491124144743727206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603336999258325028) (lf 7010528450110397169700) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 136349911965724))) (node (node (node (lf 106507) (lf 136350717411356) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1144040761269928038) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 6124985642184786214924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773485231)) (node (node (lf 7674638256168252833928) (lf 1117009266290098204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 797232803100295312) (lf 136354072313928) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 999917328870719638) (lf 7010483405318030360596) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162391)) (node (node (lf 120407194837147) (lf 136353133428812) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228259873) (lf 9372026969911710318676) (lf 4228259873) (lf 4228259873)) (node (lf 140202833862863) (lf 7969759136447480545306) (lf 140202833862863) (lf 140202833862863)) (lf 3375461)) (node (node (lf 1335331) (lf 1008908583192756282) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039095304) (lf 7969624018563054534664) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15504007335) (lf 7453376411968333201450) (lf 15504007335) (lf 15504007335)) (lf 117659824873558))))) (node (node (node (node (node (lf 548869) (lf 125356406300772) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 112162266251336) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 7231790284410349322248) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143526567) (lf 7969849220534656024624) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 7822194192156302082076) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 1144046258828066928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595533) (lf 7305577262904345001996) (lf 132505178595533) (lf 132505178595533)) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 8265123215508996046876) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 1080987063388209224) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348809) (lf 6493992585651732906004) (lf 53332287348809) (lf 53332287348809)) (lf 3277083)) (node (node (lf 120409073868947) (lf 1080980470076670036) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 8855419057754612645974) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 7969903251635556663322) (lf 140202699612367) (lf 140202699612367)) (lf 3539301))) (node (node (node (lf 1597579) (lf 139650191679614) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 1035940076561678412) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 7010483398720960593928) (lf 1679437) (lf 1679437)) (node (lf 131956832239784) (lf 7969930293024530235454) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 253969) (lf 136351522717724) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 981901279213862996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 6493947545257412608012) (lf 14295916739) (lf 14295916739)) (lf 974899)) (node (node (lf 117110136283269) (lf 8855473069064303984668) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 8265096220299510841420) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 7674728321559367811092) (lf 136354476007636) (lf 136354476007636)) (lf 3522861)) (node (node (lf 10537361557) (lf 954862088592457772) (lf 10537361557) (lf 10537361557)) (node (lf 55530236715013) (lf 1117015867520712794) (lf 55530236715013) (lf 55530236715013)) (node (lf 12986944728738332016672) (lf 7231916398394055458848) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 136353804279894) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1026938374865059926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 7231889363602151653384) (lf 5436465227) (lf 5436465227)) (node (lf 129207784521898) (lf 8191291228506517274698) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302663) (lf 8043618171436002656284) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 8043735281518988918842) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 7305676342096147333132) (lf 972894631594852500) (lf 972894631594852500)) (lf 1720444884026638398)) (node (node (lf 963870385950048390) (lf 116560313516116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824091) (lf 8855464088253328293964) (lf 12550824091) (lf 12550824091)) (node (lf 745549) (lf 6272631657866327261206) (lf 745549) (lf 745549)) (lf 3408201)) (node (node (lf 6375596055) (lf 8043735273822407524396) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 8855491120846208843872) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 7674737335355692335136) (lf 15369789635) (lf 15369789635)) (lf 3359103))) (node (node (node (lf 1630343) (lf 100066833694748) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 1080987067951743072) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714443) (lf 7674737322161552801800) (lf 16040714443) (lf 16040714443)) (lf 140203907735787)) (node (node (lf 5436219409) (lf 8486421093999130017820) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 981901273039798344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 7231799298206673846292) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 270345) (lf 954865386858905658) (lf 270345) (lf 270345)) (node (lf 140200551866543) (lf 1117015867118059604) (lf 140200551866543) (lf 140200551866543)) (node (lf 105784551419033653416149022) (lf 8781623039076013375510) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424599)) (node (node (lf 53328528777233) (lf 117659959459926) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166964805) (lf 1144050660498456682) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 7231979450987862016036) (lf 125909316706469) (lf 125909316706469)) (lf 123156577706080)))) (node (node (node (node (lf 286739) (lf 131953476034672) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 123157382692936) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 5682272789415183171592) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175128805) (lf 7674728336952530599984) (lf 16175128805) (lf 16175128805))) (node (node (lf 42334217805837) (lf 1116987276057215004) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 963872587053187130) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353681) (lf 8191020978444014092300) (lf 132506252353681) (lf 132506252353681)) (lf 1974385)) (node (node (lf 12013723795) (lf 9371927859933582409756) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1144039658134208584) (lf 12148170915) (lf 12148170915)) (node (lf 6510288981) (lf 7010528441314304147476) (lf 6510288981) (lf 6510288981)) (lf 3162407)) (node (node (lf 8043618171440365453450) (lf 1008926174573494362) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 8486511197877514797142) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194702) (lf 6493992592248802672672) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 1053944576715079738) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 1144026467618766924) (lf 99517145063557) (lf 99517145063557)) (node (lf 5167996941) (lf 7969714090555602108424) (lf 5167996941) (lf 5167996941)) (node (lf 1925227) (lf 8781623061066245931070) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 918834390011314204) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 1008923976489762902) (lf 11611234469) (lf 11611234469)) (node (lf 14430134419) (lf 7969687071156861091852) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 954862087049461892) (lf 1117024659453116444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617260679318) (lf 1117009269511323724) (lf 100617260679318) (lf 100617260679318)) (node (lf 52232909840411) (lf 7674755343157132083220) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 10805813389) (lf 1035926881885274156) (lf 10805813389) (lf 10805813389)) (node (lf 125907840311491) (lf 9371972930014716657754) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 8191147090228696973344) (lf 123709622460577) (lf 123709622460577)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1035951068658057312) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196643) (lf 136353804615766) (lf 96218610196643) (lf 96218610196643)) (node (lf 5302214727) (lf 7305703361494888349704) (lf 5302214727) (lf 5302214727)) (lf 69826572574827)) (node (node (lf 1695903) (lf 954848888547246108) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 8855464078357723643962) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 7010555458514021908492) (lf 48934106488855) (lf 48934106488855)) (lf 17114579134)) (node (node (lf 1543675913) (lf 125356406538340) (lf 1543675913) (lf 1543675913)) (node (lf 855786745484361882) (lf 1117024662674341964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794653) (lf 7231979443291280621590) (lf 794653) (lf 794653)) (lf 3195211)) (node (node (lf 12819112095) (lf 1117012565898772524) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821732469624815622) (lf 9372026976508780085344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007331) (lf 7969903254934091546656) (lf 15504007331) (lf 15504007331)) (lf 3473791))) (node (node (node (lf 9740205138888510980100) (lf 954855490448949276) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879653543) (lf 1053967669210726500) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 7969930263337716285448) (lf 1712209) (lf 1712209)) (lf 132507192058031)) (node (node (lf 14026940557) (lf 7896161312436369653788) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 981902372551442504) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976631447) (lf 6272586620770541846548) (lf 122609976631447) (lf 122609976631447)) (lf 3178765)) (node (node (lf 1269787) (lf 119858042454088) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 8855473099850629562452) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195735) (lf 7231844337501482516506) (lf 123710025195735) (lf 123710025195735)) (lf 3244383)) (node (node (lf 123705863938193) (lf 126456052482150) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964745) (lf 5903588682303826657288) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808136231) (lf 7674728331454972461094) (lf 61029808136231) (lf 61029808136231)) (lf 94567328710700)))) (node (node (node (node (lf 1138821) (lf 116560447463508) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 131953475846216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 7305586267904576503816) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175128745) (lf 7305793463174249873470) (lf 16175128745) (lf 16175128745))) (node (node (lf 112711552868493) (lf 954862087518715932) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 136351925583930) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670224) (lf 6272568601973985820684) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1657386792661942320)) (node (node (lf 7748434236364146507923) (lf 8855446047466539712540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1080992560946430024) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 8781415872393642328084) (lf 136903762043093) (lf 136903762043093)) (lf 3309863)) (node (node (lf 18143888236557) (lf 136354475606112) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 9371981935014948159574) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918370892693662) (lf 6272640670563140157472) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 119856096297032) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 1026937275353432148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545429098538) (lf 7969930296323065118788) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187979) (lf 1008906382558887964) (lf 1187979) (lf 1187979)) (node (lf 11879686285) (lf 136354475720800) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 7010483400919983849484) (lf 1744981) (lf 1744981)) (lf 8523800663)) (node (node (lf 5838659603) (lf 100067102228524) (lf 5838659603) (lf 5838659603)) (node (lf 34638576115755) (lf 1117010369022967884) (lf 34638576115755) (lf 34638576115755)) (node (lf 120410684874907) (lf 8781623037976501747732) (lf 120410684874907) (lf 120410684874907)) (lf 3473729)) (node (node (lf 2214846491) (lf 7896044227642150830124) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 9372026973210245202010) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976446263456) (lf 7674701306558673305632) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 1144037459715145824) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 1035947773143072858) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449731143) (lf 7674701293364533772296) (lf 7449731143) (lf 7449731143)) (lf 62129856897071)) (node (node (lf 1140957193) (lf 1035913683047874588) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 1144050657277231162) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 8781505939988143390732) (lf 52232641372183) (lf 52232641372183)) (lf 3195139)) (node (node (lf 5972959255) (lf 16644473000) (lf 5972959255) (lf 5972959255)) (node (lf 1482925) (lf 8265123246295321624660) (lf 1482925) (lf 1482925)) (node (lf 1826911) (lf 8191210135125922136086) (lf 1826911) (lf 1826911)) (lf 3178833)) (node (node (lf 14966579355) (lf 8634112148975479734316) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 1117021365750022244) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 8191327234213792120864) (lf 1876069) (lf 1876069)) (lf 98966516588572))) (node (node (node (lf 756683911430455428) (lf 1026913084487008284) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342749833) (lf 1053968768722354278) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192781) (lf 5682263784414951669772) (lf 62128917192781) (lf 62128917192781)) (lf 131407411994831)) (node (node (lf 11879587985) (lf 8486457122796149047324) (lf 11879587985) (lf 11879587985)) (node (lf 97318390276241) (lf 1008926169741606984) (lf 97318390276241) (lf 97318390276241)) (node (lf 999917878962176150) (lf 7969687075554907602964) (lf 999917878962176150) (lf 999917878962176150)) (lf 3260687)) (node (node (lf 50031738740763) (lf 16644374600) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019320927797406) (lf 1117021364676280404) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025162959) (lf 6493992588950267789338) (lf 123710025162959) (lf 123710025162959)) (lf 3473761)) (node (node (lf 1008894837821505680) (lf 139650192015486) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933703852041) (lf 7231754255613330292744) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400242012120989734) (lf 7231979454286396899370) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 12080734280)))) (node (node (node (node (lf 1204359) (lf 126456052113510) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 963882482523619404) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634004080183119200394) (lf 8781325793804024987656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16711983273) (lf 8781532989073698357310) (lf 16711983273) (lf 16711983273))) (node (node (lf 6346382602072256233604) (lf 1026919681556774940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 954875283403079756) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 7674521151578461880332) (lf 6107619411) (lf 6107619411)) (lf 132507191877809)) (node (node (lf 117108525670547) (lf 8855464061865049227292) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170901) (lf 1144046255204073544) (lf 12148170901) (lf 12148170901)) (node (lf 123159866687700) (lf 7674701299961603538964) (lf 123159866687700) (lf 123159866687700)) (lf 3244331)) (node (node (lf 88521223397525) (lf 136355549347952) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1144050659156279382) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 7010528447911373914144) (lf 53332690018385) (lf 53332690018385)) (lf 3260783))) (node (node (node (lf 2483200005) (lf 981896878281670732) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 136353670398036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362968260748) (lf 7231871349203642138632) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411765419) (lf 8191264204709729747014) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 136351656935452) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 136355146809450) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 7010501415318493364236) (lf 117112149942421) (lf 117112149942421)) (lf 69826438225983)) (node (node (lf 118209782145171) (lf 12215287976) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 1117012568046256204) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120410617757850) (lf 7231844335302459260950) (lf 120410617757850) (lf 120410617757850)) (lf 3162439)) (node (node (lf 2080595991) (lf 136350985158700) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 8634112177562782056544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181475939) (lf 7305793446681575456800) (lf 7181475939) (lf 7181475939)) (lf 3449251))) (node (node (node (lf 581639) (lf 136355549110384) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 1144034164200161370) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14966989007) (lf 7453367386077380771848) (lf 14966989007) (lf 14966989007)) (lf 110621361578709332567638062)) (node (node (lf 3288473609) (lf 7896125283639350624284) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1035940071326974024) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 7969885229540465754124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3318163)) (node (node (lf 2214764553) (lf 123157517500512) (lf 2214764553) (lf 2214764553)) (node (lf 1564735) (lf 9371927890719907987540) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 7674728322658879438870) (lf 69825498701911) (lf 69825498701911)) (lf 3473749)) (node (node (lf 1318945) (lf 102266796671034) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 1117021365884239974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1603336999258325028) (lf 7969759141945038684196) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 12080971911))) (node (node (node (lf 221195) (lf 1144006674798854172) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1080992565509881962) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901283135817486237712) (lf 6272559594774731063308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203773452495)) (node (node (lf 1204243) (lf 9371900838335818137628) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 1144034160575987784) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777753) (lf 7231844334202947633172) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 120407060603027) (lf 981901278274338900) (lf 120407060603027) (lf 120407060603027)) (node (lf 401441) (lf 1144050659022061652) (lf 401441) (lf 401441)) (node (lf 140202833862815) (lf 7969786158045244817434) (lf 140202833862815) (lf 140202833862815)) (lf 3391845)) (node (node (lf 2617548835) (lf 1026922981702271034) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 5534689829625983565832) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7674737340853250474026) (lf 16040911047) (lf 16040911047)) (lf 119858847760395))))) (node (node (node (node (node (lf 155659) (lf 126455917895782) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 116560312827976) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 7305577260705321746440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008828350631) (lf 8191210149419573297200) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 8043555121041219354652) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 139654621200510) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353741) (lf 7453151215494289850380) (lf 132506252353741) (lf 132506252353741)) (lf 9372026984762365821102)) (node (node (lf 12013707411) (lf 8412697168098940895260) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 136354475016264) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 7969732111551181389844) (lf 6510288983) (lf 6510288983)) (lf 3326235)) (node (node (lf 6862900449933387776138) (lf 136353670299732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 1117012568717344854) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 7969930273233320935450) (lf 140202699612319) (lf 140202699612319)) (lf 3359079))) (node (node (node (lf 1335443) (lf 102263910105146) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1053954475071193164) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 7231844327605877866504) (lf 44535388921925) (lf 44535388921925)) (node (lf 136354878750888) (lf 8191291221909447508030) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 647185) (lf 1144013271868620828) (lf 647185) (lf 647185)) (node (lf 1351106279510409228) (lf 1008922876978135124) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 7010456379322219577356) (lf 14295916691) (lf 14295916691)) (lf 811091)) (node (node (lf 810733704834072708) (lf 1117019161894895644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 8412670172889455689804) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7969876226739257507860) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 10537361549) (lf 981883686356729900) (lf 10537361549) (lf 10537361549)) (node (lf 55531042086981) (lf 9371954915616207143002) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 7305703374689027883040) (lf 123710025179345) (lf 123710025179345)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1008926172627337306) (lf 13221568645) (lf 13221568645)) (node (lf 1324114368157466630) (lf 1035945574119817302) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436465223) (lf 7453250292487068925960) (lf 5436465223) (lf 5436465223)) (lf 1071985919098699946)) (node (node (lf 1433735) (lf 8264979100320919928860) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1117009268303364154) (lf 4228243499) (lf 4228243499)) (node (lf 117112082825364) (lf 7453250294686092181516) (lf 117112082825364) (lf 117112082825364)) (lf 140203773386943)) (node (node (lf 963870386419851398) (lf 117659825143894) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550758555) (lf 1117018065604477004) (lf 12550758555) (lf 12550758555)) (node (lf 745501) (lf 6493992586751244533782) (lf 745501) (lf 745501)) (lf 3424585)) (node (node (lf 6375858207) (lf 1117009267363840044) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1117021365481586784) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 7969885240535582031904) (lf 15369789603) (lf 15369789603)) (lf 3383707))) (node (node (node (lf 1122313) (lf 837761900137103388) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 136354475704416) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 7969885227341442498568) (lf 14966972615) (lf 14966972615)) (lf 132507192090831)) (node (node (lf 9731940489) (lf 8855355975473992138780) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1008922871206674504) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 7305586274501646270484) (lf 122610110881943) (lf 122610110881943)) (lf 3227913)) (node (node (lf 5972959241) (lf 136351925469242) (lf 5972959241) (lf 5972959241)) (node (lf 140200551866527) (lf 8855464092651374805076) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658228184424664121374) (lf 6272613645666841002010) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473751)) (node (node (lf 270353) (lf 119858982715482) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 1144050660901109872) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 8781505953182282924068) (lf 15369543845) (lf 15369543845)) (lf 125355600994404)))) (node (node (node (node (lf 548899) (lf 16644472967) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 125356405981256) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 5903633718300100444168) (lf 120410282221763) (lf 120410282221763)) (node (lf 16711999717) (lf 7453376415266868084784) (lf 16711999717) (lf 16711999717))) (node (node (lf 81000834017446539126980612) (lf 100067639001116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 1008908583326974010) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069898670284) (lf 8781316788803793485836) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 8412724189696705167388) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1053968763756265544) (lf 12148170899) (lf 12148170899)) (node (lf 5973385289) (lf 7305676346494193844244) (lf 5973385289) (lf 5973385289)) (lf 3211559)) (node (node (lf 8043618172539877081226) (lf 1026940573083009114) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 8855446079352376918102) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 7305649331493499338784) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3506535))) (node (node (node (lf 1089541) (lf 136351925231674) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 963886880570130516) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 8191075019440519381000) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 7674737355146901635140) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 954863187030343708) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 1144031965311123542) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 6125039685380314759180) (lf 14698569923) (lf 14698569923)) (lf 1728691)) (node (node (lf 7822230220957683957892) (lf 9372026939125384740892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104465886920854) (lf 9371900864724097204300) (lf 104465886920854) (lf 104465886920854)) (node (lf 122610245066955) (lf 7969903248337021779988) (lf 122610245066955) (lf 122610245066955)) (lf 3391803)) (node (node (lf 10537312397) (lf 1053941280394788908) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182403) (lf 9371981937213971415130) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958062288) (lf 8781442900588476366880) (lf 123709958062288) (lf 123709958062288)) (lf 3506545))) (node (node (node (lf 11074183301) (lf 1080987064931844192) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707747) (lf 1144031965176905814) (lf 100616656707747) (lf 100616656707747)) (node (lf 6375989323) (lf 7674638242969750470664) (lf 6375989323) (lf 6375989323)) (lf 62129856929871)) (node (node (lf 1695919) (lf 981870486714122268) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1117018064396517434) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 7969786150348663422988) (lf 52232641470535) (lf 52232641470535)) (lf 140203706269886)) (node (node (lf 188437) (lf 126455918166118) (lf 188437) (lf 188437)) (node (lf 1532085) (lf 1144050658485190732) (lf 1532085) (lf 1532085)) (node (lf 696397) (lf 7305766419586253045782) (lf 696397) (lf 696397)) (lf 3244363)) (node (node (lf 14966595743) (lf 8412724198492798189612) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 1144050659827368032) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 7969930276531855818784) (lf 15772442819) (lf 15772442819)) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 963862689703706652) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 1080989266974998628) (lf 11342766217) (lf 11342766217)) (node (lf 62127843434569) (lf 8191291192222633558024) (lf 62127843434569) (lf 62127843434569)) (lf 140203907735759)) (node (node (lf 10805715081) (lf 8043735265026314502172) (lf 10805715081) (lf 10805715081)) (node (lf 97318524526761) (lf 1008923970718318664) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 7010456383720266088468) (lf 118211661586583) (lf 118211661586583)) (lf 3162383)) (node (node (lf 32437673631771) (lf 123156577386568) (lf 32437673631771) (lf 32437673631771)) (node (lf 1144019321196298414) (lf 1117019165652992084) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025195727) (lf 7305631313796454940698) (lf 123710025195727) (lf 123710025195727)) (lf 3277151)) (node (node (lf 88521290514576) (lf 128655075737706) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852101) (lf 6051162634893771505672) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012121219142) (lf 7674737338654227218470) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 136350985707564)))) (node (node (node (node (lf 1204357) (lf 117659959091286) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 16644472904) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 7674521149379438624776) (lf 129207314800843) (lf 129207314800843)) (node (lf 16711999657) (lf 7453367415764194721854) (lf 16711999657) (lf 16711999657))) (node (node (lf 112710479093893) (lf 963869286773473308) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 123157516910664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898653840) (lf 6493929530858903093260) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 202317723467824)) (node (node (lf 1220629) (lf 1117015863359963164) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 136355146186824) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 7969786154746709934100) (lf 136904298930391) (lf 136904298930391)) (lf 3326247)) (node (node (lf 15944730714125) (lf 136354744041572) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1117021364810498134) (lf 14161633475) (lf 14161633475)) (node (lf 9371950412022486253726) (lf 6494001599448057430048) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 123154362794056) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 1035944474608189524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724033677) (lf 7231862342004387381256) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630361895557480490) (lf 8191291225207982391364) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 1026920781068402716) (lf 1187975) (lf 1187975)) (node (lf 11611185293) (lf 136354744156260) (lf 11611185293) (lf 11611185293)) (node (lf 12544182333624451366932) (lf 7231844329804901122060) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 7986798679)) (node (node (lf 5838725143) (lf 954857690277511212) (lf 5838725143) (lf 5838725143)) (node (lf 34638576050203) (lf 8265123241897275113548) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 7969687076654419230742) (lf 122060489244874) (lf 122060489244874)) (lf 3522881)) (node (node (lf 2214846487) (lf 954857684640268332) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 1144050659424714842) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709555343520) (lf 7969849211738563002400) (lf 123709555343520) (lf 123709555343520)) (lf 3473779))) (node (node (node (lf 73735) (lf 136354743804004) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 1053962171652587610) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449862223) (lf 7969849198544423469064) (lf 7449862223) (lf 7449862223)) (lf 69826438324327)) (node (node (lf 3288473613) (lf 1080949679992668188) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 954875276826345544) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 7453367388276404027404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227907)) (node (node (lf 188425) (lf 139650057699454) (lf 188425) (lf 188425)) (node (lf 1482909) (lf 8412697198885266473044) (lf 1482909) (lf 1482909)) (node (lf 53332690034775) (lf 8781505945485701529622) (lf 53332690034775) (lf 53332690034775)) (lf 3211601)) (node (node (lf 12819095703) (lf 1117021361991925804) (lf 12819095703) (lf 12819095703)) (node (lf 127008023109831) (lf 1117024664284954724) (lf 127008023109831) (lf 127008023109831)) (node (lf 195719848542276) (lf 8781623044573571514400) (lf 195719848542276) (lf 195719848542276)) (lf 98966516621340))) (node (node (node (lf 92368171745412) (lf 1053934682251280412) (lf 92368171745412) (lf 92368171745412)) (node (lf 11879653513) (lf 1080990366486626406) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192777) (lf 5903624713299868942348) (lf 62128917192777) (lf 62128917192777)) (lf 131407411994799)) (node (node (lf 14027071633) (lf 8634031075386093895708) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 1035947767908483144) (lf 132503030833297) (lf 132503030833297)) (node (lf 972895731106496662) (lf 6272613642368306118676) (lf 972895731106496662) (lf 972895731106496662)) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 954875282463555660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516145) (lf 9371999948313946046548) (lf 516145) (lf 516145)) (node (lf 140202833862871) (lf 7969732114849716273178) (lf 140202833862871) (lf 140202833862871)) (lf 3490145)) (node (node (lf 123156108132496) (lf 102266661568570) (lf 123156108132496) (lf 123156108132496)) (node (lf 12101460473106039095364) (lf 7453115184498247565320) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911075) (lf 8781505956480817807402) (lf 16040911075) (lf 16040911075)) (lf 116560313245780)))) (node (node (node (node (lf 1597575) (lf 131953610252400) (lf 1597575) (lf 1597575)) (node (lf 1315106069726666756) (lf 981896881033134156) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8634058124478226456714) (lf 5903651732698609958920) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712081577) (lf 7674737351848366751806) (lf 16712081577) (lf 16712081577))) (node (node (lf 7526974222789667537028) (lf 1035926880811532316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 981896881167351884) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 7969669056758351577100) (lf 5839151171) (lf 5839151171)) (lf 16174948529)) (node (node (lf 117110136283283) (lf 1117018062383251484) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 139654620758088) (lf 12148056213) (lf 12148056213)) (node (lf 1117015867454570708) (lf 7969849205141493235732) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309867)) (node (node (lf 88521223397517) (lf 139654621102206) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 8412724223781565628506) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 7969759139746015428640) (lf 53332690018337) (lf 53332690018337)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 1008918476045942860) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855876) (lf 1144030865665278036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 112713499443340) (lf 7305658325498614562824) (lf 112713499443340) (lf 112713499443340)) (node (lf 130857656139978) (lf 7969930297422576746566) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1302667) (lf 1144014371380248604) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 136355549462640) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 7969732107153134878732) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884563640414)) (node (node (lf 118209782210711) (lf 102266662355002) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325099) (lf 8412724216084984234060) (lf 12819325099) (lf 12819325099)) (node (lf 999919527894007962) (lf 7674566193072293806102) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)) (node (node (lf 4228112411) (lf 7822338316140471222316) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 8855473106447699329120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181492323) (lf 7674728328156437577760) (lf 7181492323) (lf 7181492323)) (lf 3187075))) (node (node (node (lf 1122439) (lf 139654620864638) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 1026943872423198816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730831) (lf 7674728314962298044424) (lf 16040730831) (lf 16040730831)) (lf 110621361578709332299202606)) (node (node (lf 5435957257) (lf 8043699236229295472668) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 1080976068271767624) (lf 12819226791) (lf 12819226791)) (node (lf 122610110882003) (lf 7969930265536739541004) (lf 122610110882003) (lf 122610110882003)) (lf 3350935)) (node (node (lf 270357) (lf 131953610522736) (lf 270357) (lf 270357)) (node (lf 8523341883) (lf 8412724220483030745172) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001951) (lf 7674737329858134196246) (lf 53332690001951) (lf 53332690001951)) (lf 3490133)) (node (node (lf 2214846493) (lf 12215287880) (lf 2214846493) (lf 2214846493)) (node (lf 1035945575865442438) (lf 1117024664419172454) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 195719848296484) (lf 7010555471708161441828) (lf 195719848296484) (lf 195719848296484)) (lf 12080971915))) (node (node (node (lf 352267) (lf 810742501396021276) (lf 352267) (lf 352267)) (node (lf 58827831861283) (lf 136355146793066) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901350691461298487312) (lf 6493920523659648335884) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140203773452463)) (node (node (lf 1812111379) (lf 8265105201110486532124) (lf 1812111379) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 1026943867054456904) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 7305631310497920057364) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 120409073885339) (lf 1008922876038611028) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926021586976) (lf 8265123247394833252438) (lf 175926021586976) (lf 175926021586976)) (node (lf 122610245099727) (lf 7231979445490303877146) (lf 122610245099727) (lf 122610245099727)) (lf 3424613)) (node (node (lf 2885984291) (lf 1035930180957028410) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 5682263782215928414216) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 8781623050071129653290) (lf 16040911015) (lf 16040911015)) (lf 123157383012448))))))
set_option maxRecDepth 524288 in
private def p29240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc75d474b8f7e1e6239cc7bf0e951cde39c87368e4b1ce439247778ef21dda3b4c7790ed11d7e3bc875e8e931de43a447978f5a1e5a3c6c7ad0f191e063d687808f231f1c3c847878f8e1e1a398c7310f451dce39887728eb71cc43ad47718ee21e823b7c79f0edd1c263e087088d531ee435446d78f6e1aa2008c6d700213ae602d8eb89d33021c74c4e95810e3a5274bc0871d2d0ab604382ac9cb7019472d4e6d81ee39b220dc0890835028e04180a284bb018c12e441d81121072210c0890841098e031826284c3018c130425f80c6097a14bc087052d0a3e043828e8523021c1484293810e0a4a72ac0871ca90a56043829487b701941ed414180c205020a3c061028d0526030814880f3017c03c409f8106027a04ec0830139028604180a0828b01840a2414380c2050a727c0851c9d06260428188830f02140c3418d810a06321eec06507b90f7e03283de87b301941ec4e7f872239fa7a5c0f300e93d260238e709c93018c72441a983523d027a3c2e31de13d160e58ec780c23b1a7a1c5cf00593d0607481ee9e7f03a404182b701393cf603081cb02813cee00e802907b53ce62d6849483e3073c2d481f087c301941f04f37839e165a79ac5930b2a3cce254853c8ea7199436747158e621d4a36dc0110db61c52798c02907813cbe0e580d09e5b080c11c471b8e360a1272bc0871cad1bd60238e5e8497016c12540b38dea02ca795c0f912531174068408f9252023a039c0d1002a01ca794c68f08f93c9e2d484f69e4b1cf43714f23870e3c22769ced301653ae61628eb89e4303e478e4f1f975e0f1c57e474d8f821d3278ec08705a2034220fc089083d1bbe02b80b30dde1efc371806d0006091217bc2f701a13c6e273832c9e33144c1dd44238112108a78bc06305a6034278ac1bf00fa040476a4f138c962c62788c031011d3c362228057070e3c32787c0571e1b0fac1e546f38de602ca785c75508f93b0e76180b28de71bcc373806c8df31be40594f098c5e101a733c5a11ccd1b6602b86d89d771bbc05942459d7609123dac7c30f6a1aa24acc35f12b13c1e34f83029da73b4c1244f058d3e0bfa764c29905f51b5600880b31d921b5238fc7710e3d3c0e0eb83289e0301840ec84e702851cee3dd873a8e871cc43a14eff8d360c0a494c92901651bc637880b29ccf02cc2408e670ddd3bf605c82fa9df70b541b9428180fe0a0277cc1d306613bde3e4872f8f861cba36ec6dd0eb51b6e3b886da8def1bdc0594ef58ed21de43e74ef384a60ca2073c6b50aba1b0a020c04101ce39ba767c0e91d9d3bc622f80d09ddf010c03b470d81ce1c3275ac0b9017e3ad2776c0ef03dd1c6e0598ec90e351c663df87189d1701147454eeb840217b412547118f761c42373c7bb0dcd3b5602c80b31daa04e2396c7c70e593ba607b85ad03ed1ca638d872905d93ade75b82ec9dcf39443bd47b38d521ecc3bd4edd80fe016c1008edd05061c3c772c7c10e353b4e76987109da3016c76e49298dde1efc376470d8106010404e46df8c9a24a236ec0b30dbe1be2369c70d0e2a1b4c36e86e30e823b4239fc6f301651b6605986ef0de61b4c36c86e30e7e3b46768806c9dc71eec39f4ee18e2a1dc43a04edf88c6165a76ec20104893b6e1c384d507a13b660218e7080eb011403a47298f821ca276bc08908b2034237ec7bb0df93b5637e8ed38f761bca395c6dd0e553b4600283ca9d9f020c0d48eb48df71efc37d47058f3e1c12762cec50e193b363df870c80e3017c03847018f821c0239ec7bf0e793b2e05987011d931f043784ec39d861bda0c5c08503153b1e08181408dff1bfc3cf87129d8b1efc37147b38f8e1eca11fc087047d39f60448e7c9d87090c760c6dd0e293afe16f832c9d7b1f243c9c7c30f253aee38a80b30dba1bda11fc2db052508de11b8019047d063e042818e9d730804121418f8216063a75bc0b30e4e1efc3774eb58092027203bc05f00ed1eae03182df0406097a370c6e10f553ace00d802b04693ac6042818e86e3119c2d7436f86e2032c1b74eaf8cd61b2a756c5150d713aae106820f0d613aa604984409d4f187c17d4ea58d6e0f1c26b4ea389ba055c1fd4ea183b60dcc06785949d3f03d417d47618f8e1d8274ec6b11d37009c01485d29d33084c16e82909d2f0b6c1474e9585b20a42749c3b108713a4620984388f8b1afc34884978f8a1f1c3d2448f891e02f424b4e8f802e00a41dd42ad840a0ab41474e8d89e213ac08a4e8b80be09d403b4e6587223992744c08908c20e442114e87817a03340f84e8587b63a0e2fc86b09d03030c064802c840f081c10486b09cff019423083d89cfb118c2114e7b81de072c0f74e7988d6034273bc109096539d60e7858e9ce7111423f4e7181de39be02f807283f3040c09441f383f202e40f94e6d8b5639ae22e849480eb017c13a80749cd303d41804e678f7e1d52732c08908c2106a72ec08907163972731c45b0b2301941c483da8b1b1644066858c9cc3073c2d5845d0b25397e02f80f300e5397621884590835396e22d83d89cb308cc113802c9caf0b741494e5584160a3a3bec7c30ef9394e35781d103a60caa728c7c70f89393e08981889c9b1294253802c9c970bac34b4e4984160b6413145058a0a11c41fb42a385d60a8a723c47308ee2d021fbc3c707ed) (ReplayFast.packedGroup 6 0x1ac2845c3a3211316f42eb5087895214dc18284faa10b0e842eb5083839a407a840c413087d41fe326907d8b7a3ffe7ff8632a0f700b472684c3023a07ba798c0171e6141e602680a29ee702240438f72a0ef1dfc3d4507581aa00c40474c9d8112021429d4c99a0ea32742138c98a0eb10a42158d5ca0e70e1c36a50718d321252837c51d0d7141b628b86b8a0d712842bb84f4a0d3394436050678112021c7af8083004a00541df843ea0cb144c7f74ddf8ee21bda666c29f0536333265eccbd053a377a6bac0890106121c21e4d738b7a1762652c27d194933b604480850ae214ea652c08719da32940ca819719ed32966768083010e31f40c98cb09943020c043808502e602346508ca50536328a3fcc089010a418a3ebc7d702361fe2650c083010e02146508d73053a35d2831c4a30a7941863ed85471091417e2fb86b09acf02fc010814099db020c04380851946359c0cc8ceca0bb09f46b3482586be209282bc089010a12a42c0853e9ad702240438f7c996b020c0428ca7996a329a669cd1f032e334a65ad05719f6065c65a4ca7994e35aa82dc4950879416604480851e6533be2bb85b0994f33bc0cc8ca6a0af064c0ca8c80a0ab065c65d48298ab220a2829c2d90416097a828c2d30406099412f46a7930225dc1d0896a8d471a8c35384d68423084410986b0a09f01fc15e86f6a09b080c134825ea09711441c385ed07a135fe6d881951afd41268048422a08f0b2c0e3873e81af035c0708beca08b07f410c45698b3a15a2821c6b30d81410607a903f839a034281ec0f52077073c068503988d20f7a81bc69f08b6124a81ac205051d40ce0e69020a06300a480c8e4d02513b6e0778edaa05f12ac1ca86b0a05301848144fe189523f82816c429084e320a815cc8b02b231ca814c06509f1409e23486c8a04b03dc0748c888c0713941ca86c90c060f6a390c7310e41408e027812ca0430b541b6501f810e0b6c068501d8c823a2280dc053005940662e586b0a02f0af40ff829b0505405606780bd04be0064038501389ca400623383de860b118480042fd860a02ec17e501184fa19346fb500f892616ca806c5bb0bb1402e3c3877aa01312a429c4131820a061a095c131002e04aa803c64d0d81401625184c0a00714647fc500187220f6a7ffc5d707871dfc3ca43b98772006c1e14ffd809a10d41c583ba9ff70e8c2eb4ff98946130a7fbc4131f593fd625184c69fe7128c7f8c3b1098d131625084c49fdf12842614fed86120c827f5c4130a793fa61d885e89fcf121c2db4fe58b8618fa7f1c4130a6d3f860bf85389fbf0b6c1b94fdd8242131a7edc5c70b8a00b217bc4a30a6d0bc617882f69fb33f442d94fd78ce219bc0688fd11fab12342d94fd38ce203427e8c1ed03d603427e7c1dd0b653f3617186849f970e7421c4fc988ba12340684fc788ca1a127e2c05b0e823b8c760873f0012092a7e1c08301d203427e0c5f10f1a1b5a7dfc04d013d3ef620f842307161102792c3cb1e4a01b27ddc5c90c7d3ee622f86849f6f042c79e457f8afe3ed625485369c9f074408581868a6314c47274f0584e63c127d9c69b06013ec6088830b030d3e5e07880471f2d3ebe2f383bc9f5b12a42b685369f5704140e4819d030d3d0e0c3818b022614da394c29b03fe1ca2722c07d00b60b2c0df8ec29c7b17447a14e3b9c7a11242298e3a9c7b39142238e3c9f53180c3584fa78ba61ac27d2c2d506013e8e07a81ee9f430e541c986b09f3f1d0c1e44f9d86ae04a238dc07f058e0cdc38d4f9b88b60f6a7ccc4a109813e5e13b80709f2b19bc3644f9388d20f6a783c0f91e0d3e4623383e09f1f01840eb80d09f1b16ac0fb4f8b8aee1b327c4c6eb0eb612027c3c1d902813e1633c86c89f071a3432d4f81802e01c27bfc35905f53df633286429ef70b14100807f00b63b0a797c0611e5d3de617d80f51eef032c0f74f7585aa076c7954e7983b639e27b9c5c90c893a161c183c8806f00dc74246678cce03427b8c4cb02853dbe39887169edb040c0a44f6b835a07ba7a3c1d700c23d1a7b4c04500ed3d9e2f583da9d0b0a7c7424f659da60efa7b1c0171cdd3d362358f4c9ec30e241ec4e7985c639e27aec4671eb93d7e2e186449ebb13c41ef4f4d8d8e3d327adc68d0c493d6627883d89eaf116c2484f5589ca0f627a9c02b07793d3e3bc86f90dc61d0c7a74f51840e08e27a7c06d000a0f22785c7791e153d3617186889e7f0e241f04f23840e08f278ac6e700d93c461b78f0f86da0b8c3644729857a1ca41414f09835a0272775c7690d513b761c483bc9db701140384ed3871e0e343584ebb8aee1b22742c1ff05060864385871c8f8f012c0d68f3e8f873b841e5408f80f6023a122c05b04891f0602d8ed28f7f019474247bd808639ba369c05d0da51eee0408f088f73020479147b785963c523d6c05d1dd51e8e2278eda8f43111c787479f80f63c423ccc2c51db901b602b806c8487016c121428380fe0a0a0bbc07d02ed05e603e8178879b01741e643cb80ba0f2a201c08108050f2602e83c887a301741e843cf80ba0f3a123c05b048d092602d82488273016409c440181021002202c08108090a1603f8284880f0204203478b8f7a1e2a3b2c7bd0ec91d1e3de87468eff1ef43bf47238f861c8a008c7bb00211c2e3dd870a8ef3)) (q (ReplayFast.packedGroup 6 0x46461a99191112a46448c9c553143546461a9854f0aa2224a8c7c46d0c921a828c6c04b014542861cb90a09d4f02f47535143846a450c20e42358056006c11a5143819e02f48a1861b05f5462e2df86570c65462675e86329d4f033c7539142846b0e641c585e90c3608d2592d189164a236c2a588f0964b15342a98b24a313153c2a4855111c1461e47d8553165946161cc85d2a28711648a151838962061429c518188b210728bfc3630d9945f61c88461083945ee17186a0a2f31a6436451778862116426084a50946108a8bac459092945ce0448e4d0982130c1c5811d005945c62118459088144b6044802d024e44b25c0c55d17013f761d98fdca2df1e543bf9088a2db131c0828126a2d73eac2d85169884603340a0516783a60dca8b2c029003604b28aec01f22b9458e255802ca2c317a41158628a2bf1e443d2515d8192108a8adc39908450bc617886a0a2b3119416e82970056108a8abc1d102160622851d0a30845455627e86b8a2a71e4c8a8c7a70d212dce35986510d7d2dae5b9865116d52c46326865716212efe3268657177d2db6326865716d9453e326865714ed453673b86b0a29712b43584b8d8ac22e326e4cdc9185d452602983bea28f03947855145890e3ef28a1c4650d412dc63258b70a2830f1c2f74b1586be2b3a587cb0f162944fe1ec860a8f2f1e5c3e686c0a27b1944821513b839207ba89cc3b5088144de10582d9052d44d667c837719f513fe28584ff15e14466306868a9def3bdc36050d785ba1a1a85bc0df216d3ebe0298fae8e3706fc38d4ccd8d66435a65ecccd1979411e02d90468ad311242b447bd81e61ef2854c1c1215141160199044a06f03e481b504185aa4102782c0f91e091eee22887ba8f7311343dc47ad85921eb23d1c05d0f4544360299118a207111488650fd83aa440a876c1cb0285035e06e80d68f3f03543cf50cf8bf643f274cc2db21d9395628a90ce8a6307542984dfd8c763a626fcc2d91ca931266fe8df907ce3122899c04b047944c630a83daa25f107c20e84a3225b0e2c263512b8bda1b4a894c17f0a75449e23582dd01a144960bf9114a2470c4419451218a321ae2784c0e91e11447e357832c9e4b119416e863d0d091b4e79286d2a1d707f412150558b024022097c04f025d334e6698d809e2743ac82a8d7097fb338460c814f1815058e0b18bfc96272c3c7898b12961f19443268b0ea23b13c41964969874e0e8c4b445df8bbe41dc349511b83fa0b2c12141f9808607e2445c88311160e9c442511984e60aa42f39117840a08e288ac4a30a71444e0ea813081b30364225808ea2231ac4769910f8b9a00b2886c385084e1002885c5fd1f253a561058e94a2130b2c3e0510781de01e2882c6c906e5440e23185330b2544062e784110c7d3dfe07a8f7f03dd42e600d838b21460c2485c50ff83ae0dd2341c20304c51a0634080cf0d0543f6355826d1d560b4c12f421d83fa090c10e87090e1d43ee026809ca1f3302c0ab8ceaa1ef140c2838b64a1eb011c73750f381e2431a85dc5ed2175439603090e507ce0fac6ae50f187c631ba877c1fd218943b619f82ac85030a0438f904ea1d706640c98caca1d3031400e81a10682061a873c6ab098d30ae25084c69853309c61583e318514396030805f1826437e1f18c1688ff1b7423f50d78ca217ba768c01d00260d541ac81269ba308041224dbf858a3b42635c4bf21ad2fe6635842b17f11a8e35185ee9b7b36f41f58dbe9b9337441f58dc8a1b71aac27b50718c5618a47f8c5c10bd132e62dd85d6995731dc0db8c72983f307c6b781971971307e0cc8193195530062508ff097ff104c31f4beb97d630045f4819517fd2fae5f58bed032e307a5f5c19903262faa3ffd0db20e2437c30f87ff103d438e3be87628fff41c486d90df0c3e434c40684770ffd207e40f8818a1c3126c2dd8eeaa1bf1f7486987e0a1b7204c86987f29e4b003c0018f249a470fac1f88d22980f301c1f18c04903f11dc40f50d186ba0cc2867c06500c2128427b5071a0e21ae2607c15b181d41c606480c500c2017c83890d10b2a145486790d719c2436c0af90dd82a62ff286dc06119c2017c86ccc0f029e300286bc01d002643560948357025933860b2816102ae338209cc24b0dfe04e2868c061219e43440ab81651a854346030805f1836054c61750cf818a02dc0fb5071a19e434483886cb018e03143ee90d3069e0db2869c06300c20c2419650d1818a02dc86650cf8192031405b861f092a43360fb90cb80c2017c8658c1702a630aa865c16502ae34fa11dc23b21930d5411c4eeb8d6e3bac7525071819202dc83850c784ee01e2862c2bf04891b4e369824aa1871aac3578214a1830a5c1a88290a17f13a40a150bd83fa42ee166824aa173130409650b788f63c5678a8758a16b011c03b473b8e761d3a859ce8107b542c6300904ca15f0e2c20d50ad81fe065c0bb50ab9d560972854c52d02f1429e0de81010271429602c81c50ded428e25590a187321ac284fc2c50495427602883bca137102c2bf4ddf9bbe196a84cc09b087941ae232863907321072677c5771d763e2c289906519de41ac2d78f45064a128427984c1212f3ea473150959f7a10f23eac7d502361fda849c06102860084068509180c6097c01180d0a11f19ac364508d8942) (ReplayFast.packedGroup 6 0x1914334828ea48b0c34187802ca4470c4c92240c780c6031c911524ba48e1a82924c4e30d61491e05d80bd0d15491618a802ca4871174248524185c2097a8f6c4a30a7a068c7fc4b878aba2e1a87bd0f723da2d9291fc4ad062a1ac291ece4d005a0474261523b89e63bde3578328867b0d7c77b833c951b0d7c5464b1f963e2df42858bcea47339bc13c523788e60fda571c37706f236aa286c50d15c5381e703837706fa36e2703ce0706f236b291ac35f152948ce0bd853ca46304fc27d522f820e0424358522d862a0ca2915c1cd06e548a60fb81b0a44f080438d522586be44f290fc471243d488e03080c506e60cba910c4b10a71487e1cf850b1c694876257841ca43719343e24fbda436143c2818af0881310f47de84091cf9486e5a9850915d535766ae8c1307d6356290cc4f71f0e13ca90bc38907b948562de8632a1a31ad486852138a862972908c577211d450632591409fc315b47f051518efa4542907d1fd054d483605e8596a39348342a191c8a41b2d6c2a78b3c86cb0d94905c6710d953f5e7eb86c8a413122424180d0a40f1ac4887c5cb221d43463b08e51093a158426c86c302664342902c3ab098d47fe25084c700a60ef401582389deb3bd426c516f844208b401650198956406256fd1ff054518d68b7863485030af414043a7874e0e8c56f5069a0d21e928fdc0b30ede15928d8c6cd23f6163a5dfcbbf23622f32901c7490f05480628a8fee970b15642ae8b848f2f1e5c31ac5bd0c6947fe6b991fd8e4a1e128e1c549238547ee36591f988d61b328fbc585081614ea8fac4630b1d418e0bf9062a3e73e841f04ae38a22141c57151f18a1e140c57751ef817a16528f6c51115d51cd63708734a3d712ac72c51e988c6107a8f3c4ab0d61479622c841e9f970ff47e551e38eee1eba8f0c2eb0d25476e3c387a4a363192c5e151ab88c610728d2c5c10d6144e604b9138a1ef14342878b06a0b7118c2ca45018106022405a80c320b513fe28084ff21ee2d4a280cb65160e14045c8519982860cba8c5c46322e31194364516d8b7e192c31a515d8a461302713ce2714ba155c5274e278aba156452045a3817a163a2cfc59f1c4e168c6dc459f8b3e16746da4e2b9b6e38942d08e2aa25b45c421f51198716107284ec5c70b8242ca801c4a10a2a13027ffc2eb03c23632753c3c7199939061c584209c6f12848f048a78092027211ac2352316229a637ce371c820f9c63748a7846a229c52b854114c508d688c84a31d4e3ffc28c90030b5e13048bb823521393ffe4538a7e9d4f446489288a7116322842a68a62846b116411a841c914f44647ff88a70a3216bc22c917723621074251838b0981229e453911911623ffa5c0c559170122c68ae83531d4e108c015802900360e5c89648a7a232128c29c91ab1ffe184c88c8fff224a128c30c83fd060a4784458839d22da16f4844877b0f2218cc8cc854d234a229a8b6ca7314be29ac8ed8a44916344647ff84a3060a478489285390c320ff48b68019230a2d544f491e30a9a22c28f1c54d114d478628a84f29173461435848b1917222c48edc55d23813ffe7ff918b23b5477e8ef85450a822d028efcba50a962cf28edc35323b547762e686b0a3b73ffc8ea51d9809203ac04e51d78ac215645c851d5a3a62e942a38916a3a715042a6890a97732eac2a08bb8a3a3025c1d98440a39f294c2a08a5ea39b473444d854714a147362a0854d1131462e1a9918aa35b0c44846518b86a2462a5c5c5611715462e8d885b3235a03348e65143894647427ffcfff22863ffc88c84a3224a0ec42638351238a121c2d98ecf08813ffe88c84a30a72060c8c1912507fa29c48c591c50b7a3ffa8c5c8a5239e462a7ffc4870b6607bc07a80e90d421104324839d1ffd47462608ff9213b0e2c84e51cfa39a1074015801f003644b28e6c0bd08b2472e0f785b2a38b299c2a688a4a377462c474854b122d462e2a9854d16812cfe59f854b0a9a238a59fcb3f0aa6243a5a1d18b1686154c48c518b8a9615344754893912628842a9889a9127152c2a68892a28b128c029804f098d44661a891c5237644641a9914511e1410e2a38a309d7b195c8c58ebd20853a9e1a88ea696ab0c4435848f196aa15042a388f096ab2d542a688ee846b0d4411a51c98a8a2cb28e3c311069947168dd8a3ca387150451851c1a3163af48db514386a2450a8dec551237946fe2a18a56a37746ec2a8911906a245141a991bd8a86152448251b188b246c28ddd1192373150c52d51ad884646b47de4a1f8a86287a8dbc6570d661afa8dac2572245287e2a78a1ea367150c2a48a50a28b3a9c8a291b1890e107a8a2cea7083e16cc7538423235a45128d7c0e9013946b600d8f08a34f157435f436786ce1b3288cd1a7223245fc4f148b58a9222d28d5c3410d99469e2a8835310c6187c45251a38b7e195c8a051918a9a2d9288cd119147a187c4a25119a322469c1a985510816468c24385af0b6644648d586190a4146ae804818303dd446605d80f522321a828d4c3110659469e2a8835307fa22748d388a09ef303d47bc51a7914a229c44891a50f2a1dfc84551a5a316184c44f51a386a6152444d51a1890e16ca8cfc4870b5d4676357834ca3370be417980d0a33329a432b8a60964f154c59351978a9e238a8cac54f1125))) (q (q (ReplayFast.packedGroup 6 0x33ce3fc8021002a4352659c0c31c0930d614f829d1a0930ce0f08cf9032f32cc0cb8d68983f030c05f87f90a3214542c74171889a41ca0b7c16f02e21b525f9cc1f19e52fbe6198c3517de0a6c5f94c35853a0a7c61a53258106021c6605323818202fc1b64ca1994221228e3c087010a0d8c8e353218112021c322531f8942144c27b4c43897e0efa619cbf118660a84621531d860a3e6c21e50e78762439c7f4531b805212bc962c53d258a14da564c8fb0a92245a562c54d0a9223ca461cac50a8e150c4614ac5918a154456248c7918e2b242a688c4918f151c2a088c6974f24342a68ba6a633110421e839d07fa41fa205c40b0ade14da7afc08701123d7a112c5c7044a3fa298bc5810d9147f63058e7f0c7d0a9e15391fd0bb94c562aa8fe2a627292c23b8a089f7f07f41234433886603b422c84928f671ecc2eb4437886e3efa988c26304f14c3e2c48f94a61b05040138262a617172432053098b924c1e3398640a60b076c2c750ab8c1642ac191c3230d612b7e13e8adea607139473f50ab85be42aa980c36b02850e5e1cb852f08454bfe917802ca5fb0ca419681d724aa42340a152fb8a7a4be68898536a5ef08441484f5380323d4a97ac04901454bce1d884c0a5074a0c0164f758ce61b222c5c58b0d993bd602b805900ba305239dc6c91eea1b2a38dc6b51dea1b0a1d4c38508061cec1d441e788a218bc0f3871aa5e3419428992ef80a2130296fc46b25bd198e2e48662a5db041408485388f8b194435987c4a5d7121c21c512b88aa44aa974c0d500d947e634091f90d094b9e16e82969adb116c1ef4ca98b5e03dc2d841998332065c0c98cb6833332a40cc8d6c99e733cc64252e5991633d40ca8d00a5c733c40ca8cfc99e733fc0ca8cf2a5c318bc41d52df85c61a1a60cc15302ca05a460c52dd804a0ef296dc6770516190296cc211051d4b5e0e9834b1e854b5623190aea5a741942d381d90986129c0a152d18bfe097a967c2111d2d4b3605c80cd0925446622c9118a5970ff429b52c987d6339a963c187257f005c95f52c583aa061a961c1d9028d43760af81dd19c24372960c07f00fa328a95fc02907794af6459854511594aee07980789c5707a4488459f8b3e38aa95cc20b05b2097295bc2d3060549ce08592729ec7051c0a280b91ec54ad6230839107c14ace005800f04894ac61c591aa8cc3115c33052af8ae214e2956c10302894aae0eb81468d070b84341447d888a11f2954c05304790e6635585390a7a0e648d552a788c6106a952c64d22a235ca951c473074241de34890770bad46f62208495081a10fa8a9c78d0f99439620c8536a1af44f4773900ca197454c3194fb580a6332a794c5811f6939560e481869a73067c0e48187003a3f0a635c0e51e511bce02b86f292533aac130485581e6017c0ed892890a3021c16c80d0909f11341c383c884270a4c14782130c7d213631e90d6813f03b422c8433013e006c20d484b9b5a369c26a8d38906f170c320480d8cca1902268c4d10192031405b87dd03ee203c30f880d092a20dc3f9484381ba01b241bc4772195206622a81fd0f851f9631686848daf1ab419644d190a21ffc2aa87e500ca018c0308c6b1032187c196884f0c2e18743578307109a212c41b84fb0b76210c35b83c709a21b5c3c685ef199a1924364885498d71f9406480b700ca018402f861f106e125472a8d5f182a0fc40b083f51ab2339c6358d609cab1f9430f80c9016e125441b8617109a187400f801321ca0f1c1df8e5510851b6e0fe86db223538ee2aa8e3a8137026c21f48f1a37a23c28acc63d22b14a8608190eca06300ac81850b9872e42e27d9c2d71f653b862f6904b1dc209223e1c5ed0f8642ea94fc5770b654a7604984089d1f01447478128a5371b2494cc2e30d994a5e0ab84daa52b19fc365529380a20eea778c0f71de13f4e175837e8cdf19bc7e952918ae216ca0d8c04d00a206c2947c6411bf2182a946c083011210fa945c085011214f2944c3051f3610e2943c13d09ee384427a5285827a0cb2941d223229538160428089017e3cd464e46fd8e061bf48534df18c3637c2571cae31c0a0df46db52698d5a0caa8ebc25306e53af60ed83729be70dcc1954ba58946129c7584b87a3ae2e1c5d24df186ae25526f1c56d2011287e50f8a310a8a286a0d2c4a30a7a06942634ddd87fe3af26edc46d07ed2d961d784a5098d198e331864096832d045b2854b16592d062a4854f1681333e65e8df0998332f46f88cc10542376a665c08924d132fe65f8df3199e0a7c6f14cbf997e0a6c1508cca997f32fc14e8ddca503488c93c527f9e6614ec93ec45d0b2949ee05a80c105f548860be9220a4f312a43585271819e49c293bc2d105ae190293ac2d1051d49ce0e881429dfb032c77e5271817a0bea937c205052943e687c8161029e3062936c1d102160502935c1d31d6149a61c5802ca4cf10842e2838b0bd14996067828e9c77113c71d52638c5e0a0a930c3970835497e196832903ae050a8f5ce0d229647aa906c0b92419497616f825ea0b7416c29e524f85c61a2a708c46707b5276e92789da9c1b0c2435842a584fa0a92627cc4f1c1a0f9c708525ba35614f292cc17b0a71495e91186b095130d7c5445255865a494e08786b0a4a302ec05c8372a49f2f9413e8ad4a49b) (ReplayFast.packedGroup 6 0x11fe02f80ef210631f403a8c79220e09dc63f82c503fa0734121870f1dca405c31687130ede11fc647862f190e02241828e7f01a2185c2858f491cfe3a24254852709960c142f58c8f15ba30ac63986ff18ea3dbc64684f5038a14942cc856481cb039463d826f0c024052072c46108b6119c221805f01de073423f8c8f01ca133463f40e5859a03bc03a8c7903fa016c6438081191a3224072868f1e92320c81682430e1e1c5c388874d0eb61cfc881855b1ce511fe171910b08d2009406842d9866e05e209ccc8f0d1e112c07285eb0576033c2658ddf18e601640e1800718f60b643038c7d209e1dc432d865f0c5e1af46438c8d203a139423f400783860164003873f1daa1c44006824a800f001c00481389bbf0f549974b1f80fe0804862447f87aa09ec2858c8f099617ac03f82bb017613c42b6853318e631d402c81bd163e31fc23f924323563224316868f01ca377a23fc5eb0a6631d458f8c7f1ff2322c03f82bb0176109423f8c891cd6184c87b4b1f85760b4c63d865984021bfa23fc1bd00b21a3c07286590a2211fa37fc24b0dfe429a32cc68f228d142e64780bb0896115422b8451191232146468c8709ca322c98584e51d123fbc2b685811cd6184c58f8659162e2f1c2858b74a69f31cc64580bb02b24d367378be8a697011c8158be8a69331cc9a3c3271901494e0869252a13f07fc84f4ec59d8a01b20a4c4cb09aa05227dbc1c5038206ec6398c751f6e31da9a2c4f11919399e2248e66a68718b414b53418c0240541ed533f80be03c4068533d87d60fb464485a719154cde03f82c70e7d3c8615f82c518fe3c8463e501b9da6406a780c16b1e014c368798e749e033c046454f9783b2050a78ac74b18ee0f8c6418f971ceb0df463f475583fa0afc223805d01ca02f42358465191a321c0408e7518ee06ec2d087790eaa3c541f190f519053c56223847b21ea40b273ac74b1cea1d0476082428e431d2c63f80e5006601b43718ecd0e4231ec15f90ea8e431d2c63f80e5006601b4375875b0dd21cac371873d08861c842f5932d191e11ac2328c8d190e020442784cb09aa31cc9869273064e31d464081bf1e294cb663f80e505864ce4347905305da0a6c63e4721888603947868c8708ca323c347855f8abe12020a4c14918e50116266804518fd133613b9106808b03bc87a8c830706011472f80710e423222022c0ef21ea320c266804518f24cb463d826f00f14cb699685ed0e823b0485e4f0ba1e631fa266c0ef09961334639933721ea0e0c64144cd89aa133464690f308ba31fc7858c88a66f03bc0e58143002e397c0388c890e4209dc63f4e75870e113442783cb1cea323c2f68c7b04de441a73ac4cb266e133463981cb2679133626584cd09aa322c6468f490b5239d47fa851ca67b03bc0a192732126005c63a82d705c60b741708e5f18fe320463e8c7b191203941008e44a66f132c066846b191a13546398143002e39c2999c0df00d908ee101823a9e173d2464183830e42441a3a5c3eb07c62fa47a48c828e434ccc99b8be88abf0fac22a87a11e1a0f3c7858c870abe1d2c646428385920a0c390865aa677118c1cb4dd180fe374299ad2b91d162fa295cc0e5059a44661f5912aa1ff10c488c50fd85361e627d7c43119053dbe2998e88848b0afc12290ef040231e474c8c7c8f37055c639474b888e3ebc3cd874b1dc61d541e58c6b0702003c1c184251ede320a7d7c2c30d1e0394223865b0cbe18b435d8faf07963b8c3ac84810b3243f463a81bf037a320463982df064e43fa7d7c1b3070239f42998c75037e06f46408c7305be0c9c1ba4f6f88c60224161868f088e4b548d585330c5a31d47d781bf036a06f463c8c8118ee31cc95c8c7b0bda196c7b7824aa57301840d9868f01ca0b7c19380d101de2fa499b8729257231f2785c00b05861a3c072844700ba1be4785875b26694ce663f9337858603941f5912b18f61a3c223826918f200cc03686eb0eb631ac99ac54b09014cce137827518f631e440c83e319063d24998c37d18ed4cbe167844b07b20f6c26584f109d217ac6468c8b0d7a071c32f85690ede1e7256ec0ef00ea01e4737801700363cf42748c8b098a13c464684ef1fda4cc456e932f07b52b7664183d708b610ec2158c8907de2b72998c4e9191613c464684ef08c20c14997c61721ee3aec54386bd19020c943df532d8bda0e0c22a83d09e4f3c9c27d4c6d81a219bc7ca845d0d4131866368c6107d638d2636c3e307ce31b2995c8e31673151c59c496593120d7c4b24a9186be2a42549c35f152548d627086b09a8f13ac7554c0f981e30b40ab8d40981f05ac6074c9782d63092560d2351581324e649829f0536325a649cc93053a351a69ed223065521fe43f811b134934b60b281571a7910ae9958d2d08563222995c42f084e321a78ac2c10de511f606f8f1508f94ca62bd8f948eaf109c23e862f0eae1d34201447d884e11f2993c32b03a60452972c38b077d2a3e1af8a8ea1bb15242a6886ca1b307a40f08872a1ab164c65980d0a0e704440c34f13936e15444404e0599c2437486c4d69877e0e2c21e4b298aa2154c5944ca3a6421aac945482d84fa02240418087010a02346638ca307fe05cc41648479e264b9241fc3b1251920f6423883f0a8220f2423c5450a96211a682c1430655)) (q (ReplayFast.packedGroup 6 0x1c1c6468af90bda0f746424af98d7a09ac63d8011004e198431690c11b7e31f2383c26b18f6042c63a807d037e18140148f910e0732142f691088c0b0434085845708aa11446468c85190e3a3495a453f8bd6323c0858c75037e09ac63d810f021a004401386b10b92430463e8dd105970434085802908ae112c22a8c8d191232147468e5a84d701cc1658327190209ac12b837706f231fc7bf8c7684d7181464282cb064e320409e810b18ea043c00e802100e609ac06980df01a2322422c845f08ba321c29f8c8f191a1b4429686bd1e3e2e22135c02704be1814642810b18ea0b2c1938c81037e01f400887031912111c1bb837918fe31dc828826b0e9631e45f480330de51c0e0858c7505960c9c6408605190a009c12f8703191e007401080731de2117c63b80d101e605945f4470380ba06fc03e8011003a0084039845501661c143b7870319121c1c06887b7a04a03e473a8c768e0f322422a81bf01fa116422e8c87191a14b435e81770a9a159a381c26f17d209b499c4605821631d416583271902043408786b1027a00a4013860704be3dbc95a83e1191e321c22d84671912323429f86d11bbe14b435e8bb50c3e2eda2d0c6070d610b3e203833326850b2e087810d004e0394131425d84d231e2072c5fb0d61004615d80e5191e009c008825d0bfe098a12ec0e5191e00442ff80110576009c12f826d18fe0b04640832718e6055c99741fd8066413463c40e5858631fc00882bb004e0394136825c81cb0b3c6408011064e02c6639815701c902b61f58f1517d102ae30286b081530d4474a834c802331ec16582c5190231f419f8c7b057e31fc03980210576004499f8be90596320400e904118ee0b1463e82cd191e009c14b836d062a1bfc0879102802331ec1658c81057601cc0088373058a31f4165833f190100461668c8f08ca321c2348c85070e11ac646801d15f232241628c7d057e31fc1658c81016202b405580a9057603f401386bb0cf20a4414b82a906660d2c63c8c7503fa14b485487030e0e00443b980330ace2fa42d087b695f30b34647807308be3c8237fc63b0d611b76265859d0b42322c63b84e9008a32145f483eb109d0b262328639209108367808d47191a083410792351916082c015801907b6323c63e82c900fe037c05e8461190e191c31785630dfe2fa22b1c59d0896015c1fa8b031d763eb45898b1915f212042b186dc9e0300ac1ee4e4580b6080403f80df1c8a3ae463a8711208e4cdc64681c318e6042c78050c585a24312841c0f9218d3d560228f0b82d62fa2733c3eb01be0b2473381c70376320463b82d51e1644ac1368c7a9e1701cc7bf4e6787d6037c22a805d059201fc3bc86e31cce3c2c2f68c7b20a231e4019806c9e1701fc164845501be0fac36c4e6781be0fac2f586d88cbf0b24931450b808a4c3463b40738a1632340ec8c7321062fa40228c7700e6321406680b902aa39bc645801b1ea9142e8418be90cbe322406f8073190a142c63d81b3019a02e422480751cde31e400d83db0bd6399c8778f0a9ccf197c64480df00e632142858c7b019a020403e80a9190e31d41c881d103a631cc640800709960f62071c4e918e5037e06f80e326811ede0228c7680e7142c63d807318e6075c64082cb0cbe32240e58c7701c61edc5f483eb088e1b4c2f68c8f0cbe32240398c73039631dc07181d118ea01f40d9850b18f6016c0eb8c810596076464687b717d20fac733868d019a032c2f586cd0d111ede2858c7b00b6197c644807318e6072c63b80e3088e074463a807d0366075c64082cb0e7e1c443db4e8587c63a123dbc50b18f602e403a911b18f101ce3db807281cb03945f447b78cbe3224223850b18f601140e481cf039a2fa463a8c8d1902037c26a87b68cbf420c5f4804518ee142c63d865f18fe0afc07090ea8cbf032c32f50eba1062fa47a58c79008a31dc2858c7b02a631cc0eb81d103b243ac6408c75191a1c4403e904726ab114c9aa8c84a1d7142c8758c7aa6ab115c2279353991e321c1c8910aa18b0aa4782450ba18a31dc02281cb0a1543168628165265d4d4606680b90929037607080dd268331dc0228be8a65f09bc5f451479906398c64250c5a18a451a985c60104bd451e8418be88a17142c639510382a231ca862c0b900f1420e0b28c7703961e6a827c45508ae11446428c8d2606321a17fc2a905fd3d867b08c82872f19041cb4f6f88d20f82797c0f51e5d10060bb855308012b76170826f04da09a42ff8be918fe31e40198add190a0fac99986e30e323dbc066901d8e4240560b28c769edf31fc17086850c5a405c63e8e490a1631cc792c3271ce70ddc6404add806617fc23684690b222b74641862d07e24ccc37187190e72405c63e8f25190e10ac22283850805377e347826d18fd2b7617084690d091c4e00c825e8cbf09dc78340e5808a01ce0a98c76808b0394642804500e6320223fc2d71dfd039607780e518f609bc9a0801b00e1039688380e508fe3202039c47f220d01160228c8f0cbe31ec883827504ee31e463f807308be1d54644465f81de197c37fc26f00e1197e137801905be097c30085ff190a011464740e581ca01ca2b2c305190d156e1ed83891905142e0ab8be8899b442c647447f84ee0ddc63f407381de017c0e6847f190a011464782e300e5) (ReplayFast.packedGroup 6 0x37400e80cf00fa004407e80290e1e1c4477287010e7e0a140bc844d0c5a0792122c0a5191e043c086905e814b029c0528c7f05a20b4c63e8c7b048a1c3c13585eb1b7d09ae122870f014e029463f82d318f60b4463e826b0f5a3212135c0a7019e3cea122c10b18ea029c0528c7f05aa32041688c7d066e0b4c63d8201003a033c00880fd00523b94380828502f218b431781e58a4e108c64340a5814e029463d82df1ce5029606e80a5191a115c00e810b18ea01f400881e5190a17b43e041e5814e033c087810d00521efa0bbc6ef0de617ac01a855a814b00a4052844b08aa32242008c84814b016c06e801d014e042c63a807d021e043400880290dee3b040528c81003a042c63a807d014e033c0148f590e05029606782db18fa080485d81771909007605380cf0176042c63a810f021a0044014801d004201cc05281c1036a06fc6468c77190239e4022904105be323c5f48c7f18f605dc642912b25720fb46448ee9191505de2788e8307c1029e0858c75005205dc1678c85014e07047ac8c8c814f008400e807302ee03441658c77204a07946478f2f18fe112c06980a7190209ac63d810b18ea01f41ba82448597079464782cb05b110062788e5a86eb0b3c642817700523d9a16cc10b18ea06d40bb82cf190a00a47b3826b18f6042c63a807d0022008400e807302ee034406987c0859f07946478021003a01cc0bb80d101a609ac63d810b18ea01f400885ed08aa0b3c63b81b50f810b3e0698045204a1d2c8958be883cb008400e807302ee034406980a7190209ac63d805b021631d403e810f021a004401481e5080218b43028c8705b21984358863b06ea31f409e82011d721c3c3888ee50e9a1cfc1428175059d0b66086810f0802181464385eb1f520b64642440183ca05dc0538c81021e043482f924e85b3008400e807302ee0344069826b18f6042c63a8011089a0b640da8c77008a40943a586d317d10b6603e87c083cb008400e807302ee034406980a7190209ac63d805b021631d403e810f021a004407e8029004e1aec36386b1191a07040f28c87089e14b405986f70df21c143b78ec10e2a42a42b5833309960b3c14b8eb918f90b3e31685c9080e3dbc1c38c8483cb18e43dc417784d631ec0f2817718fa110c0858c75059e32142338c8d03823dea167c2d9191209ac63d81e502ee31f4221805b021631d403e801101fa0b3c647846b08ca323464381c10a5a0e1c05986f90e0a1c5420042cf8402110c0858c750022005c85d85ed0e2e37443a181c1059e32341c3852b88c6321a16cc1e502ee31f422180bd014e32041358c7b021631d4008802108b63d1c22e8c85191e32342f681c11ba1079603980df191207945f480db18ee3ba47aa8c8a83cb037c644804518ee03848418c7e82ef110c1358c7b021631d40088177038206d46468c7708d6119c22e8045191e32146448be90bda1d2c3694177888609ac63d805b021631d403e8011002e02cc37b873f0df21c147608ee30e2a05dc64781e508c211646428c890bda0b3c00790ba859f02f43d0934c83cb042c63a807d0022110c1358c7b00b602cc38286f90e2a05dc647873f1dc602f407e8017004e321c0f28297066642a4646846708ba321464485ed1e1a4d320f2cc87191e110c03e801100b61be438a873f1dc61bdc3b8862d1fca07942968c8d08ce11746428c890bda0e1c32d83cb08e6100a0f2c4430052005c2038405070a10941de8c8282ef110c07e802708d211ac2328c85191a321c29690a9070e0b3a053c26b18f6016c0858c7500fa004407e8027037e029c0f2853f0e0a0b64221846908d6119437c8c85191a321c38a852d21520e1c19b8177080d0b66053810f021a417c010801d00e6034429f8705014e07940858c75037e09ac63d810f021a03f401480270cc21bfc2958c870f3a430473e8c7d0a4e0b62295c029014e07940858c75037e09ac63d810d021e008400e807301a2198429f870501fa009c3a890c118fa0cdc29581788ea3016c31686b10c761d4237fc0a703ca042c63a826b18f600a4086810f0042007403980d10cc214fc38280fd004e323457c8c8721520cdc63e86ff21812be663a879d0f7314e4211479d80b618b431e8751a44e31f2330c661191a114c2278c85190e0b267b782c90d6119863838c85088e3224330844d190d1986330848b20d61ac2383c4f11edd14fe05381e5021631d40df826b18f6016c03e810f021a004401480b30a7e32343838447088a321464384f11f524ad2383c029021a043c053810b18ea06fc03e801104d631ec02d81e50166008400e80730886034429f8c8d191240947958c7706f631fa330c6850c0b18e4358453f88a632147d48f9283cb0074010807301a6037c068845f1911029e0858c75037e09ac63d801101fa0074010802700e6323c29f80d301be0344644845b08ba11646428c8d190e17b435e852d014e1e743a886610f7205de31690c118f9029e06f8c8908ba323422c8c870a5a029c382876f02ee159c0c8859903ca3a1c63b453f991e042c63a81bf04d631ec02d807d002214fc30286f701661cfc760876f1dc61c1c2658af9190a17b41e8800f04952be6265810b18ea06fc01484f109d2323464586bd0ad23e6c6444707821631d403e8011037e09ac63d805b0c0a1bdc3b88ec10052)))) (q (q (q (ReplayFast.packedGroup 6 0x180410640e38216322463f80db00ca038c2858be900e60aac63c82b318fa36fc3878ee505fe0b14643808901a20b5c16a8c8f1902112c72242c5855631e41598c7d18fe038c6df870f1dca0bfc162810b1912036c032850b17d201cc1fe84451c8a320416a80d10fd217e42fe8647191e18bc3f542ff84020b1463f80db019e11842348c87191e3b2432f42b3858a042c6448c7f01b601942858be900e63c74159910d08c21a346418c87006a0fc423e42ab8216322463f80db00ca038c03982aa858b042c6448c7f01b60194071807304e609b463c8c7b05570aac3718ecd213e42f463e8c8f08d23c72155c50b17d200cc008807326660fd4154c157099e322a085cc7f01b6142c5f4869f08b614fa06fc16b1915036e06f869f01b631ec13692b681b7037c34f810b190a142c5f480db190e0a0c64183e7190a042c06f869f01b6321c1418c830706156c1558c8e850710c424940db990a037c2ad8c8f0d3e042c2858be9070e0a0c06d8c7705520aae22a87c31032080463c90c518f90aa62858be907da12542d68c8a8507020406f855b191e0b3464284550d3e042c071850b17d21b4c1f6849519164cf42d68c8d18ee06ec3e040df821632142858be900e6322406f83eb055631f40438f1718f60a0c15442ab84f60aac6438c850a162fa464483eb021601cc1628c7b04da433c2b58f170c8e4b8464742c581c6142c5f48f0d0e823b046df42ab990a3224223850b17d20fac06f810b01c601cc0448f1718f60aac15482c518f90aa6071850b17d20b4418082a9079631e2162c2c50da50ace16882fe8557042c03980891e2e31ec6448c8505071a6c64782cd0a162fa406f91188217038c642810b24e20a64071810b0886033c2858be908fe3c1c1818c8f19121a3415582b318fa31e40ff8e6705063234317852a8217033c06480c30a162fa4039827304da31e463d80330216323c85e87171d9a1d0c37184d319123cac22c8c8d190e1e8c825840118e5134e1f593328217142c5f4855b1912037c1f583ca81c7142c5f4810b18f6038c1398c790066134c64285ed191e156c7d98c8905320fac99986e50e124112269c5eb09a6322481b8e63060a10fa269c50b17d2038c1398c790066042c63d85eb09a6110c233846108d232346438c8f059a10ac641838907ba15fc27783f5191613a43cd44ef8102037c2858be9002201cc99986f30dc607140e081c70e7a31cc63a8c8109de1b742748eb10692130c85b86b1084a17841dc442b88da0fc4215847d070a4ccc32586e30e72100a269c50b17d2038c1398c790066042c63d85eb00e6164464183f126661b8c766911b19020b541ba44cfa17e31ca071c10b18f617ac23f8c8f0bda321418280e3191240dc731843e81c7038c16882ab05f50ea61fa859d1f124cca071c0df08fe323c0858c7b0bda32142f58305190e114404082cd0a162fa463e82010c5e0ea464183890b220f747089271191a0a64321865f0ac61c7c64590a501c50ea6317846d08a200d41f8842b070a0ea43ab85d51eb50dd603280d1004a0f6a085c26d05a60dd42f5826d20a631f403984cf191e0b4c848810b190a142c5f490cf07d6399c64684630c8a321c317826d12e5133e13682d31dfd042e169850b17d2083408543cb9f7e00cc76243359d56097a078d34518e502b614d82ec80f303c403c40a7802201cc0a14045990a31ec0538c79066a323c95c8be9008a4cc2053c2bf00ba037c22180bd266a323c232846b190e323404080ad07961bdc3bc8ec10dc6029c03a8be8879706ec0e28c7718e601142008be9109e1d043a18ec10dd6029a19ac2bf05ce1194643846b191a02b404080df0886033c039875517d200cc39086f3041706ec63b4149991e1194643846b191a02b41c3808103f6017406f8443002201cc1208203041631e463e82bd0536115c37b873f05021c7c771901707920f2c318814909a6133c26a8fc118e60cd49a344579f6e07140e39348841b115c234826d041a4c2a22bc70700e6115a036c07308ce01b4169870708ad01b6809846718fe01b41f084f1205501b61c48c83006a0e44643901319160fd423380df00da11f43478c8f05c21c0a383c0f520291c160a18c728acb0afc3738711014913361c480dd09021a3c26640fd990600d41fa80fd08fa1592381c6eb0eb61b8c39c84450b22320c816803508fa0e1463584030d1a1f9464746ff87da0fcc8a346ef8b8617a2330c03305860374895806d18f61b8c031871900e60b0c80b912b18fa214463d46058bfa16448858621072a17a22b5c2e10bfe42422adc55b08da1edc63f856b19160df47aa8c768ad71a6422f849518fe16b4998455b8d32117c07c908317d214fe24a816b191616b480a445784da4242200c01100e63dc21bacf0719110b667588c74859f17fc34442cb8c7a4b9a164c5ed04d73f1495983d0848b11740f2c5a70b1d004600880b08217116c64440fd8d1a1a3c7a68c8e814f016c03640a59086016e0018242803b119c2308c8d0a5a321a008c01101fa00a4085810d021e31d403e80a7003a029464782d705c60b741708c7f190231f463d80dd066e016c12281e5190a1c1c64682c9190e42a42278eca83cb029c0528c8f05c231ec16e8c7d1d72029c0528c8f05c231ec02d810b18ea0b8c64082dd18fa0cdc10082d718fe) (ReplayFast.packedGroup 6 0x3214004800708ce32340e28c73028600240228c85000e119c64681c518e60f5c00e4007801a001c64480af008a321403280db006631ec15f850b17d201cc01a86e31d9a3ae4121824918fa000c2f58087256a3cfc0688c8719060b742158c8e806b00340038c89008a32142858be900da3d82006c045190a142c5f4800d09d2037a006c50b17d200cc63d8007191201cc0228c8500ca0034640901f18fa00d42f58dbf1d9a1b8c0368c83001231cc0de81c518ea323404284e501a24d2c9a74035801a3204004800719120114642850b17d2036c00e8c73038a32342728c8b0b2203f200ec007191202bc0228c85006631ec06d80dd0a162fa427484f1191632341fa859d060a1594643875908f61334816400d8012011464281c3038e03c2004c007191202bc06d803318f60afc2858be901ba0034641803507e201b437986e300123b34121400d829231f40438007191202bc0228c8500ca036c0198c7b057e142c5f480dd00ae01cc1c4800d0e7e02046438461203e034464082dd003a04e473f401d808a32140408c8708c21642006c14918fa021c0038c89008a321403280db00e600341ed901f01a20f6464082dd027100363888045190a11846438081001a0f742f5810a801b142c5f4805701b60374057803318f60afc0228c8508c2321c04086f10e02052463e8073015a32040ba86bb1fbe0ccc1a5824318ea003400e817882eb132c06d803318f60afc06e850b17d2015c0578045190a118464380810df21cc43b98007191211a4647868f1d6e0a642338c8d019e052463e85690cba322c31684e125ed052605780db006631ec06e8f7a80db00d41f89332800f156c0228c8508b601940198c7b00e60524036901f18fa001c3a787111d71001e0228c8508b605d42f583db070235b40038c87191e01cc032814900da407c63e862f015e00443dd84030a4e10947ab8177191a06ec0e08c7718ea06840c4417789e216ac6554175800e321c6478045190a116c0398065029201b480f8c7d0c5e00cc63d8201015e036c15f80111b7e1c3c38b8ee50e9a1cc4142865b06661a342498425080a149c0ba82d88293001c64380810216036c0198c7b057e03740038c870102142c5f480af008a321422d817700e617ac6b686ff191613a463981511dd231da085c0af01b600cc63d82bf01ba1f02036cc8108b601cc0e181c7037231cc6468c771eba13c473685ab1d5e1652003c045190a0c142f5806d190201146428e7f015e036c06e803318f60afc265800718e613a4071cc8b0a163c2a036c045190a0e4422d80af00ca142c5f480db006631ec06e8073203e31f472d83050bd601b46df8b1f19063b3401a86e310860fcc64584e9260631cc0e28c8c815f142c5f480af205602bc6398443008a3214032850b17d201cc8278c8f01c63234224844f1912321c76b830502a219b479c8c7681c7413c6478045190a13942fe9038815f0114642801100e6050c2789355191901160088073008a02bc071404582160114644850b17d2036c06e803318f60afc02d855b191e1b4c1f38c8304921c5c39881491dc2321c22c90ff050618b47c14149802201cc26581370e09042e008807301c702c47b880e280b717b402d40e3821611342298c8701c63232085c0451912036c0198c7b057e0374164805a81c70114644845d0a162fa407183e7267a3ebc24840e3808a322406d803318f60afc2858be901ba44ac02dc55b191d01161e280db006631ec15f850b17d2037403992b9008a0fac2238c8f01c631f404382dd01a20184639810b0fa2015c39f86f30e22016a085c1c302923202071c03318f6142c5f480db057e111c06e83eb0da617ac95c8c8f078a011410080e319020b8c085814918e63e3c042808918ea321c0e08387191a1b1c92785650c5a1c743a7828502ea101a0a4c2e300e606f40db8c7518ee021487480d0821700cc63d820100fe111c2858be901b60afc06e80571d85038e0198c7b040201fc223850b17d2036c15f80dd00ae3b0c223850b17d20fac06d803318f60afc0088073038631cc12187171d9a1b8c42180050286132c7cf403380660b7c64080ad86ee036a036c2830cc643fa019c06300e600cc6448ed7190e02b40368c84815b00cc644806300e6116c06880250c023e6a036c0331912018c06d807307fa01b4646845d10a2034463e855b191e18bc056855b191e117406d850b17d2125499e866104ba1f8a056c55b18fa037434687290c8631e413487ea80db00cc644850b17d201b41f68c8b0a162fa40398ee9202901b622680810066322406d80dd0a162fa42ad8c8f0586115c36c86f30bd607f2019c0db05ce142c5f4806d190a02b42f585ff191e4ce4161868f01c603742858be909a600bc002803500661e846418c790e82179c101872b04720a6417640e38d1e111c2858be907d6037437186eb0e7a1d6c2af40ad80da321406d82e70a162fa4039904d18f200cc26986e90e564cb4056825f02924242056c06d190a036c173904d18f2142c5f4803309a61ba4395932d191e037456e868d015a038c63e40ad857a02b2071c06301b60b9c2858be900e64074428406d81b603742858be9002201cc30090b100da31e464680330892038c647868f07520aa2071c60100e611a41ba40db8a162fa463f80db021632240718c7b05a6)) (q (ReplayFast.packedGroup 6 0xd4c8aa84771c961e943d887af1ca21cdc3bb8ead1fa61694073835d0aaa1b345404695821a22c233ec5851f291986328850c8a17148c7fc450384b2085209bc10d0a92298a086c9510a0629fc09b85550d4629f40868a490a2e15dc30b85b7150229d423687c4821b284c53f81370aaa132c086850b150215c452b849d0cc229d435b83c70c3a29b42dd85091dd63a944f783070ece1e3419682410be5198630b8a7e8a1729fc30b8a1314fe04dc2aa86a314fa29d41e3855b0c3a29b2281c1370b5219f226cc5190985043609b81d9028604340878a7f026e448451c8a4909b21ad428544d994fe448451c8a490a0619f424d8133026e15543518a7d09fa13648d2876914ea1f3c5b9850b8a162a02281ca6d149229fc09b91211472126c09985550d62140c2dc84d90ec6284c3be8ffa8a1715c48df449784a6095c342413794fe19f409b86611502146428b8a390d4629f4509849714da0e8c28586d8892f292435a855111420d4c1ac8a01135e0d7c17584970ca2183c53a44978d82125c34a467d8d7229fa09bc46d0cfa28e42d7851914fd04d609b81350da919f633e8a7f06b226bc3518a7d08da16cc3308a8103ba0d4c500835f1fa61ccc72892250db329d430b89508da7074c0c546618da620244058a7f0a321b3494d8a390cc2153c513920906d627ba330c6d314fe146451c86cd0b661b7436c86608dbb1b4c53f851914724a6c404880b1fb219f236cc0bd231607347b5843c8da71b344058809195216c42d786c90d4f117c00446a394fe1a3630f89508cfb1544450466d809a3c22333c4a503764812330c54f144d197e2dd85ee81c7038c71f465d894645147a8465b8ae21b22318cca9092616ba2fec31f025517d61dc859d877e013421e45958b2a2f7c32b8be28b2b19343288bdc8aff2f845f3864b17c915ae20783ad087d15a62c192588acb0ca4980832c8ac717242e682968abf104c97d84b10252014402490808ab716ec5b99153199914fe3269151211114ae322863f05ba1a22286d0690d21142e32880da89df14348f88ae70a122d421ebc4bf07ad13960288c4285430a846498c9489c3128c3fc90650a2615b46f18fad25e2041481490ff09ea16d47a28e4f09e60c44888830481bb03744d1433586560cb416f8334899f0b7c13140dd81ba0d5c78940dd899e146406e44cf824622042a689b8899b12ec35c448183e6381223fc2f708fb4a6c7e3447b861247aa230c58109523f8a22bc0570d563faa073ca4914020d7c07344559c7a1912202c445085210121d3c3a715d20e84595415582a205545fd444f89ce4b0a157c1bb0ba63a6c00c8126806b170c02b86ef2102081402582af0069112e2bd84438cfa1b22215c6b70ec21e1c351420188c60802203cceb181605446804403830e06340ea85368803317c2148c5c879732646ad43a987520f2c4bc43d780a245941df42a18116324c6a282a11a9100ee0188039007630da1e8cfa107b10f3e00c802702510f3605d8f7687971a9c1d4839f12e10f260288f64875325a43534391809a3d921c1cee721110e0678786cc86eb075c16f836c8667362c657829f1b290bfe22c841a82e302040b841f5816a02fc0fa42ed84fa45b2173c10922c50b6697c8f3285933e841ee42c5896212bc72c42c3a626290a159cb87179d0aae2b99258855300ac147829505ba4402148c4131ef90a1e2e88056850b009c00b82388507483c2ec426b8cca1b2a12ec6690ccd092e3558233076e17a2124c3b3098d090e3c1874907f108361a7837284170d3c92842018716108a0fec2eb1fa61cd434941c78aa2233a0ddc0290036049a0dcca31023622620dbc08908c640ea0c4c18919d2058460b4189829e055c60441778aae2e6a0bacb830aba2e820b3cba3170a2ed20b1c029083505260ea91f4827304e46a18157185d04e60b281531835042e357832a81fb0f1c2fa40f18196097a071cc6107e2319a06fc5c90b86188206ec6b91379036e2dd9076800b018c00240b18dda1b8c393879f25d211cc17640af81f239aa056cc19181d029e25092f2814b192c34840738a46130a036c2870c89016e01685d1051a015e2098644808b07841758da91b5e18bc6cd4035813a02ec0768e91052100ce5648551232100760168e4d2409004621c843f001f03b404e400d8d5a0ca2005d0f902b605ac0b1400985c640fa003c6810d1211943224001800202c2002c20320350006003850b17d21c1c0538001190a13a4645850b17d200241fa8005191100260538001190a13c464684e91916142c5f48c7f001631ec00380d30aca1d640028c890892167423d8481099a40b43479352800b029c0008c8509d2322c2858be9000e03dc0b38c76800331fc0058c7b057e029c26580010dc61cf476680050012016c125800f0799002605384cb00021b8c39e800518fe002c63d82bf1d9a322422383c9001e090a002c0010dc631fc0058c7b057e029c265850b17d20fac1f68c891916016c27380091919000663f800b18f6029c2658001191a139c0714001857e142c5f4800708a600040dd8c77204a1d2c26980a5000a3e7c38b4001800e034c2858be900ae09ac02d8c8907d63d3c00084d2801731fc03980111e4a0502004c4530e7a001c069850b17d2015c1e783d107d6002c812820b0ef1001e0088073008a) (ReplayFast.packedGroup 6 0x5be45e8547156105560e683808233020c15c410786e60b548bd410188b60dc207fc5770ea103869098a3e81b332d43ed403186aa0d6404c803120da13f43a1874e81631ab4355813d0229023e1ac8eec80fb19dc7dd405d82160b7c88f403d8182488c01e403f8d8a22a201ecebf1a7900c604c835906aa0d4414c87330eaa1cfc35d803d03a241947cc81271da206ec01380210206041c082803f1a6e00c421b805d195a066c6b8403180b23e640e884a10b5e16dc6c385790aea0f3483d8fc306e640f406980ef195a36046be8c210582070c01881931b0a42bc212808f01b2111c6c48d831f520f6a01fc03d20ca0d641aa81d1024e041c0818ed10e661cfc35d875501320a6401f805d00fa128484685f909ed01f62d7857520ca074409381031f32164498f405d9cc213d201fd06503a2049c083810300423e6425085b10b6e15e472e86f5086e00fc731922f0b823b742129209057601746a08dcd185a32ec02c81bd0eae41d202ec19502aa327a01fd06503a2049c081931e807b1cfc35d87550e6602641ac835506a20a6409581790af215d40c580b100c213c401e8cf51a5601f402e80ff0b6e211c680809f05620adc15a8437036a34bc6898d071a2e349c2268387057a07fc01f80e102de0a0207fc05d06a20d640c58cf500c20a641e685ab03de39ec7e183731a62034c07a8c0b19a600042238d17006206fc1608193011e06cc697403d86a20d640c5835502561aec29681b902e6360c01e83cd1f86079c1b98cd2807b01741a8835506b214b40dc81730fae062c09585b7108e027c15882b7056a03b406882bb1ae236146be8d7b1aee038401e81ff03be04640b840b186a202641ac81790af2062c1aa812b0e7e1aec3aa8733099602c4928837305aa07bc15d82e30b6e211c04f80ff0a5a0dec0b981b881ff340467a8ceb1a2e34d4697807d036a040407084511da902c61a8809906b205e42bc818b0aea0d54095873f0d761d5439984cb053203fc2db81ef01a603bc07480f519a6079c67a8ceb1a2e34c46058001058200c485386fb0161079e1af852c8367109421790af1a4d064e214844481ff0d4404c835903160d540958e61108e020c04f82b1056e0ad421b80ed0366034407f82e10326340467a8d1f19d634d46838d2f1a2601640ff81e683270dec0c98db71b3e0cdc29640ff858e03fc1bdcd71029634da07fc07d032603fc6a08db71b9a36446e08d9900b20e1401e86da858f340468f837b1a2d06ce095805f0faa101a0bcc35506b21cfc3aa873301320d4438a85b10ea2072c09581791a6e053c67a41798b621d440e584f9039a06cc2d7812b099605e40b981b906be347a0bcc52d1a3e33ac16381010dfa05e2296c11b13f10b1e6998ceb0d7a14b469a8d2f22b239947448411013e344c98e82c70bd6182432c8d088eaf11342288dc7212e375a222c445011d1cfe3aa809906aa1d5c2bb873e8eaf1d54399809906b20d542d88751039a162c39f47558e660d641aa874e8ea332a40f785b08e9f1ae445244f5894213d23a1c54714b51cce289851706aa1d0c399474b8a8e2eda3a1c55114791cfe2a38a5c8e67145c393c35906aa229238ac359195244ec2d8409986b20d443938de31c9e15b404c84a906aa27cc4aa84fb210e1cfc12b87148e53229408d8a3c8e4f0d541ac809923891c7e0f489168e2b1c5419746c586be22fa04cc35906a2160c38b80988b0712a46f1856d0a2e1c7a04cc35901320c667568b2481330d441aa83590d7214543818517025607cc04c861d0e8502661a8835506b21ae4362851703e61454095870321361ba4254874b0c2e421c2aa85830ffe1cf43938f33013238140208e8b04de0ae410885d30e661ac400b831881334a2c1a880990e511d2e28b81f30a2a04ac3818743818e381239ed0731d3a061a362c5170a2a426c254928b06b20d447f18feb082615542c19073030e1ffc35880170b863d948408e9105620254321825d092908a68c486c4818f010485a92bb088102661a880c706b21ba420992230e7a026411482b88b43168419847178952160498b90550e2e1d0429b84651c9e180c27d47418952160438f90548e7f1684196473d9fbe44dc19747398d9a074c1c04733857209e414b80bb1cdd1cc6136913705711cae95f92c48e530cb419591d706691c9e17782f521a91c860f488d08e3f393c27a471d9c92098c17088368e3341ac29b47178952160482a86cd0d621c560e990728e0f1c0c84347059bc615b472a85b28e07139c72790088dff2a4455c46f99bc615b48b546f78cca4c5a379c589204d0446088818c89af12742b084d68de3154c48246ed970e2eda353c0f70d4d1bae35a91a68dd3103c98d46e5839e3e32371c4471d090dd619383748dbb072c77446c78d8e4b7a36cc5cd25b51b56232884c8d4701ec96041d189424bc20c7c1d1031d10de07684368d2b0094818468d862a495232ac5c521390d9e2c3836687eb0c4c8ee439387120e4c26343ef95da2bf42ae8af4829314cc0a443e98a6639f2071c0e318c20fb41f483e518bd038e07183f507e60fbc63243f59c5e0fd462d40e381c638c2282c6ad05910ba617486550d25039e0738a7e834f480c2824137878a090491d40e781ce1a3453e410d8a7a069c21e40e78d2a04dc51c810d14c60d644d781e91426))) (q (q (ReplayFast.packedGroup 6 0x4c7da40098026002200ec013003925e60098d3c92e7004c63649698026495a4a8c0131fb51cee009873a8cdf004c33749178026332a485c013250111ee009847a917f004c91e48b180263f5a454c01324892286009920890a3004c911484f802645ba426c01322e5206600991108d2b004c34a481380263f0a407c0131fa120260098fc89007004c72c40d180260342016c01300591fa60098e4c8fa31e4c3c4471384e61a8233ec3631f15160e33e8583069e281a33ec67d0e26206228bc0130aee145c3e847dd8b9e479a3e1d27306551d062b88fe28e270d3c2c1467d86a6160e3e188090fba1c4c466867d0b06204a33ec7130f86233440487e90fba1d0433e88128e83233440a88128e271f0c3f487dd0e821f0c3f487dd1012203c40d867d802619f42b886cd2536423c42692af103a12bc25884872342200c87681cd0c3e3f0c220911f0e260efa426c1d3030e12c439e481d8ae24abc90e853a901f1f0c3f487dd102a206a3e1c7c30fba1fa440780130cfa15c467688150d9a3f5c94d882103a60aac7ec88030a7612bc8c0480990122baa409c54d15cd20263ee87e91012204c40d8571211e467c383852090271f7440487e9103a204a148c66508260a4410982db04d520762b8881d0a42467a3a0c581211e1c1e3838740908715442a788ca9043004c366836b1fad20760098ced0ae212a41558fd6902b199432d47e98fd2205457387c31039207e573881d8a9a233240ac7e915d21f742b8865b0d9a19241ae8815119a0784503835503fa26da40ac7c30fd31fa440a881b8aa2152446848158fd2203e2a4835714191fa63f4880f06ae2852403c4130a751fa63ee8815100e1fa41aa88198aa222423f4c0130ae21b341ae865b0c924a6c67685511e2607f40ee88ab0fd24a42403c7dd102a0d5c2b8865b0c921b341ac929b00260d7467689df100e268a40bcf430a75205640a8ad70f860e1240ac5510a9e232c1ab8a0490271524583480f8aa2235a405c2eb06aa26e2404caeb0a9e2b82403c36b03fa48240ee92908fcb1f9457248038d9a05548d047ff8d5a0c341358e9710191fee14b92e705b61b2a3fbc487233e16dc20480e91e120a0400d8e7c8fe7172494747eb8cca1b223eec7eb140e2b942a387dc8fd71fac2a18a0a838f150c0e347eb8a860d5c0e347e986d648223f2c54711991f8e7e592148fc3085c19045f58bea10e2178c01326523f24178408185b6084c04092ce8fbb0d5c46642c19efa0b0440643ff87fe41f2040d26101023e123eac5c90ce6191a3e8c6591d751f0e1ab8a068f83154c2a38ad880b70eac1d9805a8f7f024421e428d8826015c32185c91e9900d600983531ebe170c14680348f77104c02b92d70a750a3602b83b5051a0d0c37e47b780261bec872802c8f5b15c435585370c72196a3d1c4a30d921b3488a82f70c720d2435847a1869e285a02dc013077a3fac0c2805a8f3f1e6c358479d8a321de23cdc0131c791de6009857119da196432d4773802608848b785cf0df90b062e792a685330b0414c47718ae216c22cec59d1d211d9e1d584c08ec7309c0af8153180a304c3adc10302851d669298142880310045fa45bf87ce37b2268c5bf228103560a98c1c81930b3406a40c5845e188205bc3e71b89019632591e080c71a1436440618d5e131a00fc1e90b49004e009882121a6007a02fc509078e319c0ab8d60803f203c009c01321a60184031832d060e1fcc35c84d120da14643ee861d0c2e201c3fd88030fee126c35b85bb07461eca009c6b90fc2187c30e86171026207400f906d0a32205c1e38012803f204c06480c5016e125440f90cc8027204c40d806500c2017c00f8013077e20541d18c5b02ae35623abc153184d1d5631f864505ba4b62327c44f25561b32237c64f08de1a422c5c36b0b150f0e1e192148e9f2b145af8551121d1136713844d14a114be5e585411765099e0cb8ca6841b099c7b440818a5e118c930407f817e083203dc07f00f60204663474385d6218239fce4d098d1cce8f392828e2b0de41be8d4a8dfb1ac437dc4b1095e00b21e5cc990796326c2178d628db71b2c2cb412f821204ba362c5b7039e16ba361c4bd1ced196636685b10d4e16ba304c6110b8645822d5c48d0d4116861af86c28b2b0f1c5f9457f8a46450a2bac24f04f114b672486408a0f169c24744f982ae053c60144f799c60584608419786f20d741bb8197226913d65df8bc489e337e411f8328899712c408a445b810e449a1a4c1d3069241ca06ac0d52255114654b8ab3078e2ab2226ca690ac2290a223cb8b177511162ac855715e510a611a82f6884b017c02192fe870b154c2a788cc864f0c9c267437186e20e12203d1870aa2153c47443878b9e106432343859a1634543478d1086f7128c258812886e330d400043378ade14ea163c0f909290b062838b06856f16542bf429995e214445c84281887a43ec21c41e78a86242a0dfc1bf11d1077e2dd9084838715c436641bf8a8a242a0dec4131f7506e697986ab1fd106d61e386b70ef61e0c3c387490cbe463c1fb41b38ba2085204cc113016100c6018809906b24754018809906b23ab4478419b85620adc2f48ffd0c89044e0c68113005204440c59157019a075491881d30b420f6a0c9d223005a17448464179802a4b720b8c3db2461) (ReplayFast.packedGroup 6 0x1b32607d005107a13042648c0b894a1c6a2dac19d0b692fee5308549146d2fe6512854f146d2e8e252880296672e3c2a58b32971b15c422586c90cfe28025b0c145255a129c2614b3980521072471c8e30aa62ce2591c54716452cbe59785490aa22442597cb610a9a23d2594c54111c123965978b2911c92e065c0919511292e062a89192964f2fec5934aa19542154c45b4b3b922a151c5d14b2b9f163f3475d4b279656154c47c44479702111a580c1830a792aee11a853a95272a4c55d497792ee2c9a2acc6ab160225420bac1750ab22e32593cb2711e52cbe59488f4954f094486148eb954e23f42a788ea954f15442a98b2e916b22d4553854d115d25de2a8919690d725dc2a8886a92ff2fe486e897e91cf2cec473854512112cee2a9854716752a7e2b88a9e980b48342d94a9f86921b3253ec3af061a1c6a483c5530a8e2a7a471c9070a8a238a0bdca7d02f615c41c04bfb8aa2153c4734bf98aa2152443948b58aa222d25fbc6fb030214f25f4c55110c92f9e05d9242968b0e7c5a24be1869e0dba5efc20304bd2be62f28af8979f15c432d86fb1f8e14da38cc6ab0ae21c6432d4bc5a45e04a25dbc10f06552ed63568334973f3ca48359316973712b49434b8b86d2482a118c7e90981088e2538231044600b25c4c555259525de4bb855310d921ae2a7886a970717142e3871a801b1ab435583350206050c06581d700192d7e220835701392d462358b1f885e16ca58bc0cd08d6472a585c5730b652c0e515855311492c0608e84c695ff04f419a400d8b8e097c0064afd83c238aa57dc54914192be625c86b095ef200c2e2847a95eb122c24280d095e73a6c917458986d61622472c54f11c92bc674d923e95df2b5c1404aed8056006c11c4aeba4e60cba223c447173d2ba688a846315b915a6254856895cf084c3214ae59fea4b1c88a4add89464bea56dc7e90d612b6605c80bd0b252b5e05c91ee9593128c3584563945a152c53442db85b6158a562c36901a12a6e14284b2951312bc258841d1caa14ea34ac01b0d2921a6434854712d91c6e092871a8f8710f429b80910df502a618891230f8602a2518cfd501a10e4621c8391087926e613e89328c0f1aac30384fa91b3074446c496fa5de130a46cc3bd1f31207e251881e83b7076c06848d59e5a206a38dc11f005904ce2b0849d06520cb41ae81330e35233e2a88543120d210e0be84ca903f4514791481b8d1a497a255c4ab13dd041608281288f83206c40f42838f820a0c467438590860e1456b453f873a14fa469c5131f311f961f785590ac22bba0e3c1c70fc919d633a867701a123465448a9a8b07084414a4191a57e004a064c583019225041ab896f0a9a21a2064c0c90c3e0642465c5870d9a074c88a48818b1e0e022c1c58322420642233c46707a120e6448854d14190b064db832083230b0456d82c10192160c2a3819115f60d3c40a85710851064616085530a8e160c0c880c916162bec5708815094615c458b92af05ee46841fe83cd1f562ac426386490f430e7483e42c18f42285a040c26b0d92020416047a186ae2362213d1f90d95032606486b90f42109a405c125023e1fd625089ee884f032435c84268e431c847f644278b0603243fa88d915b6109c56c4721845a08843f484c28cb31964364442789463fe4957857122d5032606487f50b061c8428c84270a9a0d3c50647218f420322213c34f11210a0e2a288ca8193160c56285190a2a1fd421388d305062b242c187f50506153441c81e1152e28344b783091016185c1aa8b01137216ec383854701922bd2141c8d70fb2234439088ab0a96224443488cb0612185c1aa88d5110216ec1758541119e032625186e907ba0324092811f14621592064cfed098e085c13a827304d20e741418c231b2e369c06485de91a72b142c1851911a52b262a68b0491a71fd4469854d15fd2b165648ac515b715345834ac9884e2b1454c8a170b062b2458d4ad98a8e2bea564c3090a8e154c57d8ae10ae2128c948865b1fc60bdc358846d0c922c5c1fe85b921952b163fa88d895730454124802c8e0f1c1c2a9854d15b51c1e468854b11950bd62c0870685df0bbc17a80d0955b4b342d94a918b664b341c044278fea07cc3fa85831522109c2d483cd15622ab436681cd06da0d6c1848ab38bfe17dc97e4ab18d9e07348824aad8b061fd43108a918a3207ca540c1cb028d10be05e80cd03dd109e1aa8a1688031e6c32343cb8796055c2008bf9084e10bc5fb4a7da4d63ac42c4c57d0d99110e2c484428feb0d4c3fa4a758826418a51ccfdd14f91fd61ab8a1506ae29d4506835913461fd42c18a3913ee152c50289410c2e284439f84a31fba29f40738a7f84fa192c8b6915f23c129f67f5841302fa1e6c3aa447f88fe1b22513c6c92536289c1c04a75947244842c14a6d86d24a5239fc73f1419298e506854b1409295e580854115ed292672b823f0da128e61ab8a169463093c0164a27819a1a12050c0eb01411cfe2a08a0a8027004c39f445b8026116a37ec0130df91bee00986fa8cb3004c32c473380261cca0c9c013032500f6009803c8d4f004c3534a138026466a22ac01308a90b1600982c4836f004c0db42e780260b9a500c0131fb127e6009910e93df004c903425d802609724dec0131dad26de009901a935f)) (q (ReplayFast.packedGroup 6 0x35540a98db899af02ec1314c7d98fa315a665cccb02ca054c6084ccb9a76055c6124c8f8c3e1492185c30b11520aa46474cc787b63e4c18280cf15cd330e926863e996b00a45e14caf819602e41804cad86de057401f8c149957315c1f38e209953032c05c828f0cc619041318fb304f1327e1809310993717fc32042cf8196033414783010c820b3c13c4c999bf209e238ac68f02a61c52347cda31b761a3c6da464787be49943234c95a3ca0e6a649c41915b9323e3568b87115132363748cb300592ef63288bbc99170a3c61d4bc388324b125d7cb790aa224b25becb7d0aa224c2475c977164e239486b88ea8cc31acc3304b9da6421cca5cac5cf106a3a043444b87882219122abd05b0a7105d60ba8baf0aae2e52376c17517850ace5c382b30dda155c5ce4b6789c60cb2419c08901060f2c41945a588ee16925a2cb4516cd26fe1d083a3137d236628988d31da623623abcbe90ead32267b98bea990f14043cd4c8581da10fa641c60104f1320676384fa98ff11742494c7b897e3a3a5facc7b17e926464c8854710f531f671283f11c3517e62fc9234982b31f460a83e707e2387a63ece1918a20fac70a4c6b9d76117c595414d829a2c3a287c50f11f52fae2e48c6a832b089c2e08c6a829b0534614814b180d05765f98beb07ce0664000815d032a33c2635d14b095600b2634d0af0a5531966918d2507ce34a20a8c453089231920a6c14d02a20572604c3f107d6382a603cc071811057667e83e719fd05460ae815119ca0f9c6734b078b924232570c5c1001911d658d8ae108ea2c1a631c2270bce31aa62ac0bd050131362e385e8982b314c1f18c5488034b342004ab5917a153455a4c0d8bfe09e2323ce7f0c8d2f3673f90391fc92ec6495854717612c3e6ae8bcd161d07060e081c518191d5e614875702a62c3e86f8c1491af03045ef429991ae0a62481c903161d312e1d585010e3531061dc83bf071644042e7864505ba0d3c14744018926117c4de80c30801191e81c8646987f391c5a68b79243e2f2a61ec663106e189a61dc0070c81218663190f118d120ee16e828e906b190432180890f35209e0288bc48fdb01441df47d990c2154449b45bf907620cc41387ed0fb220b441a44458b7e111261cc029003604a261bccc319ae18bc66c43d987b2038a584c0cf0db51f9661c8c3b07c630da222cc3d18810fbe3f283ef088a2c221e1c3c31ae530f661e83e3187d16fe2df83f107d637aa2dfc5bf1bdd2c4e62583e31899240e589890298f7311414f8c3697d3055c5e68d5c8eaf1d5c6ae4bcd87e20f9c6af4b9182c2055c9644b8f8a12262a582c64d0a19235e2888509172105de582854d11ad059e0bb8166963b1ab41cd4b11a00240e436447d1a5564b0c36642ed89a21f44176490396222c720f1cb9103c6240a5c2c27d138d079e2a881e688e311c45a646df8c961b7a0b3cb8f179a15840b34177970a05dc0b344e580a2139401481289633404c1cd4b0f961e2c625accb590a8e23e25aec95110a24232598c3b702423fd22acc83f0762156246ecb310a8e2372591d2eb084639f421791a0844b089487346f18a9615143784225907e0ec45b2912d0096004c112809d017a03b42118e9291b72c8c46d4ac391fa151c5ae49c1a33e121c97586c51dbd16d67f3848717d21b147a044e1a0ca234c7d68de30ada138487f85b4918b220c2a98545110d220e44185471381230646085530a8a2312460cac30a8e230220ec58911e615c432d881708ca107440e88998052061a44acc7b1132150c44a4c7b8aa2410a5abc8710a8621b2479c36303851f8e3be87930fc64222467c8cf16ae151c4794be9890e10248cf4ba9923a05cc5d44ba189462fa41c5853c91c3151c2a288e0922324442a38ba0931b21cc2a3898c98f33ca482a840f02fa00b263bc3770d2531d6767809d091216da489c2e10d950186030832091ef23dc2a48551122531ce7f38ecf0d8531b6187830d0bd20eb41da802c98d708cc009483d8ff220f2466c8ed11ea0f1c4664c6794261a82630c0b501820c0262fca9f0d612fa6251925b22292dfe73e843a91ff23fc2a38b7e92b72fa44ad4c5d8b824232487c1e1121d316e1d788a897b7048408e895095e72bcc0944b8388ee0292594c1472586072c2d94907920e4af244dc1e1113527567f4883f1706439a46fcb2911bd24565ed82eb13a9243e0f489148de7078448746038de6180a5c6cced1719182630e860889af1ad426b439788c60e5a361c48708810e361c686c28dcb03dc3724b0d81922c3209ac4a52409016602c81348c0b00a485c446988d2181216cc4a905b10b36166912a89a31adc268490f83d2243a44dc1e91135310e024912c953b0e8c1d08a9c986b0124021873104f10f5635683d511510ce619c88c295d32b7420e80cd02622ba254fc6af153e4aba613c05107812b960668ae498431ac476984bd2525307635784a7094a213c1904c1b894241940e8811f13dd30665b3855112392f262908778974f27e456d407f818201fa1eac3d50c152d8e1848257065a04f480c884e91ef2d8c2a688f6954b2f242a48b7692332e9c2a08547123122ce744820109f522be45785510a8622ca457caa50a8e22ba60bc6af240a305a39cc4a30ae21ce49574c17861a1c6c12488a8982715c4948815582aa) (ReplayFast.packedGroup 6 0x8bc163831f044208b418d859f031a3b4c1de418da31a123c2638ff50026129425384a1031a030c0fa85bf07c209d4656459f86ae185c8dd42c786aa04e41178357045a088418f834f058e0c642778b24872b331c1ca85cf0c8d13be5dd84c686330ef495f89170b9e330a163c22f045a088418f834f06ae3dcc2e48b2500264afc48b864500fa0ab209cc3190a0204e419086ad18da13bc09c83210632140460b859f0d021abc1a783550b060c3c186836f06ae0b1c386827704de0b942e58047191a23c22e5c441087e4d4407989bc858f04e419083190a02305c277859f069e0d5c357830f0f820b1c1ce874f11e223dc27a92c507fa41f2163c68106de2a2c31086b903e6147447884f521362d6c1638b2c8b3f0d5c30b80328a0b2b1c645864124ee3262277c35706aa0c6428081390642305c1a786af0d5a2ef43aa42e7981a1902167cd1b1a3a0fac601409f8826103402a8091013e0b3c60a80d124ee320a121d175087d04e62e582430d0204e41738319069e0dbc1aa83570a0a187415b8ac109dd141661c851d255a07cc3f68c310159090e09c82e70b960c641a7835506ae07cc956851d18720f3c05680431cde30c405d87ed0b86322a09cc2e70b960c7418c834f06de0d541ab89d5024a047c0f992ad0486141409c8cca8a0b1c343de8e6f186210f405c80bd15ae0eac25e81310f7104e64688681255a07cc05684bf09761ac4282875701aa4d4493e8131222a04e435e891884874ab40f9850106de1e6c383824315b21c343de8e6f04ee30c421e8ad7097e104c2cf8ae3152e142447f4ad983e62b62121d2ad11a22a3437f8a930a120f1c56c806718620e741218cb895b302b413c84bf24ee100a173c5cb063a0c641aa8357069e2c1c5df861d079230e41e782e70ba61ac45e284a918850b9e6188c3925120f3c2af82e715b130c638687bd08812b6667e8ad919010b9e28086ab05ce322c02480bb23792efe583835700652ef620988f08e0f39243834b078b960c644ea8ead0c411c1e643883505c230ea2e5c6170b960d3c1b7835703e6148c14c92ad158236dc0a98d528b97185c1ab83d30065100e8ec830101f211021e9c31d160e0f4a18cc35506ae0d3c2e5861d0c2e1c1c18c83210d5e0c3c5928681091e0dbc263920120f2485c57281f3028a4b14201858d1c0a43cc66c803f11a22a342ca8a9286330d5c18c8b24951f30541ef83dd019e02f40158c9e86330c642e586170e0e1a041a7836f06ae07cc9568a8f177a240c6744bbd8b961ae4547835706324ab40f985cb0c2e1c1c340848f069e0dbc63d8bbd00562ba41ee858d182a09dc66c4bbd89760d5c63d8a8f024a0c6495681f3023e0c742e586170e0e1a0430e848f069e0dbc3588b6d230a305456e82770b1a3362547c34f06ae2a3a383c3550b96185c1a7835706321c1c19086af0d5a0c341878c8b0196033c0c3855718d2131c592470786ae2c9418e834f06ae0d542e5861d0c2e0c64547836f0e0e04942478bbd005617447a983dd182a09bc7378215017602e405e8b9515ae084c098911508352ef608f81250c764c843238c8b0e3602ec0678c931cde31a460a463b8f3618ec043883486330d5c18c85ca95cb39049588ae5225d1c7630886ef0e3a341c6458047168749dc13c4a8f807e2d0c2a68a8e8b970d5c8dd43d3863a0d541a7908d024a047c2e689f90b963a040608686872b0c14663839507a614aa5c2c14f1a992db67d08e8123e513e61bc84f881ab13e40b280d489f3370c6e583e7186113de27c84f696d7355c0ab8c58968b1ef4602429f9bea379414f8cd0958f2e545634b1d997e26ca563cb77193e0b8413c4aa58f7a16da343c687154912be0bf84af083214f20bac3a71689059e0b3817521ae111a552c08706de216c3f7882f10be21745609010922b388c71483eb18b11bb62dd85ef20161762277c51d09de38b227ac5ed0a9213d45df8bbd154918be5ba8b85158d17b63768b6d16d5087e70e8e151bea385c7008de90c5e17b448a421b8d5e2c72001c21b0006087a685c22f0ddd34262e78b8785522e1a661c52b019e322a5cac0bb017a1a2231dc6810f3618ec0608b9496f7173c6614b7785ae0c02557c27518292a365468aae96e309d407146ed96f62dc45bb417582ea1bb25b4c41907352d6e62c8e1d07e238a2596cdbb06fa3822555cb2d1a122da2545c03f0aa22a2a0f3c1e716b6151c47d4a8b95560d7c5454cd58d02240c06e8de71bee0a7c66a483b8c8a20ec31f4b4f969e02344984d09873e0e8c5a34b2d87420e8c59644759c8e11d2683c6ef122e1d5220ac135196a4b1420a912e81b307d406c4aa9917a15445544cff994e22f256cccfd0b262b640678c9e99fb032c05c8c9e97771aac99087e8975b111c5d68541177520961b787f9104933a66dd81531aad339e6748ce698af0f2c474cb3d11d130461b78ac102b7056c6a9815718ad056e0ad816b182133d67128c5707d6388264ac36f15822c6627c818917223042418cbe917dd20ae41585b323d22c62415cd6d192920a65f781570541165e2cb85b2904b359c06180bf03e6164c6658139104a20ac414883099e3359c7024b378a9a2cda675cead23752cf62a38b3c99d322f467483e31afe3342674cdb302a6353a673cd5102a636d2672c6af14fa130266cc71502ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x316a06fc681056e0d541ab805101be0e2438683bb0f7a10f474743bb9db2014487f838b0b6e16cc1dd84090ada14821c4c681056e31641c983891cc6388c1f68e2d0b5a05946dd4389922a0e241ed8c5507750e4e18290ff1229037e25f83d31c5a05ac62c407d86aa0d3c06f85c300fa0c84357830d061e1c7203ec0df0b8601f4126c357104d001e36a8007049a085206fc0390c41027e68487ec80fb00e406f862126420edc1d788a9064212f4358406f80720d3c1b7835700fa01bc34082b71582387431085e90d5a1714190809f1c464a24203409f87ce0f8c62c87bd1c5101f601c834f06aa0184092811f00de13cc31089510bd101be01c8d0b0c4100e630b8a990c2e0d5c1a7807d045e08b41c98407007211a41df403986ae0d5430b807d0726101c116801100fa00fc30b834f00722b041b7850f1e960d3c1b7803f0072185c560807d0a1e0e4c1aa831b045a08bc18f84f306ae12ac2bc806f1cfe122404f45799bc6393c27b44ab88b23a248f28423091200a4255809e8a1f2abc8be8e891cfe11042b687c70b650e4e03e8275069e0d5c01f861700720d54279807d063e08841168c1d0986004c560836f072610dc2d6806707d349b467f4393869e185c01c835509e601f418f8c1d09862b041b783930a1e13da1c9c34f06ae00fc30b803906aa13cc03e831f044208bc116831b183a0fa4009906507264afc21e82810f8e30121c9c31f069e213c0a2839319290fa600984c320ca2b041b790ff0716245c73f8ae50402143c55c818107d216cc7768b188a1f49b4227911484030e2c87f8201163e108a279c0c101861a1a234c6e903cd0fce87f83f31cfe14847de8cf487e70e2c87f870522d222ca1f2d2c503cd01f61ab861700fa2aa212ac4410b6630e48d542518e06079a03ec039007e185c1ab834f00fa094412a804707a6419419086af061e4b1473886f5180a39ba1e9c4bf1db22a9212ac34f15820dbc12a9065078b0c8419cc30f0617051427b4255869e0f4c95684bf18210946308808921fe0e2c12a84bf04a23b642db425581120c8460b8ae484a312fc38d86c50b6e09447d1827880fb00fc30b8357069e234c03e8061024a2b7412a8e6f1db22d1212ac8d3069e2b041aa836f06ae04949568add00ce10e40518c5680fb00fc4698617069e00e4560835506de0d5c0448e7f00fa0954165cc1d098d09564698f630e1a39fc560836f1db21ef42d9911319cd01f64698c1508b2019c9368b61028a113c08780290f71019e0ad85ad199500e61a786170c2200e4033831b04423dcc1168beb06aa0d5c037807d0826079a09cc3f307ca314a050c15d0b5a334a04fc5211f7a04e403a8caa80df2a2c1dc8a9906de2aac09c40678c2200e41a7803f0c2e17247b9835506ae095419086af060e0c34187875501420c2c20981110b9201bc1ea85c900ce011c13c8caf24ee39a40a08e0480cf2a6454584130b923dcc31685eb06de027c6f480670e1a165c220828f05ba11b419c406f95322a2c2e48f7306de0e7404f80670e1a01bc137839d088211b454c8a8b08263dcc1b7833905962ddc234859e86731724320860b04f60a3c1e283cd194e143c1fd87450e5e0ce2234c6750af211a427d84f30dba329c48f83a311f5167e2908fbd163902861a783550b92095419086af0eaa184401c803f0c2e0d5c1dc8a990b923dcc316836f15562a2c09c80a107ab37e464d40a1861e0c342f58de907aa006c050828f0176033c2498705083502866f28df50b2e43f40508e0087ab37a418685eb01460f54165859684ab184401c834f0b920d541ab859f170e1fb412a42e79b660df470142558b9230c432382551bf2100c17346479862172e5a1818c8b3f184401c83570c2e101a2cbc29f0f3237d20fdc3a10746236a09cc5211f7a386a01cc03f1ee60d3c1aa83570072419460e84c70272088418d807d135e4afc20684130862091c81a81fa848f032c1e6859683f7172482f864080fb172403e90350c8904e601c8f73183a131c01f9065069e17241aa8321061a0c3c3aa8145122e39fc02387f3181a19dc7348e0480730d3c01f861715320dbc1aa8357063a0c7c1e9812502721b6412881fb1ea600e455082470b963792123c3a1154500e61ab8355007e0c7418f861707a60d3c09281390db209440fd85eb06de167c2e5803883f717240c684bf097a417c7dd8bff081a10c42d78f370b6d00e60fd80a31ea633446f48039048e1c3c45e87091546023410c45cb869e185c560459f863e04941a78355063a04e412885c9042a1b641ab839d031a08442518906831b100c6188278827317247b987e920be19046fc828f24ea02ec91c403f86ae04e418f8221045e08b418d818d0a0200fc2cf8617116a04d43f48fa68b3f0d5c55a42c7959e09f44e9403f831a04e418d822d045e08841aa8357069e0b1c01f8f650f822a2c1ca836f155e003c84088f0807f0d3c1aa81390442063416383950a0208b4117831f042e0dbc1ab8135177613bc42784c3073a00fc3108ead07c2163411781f3042e09cc48c81671c0d0f862098fe317ee49f4577403f89fa00fc46886ff15262b048068ead0f062a340f98749078e0fe4670926d028e2fcc05c809c858f08841a7835506ae172441d841311e2140418d822d04422b6a0c6c357164a0d3c1ab83550272) (ReplayFast.packedGroup 6 0xd5c01b83cf187207ec1b78a8b00ce14841ee807c80cf0d3c18f861b15320c741aa82550ba60b740338c15246a056a16ec1031e8a3e1c92485b084ab331c03e8c150d321a7c2d382791c92098c32080cb0d563202118c357006e001c30f8032806f047c12a88d3028a07ec890834f06ae001c54c812506de00dc56082e102b6234c09c8067182900de12a8125023e0c7401b8ed90f7a39bc2db80b509761e7a01bc1fb04aa234c890834f06ae001c18f8a99024a047c18e836f06aa00dc11884c100fa1294663423189fa12ec11886b1106a021c3cd4037828a2a6416e879b0d62129425d8cc7006d0b763fc8d75120d095609281fb000e095416e82e18f7a09dc9258e6e85bb0d3c003861f04aa0c7c1aa835706de2b041548a9903e6049418e81fb04620b74350800f237610fc24291771996148c38190a285bb1a7c8ec8441237508c634d823104f20b84107826284ab001c30f835706aa095461891ba84ab001c30f834f15820aa418f8a99024a047c18e81fb06de0d541ab88250f360952154c4fd1f320a6212ac231106a18fc6fc830504f21a7c60a42318d32305463e9235207107ee30a800683e307c40af815319c507c667d814f1a75028636281ef0b6d01be03084c7044208b45dd403f8ba218ea01cc1250461001e1a7836f007e00e400388d100de028430e805f0d02240c0f88d2120da09520f8d06d0d02240c1aa8357069e0c7c028810103e20ee43f68c75055233520f8c3d305b9040628c84e480bf1ae402f906d0c3a14641dc8101064208b47b2410186aa0d5c1a786af0d5a0c340f8406f869e001c01f835506ae0284080831f044208b403786b920da07ea12ac2dd029e3d8c6ab41fb84ea23441b784f724da0514227810f0a72071a080c00706aa02841a788d1007200fc1b7835702021ae4340890320da146416e8f6303f6095216ecc5916d605849568d208203028435c803f01420d3c00388d100720dbc1aa83570a32040438681fb06421ab41868c8b01960f347d88ca7115507ee6188384820300fc0508519000e00e41aa8357069e040419086ad061a1412080c1c70abe0e12050ca99000f00e401f834f06aa0d5c003831f045e08b40fd862101420ee41df8029071641b4545836f028a13dc38686f5087902861a783570072001c11781fb007e18848368a8b06de028413a807d02020f7a050c34f06ae00e4003822f03f600fc310906d15160dbc09c8aaf1e96028209cd0131ada2c7c1ef40a1869e00e4003822f0142188401f835706aa07ec8368a8b045a0dbc557800f0b4e019c9368145021e051c29c8029225a4b32050c1fb000e0c6c116822f044200e41a7836f06aa0d5c1ca8f651516028413a807d80fa04e465540a1869e0dbc0038355044200e41ca822f045a0c6c0fd8f6506ae2a2c5578f4b069e0dbc0038355044200e41ca822f045a0c6c0fd8f6506ae00fc18f862120da2a2c55785ad0b4e13f4007806715160e541b7926d028a043c0a380a10a7232bc46782e7119a0e8c10fcc5102c234620fdc007045e00e401f809fa2421882037c01309de132428c84f2800f00fc1aa835700de1874003809f06421abc186830f09b20ee40fd870d008e397c48b843c83f70d3c1ab806f007e41b404f83210d5e1364545836f067107c63aa8c8b086210342098246813f00fc0378039000e18741ab809f01bf30e43f6409f869e41b490b836f0a320f4c5b0803702b5017e30e8355069e448404f83b8806f2a4c02f8a8c800f00fc037906d0c3a00e41a7836f06aa0d5c0038681006e0c8403086af061e2a2c35c8583028a037c386826f04ee0eec0778e710b5a07c472a842f0036110429c83df0f72087c0fd932b073e0b721ddc321061e05140308a8b06de0eec45b82dd0236338c0a98cfa87770c84187814500c22a2c1b782dd07462e1468c42dd8d0217b412acd57029e348206fc03706420c3c01f806f20da05141a7835700c22a2c1b784f6806f001c01f806f20da0d3c1aa8357224200dc38687bd1db2095406f4037869e0d5c1aa803900de00fc836912115160dbc54780370b5a1ae203ece1518a20fb470d4037869e0dbc01f806f20da0d5c8908a8b255a332a003c03f00de41b430e8039069e0dbc1aa83570c5a001c19080610d5e0c1c356830d15161ae464584fd0176032c93b81ef1f6201f43868ca7006e169c29c88bb116e0b741c9c3bb1b610b761d1839311fa23bc2b088ec806f2a2c1b780cb017607bc65382bb088216cc2aa82d1006e0b7434783bb116e0e4e1d183928777057c68c4037994e00dc4458cbd1a1a057c6ce40379a32379466880371be90e4e47a88fd119a156a168c925123a23e4870890080fb2b1c2968278800f00fc0378039069e0dbc1aa8357063a4484545807d000d037e76c80430b6604a4737810925f6483203ec07d0f7a3b640fc870d088209dc38a8b2680fb010c5ca8e6e800f41b4545836f151e001c03e86431bf2084c168827880fb2b1c22f85d10a55001e1b7906d15162a3c003845900fa174435c8cfd0b5a3db4665407d8c8201f46fc849301f209e203ec6411bf2172a003c639000e2b1a037c039007e0d3c1b7835506ae01bc03e84f30d020adc560862101be0c84357830d061e160c6fb838907261c3402382771152245c65e83ad258a23121c9c681056e0e4c1f24389876e)) (q (ReplayFast.packedGroup 6 0x18c49068c7f0141180e3558103250e14943018c6b1e4e4a7a459c4bd0bc21ac2455c309045e3fb4445cd0b0b8630821c5c6af0eaa0e2c54f841b25aa03341c046318c6203343a847c1805a213c12787c08f3349441944575861200b412783290f320cb2048c35706122e2c987858b05ea2bc485180d114262bd421e84390e1a02441d5802d109e15d2443cfed15e2213a442c30917164c3c2c5871721460e4457a80150da9209657a8438815b050c05647f3849e497a3f6c35706121d4c12784ef04d23fb2277c125023e13ba3f0c3570ef21fda3e0c69f04f1087e3e0821f0f8f0be41c947c1813a03ac1c947b98aa20e8c65c89228f3304fc08347538aca1d3e74d881a85b349e48c282d88e9701fc37d86768e8b174c8a6472f84d21c52395c6470d891c762438e9113811b4e88f81150da60cba38ac22d04420c245ce832d0652173c09e807f109d1c3e1de92bf122e2dea383c6fb16d104161848357069e3fb41e785b103f2041434c83cf0e0e022431c8733104e0124220410584a6190432186d90916121c4de8105191e04fc86d470984f21c3421e4707887a10e40248f648dff157c8a642ff8c860bfc36c45b186120d5c1968f030b610a2e7f6811f024a1e6c1848357069e128c65a871b049e0854145867706511bd6355867724d2393c36ecf970a711b6613686a08dab00941df928c8d8b1e6c5c3802c83f337e474b927503f20cba33bd1671d7a14e220cc02d08321152299c125023e11a2109c31f0425132e3328713206a3a5c05d92430ea5084e0038291102a1bdc3ff86650e2608b46b583570fd615e496184cb0a663df45f3821285e737e433286bd05e649d401586768d7b1a843de827887a74ab46b58665102a1fac0f9851f0b0e161450983d30d411a3e3328487090a09ac98286c88d0f205428d4677a54e106c36780cd220919b62e9908c8c8f02fc03f9321028649a22f5c11f024a00b476980388b9709a492f45b186120ca47f6834f1df6143a2cfc6e90ba649e2031c58f00c5165e1b48ef289db13b43a8459191860c2c1af88ea8af3088437d8bc3109d14b647880ff8b1203fa287c32d03f307e413c45058f3600b4850863f0c8a19ec14744f38d62131c1c785d28133026491f44ef8912174c01686b1097a4a32272d20d0141136660e80130d623a6c16044ab8ff22b247fa8e9b136d12261d590a1002111a63cd86b125fa093c3f442cd8ff20b3222cd05718f1113e6768bce851b0c242af84130642088441d86ab1fd63f8c727828d24d110c6218874f07be25da218c3090862196c3d683df0c92206c4728241086f16ec2f84431965e2c94806855f0fc110562e491fc86172b0c2a8830a87c31bec1f0440988da1f8a1f9cb590aa2150c48443e587ca15442a389c487db070c2c485710cb60da47e38816851b4b3c14641238946048c97d43e9894632d43fc85c915920c3438d807287cf04c47d592cd25210206332808087cb22142a1888687bf15c43d687bb0d990f4e3de80ac8777078438f439f89524c521cacbd5168e2f4c5ec8ddd17550e4e92385aa870b0c1417b8e11205e4002166c79b1591035e6168dab1bae36646e38dc101ae0f9c16640b7985236f41f880b686732dbc2a889268617150c48642e7897e037a170c201050210f40748c0485bb1d2c49842cf8926028212acc3f155638d2118cae50e55087e243844125ca0a020fdc88d0a8e27320b4c25d18cd04161828cc700fb00ac5bd4067a51a0b2a01bc21f1806059467d4007800e187c08280070c3605a4033835506ae01f424380370e1a011c6b44037800e00dc30d816900fa121c6ba834f06aa07ec0828a991582019c1b7835704620f34217866d087a0e2c1df8019002e08b4131832104f21abc3568a1319520fca118cfe7234214842738e0480fb0d3c0828007006e2b041b7835703e6323c03e4105800e187c0338007006e186c0b483b3026a07ec08290651aea121c5948c1d11521ac419082090ba61c4c31c843d04ea1f1c702410580ce00dc0b483b3026a041487a8275016a22a41904105869e00dc54c806715820d5c0f9836f104a3074261852303e204142748437059e087e0b0815f184905a60338037000e0d3c1b783570c3e186c0bc92bf07722b0460e816920ca087c02386f51e9243d41de85b3082a483210fd065061505a601b8067000e0d3c1aa861f15820d5c83c836f03e604161f481f080cf001c30d861f069e0d540fd806715820d5c0038037020a0dbc10f870d04ea1b0c1908169061e34641c98f3d1709087e54c8ac106de087c24392eb060a305210fcac106de087c0b4caab153104161b781f3191e2b0403ed0f71a3e057c6db4067806e0d3c1b783570596021404180b5017e2b043ed81ef194d00de003861f06ae00dc003861b01be019c1e98007006e186c033831d069e12fc1b78ac100fa3d4c24385b71e8a056a03ec11f00a23b4c1de8d750059019e01b835701be00dc028831d03f6001c08f84bd00ce1bd473780b505f21a843cf924680cf0d5c1a781fb006e019c7a9807d08622b748ea407d95322b0425f807d06de056a03ec36f158207cc76380cd0b2233d40b48c9680cf209438d83ab237500de003861f04620d5c01b8c3903f60d3c1b783551532019c38680431db21ef40fc81050b6638445458ce680cf0d3c0038a990462) (ReplayFast.packedGroup 6 0x23ec3b8852111f64a442b8911507ce04c40e986990d9d00be0008003005e187430f86b900ea14747fa88cb258e2e8203ac57106fd00be8dd800100062a7c47d83210ee208bc47b85208003000c00081f3005e0c242cb80750292187430f86b916221d4c247826f084e032428e84bf049e0c9c3ab41498002477a051c32b1f2e1b3204fc85b0fb620bc3f78841105a212203ac02f0612000c039cfed045e028a017c00111e200bc956800103e604948dd861d0c3e1ae4588848f019212fc0a48e6f0ead00be000802f20de2aa2017c00103e6000c01786b90c9e0524023861f06aa0c84186826300c243d413c8cfd1f4a46c2017c35503e626cc45e83bb15460234017918d24de32c455e827d152900be19086af00e50006001802f00ea00041848753049e09a408883208003027c35c802f019201d41dc80030c3e2c443278155099e000457980430ead011e13a8e048003000c04f835511de187c35c8155099e193c46684fd005e032403a83b916221d5c020827504ee0c84183837f0aaa00040e086c7008e0dc44624047808e11cc99588c505420bac0a58a9d1b49044661c8744813f472403ac02f0006448404f8355019201d448383090ea6165c2c4932905921d6c134824f061213c4137841f25ea044406881ef0fb61fbc420885707420562088c0b505f2123438d8ed3079620c44e14075805e000c03a83091fda028e134875280eb0d5489080a3231a05d4357811109861f440aa8e0504e201d405d80b906da099c45e4175814608b4110802f04ea05d4264801302aa33c20bac221257e05e416040a3813e0d54890832100c21abc088907909861f440aa8e0511ea09dc87a857d117a02ec1b68266813f027c017c61d23920d5430d822f0c3a000c01783091fda162408f84f124ce159412780a30bd602d40f781988147049408f822f0c3a12ec358895104da1f6c41787ef19422102017c61d000600bc08f812520c2254405186af14fa339445481551055028e30e9061024a047c4a8822f184217a2017c22f0c3a0c845b280610d5e10841c48583098605540cc400380060c74017800306aa1ffc0518a9f02ea41bc31041758c3a46ea051c02f014641bc8e440a3800600bc1878309028a028c8e486b904ea2172051c003061a0c241aa86d102221ffc017830f028a1ab418386af0eaa0e2c32080890dde19ec33c88d10146472435c80c909fa05541bf84cf0aaa15f47a68e05267e0704000c2d102ea00020e0c1f104ce22b42398377008e0de467c404782be053c69f402f80060c3c1848145061a1abc0178a9f196a1fe40f9831b063a018401680471c09052605c80bd110100be001831d00060c3435686af06aa1b4418d87550c82018433c90ae80070d540e581e305e6052497a83cf1872309c109861f0d722c4428e87190ae233b41f3865b178a10943668649005e08b474b837f0b12206c3ad826d0a3a16242b885990192149c35d800308da16b40e08c19074e34b43b141c18d221e9c3d4877d0f1625dc21888e50d6e077c65c83a31641000e5f48bef10c207043f281510ace1db43858003043226fc0ff8c4486ff0554548421382920c7c0f181cb05e6052431088fd0a3e13fc6b583cf06aa4bd43f583d30b0a161c0fc8a13197e270c2a789c68293078c0e58321044208b40a486b90a3a1c6467686fc8293072c0f182f306420dfc1aa918d04420ef447e86870fd619946b5821304d2132c7be81f309fe16140a485870d961c4c2cb92b5108e284c42a871f01ad0ef60f182f30c410dfe1168f31078200942bc42f3845e342c747832083c7072c0f1811f024a0b320f1c1e30396128c65a83211fea08b41de41e383961874117861b179a342c4558321097e1de40f98abf0532123c54c8e471c7e373c0f183c715f9072e1aa81cb25ea0bcc1e78c391cee020436d8c2706fe1b4435885b923921ae4588851d0b121d6c196824104d209bc13680c90a3a239c471863f08da169c36486490d224a8c3d4878b11ca237435b85f08c7f18fc5f48bef110518fe3ab83cb085e106a267c5a715210dfe45782f38396047c09282f308d20dfc35c851910790dfe3ed855310810bce0e58125023e0bcc35c84bb0a321ac43cd80bf264646c2179c1cb063e072c08f812520c21e6c1aa837f0cca2034179863e86ff188444581cb86aa0c8410b822f045a072c04084cf162209cc13a82691eca0324194881b06ba16e41f9897707ca176417587850efa1cdc3d3837f0d2e059458948f99212150c47c44cf83960c8411782690aca008495f82ca83970c8413a84cf2392187c35c851d039621760aa8e04899f0c8413a822f06aa133c0f991df0d72193c7024115864208b41108355183a045428244cf8102027a0ccc0b501820c0442e400183324b8c000426384c6133c489415983c202346488bed196e056425f8cba91fb205447d85210ee123ee2b8842f1512207429b8b391ca905562d4815491ef3fd42b88ae505ed23d68bc85b291df395c11f86ca91db2f745cb81b51971217606080c30fb61fbc42d885d0d0a011246dcb2b1f1615dc0668f1083974b0c0a381cb15591b6e9498d0a8da30a3c74b80cb019e19ec36d86d091a3006c00c867b0cf20a3c20d8644919b062c0e981d50d9922ee8968049001e027421c80bd22b522de1178fed13aa0d5c2f088268c63))) (q (q (ReplayFast.packedGroup 6 0x186c110822d04aa07d42c5827115e20044012866d0da909c63328d6b15ea1c4a12ac2910dd212ac2e986d50df907d608a8fed045a031430d83090002233413881f504aa146c7b280c905922dc4007912d214210fa12ac28b000107d630d830901920b2412a8179010621143ed885903ea1652138c6650551095630d8fed0002121c3f686650e25045600080c504e20a7c01980c504e24c3c00082f50942045408f8125063a1224358913104aa22ec25f9218822b031413882f5119a000430d84a11fde0454168814982920c82168c823182d04563328d6b0ffe045427386c885531a3c389427184e200cc13882a9063a0b441c282990a4607cc1dd88bd1b8e153422842d184e24752154c2710a46130c4118c1c84e303140008271179214841684271818a00042438d750c36032413882910ae22a7c3bc9291222a0bdc27e83cd085e07245588d391f560ff4509864908820c841ce8217156e0f0c4764271800209c418f812505a212fc36182a900560bca168c4870fee028433282f90b550aa659186c30cca47642d5809c84e335d42438c1700ce0c84110871305a2199405c8201050103161aa80c480231ccc01686c5230a0e3c00840c580020aa4062830f05fe0c6423086e920b209c4443431983ce0bfe17f80c4861f03141548001045e27541638fed0e2e30e418788bb0bd10c3e61c83b5104e180c09440c5818a188400089d500660aa41848001058e3fb44ea8c3907da39dc35888b711750bfe67782f523a90bce38691d9009209e466b809c85a3307460b8135028e062c55c42a98c42000411789d505520b1c46d8032858f08bc4ea8d0b0b863d7c1d683b5178a0b1c19042a9800208bc4ea82a900650b1e35688a9076a17a2154c001045e2754150c5210ef2079a14fcebb1f1615dc338836d039a4682145c5210b6909566b585d10a0907fe7d286ce80030d5c00041e3841a1e6473741c1856e1a04638815702ca35949508dd680e74a6c342406f8772032424790f70a4a0952000c34f000100e645c92fa800300e4000800706120704037807304ce00fc129815989521ae433b8703065501be00080070382187401c830900de056403a81e3045a2bca0f1c0390002001c0e0830900de056403a861f0c3a16c412782530d722bcc61c851d002e174c35881e302164a843ac8f971559056600383091fda0884116826903fe0cb43588e4f073101be00081c1007201bc18f8283000e187c18483550b62094c0ac86ab0cee0cac08186f48507001c25187f9196a047c427828a80df000400383090382187430f8fed00de085c134832906ba23aa13bcb0d02ba2482138c309079e0b62133c007061249e42548fed044208bc1238af1230a4b12123c00720b23fb4116822106121c543b98253027a1d2c1954213878e1bb20ffc6fb00fe3bda0e0c40700e701cc01c8001023e04940e08007061201d20e0c7f9000e15e414540738072128c00080071fda01bc263822f046100fe003831f0b6100e601f803900e641b45924073880e00fe01c8ead007e0004003803906aa0c2404f807311b246ea0ccc0070aea1ef43e04073894201cc706417986123fb4110822f045a136201fc001000e00e418488ab00de2364846811f024a173c2e8879b21663a0405f85931c6e46ea01cc001000e00e401f81c102f2044630e8309079e04420bcc001000e0704184811f24be09a4000800700720704184811f24be093c092803f06aa13c430f92f50d722db4137826d097e146424781f302f223140b28bee82f3163434080b707de240c6ec4039880e00e418f81c082eb13942d74039807e00040cc861b042605d401c82b30b1a148c1548e38807300040038355007e027c0e081250332186c0ba821325ea1f1c7378247049e094c01c817923ca1a642d681fe82eb05d414183a111d107fe74a88c5118207fc14f83271a5a2fd20ffc1ff06be2d3c61b41798f8e05e436c424783820004003811f04330c2492f42138002001c01f8355013e07040cc861b1ea60c2417385ea83ff2f941af8ad0833300040e0803f0c42049408f8355013e25442f484bf0331070601f8001000e0c247f68217044208bc11681c10c3e09a4194807f09b216420e5c0cf048e14720e0c4070002001c01f8fed06aa027c117822d04420c2426c4179962e1a2a0bac1750729058e00380c51fd900fe0b1831f0002001c1aa816302f222ac184803f0032005c00d804303f2070430f86b90a3a16c412981cb259a1d6c6f941cb8396190c20d92a7163d072e5a886888383331c1dc85210382497c17f869901c60a0a01fc001000e058c0bc830906aa072c30f86b90b62094c0ac803f0206147419581e3a4563af45568372839705e420341c18a42066631891ba82c700040038fed061208b4134832d06523a640eb8373019e0b8c41a81630c8505e60008007061201bc08f81250c8e11a20bacb1517b105661278253191501be003835511563fb4110822d00de1c3c18c414b86123fb40a4c22109e501ce11785c50b8e1c6c7f6400180e62c940398ceb000101ce000906d19de101a017c2c717a9000e383802c8003000c000802f06121074039807520de0004001802f083a46ea03acae921422b72039c003005e0c24039402f8002000c01781490c3e1ae403a851d15d22b7418e90a0829346ec01780010006) (ReplayFast.packedGroup 6 0x11042d680d5120603745f781651b26368414d8dae81ab044c340813b0bda13e4596832701a904ee1d184b70eba1e0484587b882271a0409d80d509f2044a09dc5ed0aa2246c36f891c82270dd459640af80860c2430e8fed04d21d3c2e5406780861874023861f0d721464184805f0ea60fb413481111fd9011e02186b900ce1474021805f000e187c51380670d72187400085710b4e011c0808af3187201245bf404780be001c021861f144e1ae4327815500ce011c02180070d72169c2bd857100020d5430e8321061a02bc84a82630036010404e80eb04f102be73e85a70be9019e02f800700861ae4089806700861ae425d861d05ce049400083552242187c618831f063a13bc3588489041e22ec0c6827908fe02ec0578b5e822702fc60f838080cf0004021861d182e30740a4405f80ce017c062d06f0085019e000805f0086044c30f83090a0214cc02181130c3e000402f850106aa34241ee8153061218747f680670e42307410b8221045a213c1ce84fd0d620f8406281e30b7209cc134858d06520d749288373019e125409d817707de057c2ed877b118e246452b8e512449057e0f986f313760bac6d6413b8276176c3c187770ef639440af8b3b0a9a240449790d11211057e463891902ce48944888afd0b4904ee2c681f30de62eb46e4405f82a6000408983550086187c18486b900be1464146813b063e0f3c618803f03f2094c136815f0eb60dd475a83f306160f9446182eb06be333a0afc32b06e63ad441483e48277054c08983550086000430f861d0d721464146805f251a34241ee83091fda085c116826904ea213c196881b0652393c09d85b924a20dcc0f7809d039611b40e3815d119e17643be87a711f2392c1f2415380861ae40a9851d02a6010c089861f0612000428085330086044c30f800102a6140430e80c916220c242cb83551a123fb40338c1d042e09cc1348275109e40d41ce86b1065a03142dc8e4f1fd6065c324815f03e6058c0ba85df121d058e2ed877d0f4e058c59d854d0a8224220b1c2eb0d2211dc0b141978d92190c8c5858e82c722242a389c882bf07cc379815f02c605d6611816119f1058e17589cb0a82273a0afcacd17a22ea45c983c71add054e021861d01922c4408983090b2e0d5400091210b12419c450815f1fda0f243ad8c3108822c3c7678153016d057e000804302260c242cb912120ce1624450861d01922c441aa8221045a09cc13a8c41022a11048d7813586fa02da08acc4f18122c4a089c3550002342408986af0d5a0c743aa80890826305c45741138086187c000861d02260054946850122420efa089c0430d72187c00081150a3a044c08f81250976321c35841138086001c35c81f30225045602180070002187489083df022a0c7c1e483cf1cee0bcc61882630d6210fc22082790c721cea08ac00700861ae40aa81138c9e011c1904043869e010a082c8a108790366496854d17950266446854d13a1010e1ab804281231bec207853d0a6e48cc0d1927d0879010e0008091000e0d54184804301320364082861b022608841168af10daa0042089c007061200047f685b1049e0b645798c3903810416048800701b20264021835500020b1c397810481b3036404c8043022a00cc1aa81130001045630d804281b3036404c80010086024400383551fda186c116821f0065036604c80d902c60002089c52101be31ca06cc0990002010c048800706120d547f6861b044208b47b286d50d8a148438e83e103e614847de858d056634cc0af8dd48133010c048813501320364092811f0002001c1358355061213bc24480230331036604c8125023e0004048800700860c2423482831aea21242a08852813304d42508091000e0c247f6826720ca30ac08a82210e2a026408981f305820994041807f0fb6065c06c4135842a0c7c0488007042a05d41348001044209ac09a85d3045f0c2440d421582ea0244003835505163fb20bac091000e0d540218001061208bc08f81250506191c395879b0442093c10a82470d7a476434f8441097e05d40f982990b1a0acc1dd8dd4848f1a6431e869b0e1108be0008091000e0c247f68221045a2eec1178feb04d2393c196422f8122001c7f68221045a2eec261800106aa010c184872b0a46121c13486d30276041c194414b9192151c56540438122001c1848001048e010c148814b044208bc2cf81e683830144621414b8122010c00382910b62094c18481e7095219dc1958e4f0e06378c0f990f704da2b8a08ac00104d6052a021c09105220454123835505520adc34083cf1f7a148414a8b7d1bfe18bc164804303810b26094837b25da4bec2aa83fd067215448e0892a8553079c148c0010c4209ae11789d4848f0004163862083eb001c1848fed048e08841168b9d0d5618ec05880c50315058e2af81e6822b02440b140c582764c9a048c3550002031408a83090b2e07d4135858b261e0a7c04882911109024600083090b2e162c987829f211a049418f848913aa174c0118090853f19946b58af518cd09ae0fa81150612165c00080c504d60a2c1488af3002e014402480a3088210fc1b5848b13790a4630d80c485170c24000811f063e497c4ea8271849e13ba135c3090b2e19946b5826b06d62bd436c82558eb60cb20fac1150612165c00080c51fda)) (q (ReplayFast.packedGroup 6 0x554401881b017e083405641558116047c037830901f6054c00691a5097a3fc20a9d2f3037220fc5d1400d8116049408f806f061200341668074801b022c08f806f0612000400686b1094a054c40188d71035054e045806f06120034358838d0bd10036037800d0115045e057808b00de0c2401780fb0ef246941c685c1063e17a2089cf5f10061bba07dc0fb0a45043e01180250ba504160008f50801b000400640fb80de0c2404584bb000203ec8d2862a81f7022c000811f00de16240a184bb06120cd2045c34f06aa043c08981170d5603ec03783090002022c5c5880d0fc204148478eaf02b24cec1b58259022204e456486e90c1a08e48a4804b087d041603781170d56022c5c583090002054a045c0010c56045c087810502220554017810501f6045c355810f260e022c47841558a020b120a6c0cb06d6109a082c1170226043c03787790b121d442bd80fb0d5600bc9838a6d267602bc04581050042009425941059142041440985b6821f0d540878155029a2c920acc66b211e119c305414d8226045c0008779029905560378117021e044c3558fed0612000440d8f2d00a61322087c10f164a045c12584a7094a01bc08781f302261aac0008fed100602d405f80710eb20a645fe410f880e043c306844b0226045c25284a70222200c05a82ce821f01bc08b86ab061200040878b8b02a7054c088410f821e001a0a9cbdf1035043e08b86ab00de0c240008111044e206c0aa87ab021e028a0a6c11115da2a6a089c52306aa054c088811702260534290800115da1aac07d84a309724c1c591862a829b04440008113050a2bb40a9811701f601bc0a684b3261210720a6c11100de16240008113022e1aac3ac815308960c2425184b91ed20f44064862b211e16a40f2814c8227054c07d8159022601bc07d815302b21074000860d05fa112c2c4811106123a2c2f3852107a2318c05a85bf03de124c02f41598ce620da0a9c111022e054c29041558d560c24000881b00ba097a0a9c06f0612000425386270c52089c5c5825f24bd05262d388a106d21b3209dc4ff03e6436449d8d911b3e0a6c6d5411786aa045c037813b02220c2400082850aca05241ba80a282970f64064414986121ac42fd832c827304e42c782fb018625ca09dc11702220d54037830900020a143118b8b17be497a055c001015504e605c85a2815702ac920411780de0c2408b86b0826b4904091d25d0d95045e2f181108227022c29041119fda01ba080c0c30d0903ee1aa834f00de0c246fc88ef01f61aac40d40fba59e4b6433d86ca811b21ec4bd808d127503e634c80fb0cdd03761038fa681ab19ec33c80d0818b06fc2a98b3c815f0004315408b9fe60892037c00112c1019e0008626808f1504438404596ae151c2a8897c8087152c5a6403f932a153443d4039930e154443d402f800218a2003c62300030d3c0008617000200bc003830904ae0ca401c8043007e415c03f403f86ae00fa021c357000e0c240008257065a063c01c802f027e0ca41aa803f010e022405a807f0fb61fbc41788490faa07bc0f0817320ba216a01fc0010612095c196813d0c220d545b1803f0b62095c287832d027e165c221861501a2037c73480f908064a7c037403f824a1fd201cc001005e001c1848257065a04fc1aa83571fda08841168b63191202d43ed87ef105e216c0f78ca4800f001c017803906ae1c5a01cc357007e00e4019403f800e00bc67780448073001c0178cef00cd00be000861706ae011c1ab8355008600bc28580430946022c2c187f9007200bc08f8125024600fc45486e90afd022e021802f07d20002033c35723a9011e017803280870d5c8ea802f808e00bc00080430612095c194832d03ae0d741aa881b24be49cc3ad86ab0b72172400b8357255e14f429c92511df60ff42aa809d03de18545be8067045219345d74047805e01161ab81e6805f010c184800104ae0cb419481d70c220d541ab8e4f008a2b2425187f9222a16e42e4839905b64abc29e875b05964b4c75e8efb07fa10d47f68107079a085c0238067005e17643bd87910c6e276c13e931913b100be48f8bd713a600bc0f082eb1b35019e4eb8be312560bac6194047959e2b4c56a931915a10116021835700020c2412b8329065a075c30883551036497c3ad86ab0b7217342e482db0042005c7f68721098e064410b84fd073a080402392511df60dcc17081ef05c6121c0a582dd03f62ec402285dd15be1dec5cc90d11765011e12b8329065a075c2cb844b0c2a3e3c08280eb011646bc559814b008e01142ee87850e4a0a940fd4045923e2f5c02289d2808f2f544eb8be305d60a9a021c357000e0a84003873902dd00fe00089f9174e1ac41108aa68073184400040118946142c3fc91dd0e3500061ab834f0086000402380070612004401c803f04a641b40ac88f08023010c75680388003011c003830906aa010c01c861f20da187400081f51fda08841168af10a02004202fc1350229011e021803920da3ab438b88f080730d3c1ab805f008e019c0578039018902be021830906aa1874000811f04e2497a033c0390086011c30f805f000214040bc80c48073017c021804706aa0c24278861f0c3a000435c84fd027214640338681015e045c0888101079e00fc01c826d04de09a457984990092) (ReplayFast.packedGroup 6 0x4d4477441c7894629d451c41c1a366470c51941bf800212a48554117a442045a0ddc14b117d06de3269007160a10243e4419b819e1034573840d08be10e20ccc1b722e1065e447855113c506066ba848708263a4421e804d012a0ad415886a108ae11540c0825c80b7128c02d8e90832b104c2ce4047931a153402341919ea64aa20c7d27b26490636018835a830f0da412986cb05ae09e206ac58901aa1b24365857b158905e67e989ac82ef19cc12b841482e716243328d6b02e505d62e4896882e72e2c17886c882df16ec75341679ca22dca0b1c51309c1057e0148b9a813f173404f41598a8223820aac61b0c11054e3558396829712943b3413b809e30d209cc085146104d605a87c2820b041479141238b86066a08bcc9d0f6d04461348730814722648c0406d894601b411880a2816349e425480b08213152c5318a6114ca48dc52141018a9e28aa07fc6c91f7216ca07dc7f90946196c0e1857101f214dc1b48465101d03e632d81c325220da47dc40e599da15c445840e38ade105c17b4059878e3a9426e849f00b1037e37785c3076e0ebc4288469094e1ac206bc3c719b902c619284fa815f1aac5ed84c6815b1aac5da40ab89420ebc94383b7075e2d72051c06d1fe9027e1898502811741940e884a10a2606ec943812680eb076488a406fa59a061a036c1bb15d1019e46f85450a96241202fc41317fe01b4295846b019a205a029ce4f1df204c2019c8a1171900be04180b52451001e1ab80068023122c1c8400da3422072003c34f000e1c5c006802f11e100360378011001a001c18485fb211900be008800d000e17fc75d401186aa00bc003806f061200340089211211e19ac02f86ab0b8204140278053006643dc292908f0cd6017c2e086ab020a014c02580c900023da49088b8b061244740338f0501c500ce78d84c4802302bc003800d005e00440378309000208cc2e08195178a021404180b5017e07bc01990f70a4a211c3e9403380de003400385c1061203fc924832c802301bc184800118ba12840828125002100be1aa8033005e01bc00680070612000408883cf00ea162c5c5930f2422423c335828f0b02198c85180c921ee149477780df223a022c07192f50d3e019a03ac001005e18aa02fce0d09d6182a019c00719de000401f402f800e01bc184800d18ba17040a98110801b0004006802f04061eac92086ca805f00bc006800102220f3c09a402f80020034003806f06124234250820f0156048a006c00d063e003402f803300de001c017930f1716162c18480750e2e428c045c309065a04f4094801500a2209203ac05f080d019e0f990d901ad017e1aa806700de001c67781f300660bd40068125023e0c24846802f261e00044ea8951016a49ec77786550b7e1244459805e806701bc003802f001a0c2400087dd1ad600cc07d862680670c2484685d10e3500361aa800d000e00cc38b88f100de03fc003403380ea0444003800d000200cc576852500de0c2475d866516ce0372019c00d0a4a001c38b81110002001c7b480751d761994113823300de162c0c580330042009404180b51aea16fc8598f1903de05743e9407580de003400380750e2e14b203ac0010c4604440378075000d00ce1848af7006611ea03ac30906520cb41b484e7027a49243648af70b860402006c355001900ce058813d03160dac198400d800e12840378309211a00040888209001a08e4008c24923fd003600384a100de0c2484685e5098d001e1a7808b063e01bc0038b8b01160c24000801118720f3c006825f1d5e18341b585fb0c021ac45e28eef0a42032473b80150ef22c944138af501c500361aa8109011600441e7806f06120034037851f01160c24000813b1dfa0952008c06f000e2e2c04583090002047c092803313aa0d54244856501460dac03a8067211e004409c407586aa01bc1848489000235d401682590c4d00ce045806f000e0c24019807501ca1a5405682590e360d5404f40e5811601bc1848007006601d408f8b8b000202b412f802300563aac25d84bd06aa313497a80e503e6045c1b581390d923bbc34d80f8822f0c2405140e5971600042c493291dde1d44404814a815b01bc184808b023e497a019c125023e0b341aa8080800f022c18f8355000e00cc0038bc9011601bc0728309000e02b408b8155187239dc35880df1175045e61c85c90dfd04260378117011503961aa8007164a01bc18480ad021237e4984808b000e30e420e8e7701c904261aa810882ab17040a9c8270bd10426037808b000e0f3c184800105fa0034084851f027500361478e970019045e18481098b120952006c00d066103ee2e188270ddd02b6037808b000e0f3c1848001015a097c92e80cb0eb60caa056c08b000201bc18480ad0212040c19a40ad843201ba003c355000d0036065875a800f022c092806f0612000407d8117001a001c05681550d56235403783090116001c34a8117015a00440ac815301f6055425e86ab0a064a3438d415980de022c07d8117000e02b40aa86ab260e37e4117415580de0c2426091dd189502b603783090116001c08b80fb015a1aac25e8c0f04b2206a0a9ce57052608fc52480cb161102b6003811700de022c092811f061220f44f74007800e0036037811703e603ec045811f0612054c00686950b82)))) (q (q (q (ReplayFast.packedGroup 6 0x1754000854f0aa228ac45281810411022e30a807d800200cc51e81bb00fa022c04dcbc92371022e0008a83149a09d450b407d80022a0c01981bb04ae01f40738001147a293450b852121161dec2a18e5114b61de454386b50116401a03ec07d0b92095c188881a81170d74040cef7051501f60008033147a153c2a18a2b0aa2296c20988a506b2087a019c1bb00021754019906500fa039c0b18a5b010218540458a03235a0d4c157408b800233bc5438a790cae234c1ce808b07fe18d483e8a2b04fa0ff42439099136102060008033037601f40b18a5b01ce33bc54388d3073a074483285131506020453c8cb920fe1dec294816681030004541864d0b7a12840ac8a17024e4a8c51583f5052501f60dd803303a24194289800101021854018808b02be0d4c0c9860500f902060dd803311a60e740008cef150e144c541808114f216ec359865119721dec7288787227a2dcc666843706ba155409b4081800200cc0dd81d120ca1284289815902ea08840a5822514b500ce0dd8033062202042c4836306a21b2c19592730eb237f41a64081806600040dd8a870102026c071800101ce29e452680e514b6151c14640e58cae1ad400084290aaa1afc3e5878b2346285a071c0010baa0d4c45285470aa6296c515848700b5026e0198001150e0a54040c001149a1ad41888257236a46a497e835d06c21d6c35585c9098e039c1ce806d0c2a2a0a036c64d07061b02019c001149a06ec2ea806d0b12009c0198a790102026c5c5932901a2038c52d85470a8a229451582311041038e2c484a301ca08bc20e409b81ce29e45018a830126296c2a388a506b2285c17689b0812703ec1f640818d6e162400080d5017602f40498a8302e6038c14f80808127035405e80bb0b761624000809314b6151c2a2849d114a28ac14988a109fa3aa45008a17073a155465c90e31d49024e00084a30cb61d0432481fa806700040bb80e70b7a024c32d80330cd62a0a049c589089629b4068800114b6151c2a288a5145622840499094806729b412b85890002128c32d81c3255e19249398219065a28ac019834880db000452681bb150e026c53c810d01ce195c14a806d14b615842a291b714561f2424387e280db000407386570d6a280c2ea813313620d6450b806d2346121c141413384fa0d7c3cb410d80022a1c35a8a0302662a0c0718a5b0ac2151c2a288a51456121c0b48a170b6e0f1c27e84d70ed21f3c2d040e38002128c0718191090e104c0c0810d06b5064625185bb000217545158553114a1c9c1558a13142e0f1c1d081df0ef606d43c384fd0cbe17cc26184c10c9209040c886bc82670004543813314b615842ad83c7142d04ce0008a870ca216ec09981fb83f628aa099c4a3150e3f8c50b8555078e156a04dc6150002026c07385bd004e095c5268a870d6a2a0c326821914560a4452d85610a8e127435f88a50f920a4c3da84fd060e04ca148c001150e039c5418257149a1ad4251828b06ba06da145d22d065e49cc36e4219800207ee9518a168137009c12b80010b924bf434686af03f6296c2a38545114a28ac7ee81750d8a0eac208809a83f7095c2e492fd0d5e07ec06585730cee2bac29c41fb8b92095c3ac832f24a20dcc7ef8675070e07ea0ddc28b0376000414841bb853600040dd821914f10a860d78012834f0e840d381de84330004533854b0a9a150451588a514b60a8484d856904322e2c37b8f29262e2bd406880e707fa19243d08ea884330004533854b14560a842a688a50a82296c543821901ce195c3598a0306be1e5c13e835913610866018821885430004533854d114a152c5158523004e0a4a148c29114cd0a6e0dd82958baa1882149c14b117e0ecc09084c88377000412a86150002299c0dd82918a9a0a361a988a4837706ec0008a170942000414683f514ce47142a585411456296c7ee8458851b00045418a8714ce280c8e2847703d20d7c1ac89b11c961cd47e9428b800209520ddc615000206ec12aca670a9228f20ddc0010a460a64013825705161fa426181590376049a0acc315020605620ddc1bb109a28ac8ef848f04aa390c8f6842d19bd0a2e00b896f0d5e497a132c77b0efa39443d3826485071f8c3c44275950e05bc53c4209890e0822138d06923c105be0b7878d0f161f343d4826484cf099c5c1426b8096003a132c65104c9099e8ed84d084cb31dc89e426388ee4a9212ac475179611c458d41d59fc62ffc02b8feb15ae075422d425380020d6a033c6f100cd092e251855684930924082424788ee1f1211fcf9d1fd9056612b832c80cf019c0ac8b3684730d8c0544231891a4a72117c40b0b122a7c47983df0cb64abc39e8e4f0cd6125c196422d865a040c92f422982922e32112c5451455088683281d10a26058c7d686050325087e2e480271075086e0a48a00843312847ee8feb03c605f40c9421586ae25fa107ca690a9228fa106c35f06a627fa104c1e30329080e2a6886282e315044a440cda29e039a01ec03d019905262c48148819b0dcc75e80cd02e108061848021017e01fc6824091812200b20fdc0cf05c644fa0fcc7e9005a1e7c1d59101082240e410d41f586e6042a0f2c363224504660438118804f009c18987f282d307ac0f681ad087a0224206816883c712bc68441b1877e005c75881b08397) (ReplayFast.packedGroup 6 0x10dc35286b7067626d204bc00100d617540648239146e039c2a1908b14aa1e140e180f907da1cdc1ae81dd06b205e2035c5d50192292c51d8a770d6e0f1c2a183a30b76175c52c877b0cb61e1c32485ee80b31e2c268401f8066007435c861f0006185c0a68b110baa032427e82390002025c02c91b106d2018c05e918b026601ac8e68a511486007c1ac83c70a5226a418082eb1c1d01660198003003a025c30f86b909fa185c2ea80c90a3a08e4000847f0aaa02c400fc0e700b20b0c521801f23c6029202cc64b0d6e099c26883c7085627ec40087890f1e1dec3d287930ed2422405282e908de45b41d2847904fe0162058c5d5019213f4530854d08ee007c44f877506b21b8472589ac812f187c35c84fd0c2e17540648b110a3a009c0008a4b14ca29dc2a5854d0a8203b42dd8a2911460e7452c83c70d6e053435c84fd094611fc7fa8fdd0aaa1d6c08e802d081e0e6c29e86d70346090421d85f308da1e3c3a487691d45007600180330c3e000400e86b90c2e1464036c0e7012e0334058806d145e28245238265211501b635a806d02de281c2a8889106b20d4c4d189f706be09c2036ca3714220e8c2a8806d041a227a058ca4b147629dc0728a14812f28fc5428a1914f6293c845900b09a10076019801d0117187c0008617026d0076019801d0115024635586af1035022e30f861702ce03ea00ec0330006185c30f8001003a29a40af8a60803b1754000861f004e007400080e70116024203ad27300ea092a045c54d004e187c00086170116025c44b82c30a7e01f204bc64d0d6a1574375921b0f9211dc3be883921120e7403e40918002286452782670c2e29ea00ec4a314ca152c2a68a2911460a4c7ee807d07ae0eac00e885102fa488442181d9049501f67fa84a31fba047404840038066000404b861700063ab483681c10b02118479486cd173e0c1405840038baa025c0198001000601f406a858922421ae444a835306b207b450f81491a1206c4754407d80fa00cc04b8003224203842ea80c90d72000432d86490ae216ec06a80bd01764a8c0718a0108da052406d83a31435038e1ef8b8080fb000c01991210c2e000451b807d0a86295203ec097000615c40008033012e185c0019121146e035405e80bb0d72153c2a88a250436227a001c0e10066025c03e80030b761ae42ea80c909fa0004071839d074201ac5108a4314a2473435b83c7093a0d4c1ac89a9033604243c787af0d5217cc7258307048211b42cb8329065a3aa47c74109878e1adc35c84fd0e921da426d8ea502ae15541fd86cd253611b41b58ea901a101ae2dd800108ee15048e68a410ffa0d6435b83c703d2269c72587a70f521ec43d7877d0e8e1e2c39b8777201a0fec2f9865f1fa6007c88d806b0ca61c4482340e3800232e43bd87830ec21d240718a4314a21adc1e3849d252e0fe2071c0ed0a822902001c07d0066025c35c851d0c2e2c4401385d5019213f430f800101c604241ce80031125042665c87830e9204340848a20821b152c0768a1c80fb175404b80330c2e0004530807d021a038e35c851d0946185c58880270c3e00040718feb07ae0ecc1d5927303f22144196817d04de1202070c0330c2e1ae427e861f000229dc52586b701c244840c08a3a81c7000c07140e1800200cc30f80970d7213f42ea80c9004e185c5888a770a3a29942a08a5914ca15344518003073a03b40708b3281db0f1c35b8cb90ef61e0c3b0874907ee0fe42cd815709b9038e3d18e91210203b473540039fea048408e879b000503861ac81c6812f00cc30f809720da00040708ead01c6058c57d81178746056465c854904ca29a2071ca07146e28fc51d85bb0ca24a8c5198a1b08ee1f141cf81c081c3185c01940978066187c000802701c605a435c861709fa05d40c880e10a9e15442a1826519720e741d18a051416224474890810b4e025c08b40e18b7612d42ea8a19149e0e8c24d86b71972153c07087830f6605dc5164191950a292c35981818a9e28a424d8a15074616ec25a85d50a8632e43d98a590f0605de18384130e92376c1c84175896a17542a8854317f2227c52a835906a6104c684883b032a1aac0b9c5a71fc505a607180330c3e185c0b3c00102b21524534815f82be28320b1c54914c905662a48a6081c700cc30f800101c61ae430b8519140e28dc51f8a3b02de28ba071c0330c2e187c00080fb01c604de099873f026e05640afca4302de29920acc1370a8211341238a58826f29742a08a6882672984086c54114a903ee0008a0717f628ec517816f041d038e01986170c3e00042ea805b011701f4531808b0a96077c2b1826514c9022e2b18a2902de287203eca610a96289202dc4a303aa3f8c7f586ad15ae49cc735832b00b63a82019c001037600cc51e807d01c6022c07391b91d761924000810c8117022c51e40e380fa00040198a3d03762a1c07180e701f629e432b813281f700040dd8033147a01f430a80fa81c700040198a3d237200040dd8033147a01f407180fb80022a1c54180fb01ce193400080e7026746e4086c5bd1f5a0ff431987950efe422c50b40fb8002022e8dc8ff7020101f60008033147a06ec04d8001011629e45268033147a2a1c03e80e7142e039635b908b2016468a03ec001006628f48dc81bb000200cc51e807d01c7)) (q (ReplayFast.packedGroup 6 0x198c31540f18d560c2409f924909d903b600185d5005e189a072c04306ae00bc001803e814b128412491fe80cf394c5d2404380062554017c02f0042005401180030baa010c03390c9047d019e89087f91d5a008c18480c3018202fc010820124be163c96886c8808700bc00187de805f1754001802f20da1ae428c80430c2602c427e89451282253c1d18cb90f061d243af894709360f1c25b816107f1010e072802f0d72146483680030baa1894021830901c6196c1aa85d506ae0d3c033886b0aa21ba443e887910de219c05286b506be06dc43b40e38bee17fc40d4067930a24dc43681e110d6019c32d81c30c920d740fe406792ca26240fe864d00cd010e01786b90a32000c02189450aa2038a021c02f0d721754001862501ca14644a98945128215442a783a310c6250c1a9804301da08a44ab40ed81ce193431a89b9127d010e35c851920da172420981e3008620ec12c8090814b02942d3819481cb000c01786b90a3201141ab80e19292150c4a240b186aa02c2017c02f06aa0384001894a80cf019c4c140e386b2218a070c0030a9a218c1ac802e81630c241ab80890642016e1428047a4be1eac5ef832b0196050a017c05b008e00ba035c34f0e05011e00182151d5a0d5c30980030baa011c32e80871fd900be017805b00060852017c003005e016c1ab81f305fa1754035899310e624e47ff865d008d01ae1ab85d50a9a011c43c865d00d5016e017800300b6022c75686130006252c2ea80b101922c445c586130006175411b81e9128e253c35b8213078e19246c786c91d3e1b9435040b18006252c75686130d7213f40018957128e25044a786b5034e084c2a0854d01da250c32b894910c60e7407384130349016e001805b0117018c4a5405b80b6000c4a9894b0baa032423b86b905fa08dc01781e912660bac6f081cb1b19016e0178ead0006254c2ea894b0a9615044a0895712862524131805b01cd01ae0f982fd21b236342a68742805f000c10b806b0d72184c0178fed06ae021c28a897e810f0c2435c851d010b021c08f84cd1d56497a017c003129600bc041cead00c715244a2402f80d6018c5c5802f0006184c4a78941129607a435c84fd0a3a251c58881a71286031c2a080ed12920e744658ff515ea06ac05b406380d600bc0018613129e25044a586b909fa018c2a585491286251475684a3128e01d40768335073a0c4c03e406b80d60d5c001894b12a607a44a089330a2211dc72587b10f5e1cdc3bb8fd30b4a0d742aa83530d9a24fc1af895680d7021435c8003042e17540648625004a0c241a78fed1dde0b9c34a806b0a3a0f3c03687170bf2110c1b583691d2e4c24851808301a232142474089879e021e043925d0459021e195832901e21d6a042c003042e175404380851295021e00182170baa080c042c3091fda1ae417386250d2a01ac28e806d0416229c042844116490216121848e810707cc86c80b680db0cac19485fb249101ae38d84cd07e9019e32481bc80c705c44a5402f80060096101894a8007000400188110c3e000c06180c1017e02d40448083004a008400a8023010a00042ea802f20da1ae430b90b31cde424c28c83bf00c61a140338351022201940488373220a14f406485a9048a1d5a033c5d5000600bc30b80010c3e008c0128021002a42cc35c851900c6043c05a8e6f20da0304630823d04f2019c676842709660c8a033c003002a00bc30f80010046185c012802121661ae428c806320da01b2031c5d5002a00941df8021025a02d406080bf018641b48498e6f010e419c20080e31066053c587402f8c2e01ac00180bf0c3e030c060802500420054011808500021754033802f0d7233cc1eb812d2166400c031808a80cf000c060861f018601ac34280b5004a008400a80010baa049c03386b90d92307c7358e111cde02c406440678c3e019c001408b8006030c05f87f90116164c71b406b8006022430f80c301820084043800100d60d447b983590c86191434486ad01c206342b240e184d209b408c406b8c2e000c30f80bf016a07dc06180c10112020c0128021002a021400085d501c2094c01786b919e60f5c096843f198e39bc24a806b1d5a03243ad875681c3030c0608089010e471c07040b1877e1f5c05840e3816a005473780c10042021c8338401016220ca033c5011966019a070c6890c85036e2a888a4819b0c5494240b198ca301a052c4131fc614ec35586af24e61eec19540979a060584617406b8d122b9c20d802b0b9e322a032d22d233101565e3854b1695010e0b9819480670c4c1278207042206ca00fcbc10a962d2200ec0431795000e019801d20da000c30f80010c2e007c75681c10b024c5c23e8f28803f00cc001801d0c2e41b430f80011d5a13d40e084a9003e015457d8a0680ab070408b8a3f146e039c02a8477146501562dd87c51712432a00fca650a9228ea00ec01d0066007c89085d50192185c001861f000201ac04b805501ce22541ac806509a228bc2a18a4080cb1e243c5877d0f52422c03289a480ab00cc30f8003003a1ae430b801f2242025c2dd8b110baa032401382390ff6196c2b881c301f20fb4324929b24420d742d681ed0012113c876918b066e14dc0b6819d033e1abc88f85cb04820444137826d00aa06241ce8b910bae2fbc3bd872d0f0e) (ReplayFast.packedGroup 6 0x4e0009121010e0c2419082270466004c57c86b88067012c896401d803a002a014c0010c4900760008003132e0c2400080b1010a0c24000832106aa016a005c00b12aa00741ac80292242002c03e8862805300741ac8028806301cc364402d92d6150c4b64023804631ba014c00b0049009e35585c510a22bfc016402390c20fac1f88e3280170074018800a803f01740fa400b8016186c011400b803a0d640118033003a0d6400f80230c3a007450b822b114a00f47de8521025600a42c483510ef21964013818b0af60bbc00587fb05720254020818701a1002e2c485c302461d64423808f001500a630880290c22170c02f81e6807f2edc358403d803e1874541801d0c2229e41158667076200f48738fe902aa1ab401f835d00ae2a1c2c483510292024c22084390352108c23185b2807f02a401f4057a27a1f2c526805901cd00fe194832b04da040c09d8126804700741ac8003003e29c4890803e803f00741ac801f004600ce30e8b028047007c0018b3e803f031430e8523053200f409581f30e52226c680401d803a00cc4aa9121128a007c2a78942803f007c00e803312aa1ae40418149004615c4948929b034247dc4074023806600744aa912101c1007e019801d0132020c02b8033003a25544ab89330c32183c17e89531282253c01189470ac22524031846d08e6007c4a140638ca21acc286869106ba1ea4040878b00c5007e4aa861912a6183c4a780230aaa007c2d940238ca22dcc3e686e123c1007e4aa913900ee183c00f861912a6253c328894103d60bac34981150f4a008c2f08e510d621d6489e835d021502668368954810700cc00e895510c6448403ec5511289015e019805680eb154443a405780062532019c0330c22015c00e80330c3a01d42c48cef1f1619f41b48a3d020215dc450818d253e28040f681ad033210f203ac0330c360074019861d00ae01d4515807d0a9e28f203ec5130156234a03aca8314f22a1c32886b3136201d451e8551114a150c52d8fe11fee378c50180e702da09f419e40758a26029a02bc0330c3600cc3088057003a00cc30e8a8300fa01d4543407d806618745268a790d6e26c402b8a3d0ca2036c138835f06a6280a03ac09b1479007e95a8d6d003d015e019861b0066184400e9121149a29e435b8033142e0f1c54189b105d614240418a870b12015c51584731c961ea43a387650f1648dc1fd84d1073a05940ab80e70dde137406a85c3179a01d4139855503da1d644254057804e01f402b40838d6e4484328827123c20d741af87a914061e2c18880fd04820ca203ec03d0762052422091d1054101d606f826903ca0d6a02bc35b0472079413480de80670074001803320da29c2019c00300ae00cc5388003003a187c35c861714de291451a807514e6153c2a18a530ae2196c0e1864906ba26ac51181fd02923f3a03ac00314de1ad44d58a6b0ca209c41af835313f9015e0198003007f28d42a8889c8067000c00e912114e100a629087291f7a04ac15b86811a69007600e8029142d007e90b8438803b00cc00f8029000600744ce89971be200fa00ec0030052007c03a85490a9a0074014800314e237c4452401d97ae036400e8b7916620ec402b85591fea242c207856b03463cca03ac52f23a637c45dc4055809e41c200fc01f006700a4533401f8052255401480030a9a007c538854b1456020c12a8c01114a047409081af0ad62d7200fc0750c2215242a5802900ea00cc03e8057003e01541338b3480fb2d4c5ba826716dd015e291803c806700a403a85c300ae2d048ef91bb09462b241a98b3122ba00cc18a85e71a0d015e2a085c30a9211dc03e8e4b0f4e1ea439187470106015c13d82a3042e1bbc7f4839d09fe2d4c1fb8b6e8107150452d407d8132269c0e389c680eb00a40018a7080c7090407e403d829606e411192f2805300a44a580830052000c4a6894b0d7214742a0854d0a96252443184a3166200f435888511d663fa44a14029800618740148ead021100a6014861d0192000c07c8a6f14be185c522806314d6099c07340638d721474001861d14be03942a591cf038e288a014c02900c63ab404540638052252c0318003005225343078003005225344a580ed0a82152c4a4807509462cc405686b110a20c4c1d7807d128500f62f080ae8053187404f4017802e00a409e84ad007a25e204fc617013d042652f85491469027e0018a5f01f203b41a9809e81f3000c30f8619129903b607680c50c3a252a076c20301cb1874062c00314be000c2a6889c813f29cc5078a6f14d627f423b835f0cc1014e2e483d4808725c40ae8874805f49241954023875a0ed442840038baa000c017804300a6008c00a90c9069e20bc003885f00fe0d541af818f0fdd014e021835700860d5404f80ed01ca010c184802f00061754062834f1276014c2fe828501f213c443d899b130e259c4c881e1023609f46f18e5519ed03e60218309005e172493c81e680a7000c017804301ca03b404f8fed13220c241a786f90ada49e46f1806b0c0e014a062c3091835027e021835700860d540178003007200bc00180f901da010c18485d5069e13c404f828515da197492f80051e5a012c89680c4813f0c247f6809f01f71a5438d40f98baa000c0178043061203b42e4881b04b609641aa834f051e))) (q (q (ReplayFast.packedGroup 6 0x10a012c3510c36003c1a7801b103e005600a9149087100660078351069e186c00d823508522aec1a086cd002a185402a4015a29209ac21f400f801e186c007834f002318644aa400f802200f4007834f046a0d4c0278863002a15c40264015802200f4027834f000625541a98613002a00944ad85190b6e006407a839280331464050401590c6121c026400f80220054020800f0916032c0c18057007214ea007c04f001e0d3c029400f80822bd4243836524fe0d141a88011009e01042438af506ca49fc1a986990d3e0d04172800304c224a400c84a3001e3d9421f404186a20d4c1a7843d050203a40209291009e0092026c54d1295010621e8351002200f41a9828101d61a8402a85ff008214dc8618134808310f421c804d00220d4401e8353050203ac35080550bfe01040c28531068a206201ec4131946115c1438643007a060c334825d15ea1efa00ac0150ff21b5202bc183233a2c0202ac43d050203ac925404f8c3e007a008c0110826103c027933b0686015430a86b10422174a02ac34f06860044209804f26760d4420792f705121ac42e980538c262552027c34f046900461a3853d0946004421e8487008500461a88353068e0cfc008809d0502006424384850d3214f4355853b17fe1b2c86080cb1e6900461a3853d09460d0c008402b92be00044f8402793ca27d42b089e6803f009c00f401b8056006c11e404b901e01262b892990cb5011e1a7812a8087010c001835713d215244f14043800622d2020c53d21861bea01ec1850831009e0008026807311740ed40338006277a017cbf1198a0fac664402d86ae0d547bc402780062582010c147028a02e47c0401f800627ca00ec205047a000488b4017817602e41b64013839a073c366400ba0420b5405c8302800b25644b1400380160d5c00280b5017e000c0058355000249ec0098017000e01fc184820118ba17048d2834f003e492407881f721ee2b8a00bc0130c1e000a009c309000200140018f5f0186030405f80b500424244194807f000e1ae42b28619065a139c018400b800a000c408860f000a204407c80031ebe030c06080bf016a1a14005894f0606254c009906d129607dc24a894108ee005c32580e6802f384c1be8dd28027001440880f9001602d400a8071018602fc060909100063d7c34280212126019404880ad16aa0dcc35c86c9183e04b404585a91c09002e00280030c3a2042001c0050006201400087e6800b004c002800b0612005c30685c118ba11ec7f6860f049a007200bc0170016004c0018001132e184c002906d061240641ab83550de607cc1428ead0d723da44b891490bf201b405b848f004e0cb403592490b9200cc4fc4027869e000411d85fb0bfe014c02581bf2259005e0058013000600044cb8613000a41b4184834f1fda0d5c40586f303e61ae47778971079217e40368039016e0b7c2fd85ff26a2383426f91048027002c000801306aa0014017802d0c3224ec0038357069e00f418480031dde005c1968329027e3bec083820b06e63f7c34c81ef114e0aec4cf887b133225d461e8bef03c2266c03483330cae08746c9401780160014009802f069e00b430c8007002e00f40008eef06aa24ec1ab830920a6009c1e7812904be497402482d306562fbc128816b197d009e01e83090002128484681251d56009a017c03d0002013c020402d80160004314800b06ae0d3c002801306aa000401e830920da3ab435c81f31dde30e401680cd065a04a492484e90e06436402885c31176123c05b8868805b002c0028013007a0d5c7568c39079e000477786b920da0d3c184825f24ba02ec067802f065612541ed85e10e0607cc86c80b700590106113802708f500f618480010642089c11980270e65004e00580010006265c35c8013007300140058309065a000c00083570071004e00580050006000400989971d5a1ae4001800b000200141848357079e4974195803980d621d42a3898e8027001400583090002000c1ab834f06420d544cb80a515da41b435c81f31ed24524009832d1c9e138c27481050096010a009c0030016000418483211ed20d5c002899720da07cc35c834f04761eac025832b1c9e13a40214005802600e430680048073000c0058001002600143098996803b0004838400580160c24009801d045a001412c860f0b8246949178c0b049a0d5c000805502510076002801300160c242e0860f0d620c8411982270fd20d5c01c400580160d5c001800b0002265c0098309003a1ae40718005045a010434a85fb0a3a1ac432d8e76800b0074001800b0002265c009830901c61b2c1b480c90d920d3c35c832106aa0a1474582ad15da497c002823b0bf6180402586b102a610fc283803d2242196c259403d8de607cc05b401d8006002c00e8041000200f2020c01300160c24116825901f50076001800b0002004c184834f06420d54142925f0bf608ec00286b10096007401ec0751301007600189971d16197403380032242180437981f30b1a025c22382768027002c1ab803d00160c7c01e800b003a0104009840706aa4bd40008ae10bd212fc90b89751332262c0468b8f01ad0106005801d007a2754184803f8002022201cc00b000200e2009c01d001600f400080130612022201ec01d00160c2400083210bc6011c40d87ab007d) (ReplayFast.packedGroup 5 0x4001895c801f44f4006c5bb0ca21f243e587cd0efa1e2c3708cb9199a0f8c348400b800627a2004c01f00060024676800b0cb615c436686a718260d3c30b893c801733b4004844b0cb619fc00585711eea1b3494888a1103a00341a08014801b002432d800b19da19fc94888a1089615c47ba80191039002e00485710d9a423c2c48367001a185c005400d8012004c585800d0c2e4aea006c0090ae21b340e992af096216243ce865b001a003c1ab9023181a24f2007c0090ae21b347ba865b0f3a0d9c0e992af0a76004c585908f086600340eb867f025600441e7800106aa0a5c41487d8801b075c0098e04801333b42b880092522005c32d86cd2536003c34e848d12e6074c006400f803e15c40049291002e00c40078ced25361b3400e80d101e6006c28b87591c0900760e988072599006e0049291002e1eb400d401788be196a007c57100124a44976800f002e1fac1ef801d004630e4095812900a2044c014402380de445200ec00f003a128c023401d802e1eb40078c5e802f00249488571002e4684241801b80921a1432d401780124a4432d845f103a00242b886cd0092196c0e981390d09003e2b886cd001e074c0bf80030701003e2b886cd06a6003c0018016801f15c429d865b00120124948845f001a03fc209900e801b15c440a800c801333b42b88009001e07b40ce853b00920664025400f8012003c00f85710f3a004c0238380801f2a7c2b8800925da16243bc917f026216b43829115007e04aa004c0030ae2002440a8f950d9a004c1c0800f06822072004c1c30036007467685710d7616640e68009017a034c0f680f701de03a400b8a9f2306050400f879d0a2e196c588803101923bd431683df0f5a0d441dc86b1022a2c3c011834f004a0d2c31e853a804b071429380250a6a1a8c01a802f02a211246328cdb18920a7443f402f8d46159c3b5876f0e0202cc15e8d79005e42b46874035838a114c26a856723f61db415e8ee318921b8c1f58c44804b01ec71d85670eda1dac3b786e70e9a02cc15f82bd088a00bc6248683080a00ec6fd84d3188d00260e68ced0ae2196c00482e308ca0db489481ee803b15c407a801d03860d44819401d96ee07fa00dc571003614ec0e486cd06820e0200dc5710d9215c4232801b0172007c1c0834f0c3a24f200dcced0ae200243664019800648841a9817a802b028c7a14011863e04ba007c00f06a20d3c1a98015002208da00ac00f069e0d4400c8413007a00d400e801b228a005200cc351001e0d3c30d8019062e00e489992a90d8500661a8800f069e186c00d8019004a185499d80dc80730d441a7800f103e)) (q (ReplayFast.packedGroup 3 0xc003834f06de3da47779107216a01e419080c700c21ab400980050752003200bc34f002b000c00380010009003e000802c801b38041be8db080170014665400980060054001893d003e187c30b861d006600ac4f689eb001a1ae4007800b0a3200244f1854313cd003e00f8003127a187c015861713da152c4f0835906a626844ee8a7f0a92039c4f180030fe244840e3800b0a82279a006c5bb000627d4132800f001a2dcc2eb835f0aaa0e741d189dd13c644948018026802b007c0cb86b9111e14642a6800a800f00540008007224200241ab8044802b000c008c011000215341ab8864802742d474585e88023) (q (ReplayFast.packedGroup 2 0x7c002906d00020c7c0058021150200da005c4f71db607c2002c01f00060d3c003836f001a41b4002851916c200540ad400580060d3c0038001000a007c0068003069e001c1b7906d078a0d5c00f8001001a000c1a7800706de41b4956800b079a00041e7800706de0d540078ecf051e330449a400d8002) (ReplayFast.packedGroup 0 0x240018011002e000c0038be10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29240 : (runProg 6 (evenMask 217) (s29240,get4 s29240 0) p29240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h64 h76 h94 h96 h100 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u12 Z1400 12) 28) 32)
  have u26 := (R u32 (R u28 (R u12 Z1406 12) 28) 32)
  have u20 := (R u32 (R u28 (R u12 Z1411 12) 28) 32)
  have u60 := (R u32 (R u28 (R u12 Z1413 12) 28) 32)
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
  have good : Claims4 f s29240 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4287 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5336 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z6733,Z1893,Z1893⟩,⟨(R u116 Z2649 116),Z7697,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4925 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5414 u26 26),Z1044,Z1044⟩,⟨Z2055,Z6892,Z2055,Z2055⟩,Z2872⟩,⟨⟨(R u1 Z398 1),Z5026,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R Z5688 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2244,Z7078,Z2244,Z2244⟩,Z3443⟩,⟨⟨Z638,(R Z5151 u20 20),Z638,Z638⟩,⟨Z1659,Z5790,Z1659,Z1659⟩,⟨Z2439,Z7366,Z2439,Z2439⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4362 u27 27) u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z892,(R Z5366 u26 26),Z892,Z892⟩,⟨Z1922,Z6775,Z1922,Z1922⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7778,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z297,(R Z4948 u26 26),Z297,Z297⟩,⟨Z1088,(R Z5458 u27 27),Z1088,Z1088⟩,⟨(R u121 Z2112 121),Z6918,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z484,Z5046,Z484,Z484⟩,⟨(R (R Z1338 u92 92) u122 122),Z5708,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7144,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3525⟩,⟨⟨(R u94 Z681 94),(R (R Z5193 u26 26) u27 27),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1724,Z5818,Z1724,Z1724⟩,⟨Z2463,Z7433,Z2463,Z2463⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4548 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5382 u26 26),Z917,Z917⟩,⟨(R (R Z1976 u110 110) u118 118),Z6813,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7824,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4968,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z5508 u27 27) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6973,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5076 u20 20) u26 26) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u94 Z1476 94),(R Z5736 u60 60),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7198,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3649⟩,⟨⟨(R u7 Z720 7),Z5260,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5845 u60 60),Z1763,Z1763⟩,⟨(R u121 Z2535 121),Z7464,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4904 u20 20),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z967,(R Z5398 u26 26),Z967,Z967⟩,⟨(R u71 Z2016 71),Z6859,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2851⟩,⟨⟨(R u7 Z342 7),Z5005,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z5661 u60 60) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,Z7038,Z2217,Z2217⟩,Z3335⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R (R Z5100 u20 20) u27 27) u60 60),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1591,Z5769,Z1591,Z1591⟩,⟨Z2413,Z7274,Z2413,Z2413⟩,Z3716⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R (R Z5316 u26 26) u27 27),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨Z1817,(R Z5868 u60 60),Z1817,Z1817⟩,⟨(R u116 Z2589 116),Z7517,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4130 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4298 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5354 u26 26) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,Z6743,Z1898,Z1898⟩,⟨Z2658,Z7704,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4930,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R (R Z5419 u27 27) u100 100),Z1060,Z1060⟩,⟨Z2071,Z6896,Z2071,Z2071⟩,Z2876⟩,⟨⟨(R u65 Z422 65),Z5033,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5692 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2251 12),Z7103,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3489⟩,⟨⟨Z647,(R Z5156 u20 20),Z647,Z647⟩,⟨(R u65 Z1689 65),Z5795,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,Z7394,Z2444,Z2444⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4392,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,(R Z5370 u26 26),Z902,Z902⟩,⟨Z1928,Z6786,Z1928,Z1928⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7790,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4952 u27 27),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,(R (R Z5471 u27 27) u60 60),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z6924,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z488 u76 76),Z5050,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1389 u92 92) u123 123),Z5712,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u46 Z2297 46),Z7153,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3546⟩,⟨⟨Z689,(R Z5201 u26 26),Z689,Z689⟩,⟨Z1735,Z5825,Z1735,Z1735⟩,⟨Z2487,Z7438,Z2487,Z2487⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4644 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5386 u26 26),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1986 7),Z6824,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2825⟩,⟨⟨(R u71 Z329 71),(R Z4977 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5559,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6977,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z545,(R (R Z5080 u20 20) u26 26),Z545,Z545⟩,⟨Z1485,(R Z5745 u60 60),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7227,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3658⟩,⟨⟨(R u71 Z733 71),Z5285,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,Z5849,Z1787,Z1787⟩,⟨(R u121 Z2544 121),Z7471,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4909 u20 20) u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u116 Z1000 116),(R Z5402 u26 26),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2022 71),Z6866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2855⟩,⟨⟨(R u71 Z362 71),(R Z5010 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1191 32),(R Z5669 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2224,Z7048,Z2224,Z2224⟩,Z3357⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5127 u20 20) u100 100),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1597,(R Z5777 u60 60),Z1597,Z1597⟩,⟨Z2426,Z7296,Z2426,Z2426⟩,Z3722⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R (R Z5320 u26 26) u27 27),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨Z1823,Z6713,Z1823,Z1823⟩,⟨(R (R Z2611 u118 118) u122 122),Z7597,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4172 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4308 u26 26) u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5358 u26 26) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z6755,Z1903,Z1903⟩,⟨(R u116 Z2696 116),Z7713,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z286,(R (R Z4940 u26 26) u100 100),Z286,Z286⟩,⟨Z1072,(R Z5425 u27 27),Z1072,Z1072⟩,⟨(R Z2078 u100 100),Z6902,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z430 65),Z5037,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R Z5699 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2260 12),Z7113,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3501⟩,⟨⟨Z652,(R (R Z5170 u20 20) u60 60),Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z5800 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2450,Z7407,Z2450,Z2450⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,(R Z5374 u26 26),Z906,Z906⟩,⟨Z1951,Z6792,Z1951,Z1951⟩,⟨Z2738,Z7799,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z316 7),(R Z4957 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1110 94),(R (R Z5486 u27 27) u60 60),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2128 121),Z6934,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z492 u76 76),(R Z5056 u60 60),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1393 u123 123),Z5717,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2334,Z7163,Z2334,Z2334⟩,Z3613⟩,⟨⟨(R Z700 u110 110),(R (R Z5206 u26 26) u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1755,(R Z5833 u60 60),Z1755,Z1755⟩,⟨(R (R Z2503 u110 110) u128 128),Z7453,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4666 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z947,(R Z5390 u26 26),Z947,Z947⟩,⟨(R u7 Z1993 7),Z6848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2830⟩,⟨⟨(R u71 Z333 71),(R Z4995 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5582 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2202,Z7001,Z2202,Z2202⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u12 Z551 12),(R (R Z5084 u20 20) u26 26),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5754,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7260,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3666⟩,⟨⟨(R u71 Z742 71),(R Z5296 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z5854,Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z7480,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4913 u20 20),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1008,(R (R Z5406 u26 26) u60 60),Z1008,Z1008⟩,⟨Z2041,Z6880,Z2041,Z2041⟩,Z2860⟩,⟨⟨(R u71 Z366 71),Z5014,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R (R Z5678 u60 60) u100 100),Z1212,Z1212⟩,⟨Z2233,Z7060,Z2233,Z2233⟩,Z3384⟩,⟨⟨Z605,(R (R Z5132 u20 20) u100 100),Z605,Z605⟩,⟨(R Z1602 u96 96),Z5782,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2430,Z7303,Z2430,Z2430⟩,Z3756⟩,⟨⟨(R Z806 u76 76),(R (R Z5324 u26 26) u27 27),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1831,Z6719,Z1831,Z1831⟩,⟨(R Z2635 u52 52),Z7634,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4256 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4342 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5362 u26 26) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1914,Z6760,Z1914,Z1914⟩,⟨(R u116 Z2703 116),Z7771,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z292,(R Z4944 u26 26),Z292,Z292⟩,⟨Z1076,(R (R (R Z5452 u27 27) u60 60) u100 100),Z1076,Z1076⟩,⟨Z2083,Z6909,Z2083,Z2083⟩,(R u116 Z2910 116)⟩,⟨⟨(R u12 Z441 12),Z5041,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1282,(R Z5704 u100 100),Z1282,Z1282⟩,⟨Z2280,Z7137,Z2280,Z2280⟩,Z3517⟩,⟨⟨Z663,(R (R Z5185 u20 20) u60 60),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z5814 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z7419,Z2454,Z2454⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4488 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z913,(R Z5378 u26 26),Z913,Z913⟩,⟨(R (R Z1971 u110 110) u118 118),Z6799,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2757,Z7812,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R Z4961 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),(R Z5498 u27 27),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2164,Z6939,Z2164,Z2164⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z519 u27 27),(R Z5066 u20 20),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5726,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7191,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u7 Z713 7),(R Z5251 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1759 u100 100),(R Z5841 u60 60),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2507,Z7458,Z2507,Z2507⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4704 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5394 u26 26),Z958,Z958⟩,⟨(R u71 Z2007 71),Z6855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2839⟩,⟨⟨(R u7 Z338 7),(R (R Z5000 u60 60) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5655 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z7015,Z2212,Z2212⟩,Z3322⟩,⟨⟨(R u12 Z555 12),(R (R Z5088 u20 20) u27 27),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5765,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2404,Z7265,Z2404,Z2404⟩,Z3691⟩,⟨⟨(R u71 Z749 71),(R Z5310 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u100 100),(R Z5862 u60 60),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7487,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4918 u20 20),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1017 u92 92),(R (R Z5410 u26 26) u60 60),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2049,Z6887,Z2049,Z2049⟩,Z2865⟩,⟨⟨(R u71 Z370 71),Z5018,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1227,(R Z5683 u100 100),Z1227,Z1227⟩,⟨(R Z2240 u123 123),Z7071,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3390⟩,⟨⟨Z625,(R Z5142 u20 20),Z625,Z625⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5786 u60 60),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2434,Z7336,Z2434,Z2434⟩,Z3763⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5330 u26 26),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1842 u52 52),Z6726,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2642 116),Z7662,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4276 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4290 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z5338 u26 26) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z6739,Z1894,Z1894⟩,⟨Z2651,Z7698,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4926,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R Z5415 u26 26) u60 60),Z1046,Z1046⟩,⟨Z2058,Z6893,Z2058,Z2058⟩,Z2873⟩,⟨⟨(R u65 Z415 65),(R Z5027 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),(R Z5689 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u12 Z2246 12),Z7079,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3445⟩,⟨⟨Z641,(R Z5153 u20 20),Z641,Z641⟩,⟨(R u1 Z1663 1),Z5791,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z7379,Z2440,Z2440⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4364 u27 27) u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R Z5367 u26 26),Z894,Z894⟩,⟨Z1923,Z6782,Z1923,Z1923⟩,⟨(R u116 Z2714 116),Z7781,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z298,(R Z4949 u26 26),Z298,Z298⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5462 u27 27) u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z6920,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z485,Z5047,Z485,Z485⟩,⟨Z1378,Z5709,Z1378,Z1378⟩,⟨(R (R Z2293 u76 76) u100 100),Z7145,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3528⟩,⟨⟨Z683,(R (R Z5196 u26 26) u100 100),Z683,Z683⟩,⟨Z1726,Z5820,Z1726,Z1726⟩,⟨Z2472,Z7435,Z2472,Z2472⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4594,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5383 u26 26),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1977,Z6818,Z1977,Z1977⟩,⟨(R (R Z2769 u118 118) u125 125),Z7833,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4969,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5534,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6974,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z541 u76 76),(R (R Z5077 u20 20) u26 26),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u94 Z1478 94),Z5737,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7199,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),(R Z5266 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u100 100),Z5846,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2538 121),Z7467,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4905 u20 20) u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z5399 u26 26),Z969,Z969⟩,⟨(R u71 Z2018 71),Z6860,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2852⟩,⟨⟨(R u7 Z343 7),Z5006,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z5663 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2219,Z7044,Z2219,Z2219⟩,Z3351⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z5101 u20 20) u27 27),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1592,Z5770,Z1592,Z1592⟩,⟨Z2417,Z7278,Z2417,Z2417⟩,Z3718⟩,⟨⟨(R u12 Z771 12),(R (R Z5317 u26 26) u27 27),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1819,(R Z5869 u60 60),Z1819,Z1819⟩,⟨(R u116 Z2590 116),Z7518,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4144 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4300 u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z5355 u26 26) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z6744,Z1899,Z1899⟩,⟨(R Z2665 u123 123),Z7705,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z247,Z4931,Z247,Z247⟩,⟨Z1062,(R Z5421 u27 27),Z1062,Z1062⟩,⟨Z2072,Z6897,Z2072,Z2072⟩,Z2877⟩,⟨⟨(R u65 Z424 65),(R Z5034 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R Z5696 u60 60) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2253,Z7107,Z2253,Z2253⟩,Z3491⟩,⟨⟨Z649,(R (R Z5163 u20 20) u60 60),Z649,Z649⟩,⟨(R u65 Z1692 65),Z5796,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2446,Z7398,Z2446,Z2446⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4396,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,(R (R Z5371 u26 26) u60 60),Z903,Z903⟩,⟨Z1931,Z6788,Z1931,Z1931⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7791,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4954 u27 27) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u94 Z1104 94),(R Z5472 u27 27),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u121 Z2123 121),Z6925,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z489 u76 76),(R Z5052 u60 60),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5714,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u46 Z2304 46),Z7154,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3550⟩,⟨⟨(R u94 Z690 94),(R Z5202 u26 26),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1743,(R Z5826 u60 60),Z1743,Z1743⟩,⟨Z2489,Z7440,Z2489,Z2489⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4650,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z943 u27 27),(R Z5387 u26 26),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1987 7),Z6831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2826⟩,⟨⟨(R u71 Z330 71),(R Z4991 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5564 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6978,Z2189,Z2189⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u12 Z547 12),(R (R Z5081 u20 20) u26 26),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1487,(R Z5748 u60 60),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7239,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3661⟩,⟨⟨(R u71 Z736 71),Z5286,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R Z5850 u60 60),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z7473,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4910 u20 20),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1002,(R Z5403 u26 26),Z1002,Z1002⟩,⟨(R u71 Z2023 71),Z6869,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2856⟩,⟨⟨(R u71 Z363 71),Z5011,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1197 32),(R (R Z5670 u60 60) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2226,Z7049,Z2226,Z2226⟩,Z3359⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5128 u20 20) u100 100),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1598,Z5779,Z1598,Z1598⟩,⟨Z2427,Z7298,Z2427,Z2427⟩,Z3752⟩,⟨⟨Z788,(R (R Z5321 u26 26) u27 27),Z788,Z788⟩,⟨Z1825,Z6715,Z1825,Z1825⟩,⟨Z2613,Z7605,Z2613,Z2613⟩,(R Z4176 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4322 u27 27) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z5359 u26 26) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z6756,Z1905,Z1905⟩,⟨(R u116 Z2697 116),Z7726,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z288,(R Z4941 u26 26),Z288,Z288⟩,⟨Z1073,(R Z5426 u27 27),Z1073,Z1073⟩,⟨(R Z2079 u100 100),Z6903,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5038,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5701 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z7114,Z2269,Z2269⟩,Z3503⟩,⟨⟨Z653,(R Z5175 u20 20),Z653,Z653⟩,⟨(R u65 Z1700 65),Z5804,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,Z7410,Z2451,Z2451⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4472 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R Z5375 u26 26),Z910,Z910⟩,⟨Z1954,Z6794,Z1954,Z1954⟩,⟨(R (R Z2740 u54 54) u61 61),Z7800,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4958 u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1113 94),(R Z5489 u27 27),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2131,Z6935,Z2131,Z2131⟩,(R u57 Z3029 57)⟩,⟨⟨Z493,(R (R Z5057 u20 20) u26 26),Z493,Z493⟩,⟨Z1447,Z5722,Z1447,Z1447⟩,⟨Z2336,Z7167,Z2336,Z2336⟩,Z3614⟩,⟨⟨Z705,(R (R Z5220 u27 27) u60 60),Z705,Z705⟩,⟨Z1756,(R Z5835 u60 60),Z1756,Z1756⟩,⟨(R (R Z2504 u110 110) u128 128),Z7454,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4668 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z948,(R Z5391 u26 26),Z948,Z948⟩,⟨(R u7 Z1995 7),Z6849,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2831⟩,⟨⟨Z334,(R Z4996 u100 100),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5584 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2206,Z7005,Z2206,Z2206⟩,Z3318⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5085 u20 20) u26 26),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5759 u60 60),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7261,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3670⟩,⟨⟨(R u71 Z745 71),(R Z5301 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1802,(R Z5855 u60 60),Z1802,Z1802⟩,⟨Z2556,Z7482,Z2556,Z2556⟩,(R Z4052 u20 20)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4914 u20 20),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 Z1009 116),(R Z5407 u26 26),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2042,Z6884,Z2042,Z2042⟩,Z2862⟩,⟨⟨(R u71 Z367 71),Z5015,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1215,(R Z5679 u100 100),Z1215,Z1215⟩,⟨(R Z2236 u123 123),Z7061,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3385⟩,⟨⟨Z609,(R (R Z5134 u20 20) u100 100),Z609,Z609⟩,⟨(R Z1603 u96 96),Z5783,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2431,Z7308,Z2431,Z2431⟩,Z3757⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R Z5325 u26 26) u27 27) u60 60),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1833,Z6720,Z1833,Z1833⟩,⟨(R Z2637 u52 52),Z7639,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4266 u26 26) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4346 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5363 u26 26),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1919,Z6761,Z1919,Z1919⟩,⟨(R u116 Z2705 116),Z7772,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z293,(R Z4945 u26 26),Z293,Z293⟩,⟨Z1077,(R (R Z5453 u27 27) u100 100),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6911,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u12 Z453 12),Z5043,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u94 Z1319 94),(R (R Z5705 u60 60) u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2289 u100 100),Z7138,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3519⟩,⟨⟨(R u46 Z667 46),(R (R Z5188 u20 20) u60 60),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1706,Z5815,Z1706,Z1706⟩,⟨(R u46 Z2456 46),Z7423,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4500 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z914,(R Z5379 u26 26),Z914,Z914⟩,⟨(R Z1973 u118 118),Z6801,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2758,Z7818,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R Z4963 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5502 u27 27),Z1129,Z1129⟩,⟨Z2166,Z6942,Z2166,Z2166⟩,Z3211⟩,⟨⟨Z531,(R (R Z5071 u20 20) u60 60),Z531,Z531⟩,⟨(R (R Z1470 u30 30) u61 61),Z5729,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7193,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3635⟩,⟨⟨(R u7 Z714 7),(R Z5252 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u100 100),Z5842,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2509 57),Z7460,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4716 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R Z5395 u26 26) u60 60),Z961,Z961⟩,⟨(R u71 Z2010 71),Z6856,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2848⟩,⟨⟨(R u7 Z339 7),Z5002,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5656 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,Z7017,Z2213,Z2213⟩,Z3325⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5092 u20 20) u27 27),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5766 u60 60),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2405,Z7266,Z2405,Z2405⟩,Z3696⟩,⟨⟨(R u71 Z751 71),(R Z5312 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u100 100),Z5863,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7503,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4919 u20 20) u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5411 u26 26),Z1023,Z1023⟩,⟨Z2052,Z6888,Z2052,Z2052⟩,Z2866⟩,⟨⟨Z386,(R Z5019 u60 60),Z386,Z386⟩,⟨(R Z1229 u96 96),(R (R Z5685 u60 60) u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2241 u123 123),Z7073,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3422⟩,⟨⟨Z629,(R (R Z5146 u20 20) u60 60),Z629,Z629⟩,⟨(R u32 Z1614 32),Z5787,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2435,Z7339,Z2435,Z2435⟩,Z3775⟩,⟨⟨Z811,(R Z5333 u26 26),Z811,Z811⟩,⟨(R Z1843 u52 52),Z6727,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2643 116),Z7667,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4278 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4292 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z5352 u26 26) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z6740,Z1895,Z1895⟩,⟨Z2652,Z7701,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4927,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5416 u26 26),Z1049,Z1049⟩,⟨Z2059,Z6894,Z2059,Z2059⟩,Z2874⟩,⟨⟨(R u65 Z418 65),Z5029,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),(R Z5690 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2247,Z7084,Z2247,Z2247⟩,Z3446⟩,⟨⟨Z644,(R Z5154 u20 20),Z644,Z644⟩,⟨(R u1 Z1666 1),Z5793,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,Z7384,Z2441,Z2441⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4368 u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R Z5368 u26 26),Z897,Z897⟩,⟨Z1924,Z6784,Z1924,Z1924⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7787,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4950 u26 26) u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5465 u27 27),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6921,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2941 57)⟩,⟨⟨Z486,Z5048,Z486,Z486⟩,⟨Z1379,Z5710,Z1379,Z1379⟩,⟨(R (R Z2294 u76 76) u100 100),Z7147,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3534⟩,⟨⟨(R u94 Z684 94),(R Z5198 u26 26),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1728,(R Z5821 u60 60),Z1728,Z1728⟩,⟨(R Z2479 u64 64),Z7436,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4616 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z5384 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),Z6821,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7834,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4971,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5543,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),Z6975,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z543 u76 76),(R (R Z5078 u20 20) u26 26),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u94 Z1479 94),Z5740,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7203,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3653⟩,⟨⟨(R u7 Z723 7),Z5269,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z7469,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4906 u20 20) u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z997,(R Z5400 u26 26),Z997,Z997⟩,⟨(R u71 Z2019 71),Z6864,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2853⟩,⟨⟨(R u7 Z344 7),Z5007,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,(R Z5664 u100 100),Z1177,Z1177⟩,⟨Z2220,Z7045,Z2220,Z2220⟩,Z3352⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5105 u20 20),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1594,(R Z5772 u60 60),Z1594,Z1594⟩,⟨Z2423,Z7289,Z2423,Z2423⟩,Z3719⟩,⟨⟨Z773,(R (R Z5318 u26 26) u27 27),Z773,Z773⟩,⟨Z1820,(R Z5871 u60 60),Z1820,Z1820⟩,⟨Z2596,Z7531,Z2596,Z2596⟩,(R Z4162 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4302 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5356 u26 26) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,Z6748,Z1900,Z1900⟩,⟨(R u116 Z2693 116),Z7707,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z267,(R Z4935 u60 60),Z267,Z267⟩,⟨Z1067,(R Z5422 u27 27),Z1067,Z1067⟩,⟨Z2076,Z6898,Z2076,Z2076⟩,Z2878⟩,⟨⟨(R u65 Z427 65),Z5035,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5697 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2255 12),Z7109,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3498⟩,⟨⟨Z650,(R Z5165 u20 20),Z650,Z650⟩,⟨(R u65 Z1694 65),Z5797,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2448,Z7400,Z2448,Z2448⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4408,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z904,(R Z5372 u26 26),Z904,Z904⟩,⟨(R u46 Z1933 46),Z6789,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2719,Z7793,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),(R Z4955 u27 27),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1107 94),(R Z5474 u27 27),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2125 121),Z6928,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z490 u76 76),(R Z5054 u60 60),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5715 u60 60),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2310,Z7158,Z2310,Z2310⟩,Z3589⟩,⟨⟨(R u94 Z692 94),(R Z5203 u26 26),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1744,Z5827,Z1744,Z1744⟩,⟨Z2498,Z7441,Z2498,Z2498⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z944,(R (R Z5388 u26 26) u60 60),Z944,Z944⟩,⟨(R u7 Z1990 7),Z6832,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2827⟩,⟨⟨(R u71 Z331 71),(R Z4992 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5574,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6983,Z2198,Z2198⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u12 Z548 12),(R (R Z5082 u20 20) u26 26),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1499 u125 125),(R Z5750 u60 60),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7257,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3663⟩,⟨⟨(R u71 Z739 71),(R Z5290 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1789,Z5851,Z1789,Z1789⟩,⟨(R u121 Z2548 121),Z7475,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3884⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4911 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 Z1003 116),(R Z5404 u26 26),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2030,Z6874,Z2030,Z2030⟩,Z2858⟩,⟨⟨(R u71 Z364 71),Z5012,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5672 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2228,Z7056,Z2228,Z2228⟩,Z3372⟩,⟨⟨Z599,(R (R Z5130 u20 20) u100 100),Z599,Z599⟩,⟨(R Z1600 u96 96),Z5780,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2428,Z7299,Z2428,Z2428⟩,Z3753⟩,⟨⟨Z799,(R (R Z5322 u26 26) u27 27),Z799,Z799⟩,⟨Z1827,Z6716,Z1827,Z1827⟩,⟨Z2632,Z7607,Z2632,Z2632⟩,(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4330 u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R Z5360 u26 26) u100 100),Z859,Z859⟩,⟨Z1908,Z6757,Z1908,Z1908⟩,⟨(R u116 Z2699 116),Z7769,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z289,(R Z4942 u26 26),Z289,Z289⟩,⟨Z1074,(R (R Z5429 u27 27) u60 60),Z1074,Z1074⟩,⟨(R Z2081 u100 100),Z6905,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z436,Z5039,Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5702 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,Z7117,Z2271,Z2271⟩,Z3505⟩,⟨⟨Z654,(R (R Z5176 u20 20) u60 60),Z654,Z654⟩,⟨(R u65 Z1701 65),Z5810,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2452,Z7411,Z2452,Z2452⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4484 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z911,(R Z5376 u26 26),Z911,Z911⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨(R (R Z2741 u54 54) u61 61),Z7808,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4959 u27 27),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1116 94),(R (R Z5492 u27 27) u60 60),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2136,Z6937,Z2136,Z2136⟩,(R u57 Z3030 57)⟩,⟨⟨(R u12 Z497 12),(R (R Z5058 u20 20) u27 27),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1458,(R Z5723 u60 60),Z1458,Z1458⟩,⟨Z2339,Z7169,Z2339,Z2339⟩,Z3617⟩,⟨⟨(R u7 Z707 7),Z5226,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z5836,Z1757,Z1757⟩,⟨(R Z2505 u128 128),Z7456,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3835⟩⟩,⟨⟨⟨Z87,Z4670,Z87,Z87⟩,⟨Z950,(R Z5392 u26 26),Z950,Z950⟩,⟨(R u7 Z1996 7),Z6851,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2832⟩,⟨⟨(R u7 Z335 7),(R Z4997 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5586 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z7008,Z2207,Z2207⟩,Z3319⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5086 u20 20) u26 26) u60 60),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5761,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2401,Z7262,Z2401,Z2401⟩,Z3689⟩,⟨⟨(R u71 Z746 71),Z5303,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,(R Z5858 u60 60),Z1805,Z1805⟩,⟨Z2560,Z7483,Z2560,Z2560⟩,(R Z4058 u26 26)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4915 u20 20),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u116 Z1012 116),(R Z5408 u26 26),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2044,Z6885,Z2044,Z2044⟩,Z2863⟩,⟨⟨(R u71 Z368 71),Z5016,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1220,(R Z5680 u100 100),Z1220,Z1220⟩,⟨(R Z2238 u123 123),Z7064,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3386⟩,⟨⟨Z615,(R (R (R Z5136 u20 20) u60 60) u100 100),Z615,Z615⟩,⟨(R Z1604 u96 96),(R Z5784 u60 60),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2432,Z7309,Z2432,Z2432⟩,Z3761⟩,⟨⟨(R Z808 u96 96),(R (R Z5326 u26 26) u27 27),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1836,Z6723,Z1836,Z1836⟩,⟨(R Z2638 u52 52),Z7652,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R (R Z4268 u26 26) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4350 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5364 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1920,Z6763,Z1920,Z1920⟩,⟨(R u116 Z2707 116),Z7775,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z294,(R Z4946 u26 26),Z294,Z294⟩,⟨Z1079,(R Z5454 u27 27),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6912,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2914⟩,⟨⟨Z473,Z5044,Z473,Z473⟩,⟨(R u94 Z1320 94),(R Z5706 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7140,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3521⟩,⟨⟨Z679,(R (R Z5190 u20 20) u60 60),Z679,Z679⟩,⟨Z1712,(R Z5816 u60 60),Z1712,Z1712⟩,⟨Z2459,Z7425,Z2459,Z2459⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R (R Z5380 u26 26) u60 60),Z915,Z915⟩,⟨(R (R Z1974 u110 110) u118 118),Z6810,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2761,Z7820,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4964 u27 27) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5504 u27 27) u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6950,Z2171,Z2171⟩,Z3231⟩,⟨⟨Z535,(R (R (R Z5073 u20 20) u26 26) u27 27),Z535,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5730 u60 60),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7194,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R u7 Z716 7),(R (R Z5256 u60 60) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u100 100),Z5843,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2512 57),Z7461,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4724 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,(R Z5396 u26 26),Z964,Z964⟩,⟨(R u71 Z2012 71),Z6857,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2849⟩,⟨⟨(R u7 Z340 7),Z5003,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5658 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2214,Z7018,Z2214,Z2214⟩,Z3326⟩,⟨⟨(R u12 Z557 12),(R (R Z5095 u20 20) u27 27),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1553,Z5767,Z1553,Z1553⟩,⟨Z2407,Z7267,Z2407,Z2407⟩,Z3712⟩,⟨⟨Z758,(R (R Z5313 u26 26) u27 27),Z758,Z758⟩,⟨(R Z1815 u100 100),(R Z5864 u60 60),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7508,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4126 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4920 u20 20),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5412 u26 26),Z1032,Z1032⟩,⟨Z2053,Z6889,Z2053,Z2053⟩,Z2868⟩,⟨⟨Z387,Z5020,Z387,Z387⟩,⟨(R Z1230 u96 96),(R Z5686 u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2242,Z7074,Z2242,Z2242⟩,Z3425⟩,⟨⟨Z632,(R Z5149 u20 20),Z632,Z632⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5788 u60 60),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2437,Z7349,Z2437,Z2437⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R Z5334 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6731,Z1871,Z1871⟩,⟨(R u116 Z2645 116),Z7668,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4283 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4294 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z5353 u26 26) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z6741,Z1897,Z1897⟩,⟨Z2655,Z7702,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4929,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R (R Z5417 u26 26) u60 60),Z1058,Z1058⟩,⟨Z2070,Z6895,Z2070,Z2070⟩,Z2875⟩,⟨⟨(R u65 Z421 65),Z5030,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5691 u60 60) u100 100),Z1235,Z1235⟩,⟨(R u12 Z2249 12),Z7091,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3449⟩,⟨⟨Z646,(R (R Z5155 u20 20) u60 60),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5794 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,Z7388,Z2443,Z2443⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4376 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z5369 u26 26),Z899,Z899⟩,⟨Z1925,Z6785,Z1925,Z1925⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7788,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4951 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5466 u27 27),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6923,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z487 u76 76),(R Z5049 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1384,Z5711,Z1384,Z1384⟩,⟨Z2295,Z7148,Z2295,Z2295⟩,Z3545⟩,⟨⟨(R u94 Z686 94),(R Z5200 u26 26),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1729,Z5822,Z1729,Z1729⟩,⟨Z2485,Z7437,Z2485,Z2485⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4624,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5385 u26 26),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u7 Z1984 7),Z6823,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z328 71),Z4972,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5549 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6976,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3257⟩,⟨⟨(R Z544 u76 76),(R (R Z5079 u20 20) u26 26),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u94 Z1481 94),(R Z5741 u60 60),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7204,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3654⟩,⟨⟨(R u7 Z725 7),(R Z5275 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R Z5848 u60 60),Z1773,Z1773⟩,⟨(R u121 Z2542 121),Z7470,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4907 u20 20),Z141,Z141⟩,⟨Z999,(R (R Z5401 u26 26) u60 60),Z999,Z999⟩,⟨(R u71 Z2021 71),Z6865,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2854⟩,⟨⟨(R u71 Z361 71),Z5009,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5665 u100 100),Z1182,Z1182⟩,⟨Z2222,Z7046,Z2222,Z2222⟩,Z3353⟩,⟨⟨(R u12 Z564 12),(R (R Z5113 u20 20) u60 60),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1595,Z5776,Z1595,Z1595⟩,⟨Z2425,Z7295,Z2425,Z2425⟩,Z3721⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R (R Z5319 u26 26) u27 27),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨Z1822,(R Z5872 u60 60),Z1822,Z1822⟩,⟨(R u116 Z2602 116),Z7538,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4168 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4306 u26 26) u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z5357 u26 26) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6749,Z1902,Z1902⟩,⟨(R u116 Z2694 116),Z7712,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z270,(R (R Z4937 u26 26) u27 27),Z270,Z270⟩,⟨Z1070,(R Z5424 u27 27),Z1070,Z1070⟩,⟨(R Z2077 u100 100),Z6900,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2888⟩,⟨⟨(R u65 Z428 65),Z5036,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5698 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2257 12),Z7111,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3500⟩,⟨⟨Z651,(R Z5166 u20 20),Z651,Z651⟩,⟨(R u65 Z1695 65),Z5799,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,Z7404,Z2449,Z2449⟩,Z3791⟩⟩,⟨⟨⟨Z35,(R Z4416 u60 60),Z35,Z35⟩,⟨Z905,(R Z5373 u26 26),Z905,Z905⟩,⟨Z1937,Z6790,Z1937,Z1937⟩,⟨Z2735,Z7798,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),(R Z4956 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5480 u27 27),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6933,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z491,Z5055,Z491,Z491⟩,⟨(R (R Z1392 u92 92) u123 123),Z5716,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2332,Z7159,Z2332,Z2332⟩,Z3591⟩,⟨⟨(R u94 Z695 94),(R Z5204 u26 26),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1746,Z5831,Z1746,Z1746⟩,⟨(R (R Z2501 u110 110) u128 128),Z7443,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4662,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z945,(R Z5389 u26 26),Z945,Z945⟩,⟨(R u7 Z1992 7),Z6834,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2828⟩,⟨⟨(R u71 Z332 71),(R Z4994 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5575 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,Z6988,Z2200,Z2200⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5083 u20 20) u26 26),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5752 u60 60),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7258,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3665⟩,⟨⟨(R u71 Z740 71),Z5292,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,(R Z5852 u60 60),Z1790,Z1790⟩,⟨(R u121 Z2550 121),Z7479,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3885⟩⟩,⟨⟨⟨Z179,(R Z4912 u20 20),Z179,Z179⟩,⟨(R u116 Z1006 116),(R Z5405 u26 26),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2036,Z6875,Z2036,Z2036⟩,Z2859⟩,⟨⟨(R u71 Z365 71),Z5013,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1209,(R Z5673 u100 100),Z1209,Z1209⟩,⟨Z2230,Z7059,Z2230,Z2230⟩,Z3382⟩,⟨⟨Z602,(R (R Z5131 u20 20) u100 100),Z602,Z602⟩,⟨(R Z1601 u96 96),(R Z5781 u60 60),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2429,Z7300,Z2429,Z2429⟩,Z3754⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5323 u26 26) u27 27),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1829,Z6717,Z1829,Z1829⟩,⟨(R Z2634 u52 52),Z7613,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4334 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R (R Z5361 u26 26) u60 60) u100 100),Z864,Z864⟩,⟨Z1911,Z6759,Z1911,Z1911⟩,⟨(R u116 Z2701 116),Z7770,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z291,(R Z4943 u26 26),Z291,Z291⟩,⟨Z1075,(R (R Z5447 u27 27) u100 100),Z1075,Z1075⟩,⟨(R Z2082 u100 100),Z6906,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z440,(R Z5040 u60 60),Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5703 u60 60) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,Z7124,Z2274,Z2274⟩,Z3506⟩,⟨⟨Z657,(R (R Z5181 u20 20) u60 60),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z5812 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2453,Z7412,Z2453,Z2453⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4486 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z912,(R Z5377 u26 26),Z912,Z912⟩,⟨Z1963,Z6798,Z1963,Z1963⟩,⟨(R (R Z2744 u54 54) u61 61),Z7809,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4960 u27 27),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 Z1119 94),(R (R Z5497 u27 27) u60 60),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2160 u58 58),Z6938,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u12 Z500 12),(R Z5063 u20 20),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1461,Z5725,Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z7184,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R u7 Z710 7),(R Z5248 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z5837 u60 60),Z1758,Z1758⟩,⟨(R (R Z2506 u110 110) u128 128),Z7457,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4688 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,(R Z5393 u26 26),Z952,Z952⟩,⟨(R u7 Z1997 7),Z6852,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2836⟩,⟨⟨(R u7 Z337 7),(R Z4999 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5653 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,Z7010,Z2210,Z2210⟩,Z3321⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5087 u20 20) u26 26),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5762,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2402,Z7264,Z2402,Z2402⟩,Z3690⟩,⟨⟨(R u71 Z748 71),(R Z5308 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1808,(R Z5860 u60 60),Z1808,Z1808⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7485,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4060 u26 26)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4917 u20 20),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u116 Z1015 116),(R Z5409 u26 26),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2047,Z6886,Z2047,Z2047⟩,Z2864⟩,⟨⟨(R u71 Z369 71),Z5017,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,(R Z5682 u100 100),Z1224,Z1224⟩,⟨(R Z2239 u123 123),Z7070,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3388⟩,⟨⟨Z621,(R Z5138 u20 20),Z621,Z621⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5785,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2433,Z7316,Z2433,Z2433⟩,Z3762⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5328 u26 26) u100 100),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1839 u52 52),Z6725,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2640 116),Z7659,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4274 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4358 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z5365 u26 26),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1921,Z6764,Z1921,Z1921⟩,⟨(R u116 Z2710 116),Z7777,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z295,(R Z4947 u26 26),Z295,Z295⟩,⟨Z1082,(R Z5456 u27 27),Z1082,Z1082⟩,⟨(R u57 Z2097 57),Z6913,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u116 Z2923 116)⟩,⟨⟨Z476,(R Z5045 u60 60),Z476,Z476⟩,⟨(R u94 Z1331 94),(R (R Z5707 u60 60) u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2291 u76 76),Z7141,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3524⟩,⟨⟨Z680,(R (R Z5192 u20 20) u60 60),Z680,Z680⟩,⟨Z1723,Z5817,Z1723,Z1723⟩,⟨Z2461,Z7430,Z2461,Z2461⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z916,(R Z5381 u26 26),Z916,Z916⟩,⟨(R (R Z1975 u110 110) u118 118),Z6811,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7823,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4965 u27 27),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5506 u27 27) u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z6955,Z2177,Z2177⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z538,(R (R Z5074 u20 20) u26 26),Z538,Z538⟩,⟨(R u94 Z1475 94),Z5732,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2347 u125 125),Z7197,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩,⟨⟨(R u7 Z719 7),Z5258,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u100 100),Z5844,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2518 57),Z7463,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4732 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z966,(R Z5397 u26 26),Z966,Z966⟩,⟨(R u71 Z2013 71),Z6858,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2850⟩,⟨⟨(R u7 Z341 7),Z5004,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5660 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2216,Z7027,Z2216,Z2216⟩,Z3328⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z5099 u20 20) u27 27),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u32 Z1557 32),Z5768,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2408,Z7273,Z2408,Z2408⟩,Z3713⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5315 u26 26) u27 27) u100 100),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1816 u100 100),(R Z5866 u60 60),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7513,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4128 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4921 u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,(R (R Z5413 u26 26) u60 60),Z1041,Z1041⟩,⟨Z2054,Z6890,Z2054,Z2054⟩,Z2869⟩,⟨⟨(R u1 Z392 1),Z5022,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1231,(R Z5687 u100 100),Z1231,Z1231⟩,⟨Z2243,Z7075,Z2243,Z2243⟩,Z3427⟩,⟨⟨Z635,(R Z5150 u20 20),Z635,Z635⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5789,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2438,Z7362,Z2438,Z2438⟩,Z3778⟩,⟨⟨(R u1 Z817 1),(R Z5335 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6732,Z1879,Z1879⟩,⟨(R u116 Z2646 116),Z7684,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4286 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29240 ok29240)
