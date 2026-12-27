import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s30712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (node (lf 15101206733) (lf 8855446078252865290324) (lf 15101206733) (lf 15101206733)) (node (lf 8855513644349823500462) (lf 855785094336987158) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 221195) (lf 139646432886791) (lf 221195) (lf 221195)) (node (lf 62126769446959) (lf 136347495432246) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769431) (lf 9150666050922397696102) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712122552) (lf 855774095059959844) (lf 16712122552) (lf 16712122552))) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 1117004865827602490) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194702) (lf 7674566185375712411656) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3522845)) (node (node (lf 6107389979) (lf 8634085116382599184408) (lf 6107389979) (lf 6107389979)) (node (lf 129206375243971) (lf 1117012562409111616) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526567) (lf 855785093665898508) (lf 131407143526567) (lf 131407143526567)) (lf 3359067))) (node (node (node (lf 1335431) (lf 981868290710913048) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 139652339056726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430150867) (lf 8412697199984778100822) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 720660608680460314) (lf 974965) (lf 974965))) (node (node (lf 385035) (lf 139647037456442) (lf 385035) (lf 385035)) (node (lf 1466533) (lf 1035944469373550646) (lf 1466533) (lf 1466533)) (node (lf 52232909840411) (lf 101166881873968) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388927) (lf 1071957877524906022) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10268876933) (lf 1080947480969265176) (lf 10268876933) (lf 10268876933)) (node (lf 55531042021443) (lf 1026940568519524410) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517664) (lf 828759097586614280) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408183)) (node (node (lf 1279072873855795220) (lf 9150666008041444212760) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 59928820162573) (lf 1144040757645852736) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030211084387) (lf 6125012668180596998164) (lf 61030211084387) (lf 61030211084387)) (lf 3375461))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 131956697071716) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102762974726248130400632900) (lf 8412724223781565628506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 1026937272333533268) (lf 1695903) (lf 1695903)) (node (lf 16711622809) (lf 1117012562409111606) (lf 16711622809) (lf 16711622809)) (node (lf 761947) (lf 5460866824533992112136) (lf 761947) (lf 761947)) (node (lf 3547567) (lf 8781505959779352690736) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 1026904284635594776) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 1144042956669141050) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 5534689831825006821388) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 12819112095) (lf 13690830906) (lf 12819112095) (lf 12819112095)) (node (lf 6376005711) (lf 9150548943038434689100) (lf 6376005711) (lf 6376005711)) (node (lf 7584194667) (lf 828753600833699860) (lf 7584194667) (lf 7584194667)) (lf 3285391))) (node (node (node (lf 188423) (lf 17046683659) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 119852807700534) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 8855473106447699329120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 855771896036704288) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 1117018060974129252) (lf 11879456909) (lf 11879456909)) (node (lf 69823216705591) (lf 1117021358502264886) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 6124994647185017716744) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195157) (lf 114361558040656) (lf 3195157) (lf 3195157))) (node (node (lf 101715631349911) (lf 8634031073187070640152) (lf 101715631349911) (lf 101715631349911)) (node (lf 1630345) (lf 1053958868151468096) (lf 1630345) (lf 1630345)) (node (lf 65428391780423) (lf 6493929530858903093260) (lf 65428391780423) (lf 65428391780423)) (lf 3211601)) (node (node (lf 123705863954585) (lf 15301640256) (lf 123705863954585) (lf 123705863954585)) (node (lf 16040714439) (lf 9371981929517390020684) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 7010483406417541988374) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 9328607239) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 126458065109076) (lf 15235113123) (lf 15235113123)) (node (lf 123709085556881) (lf 8855464092651374805076) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 7231979443291280621590) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 9328656442) (lf 1269899) (lf 1269899)) (node (lf 16107577518) (lf 981896874993221686) (lf 16107577518) (lf 16107577518)) (node (lf 53332287332377) (lf 9372063010803357253738) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007675) (lf 7231916401692590342182) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (node (lf 6644359235) (lf 1008922871206674490) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918370892693662) (lf 7305649318299359805448) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227943)) (node (node (lf 119857371897994) (lf 8486529178191163850776) (lf 119857371897994) (lf 119857371897994)) (node (lf 129207314768067) (lf 1053965465221333056) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143297191) (lf 101164465717260) (lf 131407143297191) (lf 131407143297191)) (lf 3490139))) (node (node (node (lf 1597579) (lf 1053925885017407512) (lf 1597579) (lf 1597579)) (node (lf 126455515504774) (lf 128657491050586) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 1007735) (lf 7010555466210603302938) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 119856096297024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515669) (lf 1144030862041055286) (lf 1515669) (lf 1515669)) (node (lf 122610245066955) (lf 936845487771353136) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243140798) (lf 936839987864404006) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 954846693886673028) (lf 954846689523875864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953868503918561476612) (lf 1053965465221333050) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101313232) (lf 792708307113869320) (lf 15101313232) (lf 15101313232)) (lf 3359035)) (node (node (lf 2214846491) (lf 13690830902) (lf 2214846491) (lf 2214846491)) (node (lf 114912724082885) (lf 1144050653250650176) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 6051252713483388846100) (lf 61030076604459) (lf 61030076604459)) (lf 3506533))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (node (lf 95668988559498) (lf 136354877866086) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295908548) (lf 9371954915616207143002) (lf 14295908548) (lf 14295908548)) (node (lf 135255098540210) (lf 828759099197227040) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1140957193) (lf 1080980467862077524) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 1080987063388209206) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 5682263782215928414216) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 909831590682116158) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 1116976278525181976) (lf 18143619768329) (lf 18143619768329)) (node (lf 1630279) (lf 954875276826345536) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 6124985642184786214924) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 14966579355) (lf 15033172026) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 9371927886321861476428) (lf 7449731147) (lf 7449731147)) (node (lf 7584194637) (lf 7010555462912068419604) (lf 7584194637) (lf 7584194637)) (lf 3441009))) (node (node (node (lf 1237127) (lf 9328656438) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 131948912001078) (lf 11879702699) (lf 11879702699)) (node (lf 135804653068487) (lf 9371999954911015813216) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 1117024658043895920) (lf 14026940553) (lf 14026940553)) (node (lf 17047216286) (lf 112155286831162) (lf 17047216286) (lf 17047216286)) (node (lf 123710025195727) (lf 7674521149379438624776) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 1071978769453793374) (lf 3227927) (lf 3227927))) (node (node (lf 101715094446217) (lf 8043744270026546003992) (lf 101715094446217) (lf 101715094446217)) (node (lf 1712265) (lf 981902372551442496) (lf 1712265) (lf 1712265)) (node (lf 13208400242012121219110) (lf 7010456379322219577356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342675)) (node (node (lf 123156108132504) (lf 16643981376) (lf 123156108132504) (lf 123156108132504)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 6493992586751244533782) (lf 140203907735787) (lf 140203907735787)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 10200743947) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 139652204838996) (lf 15369281699) (lf 15369281699)) (node (lf 16174948497) (lf 9150621005030519259220) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792662171696) (lf 8191210135125922136086) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 79174300680324) (lf 117656804573242) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 1053954470104891446) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438565912) (lf 666609718919331852) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1711434936395595868) (lf 8781442903887011250214) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1220629) (lf 918817891968008216) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 1117009263874179130) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051105) (lf 828753600028393480) (lf 53332690051105) (lf 53332690051105)) (lf 3522857)) (node (node (lf 2214813709) (lf 9371972893730832941080) (lf 2214813709) (lf 2214813709)) (node (lf 8634058124478159274122) (lf 1035953265466703936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892581) (lf 8191210129628363997196) (lf 1892581) (lf 1892581)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 442375) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 125359358771296) (lf 3288653833) (lf 3288653833)) (node (lf 8043744303020015894674) (lf 9150611998930776129622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 101165405241370) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 136348770959424) (lf 1433745) (lf 1433745)) (node (lf 30239992635415) (lf 1035945568885194806) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489244874) (lf 108864000188486) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227907) (lf 101166881636400) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 1035911484024504344) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15369543875) (lf 1053967664244621370) (lf 15369543875) (lf 15369543875)) (node (lf 15101198496) (lf 7231979435594699227144) (lf 15101198496) (lf 15101198496)) (lf 3522875)) (node (node (lf 2080595991) (lf 15033172022) (lf 2080595991) (lf 2080595991)) (node (lf 114362968260804) (lf 8486457149184428113996) (lf 114362968260804) (lf 114362968260804)) (node (lf 109412288167125515646877738) (lf 7010483405318030360596) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 139653681234026) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295793812) (lf 9150621008329054142554) (lf 14295793812) (lf 14295793812)) (node (lf 2023543) (lf 792721501253402656) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 1080981567373705302) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 1053967664244621366) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 6493920521460625080328) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 1071961177267748926) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233365) (lf 8486421091800106762264) (lf 48930482233365) (lf 48930482233365)) (node (lf 98531217821735768159698950) (lf 1053954470104891456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426148) (lf 7010429357724455305228) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293511)) (node (node (lf 1318945) (lf 16107044922) (lf 1318945) (lf 1318945)) (node (lf 14027448523) (lf 8855446073854818779212) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574827) (lf 7231979442191768993812) (lf 69826572574827) (lf 69826572574827)) (lf 3359091))) (node (node (node (lf 1140924421) (lf 117656804573238) (lf 1140924421) (lf 1140924421)) (node (lf 11745452199) (lf 116553870213174) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951430) (lf 9150621013826612281444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 747687704002871332) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674638256168252833928) (lf 10200989720) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35738356162593) (lf 123151745286202) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862871) (lf 828747002958528520) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522841) (lf 7674737351848366751806) (lf 3522841) (lf 3522841))) (node (node (lf 828750302635278484) (lf 9150548914451132366872) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 58829979623499) (lf 1053959967663112256) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504007335) (lf 6125039685380314759180) (lf 15504007335) (lf 15504007335)) (lf 3490133)) (node (node (lf 1335331) (lf 119860458373196) (lf 1335331) (lf 1335331)) (node (lf 101553901350691461298487312) (lf 9150548947436481200212) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203907735727) (lf 828753600967917590) (lf 140203907735727) (lf 140203907735727)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 83567178874887) (lf 1204357) (lf 1204357)) (node (lf 3691307043) (lf 126458199326806) (lf 3691307043) (lf 3691307043)) (node (lf 5839167571) (lf 9371999948313946046548) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 6125039693076896153626) (lf 16175194289) (lf 16175194289))) (node (node (lf 139275) (lf 126453166161978) (lf 139275) (lf 139275)) (node (lf 1466531) (lf 963886874261880886) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 855771898385514528) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 909828290939273254) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981044251920580612) (lf 1008889885857595416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15235342531) (lf 1053959967663112250) (lf 15235342531) (lf 15235342531)) (node (lf 53332555800657) (lf 7453232278088559411208) (lf 53332555800657) (lf 53332555800657)) (lf 3260715)) (node (node (lf 6241394709) (lf 9371981900930087698456) (lf 6241394709) (lf 6241394709)) (node (lf 42336231399437) (lf 1144039658134208576) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040037) (lf 7010438369321756573716) (lf 2040037) (lf 2040037)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 475147) (lf 2483101701) (lf 2483101701)) (node (lf 162730942431240) (lf 136354475212896) (lf 162730942431240) (lf 162730942431240)) (node (lf 51133264076869) (lf 9150639020528540401750) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 6125057710773940551712) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 1035940073541779532) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 1144031961552699446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 936853183950094398) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 7453340386469849055280) (lf 3350935) (lf 3350935))) (node (node (lf 7895918115861830975622) (lf 918817891968090136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15369609413) (lf 1080990361923141690) (lf 15369609413) (lf 15369609413)) (node (lf 7181492323) (lf 8191210127429340741640) (lf 7181492323) (lf 7181492323)) (lf 3440961)) (node (node (lf 6375596055) (lf 16107044918) (lf 6375596055) (lf 6375596055)) (node (lf 114362968211596) (lf 9371900864724097204300) (lf 114362968211596) (lf 114362968211596)) (node (lf 130857656139978) (lf 6493992585651732906004) (lf 130857656139978) (lf 130857656139978)) (lf 3391851))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 4295442486) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 9372063002007264231514) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 101165807894560) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 1144034161180262490) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956091) (lf 1053968763756265526) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 7674512142180183867400) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 108863999901766) (lf 3244303) (lf 3244303))) (node (node (lf 88520954929301) (lf 8043735262827291246616) (lf 88520954929301) (lf 88520954929301)) (node (lf 1630405) (lf 981901273039798336) (lf 1630405) (lf 1630405)) (node (lf 15369543845) (lf 7674512144379207122956) (lf 15369543845) (lf 15369543845)) (lf 3244363)) (node (node (lf 4362346513) (lf 14227767360) (lf 4362346513) (lf 4362346513)) (node (lf 13893198023) (lf 9150611993433217990732) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 8191210134026410508308) (lf 69826438324327) (lf 69826438324327)) (lf 3252619))) (node (node (node (lf 10268844169) (lf 126452897726518) (lf 10268844169) (lf 10268844169)) (node (lf 16040452263) (lf 125351036977206) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 9150666049822886068324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 206716307161204) (lf 792723700276658212) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812127763) (lf 116558433779736) (lf 1812127763) (lf 1812127763)) (node (lf 1441187619047604256) (lf 131948912050234) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612375) (lf 6493974564656153624584) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375389) (lf 8191291221909447508030) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 9150566928849641881624) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 1008926169741606976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 720652912099065868) (lf 16577781959) (lf 16577781959)) (lf 3178841)) (node (node (lf 11208532131) (lf 128656551526476) (lf 11208532131) (lf 11208532131)) (node (lf 123709085573325) (lf 9150566961834990714964) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 7231916392896497319958) (lf 140203773452495) (lf 140203773452495)) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 119860995244116) (lf 12013854883) (lf 12013854883)) (node (lf 16174948557) (lf 9150593983432754987092) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762365821102) (lf 891813891356016662) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 352267) (lf 139647037456438) (lf 352267) (lf 352267)) (node (lf 4362477585) (lf 139646432968758) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348761) (lf 9372026979807314968678) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 936838888352776228) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (node (lf 5570601027) (lf 1144026463994478650) (lf 5570601027) (lf 5570601027)) (node (lf 8265145767599913156766) (lf 720650713075810312) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178785)) (node (node (lf 85232590957989897410068490) (lf 8855446045267516456984) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 129207314784459) (lf 1144034160575987776) (lf 129207314784459) (lf 129207314784459)) (node (lf 127008828350631) (lf 882806691430170636) (lf 127008828350631) (lf 127008828350631)) (lf 3391835))) (node (node (node (lf 1597575) (lf 1026904286984699928) (lf 1597575) (lf 1597575)) (node (lf 95668720124038) (lf 123159932829786) (lf 95668720124038) (lf 95668720124038)) (node (lf 14698586323) (lf 9150566962934502342742) (lf 14698586323) (lf 14698586323)) (node (lf 958563) (lf 828753601236353050) (lf 958563) (lf 958563))) (node (node (lf 385055) (lf 139647305891898) (lf 385055) (lf 385055)) (node (lf 1466517) (lf 1053958868151468086) (lf 1466517) (lf 1466517)) (node (lf 104576584825608357357961290) (lf 101166881923120) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140203773386943) (lf 7674701309857208188966) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108257235077) (lf 1116976278525100056) (lf 117108257235077) (lf 117108257235077)) (node (lf 55531042086981) (lf 1117012562409111610) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600452128) (lf 7010555456314998652936) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424567)) (node (node (lf 1279072873855795212) (lf 9372026936926361485336) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 51132458639373) (lf 1117021358502264896) (lf 51132458639373) (lf 51132458639373)) (node (lf 61030211084331) (lf 828747003763834900) (lf 61030211084331) (lf 61030211084331)) (lf 3391845))) (node (node (node (lf 4630683653) (lf 14227767307) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380318601226) (lf 136354743648356) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 102762974726248130400632852) (lf 8486511200076538052698) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 7231871362397781671968) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 1026937272601968724) (lf 1695919) (lf 1695919)) (node (lf 16644513944) (lf 1144034160575987766) (lf 16644513944) (lf 16644513944)) (node (lf 6510321749) (lf 5682227753418909384712) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 936845485422542896) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 1035911484024553496) (lf 18143619768341) (lf 18143619768341)) (node (lf 117111747289221) (lf 1117024657037197370) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 5682263784414951669772) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 14966595743) (lf 14227767354) (lf 14966595743) (lf 14966595743)) (node (lf 7449747535) (lf 8412697194487219961932) (lf 7449747535) (lf 7449747535)) (node (lf 7315742821) (lf 7674593213570546450452) (lf 7315742821) (lf 7315742821)) (lf 3309935))) (node (node (node (lf 319495) (lf 9060171830) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 123151745237046) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631495) (lf 9150621011627589025888) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 8191210140623480274976) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 1080990363466727526) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672815) (lf 1117024657037197366) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424395685918) (lf 6493929528659879837704) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326229) (lf 999913478834339920) (lf 3326229) (lf 3326229))) (node (node (lf 101715094462601) (lf 8855392002071987912728) (lf 101715094462601) (lf 101715094462601)) (node (lf 1712325) (lf 1080980466318344256) (lf 1712325) (lf 1712325)) (node (lf 61029808136231) (lf 6051225687487578062860) (lf 61029808136231) (lf 61029808136231)) (lf 3244369)) (node (node (lf 123705863905425) (lf 15435874368) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040845519) (lf 9150639015030982262860) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567638062) (lf 7674566193072293806102) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 9328656391) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 128657088397396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132505178579089) (lf 9150611997831264501844) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946225) (lf 7305766419586253045782) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1400971) (lf 112159514787898) (lf 1400971) (lf 1400971)) (node (lf 131953275027600) (lf 1008918473160097846) (lf 131953275027600) (lf 131953275027600)) (node (lf 66526426865689) (lf 9372063014101892137072) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007725) (lf 7305703377987562766374) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (node (lf 6644392003) (lf 1026937269984591930) (lf 6644392003) (lf 6644392003)) (node (lf 9371950412022486253726) (lf 7453223270889304653832) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260711)) (node (node (lf 119857170497674) (lf 8634103130781108699160) (lf 119857170497674) (lf 119857170497674)) (node (lf 8043708269824413548682) (lf 1080987063388209216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805189808295) (lf 7453340366678639755276) (lf 135805189808295) (lf 135805189808295)) (lf 3162463))) (node (node (node (lf 1335443) (lf 1080947482513244184) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 131956025983066) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 9371954913417183887446) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 855785094605422618) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 123151745286151) (lf 1187979) (lf 1187979)) (node (lf 12416491669) (lf 981902372551442486) (lf 12416491669) (lf 12416491669)) (node (lf 122610245066907) (lf 96765278355504) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203706269886) (lf 999890383050309670) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1237015) (lf 963853888912834584) (lf 1237015) (lf 1237015)) (node (lf 11953940561512599404548) (lf 1080987063388209210) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101313184) (lf 855785093397463048) (lf 15101313184) (lf 15101313184)) (lf 3391803)) (node (node (lf 2214846487) (lf 14227767350) (lf 2214846487) (lf 2214846487)) (node (lf 114912724082829) (lf 8043735291414593568844) (lf 114912724082829) (lf 114912724082829)) (node (lf 58830516477995) (lf 6125039689778361270292) (lf 58830516477995) (lf 58830516477995)) (lf 3539301))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 139653412798566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295908500) (lf 8486529214475047567450) (lf 14295908500) (lf 14295908500)) (node (lf 991349) (lf 7231916398394055458848) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909018) (lf 1117015860944044086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 5903624711100845686792) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 936853188446388286) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233367) (lf 1143997876692058136) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027664488512300269574) (lf 981896874993221696) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 12819095703) (lf 15301640250) (lf 12819095703) (lf 12819095703)) (node (lf 6375989319) (lf 8412724216084984234060) (lf 6375989319) (lf 6375989319)) (node (lf 7315693645) (lf 792714904183635988) (lf 7315693645) (lf 7315693645)) (lf 3457393))) (node (node (node (lf 1368199) (lf 116557292929078) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 136347495383094) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 9150666047623862812768) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 828753601907441700) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879587985) (lf 1144046255808168048) (lf 11879587985) (lf 11879587985)) (node (lf 139650795946142) (lf 116553870213178) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202833862875) (lf 675614716802023432) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277079) (lf 7674728344649111994430) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349897) (lf 8265105198911463276568) (lf 101715631349897) (lf 101715631349897)) (node (lf 114362498449544) (lf 1008923970718318656) (lf 114362498449544) (lf 114362498449544)) (node (lf 13208400238163494748198) (lf 7674539165976971395084) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375445)) (node (node (lf 123156108132496) (lf 17046683712) (lf 123156108132496) (lf 123156108132496)) (node (lf 62128917192721) (lf 8412679184486756958292) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 7674584207470803320854) (lf 132507192090831) (lf 132507192090831)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 83571943850008) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 119861129461846) (lf 15369281669) (lf 15369281669)) (node (lf 132506252353681) (lf 9371981933915436531796) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792661942320) (lf 7674728322658879438870) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 918813498284261508) (lf 119856096297018) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1080976068271767606) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495457816) (lf 720658411603361814) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2089087) (lf 855785095410728998) (lf 2089087) (lf 2089087))) (node (node (lf 5704425491) (lf 954846689523843096) (lf 5704425491) (lf 5704425491)) (node (lf 15235326147) (lf 1144030862041055290) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 7010510420318724866056) (lf 53332690018385) (lf 53332690018385)) (lf 3162411)) (node (node (lf 6241394715) (lf 8634112137980363456536) (lf 6241394715) (lf 6241394715)) (node (lf 1679437) (lf 1053967664244621376) (lf 1679437) (lf 1679437)) (node (lf 1974503) (lf 5903633724897170210836) (lf 1974503) (lf 1974503)) (lf 3342687))) (node (node (node (lf 1089541) (lf 1105974) (lf 1089541) (lf 1089541)) (node (lf 3288637449) (lf 126458870415456) (lf 3288637449) (lf 3288637449)) (node (lf 1744981) (lf 9371972927815693402198) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 7453340374375221149722) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 139647305891904) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 1053959967663112246) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 12348989528) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260675) (lf 999900284157935664) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 1080947480969297944) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 117111747289283) (lf 1080989262411497530) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 7305766411889671651336) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 4228112411) (lf 15301640246) (lf 4228112411) (lf 4228112411)) (node (lf 936861435992506508) (lf 8634031101774372962380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962059) (lf 7674566191972782178324) (lf 131407411962059) (lf 131407411962059)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 15435874315) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 136355548954736) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9150639022727563657306) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 855785095008075808) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 1117010364392734806) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244535) (lf 1080989262411497526) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 828743704423596040) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 909834889216999492) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 8633995044390051610648) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503909063) (lf 1117004865827602496) (lf 15503909063) (lf 15503909063)) (node (lf 13134604253569890156580) (lf 7231790286609372577804) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342663)) (node (node (lf 4362346527) (lf 16643981370) (lf 4362346527) (lf 4362346527)) (node (lf 14027448519) (lf 9150593979034708475980) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574823) (lf 7453340371076686266388) (lf 69826572574823) (lf 69826572574823)) (lf 3391859))) (node (node (node (lf 1677860873) (lf 117657073008694) (lf 1677860873) (lf 1677860873)) (node (lf 12819226795) (lf 117653516058678) (lf 12819226795) (lf 12819226795)) (node (lf 999917328870719638) (lf 9371981942711529554020) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1144050661371723990) (lf 828759099465662500) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1204243) (lf 10201022488) (lf 1204243) (lf 1204243)) (node (lf 175926223028272) (lf 125351036977210) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162911) (lf 7010456377123196321800) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 891817185730150462) (lf 3195163) (lf 3195163))) (node (node (lf 828746454143238280) (lf 9371909843336049639448) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 58829979639883) (lf 1080981565829988416) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577847527) (lf 6493974566855176880140) (lf 16577847527) (lf 16577847527)) (lf 3539285)) (node (node (lf 2617548835) (lf 123158993305676) (lf 2617548835) (lf 2617548835)) (node (lf 12396716473473078771728) (lf 9371909876321398472788) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773485287) (lf 7674593214670058078230) (lf 140203773485287) (lf 140203773485287)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 918817895927611416) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 128657222615126) (lf 3691372583) (lf 3691372583)) (node (lf 6107603027) (lf 9150666041026793046100) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 6493974574551758274586) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253969) (lf 128651921014842) (lf 253969) (lf 253969)) (node (lf 1466515) (lf 981901273039798326) (lf 1466515) (lf 1466515)) (node (lf 52233044189259) (lf 792724802137096230) (lf 52233044189259) (lf 52233044189259)) (node (lf 14093884496544902398014) (lf 936849888703545382) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10268876947) (lf 1026904284635512856) (lf 10268876947) (lf 10268876947)) (node (lf 14161633475) (lf 1117010363385823290) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800609) (lf 747672310840082440) (lf 53332555800609) (lf 53332555800609)) (lf 3309867)) (node (node (lf 6241394701) (lf 8855491081263790243864) (lf 6241394701) (lf 6241394701)) (node (lf 59928551710733) (lf 1053968763756265536) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040049) (lf 7674521155976508391444) (lf 2040049) (lf 2040049)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 1105984) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (node (lf 51133264076821) (lf 9150666042126304673878) (lf 51133264076821) (lf 51133264076821)) (node (lf 111830139851395718072385586) (lf 6493992592248802672672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433735) (lf 1080976069815566412) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 1008926169741606966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 999903578733396030) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 7674701315354766327856) (lf 3449251) (lf 3449251))) (node (node (lf 963853893275631750) (lf 954846689523925016) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15369674949) (lf 1117019159478976570) (lf 15369674949) (lf 15369674949)) (node (lf 6913024035) (lf 8781505937789120135176) (lf 6913024035) (lf 6913024035)) (lf 3473729)) (node (node (lf 6375858207) (lf 16643981366) (lf 6375858207) (lf 6375858207)) (node (lf 1695823) (lf 8265105227498765598796) (lf 1695823) (lf 1695823)) (node (lf 130857656139946) (lf 7010501419716539875348) (lf 130857656139946) (lf 130857656139946)) (lf 3441003))) (node (node (node (lf 7231862348606289805445) (lf 16643981323) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 112155286782006) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 8486529217773582450784) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 999900283084193824) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 1026943867054456839) (lf 5436219409) (lf 5436219409)) (node (lf 35738356211759) (lf 1080990361923141686) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364418591) (lf 666607517547266056) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 999907981276201030) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 8265096191712208519192) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277897) (lf 1008922871206674496) (lf 13356277897) (lf 13356277897)) (node (lf 125909249589412) (lf 666609716570521612) (lf 125909249589412) (lf 125909249589412)) (lf 3342667)) (node (node (lf 6510092321) (lf 14362001472) (lf 6510092321) (lf 6510092321)) (node (lf 14966972619) (lf 9371972922318135263308) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833839) (lf 7674755343157132083220) (lf 61030076833839) (lf 61030076833839)) (lf 3375481))) (node (node (node (lf 684626317392527492) (lf 131950455947318) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040583343) (lf 126450682822710) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 9372063007504822370404) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583256) (lf 855785095276511268) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570256915) (lf 117657945423896) (lf 5570256915) (lf 5570256915)) (node (lf 175926222913568) (lf 136347495432250) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245099679) (lf 828750301493461000) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391773) (lf 999903577189843006) (lf 3391773) (lf 3391773))) (node (node (lf 3959676955) (lf 9371927857734559154200) (lf 3959676955) (lf 3959676955)) (node (lf 113813212455107) (lf 1026940568519524416) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577781927) (lf 828753600296828940) (lf 16577781927) (lf 16577781927)) (lf 3227993)) (node (node (lf 11476967587) (lf 131955086458956) (lf 11476967587) (lf 11476967587)) (node (lf 132505178595533) (lf 9371927890719907987540) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452463) (lf 7305703369191469744150) (lf 140203773452463) (lf 140203773452463)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 123159530176596) (lf 15235080355) (lf 15235080355)) (node (lf 14027432081) (lf 8486529211176512684116) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762097385646) (lf 101165136805910) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 614411) (lf 139646432886795) (lf 614411) (lf 614411)) (node (lf 7583834161) (lf 954875276826345526) (lf 7583834161) (lf 7583834161)) (node (lf 66526426882073) (lf 9372063008604333998182) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007723) (lf 828755801064947750) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 128653061865496) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 963886874261880890) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161194654) (lf 828752500516749320) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244321)) (node (node (lf 86871821664394) (lf 9150593950447406153752) (lf 86871821664394) (lf 86871821664394)) (node (lf 129206509461699) (lf 1026943867054456896) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726941383) (lf 909828289194442764) (lf 135805726941383) (lf 135805726941383)) (lf 3440987))) (node (node (node (lf 1204363) (lf 1035911486239457304) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 125358956118106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 8412724221582542372950) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 7010528444612839030810) (lf 958547) (lf 958547))) (node (node (lf 647199) (lf 116557561364544) (lf 647199) (lf 647199)) (node (lf 12013838485) (lf 1080980466318344246) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961242) (lf 855780694075883568) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243271902) (lf 855775194571587622) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14295441557) (lf 1143997876691976216) (lf 14295441557) (lf 14295441557)) (node (lf 55531042021381) (lf 1144034160575987770) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944727638820388896) (lf 7305703361494888349704) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473719)) (node (node (lf 1279072873855746060) (lf 475190) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 59928551661581) (lf 1117024657037197376) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930565173291) (lf 7010456383720266088468) (lf 59930565173291) (lf 59930565173291)) (lf 3424613))) (node (node (node (lf 4630814725) (lf 14228217940) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 139653278580836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726246480931749908) (lf 8634085152666482901082) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 7674593220167616217120) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 1035944471588290644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 1026943867054456886) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 5903588682303826657288) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 882809992917844030) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1053925882802470936) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 1144046255204073530) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 5903624713299868942348) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 10671579287) (lf 14362001466) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 8486484170782192386124) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 747678907909849108) (lf 7315742797) (lf 7315742797)) (lf 3342703))) (node (node (node (lf 581639) (lf 9328607286) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 125351036928054) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631447) (lf 9371981940512506298464) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 936836689329520672) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715081) (lf 1080990363735162982) (lf 10805715081) (lf 10805715081)) (node (lf 12819218590) (lf 1144046255204073526) (lf 12819218590) (lf 12819218590)) (node (lf 105785658223678075989245982) (lf 828744803935240200) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162391) (lf 122058139484248) (lf 3162391) (lf 3162391))) (node (node (lf 88520954912905) (lf 9150539907251877609496) (lf 88520954912905) (lf 88520954912905)) (node (lf 14027366537) (lf 1117009263874179136) (lf 14027366537) (lf 14027366537)) (node (lf 65427854647335) (lf 6125012663782550487052) (lf 65427854647335) (lf 65427854647335)) (lf 3260753)) (node (node (lf 88521290481808) (lf 15704342592) (lf 88521290481808) (lf 88521290481808)) (node (lf 1712209) (lf 9371999943915899535436) (lf 1712209) (lf 1712209)) (node (lf 110621361574202983892762670) (lf 720658409657204758) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 116557292929035) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (node (lf 16175079633) (lf 9371972926716181774420) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 7674701301061115166742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 116557292929082) (lf 1663115) (lf 1663115)) (node (lf 131953275027600) (lf 1026932871938015286) (lf 131953275027600) (lf 131953275027600)) (node (lf 66526963769369) (lf 792708309462679560) (lf 66526963769369) (lf 66526963769369)) (node (lf 958573) (lf 7453277330577507614758) (lf 958573) (lf 958573))) (node (node (lf 14161240211) (lf 83566776467480) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1035944469373550650) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 738665111585325064) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 981871590588432522) (lf 8855464059666025971736) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8634004080183119200394) (lf 1117015860944044096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870067985174806694) (lf 7674701295563557027852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244383))) (node (node (node (lf 1597587) (lf 1116976279532273688) (lf 1597587) (lf 1597587)) (node (lf 3288653861) (lf 136354072559706) (lf 3288653861) (lf 3288653861)) (node (lf 14698569923) (lf 8486529212276024311894) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 882806692369694746) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 123154631229504) (lf 1187975) (lf 1187975)) (node (lf 1351829) (lf 1008923970718318646) (lf 1351829) (lf 1351829)) (node (lf 122610245001371) (lf 104465953628222) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148553160883421374) (lf 855785096081817648) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 47832447000599) (lf 981868287690752024) (lf 47832447000599) (lf 47832447000599)) (node (lf 13758931139) (lf 1117015860944044090) (lf 13758931139) (lf 13758931139)) (node (lf 123709957996704) (lf 101164197281800) (lf 123709957996704) (lf 123709957996704)) (lf 3440955)) (node (node (lf 4228128799) (lf 14362001462) (lf 4228128799) (lf 4228128799)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609034) (lf 6493974571253223391252) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359079))) (node (node (node (lf 13221568645) (lf 15301927012) (lf 13221568645) (lf 13221568645)) (node (lf 128654538793098) (lf 131957099724906) (lf 128654538793098) (lf 128654538793098)) (node (lf 117112082825364) (lf 9150612001129799385178) (lf 117112082825364) (lf 117112082825364)) (node (lf 958565) (lf 7305703374689027883040) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 1144030862645379156) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957843482) (lf 1144037459110920246) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761933) (lf 6051198663690790535176) (lf 761933) (lf 761933)) (node (lf 3178765) (lf 104465953390654) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 7896125281440327368728) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736546106338197510) (lf 1008918473160097856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930162274341) (lf 6493920523659648335884) (lf 59930162274341) (lf 59930162274341)) (lf 3227975)) (node (node (lf 14966579351) (lf 15435874362) (lf 14966579351) (lf 14966579351)) (node (lf 7449731143) (lf 8486511192379956658252) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 855785094202769428) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 1630343) (lf 116557561364534) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 139646432919606) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068439) (lf 9372063005305799114848) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 7305658340891777351716) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 1144050653854679160) (lf 14027071633) (lf 14027071633)) (node (lf 139650795946142) (lf 117653516058682) (lf 139650795946142) (lf 139650795946142)) (node (lf 123710025195679) (lf 8781325793804024987656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 882809986475393086) (lf 3293463) (lf 3293463))) (node (node (lf 6789122479188201341064) (lf 8634040080386325397528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663051) (lf 1026938369496236096) (lf 1663051) (lf 1663051)) (node (lf 16040911075) (lf 693631314334793740) (lf 16040911075) (lf 16040911075)) (lf 3391829)) (node (node (lf 1008894837821472912) (lf 116561923440716) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12396644407632502292496) (lf 8634040113371674230868) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192090799) (lf 738672808166719510) (lf 132507192090799) (lf 132507192090799)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212285464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 123159664394326) (lf 125355399856260) (lf 125355399856260)) (node (lf 8855446076609906966672) (lf 8855491114249139077204) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792527724592) (lf 936831191771381782) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 112159850864778) (lf 123154631229498) (lf 112159850864778) (lf 112159850864778)) (node (lf 3691405347) (lf 1117004865827602486) (lf 3691405347) (lf 3691405347)) (node (lf 12691900407449987498008) (lf 792721503602212896) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 69826438225983) (lf 882806693175001126) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5704458261) (lf 963853888912801816) (lf 5704458261) (lf 5704458261)) (node (lf 13624729795) (lf 1008923970718318650) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 7231871349203642138632) (lf 53332690018337) (lf 53332690018337)) (lf 3195179)) (node (node (lf 1812111373) (lf 8855473066865280729112) (lf 1812111373) (lf 1812111373)) (node (lf 44535388921925) (lf 1080989262411497536) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040039) (lf 6124994653782087483412) (lf 2040039) (lf 2040039)) (lf 3375457))) (node (node (node (lf 872488965) (lf 442379) (lf 872488965) (lf 872488965)) (node (lf 162730942447652) (lf 128657893703776) (lf 162730942447652) (lf 162730942447652)) (node (lf 48933972369477) (lf 9150621006130030886998) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 7674701303260138422298) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 954875280248963148) (lf 1302667) (lf 1302667)) (node (lf 11437260579116744491030) (lf 1080981565829988406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489179290) (lf 12349038680) (lf 122060489179290) (lf 122060489179290)) (node (lf 3318163) (lf 1071957878195994672) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1116976278525132824) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182403) (lf 1117018059967332410) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7674701293364533772296) (lf 6913040483) (lf 6913040483)) (lf 3375425)) (node (node (lf 6375596059) (lf 15435874358) (lf 6375596059) (lf 6375596059)) (node (lf 114362968260748) (lf 8855392030659290234956) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411962027) (lf 720657310145576980) (lf 131407411962027) (lf 131407411962027)) (lf 3539303))) (node (node (node (lf 11074183301) (lf 15704612970) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 139654083887216) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 9150666044325327929434) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 891813892027105312) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 1117012563415990362) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244527) (lf 1117018059967332406) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701911) (lf 7010429355525432049672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 936856486981271620) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233353) (lf 9150503878454858579992) (lf 48930482233353) (lf 48930482233353)) (node (lf 8486466157489704943750) (lf 1144026463994478656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 7305577262904345001996) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162443)) (node (node (lf 4362346521) (lf 17046683706) (lf 4362346521) (lf 4362346521)) (node (lf 14966989007) (lf 9371954907919625748556) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897071) (lf 7674701299961603538964) (lf 62129856897071) (lf 62129856897071)) (lf 3424627))) (node (node (node (lf 9739988966106397196292) (lf 119856096297014) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 119852807749686) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951382) (lf 9150639028225121796196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 10201071640) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028256) (lf 126450682822714) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862863) (lf 6051252706886319079432) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 8191246185913173721150) (lf 3277083) (lf 3277083))) (node (node (lf 828750302635278472) (lf 8265123213309972791320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 99739700883462732043010058) (lf 1117010363385823296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 828750301761896460) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 2885984291) (lf 125358016593996) (lf 2885984291) (lf 2885984291)) (node (lf 12396716473473078755344) (lf 8265123246295321624660) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203773485263) (lf 747680007421476886) (lf 140203773485263) (lf 140203773485263)) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 954846692946640920) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 131955757547606) (lf 6912598055) (lf 6912598055)) (node (lf 6107619411) (lf 9372026969911710318676) (lf 6107619411) (lf 6107619411)) (node (lf 16174948529) (lf 828750302701420570) (lf 16174948529) (lf 16174948529))) (node (node (lf 385041) (lf 136348502523962) (lf 385041) (lf 385041)) (node (lf 1515699) (lf 1008922871206674486) (lf 1515699) (lf 1515699)) (node (lf 51133398278171) (lf 101166210785318) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093884496544365527102) (lf 101166210547750) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117108257235091) (lf 1035911484024471576) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235375299) (lf 1144031961552699450) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 8781397851398063046664) (lf 53332287299617) (lf 53332287299617)) (lf 3326251)) (node (node (lf 6241296397) (lf 9150638986443679940632) (lf 6241296397) (lf 6241296397)) (node (lf 44535388872717) (lf 1080990361923141696) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355549855972) (lf 675621313871790100) (lf 136355549855972) (lf 136355549855972)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 524299) (lf 1409392645) (lf 1409392645)) (node (lf 58827831861283) (lf 126459138850916) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933972254741) (lf 9372026971011221946454) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 738678305724858400) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 1144026464867303500) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503480342) (lf 1026940568519524406) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869909) (lf 114357464399952) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 855780692129726512) (lf 3482023) (lf 3482023))) (node (node (lf 963857191877664902) (lf 963853888912883736) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 14295801989) (lf 1144040757645852730) (lf 14295801989) (lf 14295801989)) (node (lf 15772459235) (lf 936823495189987336) (lf 15772459235) (lf 15772459235)) (lf 3506497)) (node (node (lf 10805829787) (lf 17046683702) (lf 10805829787) (lf 10805829787)) (node (lf 5436465227) (lf 8412679180088710447180) (lf 5436465227) (lf 5436465227)) (node (lf 130857655943338) (lf 7674584206371291693076) (lf 130857655943338) (lf 130857655943338)) (lf 3457387))) (node (node (node (lf 1105927) (lf 16644137080) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 116553870164022) (lf 3154468903) (lf 3154468903)) (node (lf 65427317907527) (lf 9150612004428334268512) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800663) (lf 1071957877122252832) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731940489) (lf 1035953267681312868) (lf 9731940489) (lf 9731940489)) (node (lf 35738356211743) (lf 1117019159478976566) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658228184424664186958) (lf 5903633718300100444168) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3293455) (lf 936859785516154954) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462613) (lf 8412670144302153367576) (lf 101715094462613) (lf 101715094462613)) (node (lf 1712327) (lf 1026937269984591936) (lf 1712327) (lf 1712327)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 53330676293657) (lf 14630469696) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040714443) (lf 8855473095452583051340) (lf 16040714443) (lf 16040714443)) (node (lf 69826438291535) (lf 936830092259754004) (lf 69826438291535) (lf 69826438291535)) (lf 3408249))) (node (node (node (lf 1138699) (lf 136347495350279) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 128649974513718) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 9150639029324633423974) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307144792) (lf 101166076330020) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 981896874993221690) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 7010483398720960593928) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440925) (lf 936857580050448454) (lf 3440925) (lf 3440925))) (node (node (lf 6107160603) (lf 8412724187497681911832) (lf 6107160603) (lf 6107160603)) (node (lf 129206509478091) (lf 1053962166686400576) (lf 129206509478091) (lf 129206509478091)) (node (lf 15503777959) (lf 828759097855049740) (lf 15503777959) (lf 15503777959)) (lf 3277145)) (node (node (lf 12013838499) (lf 136353133035596) (lf 12013838499) (lf 12013838499)) (node (lf 15101206735) (lf 8412724220483030745172) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762366017742) (lf 7674638250666331865110) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 125358553464916) (lf 12013887651) (lf 12013887651)) (node (lf 132506252353741) (lf 8634103163766457532500) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372022478413690945710) (lf 1071957876451164182) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1155211) (lf 139647305891894) (lf 1155211) (lf 1155211)) (node (lf 11879694480) (lf 963882476215304246) (lf 11879694480) (lf 11879694480)) (node (lf 66526963769429) (lf 9150666053121420951658) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 828759099599880230) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (node (lf 5570617411) (lf 981901273039798330) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161129118) (lf 7010501413119470108680) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277089)) (node (node (lf 981871590588432522) (lf 9371954879332323426328) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129207314800843) (lf 1035951066443415616) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805726941351) (lf 936849886958714892) (lf 135805726941351) (lf 135805726941351)) (lf 3473755))) (node (node (node (lf 1335435) (lf 1053925884748972056) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 126458467762266) (lf 126455045701766) (lf 126455045701766)) (node (lf 14295916691) (lf 8855446079352376918102) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 828759098794573850) (lf 958515) (lf 958515))) (node (node (lf 647215) (lf 117656804573248) (lf 647215) (lf 647215)) (node (lf 1515685) (lf 1117009263874179126) (lf 1515685) (lf 1515685)) (node (lf 104576584816600607743361050) (lf 936845487368699952) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243271870) (lf 891803991590617126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14295408773) (lf 83567179153432) (lf 14295408773) (lf 14295408773)) (node (lf 11953940565911115702338) (lf 1026943867054456890) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123710025113761) (lf 7453277314084833198088) (lf 123710025113761) (lf 123710025113761)) (lf 3522871)) (node (node (lf 1302559) (lf 524342) (lf 1302559) (lf 1302559)) (node (lf 100344827939107644646129676) (lf 1144046255204073536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564976683) (lf 693635712381304852) (lf 59930564976683) (lf 59930564976683)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 14630469643) (lf 9463472261) (lf 9463472261)) (node (lf 129204361715875) (lf 131956831289446) (lf 129204361715875) (lf 129204361715875)) (node (lf 117112149942421) (lf 9150593986731289870426) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 747685504979615776) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 1053958870097805396) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 1035951066443415606) (lf 32439015923739) (lf 32439015923739)) (node (lf 794717) (lf 5534689829625983565832) (lf 794717) (lf 794717)) (node (lf 3227913) (lf 891817192172601406) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 1080947480969347096) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670172895966150788) (lf 1144050653250650170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 6051198665889813790732) (lf 15772442819) (lf 15772442819)) (lf 3227973)) (node (node (lf 12819095707) (lf 14630469690) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 9150566957436944203852) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 828759098391920660) (lf 7584194661) (lf 7584194661)) (lf 3408241))) (node (node (node (lf 1122439) (lf 9060220982) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 126450682773558) (lf 7449600047) (lf 7449600047)) (node (lf 118211661586583) (lf 9150639026026098540640) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 999887084515426336) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456905) (lf 1117019160485757030) (lf 11879456905) (lf 11879456905)) (node (lf 17047216302) (lf 1144050653250650166) (lf 17047216302) (lf 17047216302)) (node (lf 123710025195735) (lf 7010438362724686807048) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 130854232637528) (lf 3211543) (lf 3211543))) (node (node (lf 101715631349909) (lf 9371900836136794882072) (lf 101715631349909) (lf 101715631349909)) (node (lf 1613961) (lf 1144030862041055296) (lf 1613961) (lf 1613961)) (node (lf 13208400242012121219142) (lf 828747003226963980) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342673)) (node (node (lf 1008894837821472912) (lf 16107044928) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 62128917192783) (lf 9150666036628746534988) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090855) (lf 6125057705276382412822) (lf 132507192090855) (lf 132507192090855)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (node (lf 6778298403) (lf 136353669906516) (lf 6778298403) (lf 6778298403)) (node (lf 15101206673) (lf 8855473099850629562452) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792662171728) (lf 855766398478565398) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9887797105876965343236) (lf 116557561364538) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16107577488) (lf 1035940071326974006) (lf 16107577488) (lf 16107577488)) (node (lf 12691900407449987498068) (lf 666609718516678668) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 893021) (lf 792724799788285990) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 83567179120664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1080980466318344250) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 6494001586253917896712) (lf 53332690051161) (lf 53332690051161)) (lf 3457321)) (node (node (lf 2214813717) (lf 9150611964845915668504) (lf 2214813717) (lf 2214813717)) (node (lf 8634058124478226456714) (lf 1144037459110920256) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175128805) (lf 855760900920426508) (lf 16175128805) (lf 16175128805)) (lf 3277151))) (node (node (node (lf 1597603) (lf 1143997877296545816) (lf 1597603) (lf 1597603)) (node (lf 2617548809) (lf 139652607492186) (lf 2617548809) (lf 2617548809)) (node (lf 14698569875) (lf 8855464093750886432854) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 909828290133966874) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 131950724382784) (lf 1302673) (lf 1302673)) (node (lf 101167016476820) (lf 1026938369496236086) (lf 101167016476820) (lf 101167016476820)) (node (lf 120410684874907) (lf 104465953677374) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 936849889374634032) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 1008889885857628184) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14295802051) (lf 1144037459110920250) (lf 14295802051) (lf 14295802051)) (node (lf 123709957996704) (lf 999900281473581064) (lf 123709957996704) (lf 123709957996704)) (lf 3506491)) (node (node (lf 6375612447) (lf 14630469686) (lf 6375612447) (lf 6375612447)) (node (lf 114912724033677) (lf 8412670172889455689804) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261609002) (lf 828750302298767380) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408231))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 10000375941) (lf 10000375941)) (node (lf 128654337392778) (lf 136355146301546) (lf 128654337392778) (lf 128654337392778)) (node (lf 117112082825364) (lf 9371972930014716657754) (lf 117112082825364) (lf 117112082825364)) (node (lf 958549) (lf 7674638256163890004000) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 1008923970718318603) (lf 5435957261) (lf 5435957261)) (node (lf 11585104749883086422042) (lf 1035953265466703926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 999903583229689918) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 8265060162915189489688) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736550504854511622) (lf 1035940071326974016) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13134604257418382426180) (lf 828743704692031500) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260743)) (node (node (lf 14966841503) (lf 15704342586) (lf 14966841503) (lf 14966841503)) (node (lf 7449862223) (lf 8634085144969901506636) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 101165002588180) (lf 62129856929895) (lf 62129856929895)) (lf 3539313))) (node (node (node (lf 1122313) (lf 117653515976711) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 112155286831158) (lf 16040468655) (lf 16040468655)) (node (lf 135804116066455) (lf 8855473108646722584676) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 7453232293481722200100) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 1144050654123114616) (lf 14027202705) (lf 14027202705)) (node (lf 139650795946142) (lf 119852807749690) (lf 139650795946142) (lf 139650795946142)) (node (lf 123710025162959) (lf 5903651732698609958920) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 8191237178713918963774) (lf 3326231) (lf 3326231))) (node (node (lf 720660063086346376) (lf 8855401009271242670104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 58829174317131) (lf 1035945568885194816) (lf 58829174317131) (lf 58829174317131)) (node (lf 15504007367) (lf 6051252709085342334988) (lf 15504007367) (lf 15504007367)) (lf 3424597)) (node (node (lf 123156108083344) (lf 117661435084876) (lf 123156108083344) (lf 123156108083344)) (node (lf 12396716465226540220432) (lf 8855401042256591503444) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203907735759) (lf 6494001593950499291158) (lf 140203907735759) (lf 140203907735759)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 83571943882776) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 9150639019429028773972) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 6051252716781923729434) (lf 16175194321) (lf 16175194321))) (node (node (lf 112159649513604) (lf 125353654517818) (lf 112159649513604) (lf 112159649513604)) (node (lf 3691405331) (lf 1144026463994478646) (lf 3691405331) (lf 3691405331)) (node (lf 12691900407449987481624) (lf 101165808132128) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 14093884496544902529118) (lf 891813892429758502) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5704425477) (lf 981868287690719256) (lf 5704425477) (lf 5704425477)) (node (lf 14161600707) (lf 1026938369496236090) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 7305658325498614562824) (lf 53332689952801) (lf 53332689952801)) (lf 3244331)) (node (node (lf 2214764557) (lf 9150620972045170425880) (lf 2214764557) (lf 2214764557)) (node (lf 44535388921869) (lf 1117018059967332416) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974501) (lf 828744804740546580) (lf 1974501) (lf 1974501)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 1105978) (lf 1409359877) (lf 1409359877)) (node (lf 162730271342600) (lf 131956428636256) (lf 162730271342600) (lf 162730271342600)) (node (lf 51132995625029) (lf 9371981935014948159574) (lf 51132995625029) (lf 51132995625029)) (node (lf 811059) (lf 8191210137324945391642) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1026932874287022156) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 1117010363385823286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 130854232744046) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326211) (lf 7231979457584931782704) (lf 3326211) (lf 3326211))) (node (node (lf 711652314142883974) (lf 1143997876692008984) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14295867589) (lf 1144039658134208570) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 855758701897170952) (lf 7181475939) (lf 7181475939)) (lf 3408193)) (node (node (lf 4228112407) (lf 15704342582) (lf 4228112407) (lf 4228112407)) (node (lf 112713499443340) (lf 9150539935839179931724) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411765419) (lf 6125057704176870785044) (lf 131407411765419) (lf 131407411765419)) (lf 3359083))) (node (node (node (lf 13221666949) (lf 16107266160) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 9372026973210245202010) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 909828290536620064) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 1117012563684425818) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244511) (lf 1144039658134208566) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451415) (lf 7231790284410349322248) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 999906881764573252) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421454868) (lf 7896161310237346398232) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14027382981) (lf 963886874261880896) (lf 14027382981) (lf 14027382981)) (node (lf 13134604257418382180388) (lf 7453151215494289850380) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3195211)) (node (node (lf 6509830169) (lf 13690830912) (lf 6509830169) (lf 6509830169)) (node (lf 16040730831) (lf 8486529206778466173004) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574767) (lf 855765298966937620) (lf 69826572574767) (lf 69826572574767)) (lf 3473779))) (node (node (node (lf 10268778629) (lf 123154631229494) (lf 10268778629) (lf 10268778629)) (node (lf 12819226791) (lf 123151745286198) (lf 12819226791) (lf 12819226791)) (node (lf 1108003719927611542) (lf 9371999957110039068772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693419988264583256) (lf 7453277329477995986980) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 112160387203096) (lf 1812111379) (lf 1812111379)) (node (lf 1441187619047604256) (lf 128649974513722) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862815) (lf 6125039683181291503624) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 936853182003937342) (lf 3293467) (lf 3293467))) (node (node (lf 828750302635262088) (lf 8634058094784834912280) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 99740291179273090748661770) (lf 1144031961552699456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 7010483400919983849484) (lf 16040911015) (lf 16040911015)) (lf 3490135)) (node (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 14027448525) (lf 8412697198885266473044) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485231) (lf 828759098526138390) (lf 140203773485231) (lf 140203773485231)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 963853892201398296) (lf 1204359) (lf 1204359)) (node (lf 6912663591) (lf 136353804124246) (lf 6912663591) (lf 6912663591)) (node (lf 102157552558725185994768402) (lf 9372062998708729348180) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507124760752) (lf 7010483408616565243930) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 647185) (lf 136348770959418) (lf 647185) (lf 647185)) (node (lf 12416606373) (lf 1026937269984591926) (lf 12416606373) (lf 12416606373)) (node (lf 52232909905947) (lf 101166210834470) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388959) (lf 999900283486847014) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14295408787) (lf 1053925882802389016) (lf 14295408787) (lf 14295408787)) (node (lf 1613893) (lf 1008926169741606970) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 7231889363602151653384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031)) (node (node (lf 1279039888104259596) (lf 9371999915328597213208) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 51132727140365) (lf 1117019159478976576) (lf 51132727140365) (lf 51132727140365)) (node (lf 1925227) (lf 6051225691885624573972) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 1138752) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 128658162139236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132995510293) (lf 9372062999808240975958) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 6494001599448057430048) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 1008922871206674443) (lf 1433759) (lf 1433759)) (node (lf 93696104730988573316399126) (lf 1080983764853276726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869901) (lf 130850138996824) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 8191210149419573297200) (lf 3514795) (lf 3514795))) (node (node (lf 963857191810515078) (lf 1008889885857677336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15369543813) (lf 1117021358502264890) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 1071931485487562760) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 10805829783) (lf 524346) (lf 10805829783) (lf 10805829783)) (node (lf 5436465223) (lf 8855401037858544992332) (lf 5436465223) (lf 5436465223)) (node (lf 129207784521898) (lf 6494001592850987663380) (lf 129207784521898) (lf 129207784521898)) (lf 3162479))) (node (node (node (lf 73735) (lf 17046683655) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 117653516009526) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 9371972933313251541088) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 7674701306558673305632) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 1080989263955099748) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956087) (lf 1144040757645852726) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 6051207670890045292552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 999910180299456586) (lf 3326223) (lf 3326223))) (node (node (lf 88520954929289) (lf 8486457120597125791768) (lf 88520954929289) (lf 88520954929289)) (node (lf 14027382921) (lf 1035944469373550656) (lf 14027382921) (lf 14027382921)) (node (lf 56631493189671) (lf 8781316788803793485836) (lf 56631493189671) (lf 56631493189671)) (lf 3178833)) (node (node (lf 87046201075363972919787536) (lf 15033172032) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14966972615) (lf 9150621000632472748108) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 828750302432985110) (lf 69826438291503) (lf 69826438291503)) (lf 3424633))) (node (node (node (lf 106507) (lf 136348770959414) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 131948912050230) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603545) (lf 9371999958209550696550) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130745) (lf 7674701308757696561188) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 1026932871938015290) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 7231844327605877866504) (lf 140202699612319) (lf 140202699612319)) (node (lf 3490077) (lf 1071971067906162768) (lf 3490077) (lf 3490077))) (node (node (lf 3959644179) (lf 8486511163792654336024) (lf 3959644179) (lf 3959644179)) (node (lf 120410282221763) (lf 1080983764853276736) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526599) (lf 7010555458514021908492) (lf 131407143526599) (lf 131407143526599)) (lf 3342681)) (node (node (lf 15235063971) (lf 139651667968076) (lf 15235063971) (lf 15235063971)) (node (lf 16174948559) (lf 8634085149367948017748) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017710) (lf 792716003695263766) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p30712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c1264f1981163c62127c08b049d04de0348136827b01a409e413f80d204fa049c087012502560438094827701a409d413980d204e20c3c089030d06160448184831702240c5422b80d608aa823c27b1f95411603481bf02c204da385c1bf00d2056438550438a8e00c2820c1bf03c9024604380909e6f149c79b503f80a240f604380df01210d560368354a077070c2855039885212da81bc5e90d5540d626a8a128eb71ccc3ad4f4980963d2203dc04900f540ce20183b0a06300b41a3502f81120724812502d837e0312815c35308ed1c5638a82449e37022c78d46db95f22e9c1708a7e81531b6c054502980963cba813c0ef07a60312812c0ef20470f5406246cd8d9a023a7e7c15f00d204e400c8fce80f7056c03d502181063efa22ec45d08b63c7280fc7490d85407602f80851f52402a80dc7cf0e821cfc17d4fdf9fbe077a80cc4cd1e39405e3a587578fd61d5a80ac08b04d203121c7c08d071d3e7607581e68e9b1a5427246d981523e7409846d581521b5436c87e90fb21b0c3a68075000e0d2a1c8c08d0721404e035826b01893f067e081dea02306cc04080f905663efa807c0b30519403601a808ea0170ef402f83050699402602f834ca00f1d7c1f746df8dbe02a2802c05f029204c2801c5a906f13c8e28b8f22a0031b1c3b14fff8daa02a23e9c7f10fa618ea7fec05f007601d27fdc51707e53fe6304828c9fef0b645304ff58c3a0a2a7c8c0a91f22077a7c9c01501523e4c357471b8f221c6a128c08b04a11d1e3ec87469fe7186479347538e661d4a7f8c61905191b3636680a88daf1b5c0544f2381520fcc79186d49fdf3f6c17d4fed83f23e5a7f5c6c70da108fe162823e9fd312ec20e84d109493f9e2688c5e9f0f01ac7c34fe5846a1c3c3f14fd58c963f527f1c2d905e53f863ff872b8fe21caa7efc6e90e093f763b387330da53ec604380e11f613f6e3ef87388d731ae43b34fd98cf23f5e34887dd0fe21fba387c7cd0e1d3e7e05780b91f3d1afe35f87709f0f09ac7c34f519ea214827eac6530cf13f4e3ff87838fe21e0a7bfc28505e51ca639487fd1efd1f7e3f087de8dbb1b7405447778eee1e7c402476d8fe21db234dc65d09aa1a6a7e8c29305c20b2a7bdc0df1f311fee3fe87fb1ef53f3e072815f00f53f3651684d7143d3f2e1eb80c49f9303747d64f8b815e02d47c54fc780d2072c09b4fc581ca07927e1c2410e2b02a47c987148e271fa438947098fb21c227e0c7050d8f1f643634fbf80c202a47ce81349f7b1ff43944fbb81820bba367c7eb0d9d3c7631d86911e3a1f427dccfb50d353ede3258f7b1f6b1a4478e87fa9f673c243d04fb180a202427d7c7eb0e291b3636a87e90d993eb6043804701213eae2e88a469f531d4c35cc0a90d721b7a7d3c6d901513e9617f80a9069a1b647d1c7d90e993e86182845f06a13e7e024807a9f373e6c05446e98fb21ba27cec6e90fb21b627cdc6db0af204ba7ccc0871f151b963f486e49f1b02a47c686c29f2f09dc111c06b04451bd63e086f49f2b019c03d46f38fd61bca128c1fb04a11d263f487489f271fac36b4f919f1a1c0a0c4c08903113e3e05782868e1703f409b46eb8dd61f0438546e18fd61b8279fc08b1f1d1c360468f3e8d6b1ad438647b98fe21ee27c7c27304990636044810503193e363f486d49f17013c0484f89815e02c41774f8783f2088a3e5c6110d7b1af43e54f858ca61a64785cf0b0ced3e0e19d84489f0302240c64f0d87be142a174c6531e190b9e17480bf05cd1c9e19b84488d831b0439342038406081432446bf8d7e1f927bfc73505e93df60c081a09ef7194c7b54f619ec21ca235dc7df0d761ce41794f79818614227bbc1fd00613dd61428a409ee7197c34d4f7185ea0ae47b7c7350e3f1ff438f4f6d8eda1fc43cb4f6b8d061a6a7b4c12d05711f563ea863a8dfb1bf43b7c7e10edd3d9e33386a69ecb1e243cf872e8f031ff43c04f638f023d863fe87da9ebf03ac1434f5d8d761c8c15c4f5b894a18ec3c287e10fa93d663b587758ffa1dd27abc665090604b42304f5584e609227a9c38307613d463ef87e10f313d3e32f82df056d3d360fd82489e9711ac231810e9e93019c073807a88f30c5423c4f47811a0f6418a83909e8b02cc06081e69e833cd47a084768003001c0028001077e11641a581311e871d3c2bcc7c10dd515be2b785790c913d060e18f350cde141a0ffc6910f4a1f843f941fd83fa07fc3244f3f87b60e4279ec0e5037e057c0f24f3b87c6031279cc10308613cde1ea8f358386140a799c2a50c913cc607281bf02be079a797c0e500ce05ac03d478b8fd21e2a796c15901fa04a20f7c0ad017207aa0f4c1ef015e07a2795c6670d013ca605f81ea9e4f03ac1464f2587da1d24791c7e90ebd1416137860488f302341ec838a88e711e431f84728a03141406085009e431a4417987ef0fe21cda78fc213042200c278ec7fd0fd93c6e13a824c9e3308041244f178c9619e42a88f158fba1e8e3f887a29e271a1c25f8371094d3c4625d84a49e1f0ff420780c49e1b19e434c8f0b8fb63c263fe87fa830f04340c34c019e12300423e8c269e1312042438bee8cf7192c32c867a9e0f109421380309e0b1a2414982d3059108ae100827104553c0e25d868709a210742514f01843e08d233bc64b0ced) (ReplayFast.packedGroup 6 0x3d407c8d42a2af0704172515581620b9236cc0610db1454e02c80309fa30b94173827b1fa1454627882e68c0702cc05886a30c05453e12a81f5048145360e28105027d0a3e0e3827305c90a2614780b10511452e2e98610a293087c74951478a6a15428a2c41908f6110a8a1c5690e661e828a0c5210f3a201289fc14f1a6d44f621484b2a277174434c5139866e114289bc4230e4d44d62118448a26709d47a6513185521a023ddc7a50f7544be3359126a25b1f44895c6bd0c2944a63b887eea24f0b04340512589a612ec29051238846112a890c383218916c62e185b08c6b1db43d1854f0c6a110288fc423089d0b3616c82cca23b0cec88dc4210899446619d8450a22f103429851158842112a889c34108a144461a0855aa21f03fc0c2510d880e14c2885c76f0e59442629e85b8a20f0e0c25851058dfe1fba881c76f088544063298676a1ff1d143b047998f2e1e643b687df088618b433b45418a8214fc01850fd884612c287dc1c70309437625e90dc8be317c406250f98cae19dc87bcfdb05e943d62038528a1e7103429450f187ca43be0e8852ca1db09ec30050eb88fa4382874c4b50c7e1aa4873c1c7217543961ab84488df33ef437c50e38d2218a433b50e19fae19da2d8c085010616c286fc1db034516c629b85b0a1bb106c25350db810e037c062463b8ad21ecc31d50d980a6024a86bc38f07220c3c1dc502781da409a86ac1bd030d1fc6030845f0fe23d0c09a50d38a8616e2868c0cd073201043664e3380760d346e9d01f00e9362e7198dd3032a362a867c26d1fe943360238092895707140828184830f12ac0c350cb82160612864c1b7056604ba863c55908960d1a862c42909ce12c2861c177026d430607f90bf837a061285ec0cf00820e7404750bb830a062408684b0a0cf03ac83350b9837e07b285bc0ef0519410e2a490428b0b00b4080810306aa15fe2bf85850c9142d6349850aa167070485750b1828242be07581e4a15b02fc0f2461b8c360a32855c4f10a510c6618c83170c911c56041825f058a1c52854c4210891429e2f786a49f1f02fc7c74ff581de3fd2852c3df06a9428e1e0879ea14301a40e580c4a13f00d403a509d8a4e07b284dc66f09e21aa2833c1bf20cd42660028074a12f073409b50959ede0bca849c5f50d4942460738168a11f058c7e3908d80323e52845c1cb211309b417250878bd216f20b4c04902d142161378ff0a05b01a4816504fa09e0fca841c26d1ebd42061308fa6a0ff1b0c03a507d807201d283dc1cf05c941e613681cf20493cee0e78f3aa0ef108439350758a3a0fb2839c2ff069541c62f580c4a0df09b4143506d81fa04fa823c1cb00d2411a834c3e320d13cee13d8f3aa0d714f42df50698d46418a359c5790d65419e0b081e4a0cb117c09a50078f3e401a831c27b0c0905a60b48f94a0c31b743c885e2a0a34144172505f8d460b9a82ec30d06a9416e2669002a0b31a4c173505788a615741aa505580963e52829c2e705ca19bc828c27b0d49413e28681eca09b0bfc1a650278a4e07aa80ec0fd026d404639f8690a01b171c3de50098ebe0fb2802c78109450ebe07183af0125400e348873f05e90c4e18983110c913ffe0da879e9ff719bc7e8c4f10d493ee60728fb782ca3e860248f949f0b038c0484f7381be0792366c07f0d993c463418fb88ffb0f1480e423f810608fa3fcc0d507d91fde1e08ffa8feb0214801474d879e1d323f9c26320211fc61e38fa08fdb1a0c7db42e98d060ba23f5c06d204d1fa60d590048fc30efc80447d980fe40323eac6891fa11f363418f848f8b1a0c7b9407580be01d22d8c6850b6116be34285ae8b5b1a142d644a38d0e128a2a9c64d0aa515563268554811f01fc0474241810609020c1c08103050d36032834c86ef02141bb434b80ca0d2a1a8c06506a10d3e032834e8443018c110413580c204d2098c061026104ce0308132825f01840974375810a0dd2222c64f0889110e3278442848b020c1224379810a0de233cc64b0cf11a5e341869685931a2416444a78d0e129a252c68709491f0e3438f10859f1a2416742cd8d120b32165c689059519f6325867c8883193c22046998d061a6234ec6830d39090e04182428aaf19342ab454f8c9a153a2a8c64d0aa101ee034807a8f7f1f843ea47b18fc21ec2391c7e10e451e963f087a48f7b1fc43f646fb8fe21bea358c7d90d611dee3ec877a8f3f1fa47ff47558fd21efa3a0c7e90ea91cfe3a0873e8e631d0439847118e821c42380c7410e011bc63a086f08f3b1e7c3ce47898f3e1e223b8c79f0ee11d763cf875c8dff1e7c37f47b78f9a1ef23d9c7cd0f651e9e3e687a68d6f1ff435b47ad8ffa1eda399c7fd0f59107e399841e8f831ccc3e247938e661e4a3bfc7330efd1d9e39987668f231e443e1478f8f821e3a3bec7c10ef91c1e3e087068d5f1fac35747458fd61d12348c7f90d211fbe3fb86908fdb1fbc34847d78fda1a423e8c7f50d211da63f986908c771f5c31d46b78fa218ea20fc769083d005635b80148d671acc00a46b18d620052357c6af0029412e06e80471f293fa63438fe88d371a0c34d50498cd61a027aac08b1ea93d360458f4c871702341c54097810e025a1c6c08d0719089e0358226844b01ac112422980d608a2124c08b0491092e045824a849b)) (q (ReplayFast.packedGroup 6 0x47360368069084211da8e5c8c5043e21aa8e4c7450651471e696814b19c9471611086eb02693b6e76d85631dd1470e16f87c523830bcc7abc73f100d1dd63ba8f56902f0b4c40b461b817602b430d4e73846208bc7394017802e008410a47758eea1e528dfc6c90e9e0d2c0038074a37b3dbc17a4029803a008c014802f23773c1c22651b98afa46528dbc0b301621a8c30351b5875a46ce187838aa363080c11151af8942060a8d6c1b101f204d28d5c06103721b728d4c31d0c91469e0ac8138a34b12b423c51a184ba0882899c10908ce04fa894d0f70cf94396324903987ba16cc18e838ca06312ac23a47b789e214a421090e508e11e1e3db8786804f01ac1128027018940ae3ee87a30a9d3d6e2608687052606047ad4fd98cda1a927b4c5370a9d3d660e0915e9e3b14f483591330b71395e1c183b69c6312ec26984a29c5f0cc419f80309c4b00648184e1f85be0bd26fbc053012d36be7428e990b523a826d2cdf71d0e0acc7564523899e148a6d1c4cb022a21fa6c5c5350c9a3c726bcc4010a6135de2e686aa9ad31dc422048ef9b5e368c0c88d4e8f331e6429048d78ce240aa459cda90322351a456c64b05c20ba2454c08d010e101c1da48a58c963f6244bc5370aa12256046808909d612d2449c41b08851366046808909b1221e3328f6890ff106423f844290cb132c332812d08fe04542308f590885202e344912889b3108c25b407d910e01f44328025016a04dc09f80b705ca21fc26c880a8adb15b4324480ba0920a4c046808910161cc416581812072235a405c089100e202c46b81811c55202e04680890852202c25c88ef099e1f1243fc025016a04dc09f887f209213660b0815d09b1221e03e8865004a02d409b813f225e21fc16988b090ef1f4435e860e8f971f2c3e848758fa221a63d3854e90af0ae4881867890ab3ed434c480b811a022421484f909711fb6046808b210d1cbe42a85c110ad1366043808903431cbc44b407d816a009409f8e2f034201f426c472f912636c40ca8d7689b3219443a8659052604ac05b80b5010e0b9445482d31af20ae444982cb057f1cac390407d816a009409f81a1222a219405b808701120b9403e886903020afc84d888705b236946b481971c3e411471542bf816a02ac0f58e5680fb009405a8137028204fc43b807d05a60b843f68e3080fb04ac0c084c10cb20a4c046808700fa022c0448d8b059636947128d690e5a1cbc01e81970e461e246bc8e1f057e229440588ad1e7a097420d909b19e6129445980c900ea0f1c26c8f8c90ef00940c08877208a22527aecf5d1001225e44b8e1e9caf395c0c08877810e022443b8da6a2071b043f348779c42065c6b641a1816a02dc17281a090131dc43f2867a873713c429541a1804a02d409f8e2f2206009405a813702b61c2c0ae8865028206041cd81a08fdb426c45941a1816a009409b8125016a009409f8e2f22061c2c09b815d0222192c43286890fda21b443484c10302106c3f786ff0f12068425281db099e14ac43b47ed9c5e192c34488090982229420d87ed115a227a3f6d09b0a5622cc26782e10fd9440e3858025016a04dc0ae813f10ea20244544feb89a61292717c08d011240e21cdc08d010e022470e8e2f1ace33c41cd80cb1ee300d403a8feb0fb1395e436848710ed22b64528487115938c67188487114a0b4c4364e31915a0b4c43b4d798cb20a4c1698f709ad71afc221486590ca395a451c197031e35aa44fd1030ed122668948440912b021c0448e309117192c33b87dd11131e8c3de86310aa1219601280b5026e05740b1816110ca04fc05b8087004e0224160889f04460b94444888b03b6225484d88a305be224c44bcda5032e35a2449c18f03223542445c889010e022444588952136228c16f91a09117196404384c71132222c6da888f832a35e2445c64b090e223c891911b066e224c19d888b0d0e225c2e58fd8913302dc055808919de3864118821f1c3622648d1c593051946866bb8e1f032a36c272bc88910ca009405a8137027e02dc172808d010e02248d191a11012395c21484b905be13e445151a39112219405a8025027e02dc17280ab010e022438581eb2136228c16f8e2b1b0206546e64809810e468472b82d31012224a72bcd810322394a404d1a102fa2024229808d010e01f416d82df1146426c44a81db1aea395c0ca84a11b5e396c0ad846b19f639540648305078a3ea41a551a18112387471581db05a60b7c44a909b1145467e33786a89c63373c71881951b1146761359194a337081c1048648a3333c0c24084d1232f1e0c3cb8520a32b07e411251938a1202bc20a5191862210842c88346a31f0f24182856306a146362b1834ea31703e436c5189a27a0e428c3c085078e1e7a8c2c14d0265460e28984e2a303167c125517f8cb61a628bec0eb22f7070406251798c3a0a228bbc0eb038603128bac2691e9941560729054a2e7171c8a347fb8ff61f6a8b8cf150cf10af603482bc8aab14dc2aa516f872e0e546a94fd19fa20b0a8b6c61122d71af43f14fd18cd63f428b4cdd30695459e6ad814d1a813f4e7e984a4a2cb12548b1c77f0d950af60368472856b0ad431782bca2c312841ba471d8f821c727e8c1c105ca3f4405881eca2bf022c13980c4a2bb10f4248515b82163e0427c82e6a2b3) (ReplayFast.packedGroup 6 0x2df6343868516f9438e3f390e29ec73d8c1db52ed8cae196455652eb861e0e32974ca510b8a27fa973ca510b8229524fcc9f90b8a17044fd52e59456170451452e3949e170452952e1949e17144fe52df8b8226e296ed1c10d314b6e3de92d98e6e0bea4fcca4d0b9227e251fca4d0b8e28fa96bc4d1157130862698c20a5ab0b7c34d45458a8a1922969c0e101214b4626b84d318514b3e26384c1188d312662484bb098a2f22966c9df13ba3c0c4ed4c4997aa12fc62450e18c964382965c4d718494b2618f8d68a58f3c5433b527d8b8627825e9c4cd098e2f4a288c2df0a22146c28782f51eae1f12288c2df0cf649f43ed85111e121f125e5c4c717952d3626384cd16992f2e2668bcaa58b131c2668bd4a587108c02c8055089d4b0616f8f2097eb13042638bf48d771aec33c51718b9a09f430f4d698b8645c47b447a99ed235a43d452bf88364af620c8c228ee7172c1918772a577176432d8696a5730c8c31a490b937a2884096890aa56f103429752b589aa1a5a959c5350caa3c5a93ad2750c3d22668e092728ee7193c44c46f1880e14b20abc12d0ee61bc40ab52b18ce20d4c23852af8cce1a92956c6550cf11d763ae838ca557014404b51a9863646a2954c47d090e3092951c5c325451d7606180b30eb94a9e29c85d90b5915563d28554a54b28fc2e589f8a54717144fa475d850e4a521d3c7ef0eba0e9a5d6c4cb098e13345d652a180a2024a94fc4cd176d2d262668b48a53b076c801529b85be400a94cc3d10a514a5e0bc913ca52b0f441ee861ea5270f441c652918b9640aa947c31507b20e325fdca9b05be2fea946c6850a6e170c2a8c1ff0aa14a2e3858472a51319bc324528783b607544be52858ce216327b1c39107a20ee2253cf63094d4a0e2e3902a98431354610528183b649fe1699252a4fb0b7c929527b838e0baa93cc5c724c949de20280c4a4eb09f417d4fef9fde19da939c65f05be1a62933c6850a7219543e99266888b1114938c7710f5149b61ee827524d949be336858ca4db092c0178390a4d7498c928d251100149a60e2818ca4971a0c92552678fba19e2932c7bd0fba19f243ac5350b8e21d2931c65b0ba61a5a759d1730c2208b42b44eaf8cd611c2724ceaf1c92145c7594e31883638c2930d22702e9497e05f81ec8ff71fec33b525d911e36d292dc4010a514966784924ea4af0ce42ad525583b6494e87b867aa4a31f7c7ea524f8ba645fa926c1bd0189492e3de87dd1fa949262e38690a48f170463c52458fba19da921c1d71281490633386a8a47f076c5d249578902255a91ec5c10b86302291dcc870b8e31d2863c059218d430e0e690c28e2b06cc38a41198086046291cc0d524353ea61e58fa88acf196c2b351bf81aa46fa8c9c3d52325460e1e09182a2b7073c8ad47f183721fc22c2c3e10b091ff606a87fc8aab170c2aa403f807e023a357c0630d5d46be0da91aea31b0f348c6517d84da45f2432c41910c908fe12f823e8fef03643fb47f587921fd23a6c1bb0e990ba632582e8a42f016490b51f5877a47d2907c1c9241d48de0e491de9fe709bc7f951a7837e469a3dbc66f0f6d48d616f87c4a28b130c8a250278386409a847c0e7211d1f6606487d89e3309cc7a641878392061a73bc2711e310e3e1c7838d08460c3c2274d2787c609d40624d0b9a4e342c1188e769a4f08b41178d268a3f0fa428f52338fbe19e2918c1f9044548be1358228823310f408c46d58daa000c0069168a45b07e4113522b8b8e153a914c61522d619f2913c13d20da05da912c0e30129488e1ee82750b6e18028d0c1f723413886337842909f211c26b6c4f9227915561918554911f35b44478e20a443198432b865d190925662608958a43f03bc075852ea43b039c1464f0d88c63c3290dc51d07e5433606e90cca433012407e815b0251485e2ac921583f60852909c423096548460e4910e8d9b033c1e186cc9efb13047be4f0b8ca63c2c34b51f586020e541ba4e6d9cda08c48fa520f87b612b4283520d820a3f1a905c547070216e22ffc1cb05d917f62fe80c30bfd48262e9869910021c8c3d882b70c6e15a28a1c53522e6174c8a1520780a6024287fc39d0082033c1df82ff21fe41cc3a58fa30e8a1d8c194848907d943fe1ce8041019e11fc241832921fe0fb2902c47f090612146014fa98102019422a81b51f5241ca901cfa3069548062e5854ea057195429a902b0cf147fe35d867ca3fb06ac06b86d8a3f710c43244d6d832e063c6b6473d85f614943ce873ca3f306e48fbc45f026147d61178e748d5f020c0fb86aea3e7190c22750ef899e43ba35cc4df0f261bba1f8c6b907e1159e2e98566a3e31bbc3c984e2a3df195c33b51ed817602e417251eb8ff63f528f4c0bb015a0a32449c4bd1125479e2db824aa3cb1d3c7d185791f4e002409851e38a6e170c2a851e1817602b414351df895a3e028eec5350a9d473633891cca3b7194c34b518b870616e2677c30506e933260d8918a998b19bc8e64cc39986332c66081911991330e6618cc5032a33ba661c197031e330a8ecc4c30a41475e20c84409c670a1417d4de788b2379a468c2ff1c65229e453828511a139b673682331d15219e433828510f54756116822f1a51474e11881531b714746671814719a1473e035806900ce346c6fa81491c8d))) (q (q (ReplayFast.packedGroup 6 0x50561018226a82706e422b93a0a8230f2c839540f877e1164839502381d2019c0e79022a81b0394298540b811609c4062424d878a0c141a54209849a092410485b8a813041491b506583724192a03c2ff280b10f419454038a7a16eaa00c5e90b7537b60a48deca60b0b4498253ff850a338a9fec6c900e94fee32e8f5d0d354fe67ab9376a7ef01b4034847310e1218e16c8862a7eb3b442b18ec6a7e716dc1c6489b8d121a1444d451f898a147a9f8c1811fd14fbe9488822a7db0a4c15b53eb87ca0daa6b5cd6b0ced4fa614982d3056d4f9e3ee876d23ad3ace29a85c70ffe200440187a30f621af475951f3a3e6156a9f2c31f06d54d5e8cd824aa287196c8a151bf877e46fa8ccc4bb233149b62e193568b5f170c2d74bf589962fd28f2c5b724d93da62e18f68807f033401f51d38d064eea5a0c6831681469e07e91a69f3701847cd516980c247923f4c22f23a500160a491bf0af21fa4008800522d133260408cc89113193444453e3897e1da29f0c1d50df94f7e33386a504f649028b5d16b0cf14f761428f20a7b7049422553d98cce449a9ebc1c120a14f5635286a904f6455a87bd0f70cf117c62f785f08dfb130420d811508861bf47be53d384de45da9e8c4eb0a5914860ed84c70a414f3e9e78c870b922f8a9e7c5c10b8a2f9a696cdcf1a5a051470253cd89a61f129e5c5bb1cee163273eceb11cfa08b474e53c9810e02341db53c78112023425b53c5878e128467753c38c7e190408745878b0e19229e0c4cf0a55243616c890c85d7073c17553878846109c7c0525f8162497a9c1c1bd1f014b469689383188d2ea69c38ba8a4433a4c1178d2a986f488461b53bf8bda4ecc30f53bd89ce44f25a0c6890d0a2d029ddc6870d122c92014c33500514ee62f385baa72f08ec9cb539f811a4e7a4d2c2df05b226929dbc3d50a1114962618524a76b09a412653ab81864eaa9d9c26904de16ea9d8c26904914ebe1618ecca75b071409c53ab81660a1a9d4c1c5274f041409b53a5863610c29cfc30f0061367626791ea99b74e7c6da8cdb029236729d1c13100121e7a9d0c0f502614e7e9ce8ceb029e37929cec143028a340a9cdc31b07154e666968eb104623a729a3c0af268d4e5e2e685ba893f1cac3e9849f05954e5613d8606a727117c6645387968e0b4c573537b8c9649929bbc2d905e94d0e29e91090b7e07ec9c652bda6864af45fc4e73a6f6375a690d377270d34166908d051ce639aa9c8cb6505b22c429c7c1090c914e362df85ed04914e2e14c829b00610ebe02983aea4cf07340ba51db8c96499a690d1db1a414e2613c8224a70f2bec1708a80a70b3b2c28e8e52a70713546114a7d94fa176453d51db846608b4688517f899e476a34ec69d22fe31442698c62a7030b6416f8a5ea6f74dec707537f85b20b2249bc2d3126d4df66958dcd029e394a9bdc1451a6d4cae995897509ae25aa4bdc97b09a225ca690ce871ce6348236ac0650da94de657582e114e14dde16f82d914d54dd65548b131e0a2d9a9b9c72310014dc608081030c914d2e329934aa6df070c284536d843e3d3a9b5cae505a62d12928c28523851c560fb8714994f329c8964c378caa30da8edd25123b54da6216838ca6cf194c3268d690872492a86bc1d10a612fb65f6847d091625b21bdc3b521ae0dec38652c9a59211429b2c5d105be0ba29b1d36308fa122c47d53639402121447c4bed97da12144b05361883612f43c0535f941e287c23f8908a6bb11dc84b8470a6b7194c32c8ae487e318341f853599f720daa9abc5370b594d560968e04a6a709b417653518d061a1460c534f85be0bca5b4c41b08322da293cc64d24f140ae18f902aa69b0b4484d47818f021f5a230c65d08c21a5a9a5c65d0cbe2ada9a4cf570d314d1e059850a9f6b0b7c7da924ea68b1ffc34c5343883610745f847878f0e3c4a9a0c48117d540ce19b9032a67f0ccc22747778cba04b491a84618eee11823fdc6530ff54cf624084871401225e2e18896a677050416153398b86293a980d3010f41155632686850aa93c562e18a0a912f19dc78a8896a66f122c23e896aa66b197c3328c2aa6671eac3888f00a00b40143d0489985be174444c533181521e3c26f4fd38cba107426b8fd31ed545068a08f6aa32f12ec24191971e054cbe0a28dfe947f28fc2e085c314814cb62618bf4a06b134c81a532b89a613544b445af8a6e16ba7d5c5d91f5507fe34281ff1ed11cee39d8614a6531a1c3428a28a037406c30a5327850a2932992c5390cc6173c991c21f0ad13a462e78e90a6430f6c281527787ee49da98fc7870b594a9601784308aab15543b452a3a5464a9298ec31906a94a36326928c8f530c8c3d4531b8166142239dc6bd0e754c662e684cf255d48a61429228a62f19b43535315818210528b5d16b0c294c4e0a185208f031e0425253018f024c02988c5d124e54c3e1428610a61b0a144ef530b8d061a14644530987b60e32983c6850f7943ae32b90eaa60b133c354530393da1714505530188363c4a622c6870d0a31127f5c41b1fd54bfe51a85c513e54bf650585c114194bee32c86551541482632f9208a5f3194c32c865515bd4bde2109288a5eb02cc28152f3a5e63be428e8e62a5e714542898e5ea5e3398477b85171df54bbe32c865714e525364b683711299) (ReplayFast.packedGroup 6 0x356aa3dc16b1a9d50267978d4e8e3b0984120871d0bc10c6e1ed831aa5d70c141808d5506b6354a038c22d0462351c6608071232b0da46ac40718ac60f3406d860d046233046a790291ab6351490d87631f460d341a7830500e211546ab91951ab90ea61d492eaa0470f141df8d571ab2023481150fb820a43ea899c13f2266041c2bf5195835606a46a194091a81374e0198d4e80e30c146ab82ff1aa6003417e825b0c1a036c1df80650dbe1b7480387670f821c6c1c983f300e217842ae85631a92374c6ae944d0952431c6a3914f0456352a6e9c0db0c1a0fcc2898d5a8d5f46541d3c2331a8d01c6262830505fe323c64885c5074d00ce0d380331a8a41140b08105027a350c0d98fd11aa100ce0d481af035a350c6ae8d51229a1194236803328f63522019d14d08d60a3c6a58d552752058c6608453028200cc82f8d5e806700cc8c680071ba500ce1e68563010609940348063069a08c4117874b1f461d4c6a68d470d9601c47d394a90282058446880751a8a354c01981a9035e06b46a18d5d1aa20224082914d08da11940fe915b062600c2038c0d100e2351435780f3208952a69d48d430352419e8338d44a11f0d846aa83671aa6020c13280630ac60f3417f8f3d1a8a353c8478d5106d20d34a548d58a9a7058c6a7456d8ae615b2a68c09107711a7634c86530d39533e2e589fe9acf121c5184b99890e26aa477cd6711dd2bd657a8b3d05a62b7a59bcad717320b4c59b4a6594ca29e41708af294cb0b7c16c8a6494cf2bd416f8a66a99b26944d389bf05c227aa4d2c9a5137a0b4c4ea420388c611a41014937921a24dc4a5490d921a2492a65ce5919f605346ef4ba99a422ea2578ca7705c22bc2a64c5350ad5531e52b8a3b090e28426c9c14d02a605546c954c593b2277c24389e8a98711bc3244ddba986376c1cc8d58a9870e741ca8d56a98306ac22c8132a4370efc90d4f7181923dc2a5fc395283e16a4a5ec7610eae0ddaa0fc395283d52ee06a83f3200201d2a5cc45f18591cf6263873ca96f1b648b494b580220d2aa59c1e10a5d52c60f0852a921b24344874a6385b20b7c5314b6795522c4c1698b66963b2c7455c82d316ed299e16c8a669763132c2668bb0a8fb0b64a3e54af883211f42214f61883604542214da18cf63d84782488f911e36829e4c341279152b619d90a89b6b04546da531f884211327c9c1252231386e18f90a89c2f049488a4dad86e2171498f84a29b5305146e64d9f9b5a35cc0ca8e1a916722cc6cf4d6f9ade385c0ca8da882ff131c34481db25b505ee0bd817f1f2535c60ca8d70a9573e8c1a654a98ea6516aa53c6850b8a13343de45458cda1512a52c4c709962c22a1ec02d085a12de25b943d0961528e2638b5aa58f4b1c7b454a18982132c5834b1f8982131c58f4b79898e13045bc549f81160234835549d8d0a1704870549b8a2a0be29a4c2d926924dda3e5c64b0f9552661918f68a92f15ac15a86c10f6952563a48778a03f407c126441f869211c200ac41f0029524e3a48742a9230efc792824ca91f06dc9d0548d81aa3ff287bc4f30a5507fe2e181fe8d67196487b453b8a761acaa45c40f280f078c298532b8086501a4bdd32b12f6261a942c353250952262a185baa647198c99154878a8652162f985baa90703fc91b5481839e140aa3fc2d328fb1a24790547b84ee46c218dc31b09520e42a3cc423089651de25b9211096151d631a9244a8e7013c04b5471868211229e9c3e327a551be170865927da440c7ea50d387c60f6c86953ed843e4fb2a36c285141951ae4f589e3249e279aa34c05f01a609540545005897a106c29b832324020dc4802546785c2517614982c8a773196433c4e1d8a864ee26b3d45d1c3a359aa32c6192445518e07f81030965518620383b0a8bf179c869545d832e359a6b2c197031e359257acba115ea0b8453d545b835a036436f54598bfa18041f186a8a8af198c10f93e89eaf3d5c70f54558a5203b42954da78c9e132c3de4d759aea35226d0cd5b1b4e06446da4d759b4206446d54d679aea063c6b34e1d832a38728e3d1c702aa05247025453a8a605540a48dfea8a751546714deda8a605546f65455829634a2a29cd0d0296337aa28c0f90261466e8cd8248a89f0f6c25691b2a89b0f6c8d94201840215dc112544ba3363d52a24c5710c91511e38381dea88b11642485443860a0f141a65441821204fa975c3d125d550fe14982caa87b07240c2543b839a04f2a1cc955178204b454a4fdf83563f7c09752f39d2e0acc76352f1a5e64bc27cfc0fd1f3e04daa1bd4150452042405f8136a75b04149d6543581ca07b2a19c3d9062a0d528e0d24f050a4702a18d431171e075c4a5543183b607544c3500f84de403c282542f861e4c22a16c3cf0bc95076030806305751ace15d941d00c21acaa15c383096d50a627584b282bb0574a13c0fd0275509613c8228a847072c09e529989d24a6425854218916132c87046bf8d7e47baa0fc3bd07dd222e326888b0c5618a42a8444d824a1132a0ec2b7057606dc098536387b60e2a9afc48d0916281294ad36326bd17ae94a85eb0b71506e3d98802a8330e2425853e7885611da7d9d24f1f6645ca932c64b099a49927b2c059273d12967b284a4a20311f49f391009ebb197c7ae87c4a82f06f40c2801f21b5)) (q (ReplayFast.packedGroup 6 0x53f40fa85d30fed063628b81af03a2133c6aa82ff077e53fc1f2800f069a1d3c7d1878f0ec61fdc6ad852f08aa53f426f85d7093209847d488cf1a8606342394fed9aa6355417f83bf00ca0234a7f800f07b63fb46af90c91a8a4fac03380e729be404c80a826d1a92352c6a88563035a52aca6c50c987ca07cc1b54fed87b60f94007826f29be0daa7efd4ff07ca355c6ed83bd07d93f2e1378fca8d6b1ad46a491791f4b01c46a646b580760bfc1e6855d069a1d4c3658fa300ca1ad46a680d3046601d46a391671fda354473b803329b2352a35ac26b1fe913ee06883f582aa01d2130d4ff00ca07cc1b38d451aa606bc7d24221a2d20d2a0e5c6b5234102867fe8d52801f356c1308d492a06356400783c11aba073c6a881cd1a820acc0e18d45039245648fb8d55077a355c18a83c31abe53fc28e814b21923f7c37794f30ece18241fa8393251e11e42f384fb29d9003ea818d5929fe09846a481a719225304a7b8d450142003c6a881cb038e073c6a091591aba145ca828d5b08ae1b6409882650dde1d9c3bf87930fee0fb424a8491230617246d386532689003ea818d5929fe530405094f71a8a09846a48063034e098c0548707001e35040e68d5d0a2e3c8c30494f30442077aa79c0af017e0bc4a794221839a53e46ae400f84c2352403195031ab253fc05081a704c63e9c38482b30442003ca828f9a8143540c6ac94ff04c2352404080a11a8607140e381c91a8235446ae91c52a27115c6ad55119ffa5432a7bd5031ab253fc1308d49034e07cc0df81bd038233046a08d4322b235440408263056653dc7cd54ff81aa0364a7f54c1a3ee3554a60950f86c23302a60d4c104c208746a454c1a3ee3554a60950d86b2354aa60d4f704c2352403181a71ffa1b0c10f86e50f3e02040048d43025e07146a0521b80ea001c1a651f7aa0635641df91f71a8207146a18081034e09846a48063037e351406c81cb1aa2098c054878f1f4e3e8c0e68d5d018202fc79186091ab611548c1834f231a1a4c2ae86051abd47de6ad95031ab20efc1308d4908b247dc6a281f3037a07046608d431aa203543f951f788b2540c6ac83bf04c2352403181a71922036428e814b23ee1bbc37487530ece1dfc1a5918d07da486c2488495001a17242648fa704ae1f2a8fbc14b04c23524a6091f72a19540ea8183691981540e1308d49017e08c4a81550d85663542a85d1e71aad542606b80d329ff35140f98cc0a3ef069c0e581c7039e35048ac91f71ab953d61e594f484c302bc05f82611a8253fc111801b2a0f534c7ca4261815e02fc111801b04c205047ca94f719810986a7f8361017e08a42bb8d5529fe39dc6a58083034e357c1e6826103e635141b48d5b1ab2116406c94b6aa0b052c6ad55039fea3532a80c3cd1abd53fe66080af017e088c0fc8d4704660a1c6a654f9815e02fc0a094f719823e5400d94f904463522a7ccd5b29ee33040f98d45029635040e28d4304c653e2a7ec4552822138ca7dc78f0e9d53e60aa8cc106ce354c1b083691aaa356406c8fa8a9ef356c8b38155037e3512a7ac45f069d53ce1468d4ca9e3356407782331a9953bea548d40a9db0f841aa4ff3839604fa358c3bd06020dda0fac04505fe0efc03287631f46503c839834d1a82114c22a855d1aba08ac0e68d4b010607d435880f3027d1d46182834c83e70d846aa81f31abe1d447f98d4ca9d715741388d4b00c253647d1857d29d30d3c6aa54e7858a060a8e2c1b700c20acc0058fa71f7e1c2400782208017002400591c4a35b094c135826d1a9235440fb82b304421bac8d6538f820e4e3a899c0ef1ab202bc1de83bf07820f0c6ab8d551aba357c235913328653c8e1e08f22a9cb0d746ac53a38ec61d7c37493a2a9c702346ab83691ab253861b086031aa9537e03380e7018953760d682590f3d536e0c28d42a9b3020c12f8fa6a9ab05846a7547b846235228a9c35d1aa942ce1188d4c9fe30c4c8a9460381b20c1403283bd010a019c7f88d4d040242cc3ac87631f4e06b40d781ab035235446ae8d411a86180c90d8d5a8c0702241de86090c1a357c79d86030b3e0de424c92689fe303641de836722de3fc40d581a91a82350c6ad90750ec63e8c126845322993fc61b38d5301ce03641828065077a02147f8834d1f461d8c7d3941f04a63fe27f8c36722de039c6ad80d9060a01941de808520ea1d843af87570f3e0ddc12985db1fe2357aa05c1cd0271502622a8d5aa1673e8c1268453216606ac0d48d411a86534c9d650b38402019404283bd01b21e7c3af80d9077a356c85990748403094c12a825704b6352c6a482011abd42ce1b3916ea09f0f0c6af50238796408c6ae47518ea235246a79029045a351a3a8c1f31abe09e42bb8225003650220f9c5cd209e35040f98d4d28f6502a0f9d47b06ce354c1e694d520e61d4435a80e51e923e546a3801b03e609ac11285931e4d07ce6a482650ac607cc11082b321663542a05c0e51f2a03941b38d5329aa0f34033801d0096351c1168d491ab60da48398d590e963e8c30680db1f5e1d8c1f783f30726376c2898d5d03860f6c984940b0b3e453c6a5504fa32a057c0df904f215e3532a6bc6952305413e6af83cd29aa03940af83671aa60bfc1a58fa30ec606fc30680db209d535622994a91a8206fc7e754a988b2) (ReplayFast.packedGroup 6 0xd846a98d591982356c01d82311a9a45f47c48d45035213ec83386c31aba1e7c351904e815311bc6a885871a9202a43a88d5e8153161c6a4834d08de354408481070ada02a46a582c70c0a181c30c86170b6e35346ac8d57046233040f986031a890b1e08381090056462412540a9805a04140838109069a009400f800f018a161c6a4856d0816031c2378d5100c6350c040919d01e60de4324845d0d4635740da80a90dbe1bd43c7875b058e355c2d9915888bb003c17743798d420bba163c1b5191e324418284a1235e0de41ba82c70b3e16ac2d384cd272a1a4c22e84e4869b11bc6a885871a92018c0828d43010246740798c8f19220eec38a858b1a96374c6aa87511abe0f8c1ee8d5d1aae06d4250830501523e9c36f86f51f461d6c8d7834d049a0de41ba82c70abe159438c475180e21d426e9c5871a921c542c58d4b077611bc6a88063020a350c040919d07be0f641f08d5d1aae357c0da84a10dbe1d6c3fa92eb198208c43a8d08b1a991c6622d85a720311c562378d510b0e3524a7f86951ab2357c1e98d5500e2433c6a6458b9ba60eec05985871a92018c0828d430102467436e86df0f221d6c2c58d5f0e2a0f646aa856300e2353438c859f0e9b3fe42f047198056092a1a6c3bb06991c560828d43010246741dd85871a92018c36f875b0b1600ac1258d571abe0eec040919d00c61b7c3ad8fa71f46167c38a84a11aba0f7c6aa85630ea11c561dd8379060a0c04a868d548b170eec01583e107c60f746aa8d5d1aae1284182918088df161c6a48063020a350c040919d01e600ac0d9858b0d2a1d3437a846f07760f841f183dd0dbe35546ae8d570eb612848d78305058a1c641bc446f8b160424083856d004a007c00780c50e9a1bd42c58695020a350c0d985871a92042408380f3005a00ac205846f0e2a355c869824b0e1a352c24c94e68e2b00b42c5846f23ee355434a81051a8602048ce81b30b0e352403181070212009400f800f018a102c36f875b0dba1c6c01583050e2a092c6a5823f83ee08fa38ac063001e167c1bc8499241a19242da8714a41b1a7c236850a88df162c34a81051a8602048ce81b30b0e3524031802d020e0424012801f001e031420586df0eb61d3437a80f3005635749068d57094246bc1628d4b049616d42cf864906f20c146aa846f29d948366a190d322b312cc1c850d380c6167c2db87158e2a352a205c40b1aba0f2c1e38d551aae53b48ac94c28817003c8fb8d55077e356420583c51aad102e869840b08264c2481c85e90c9211b428451f788d653b23a6c58b0d2a04146a181b30b0e352403180810212041c8ce80a90e9a35748fb83bf077a35546ab846b0afe50ca8fbc58b020a350c0d98081233a161c6a480630d2a02a4012801f001e0eec062874d1aba356481280e9231f35348c1c2311981434e30086050b661a7c324474d87820f2ca728d548d2b007c012800f018e53fc06283d71ab1162e0828d430b0e352400f8025001e357c2c580c729fe03146ac83d307aa0f446aa8d5d1aae1284a0486948e33167c1258d4a8d2b463ca7d874c8b17357c0828d430366161c6a480630102467438c8f4b01523e9c3c78fa30b16114c34a918d1aa91a5622981051a8606cc00f8025001e11ac6ae8d5b0d2a1d348c18499094235646ab927708f1162e0828d43010246740d985871a92018c7a586df0eb61b743c890d31aba162c2b18d5528660d746ab83591ab212848fa8d528b171a548ce800f285a167c2c5813ca1a73d2c01690a51aaa353c2c38d490ac6018c0828d43010246740d98fa70d8e3e8ca1d814102c6486c6604f4b820e04141e783cd079235746aa8d571e9650ca38ccd5f0b0e35240318105003e009400791f70ce219b409e858b0e320eec1e783c31aba356478785088e33167c2ae8d5f1a8606cc040919d0dba02a43c886f50e0e179434a8d5d21a605040d980f3003e009400780c50a16142424c850d03c6060c6a282d903bd162e0828d430366161c6a4806301024674079802d0056092c6a581f7058a162c1228d4f0b52058c6ab8cc10e3202a437a82310306353424c93ab072147de6af81051a8606cc2c38d4900c60424083802b0c92150c1258d4b03ee0b142c5823e8e3300b400f8025001e0eec1e1838d24ee35622c5c081233a03cc38c8faf0dea1b5c0c183cd079212646aa8f471aad160e2c1858b0c9146068c08378a33b467412985878056088a2c0c5810b0d46766a482631aa209746a5802b1ea9462635085b50c9145a6352863d0b7145661ee85b3231143266608513078253fc1ac8d531ffa3f7c36186cb0f161d9c26f87f909320e4c23c4fdf80da144ca7f81b9036a06bc0dd8d411a8635146a88089020a45a47fe86cb0ece3f7c1ec917d1a9a4324229835322b145a60a0920ca2b30f6401d8513078253fc7fe94bb0d861b2c304860d0f161d9c6af87f920c60e4c349847909321372864c00f29aa04e2833c05f0a260f04a7f800f1f4e1e7c363875f1ffa1fe47ef814122ce0e4c23c84992662114c09e4fa987860f946ab8ddb1fbe16a418094bc9e4706bc79147eb87860f341e48d591aaa355c04687ea8d5f353413c85770d5d233ea7f807484c3018c6a580830d861e7c6a781f59aa206dc6a081ad20cd063628b81af1aaa0efc0c6855d0ac635248ce8d5b1a8e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d46af8d4b0dda158c0e5423f8212088c6a480731a824674079827b04ea35446a581b705664082111c0a11aaa01cc6a094a90abe15740398d4100c2161c1358d4d2a1246741388d4b010609dc6a881b71f4e3e8c05094e8821302846aa807329dd026600f8025001e031ca7f80c507aa3562005c02b001635247cb8d510016352411f8d4d2a1201cc6a081b90142355422f802b044e53ac111400b80e6350400582b301323542005c1091a9a02846aa83791abe158c27280731a8206e422f919d01e615940058fbe813302646a281091a9a02846aa83791abe158c27284cf0152350c0398d41233a03cc00f8025001e353c14782ed1a964abc041840b018e53fc06880c51ab233041ff921c881706e422f933b0db102660848d4d014235541bc8d5f0ac613940398d4108be4674007840b013247142b7440b821235340508d5506f2357c2b184e500e635040078583081513960508d5500e63504079826904da352c6a882b309ca4192205c0a11aaa04246a680731a8206e422f919d01e6003c85886d886f304246a680731a8206e40508d5508be4674079800f04de1a540c185711f7d060e0158083010a542c6a5410980e635040dc80a11aaa117c8ce80f32a1208c466081f31a8a060c6af810906a3541436c4109805604220c1c0a100e23552084c083010a352c6ab827523cd02a605483511abe04246a480731a8206c404080a11aaa4674079801f004a003c137869503060314a6f80eb01de33046a28d5902920efc9c98f9b06f235720c1c3511abe01cc6a081b1010202846aa8061233a0eec1ee83e30dbe355c6ae8753060a117c1a540a99a9a01cc6a081091a92060c1598d51015211720c1cd4d015204246a480a11aaa060c6a8840b2046460a205cd4d2a12102a0c1c0a92a1204246a480731a8202846aa818329521fca0c1c0a11aaa007c012800f07760efc0628d5901d2460a054d50906a2357c0848d4900e605e49e18d41036202846aa80f3005a003c061827b04ea35446a582b3058a02a4205818307960f1424c8d5d1aae0e442fb93e70a150d460848d49014235547d28351014235540848d490ac601cc6a082691a9652a48d64351814235540848d490ac601cc6a0800f06a2160e2b28571856615be1728d5086a301cc6a081091a920d44159845d1aa10d4605083511aa915960508d5500e63504079801f004a003c06394ff018a35641ea83d11aba1fc46ab41098212157e0158226821300ac7cb810888df1a8c9a341098aba35442b8857702110d461e68350881702846aa835180e6350404081b101e64674a548fbe821302846aa8d5f079a01cc6a081b1010201848ce80f3005a00ac007823f1a9a54241118e770dae1b7436f80c31a961bcc3c88753058a060c24c85bb0722355c18285a9235e0d442f28d5d08a642d2050c0731a8202840848d49056635441b08cc1001e102c172445d801e0b92205c26d216504262be810886f30acc82f8d50858f01cc6a0801f004a003c163410982125392163d07901de354480982b31a91042608480731a82007c01283e529fe0b1c6ae83611982459c1bc80a5035606dc0d88d451aa2350c8be8d4d06b2354c7fe86cb0ece102c1f78393234a376a205c6090c1a41a46af4379805a04241aa807306c233048b394ff08a6350407981310af21b24a8842c7a9fe01cc6a081b90782543c016810906aa114c0398d41233a03cc163813108161b62163c073058d04260398d41233a03cc1dd83df07b20f4c6ae8d571ab206e404294ff02121b64163c45d1a8104260398d4107be544c6ae40a180e635048ce80f301420eec1ef83d907a635746ab8d5903720214a7f95131f7d028603983790af21b241b08cc1014235240848d4d22ce5424a8841098056003c084826b058d02861b08cc106f215e436482310142353404f8108814301cc1ac916701410de60398d410abe354423780a5035604246a28d4d03e63304a3d827706f111be0398d4101e611ba2afc0731a8203cc0db846f825e117622e9167198111760f995051a8904260398d4100c24674079802d08de09ac13682691a9235446a581b70106042422e8fa689cb1bac8d0446f80e635048ce80f3003e009400780c529be031c0758cc11a8a05240d5812f1f36102e2bc800327f90de60398d41005606e40d581b11aba35146a190d50216160c11242c78fd6357c2c48224847f09ac2c341098dd21c2409a9057234102a637b871b047d01ce00c80a9016201cc6af826f1a9a09e46a482312a0e3302039c2c7015204146a180810212041c8ce83791a9a09ac205807308de15bc6aa446f9a92018c1e686d729fe45e46ac4073881602a41bc8d4d04d6352403181051a8609b46a882691a960b141638081233a3d2c36b846f1aaa158c8478d4f198203440398d4502c224c2237c0a906f235341358d4900c60b1c0828d43010246742058f4b0dae1176a7f94e4881704146a180a906f235341368d5104d2352c162826b1a9207dc16380c3233a03cc0168faf0de609140c1859f0b5212641c88d5686f30de46a4802b020e0424113857b28910de6118807119820d361b08d54858f02a406181051a86007c01281a9036635146a881f322fa09dc660947b1a9902a6012801f001e0d3406280c708de35442c38d4900c604146a18081233a02a46aa835906ba) (ReplayFast.packedGroup 6 0x1cc6aa83c1078635746af8589030501ce0c683bf079a0f2c6ac8d5f00e6357209ac1f9004e02c411291b90aee54046aa40098012009601380b108b900260058d41004e031c0c68cc100be35440db80251a9a03ac6a28149026a35241598008826b00946a68d51021306346608f871a8e00e4013800b1a8203ac6a2814901de35640db80c700be39dc6a594d90d8e233a012c18d19820094a3d4009845e351c004879f1f361b0c84c4009804e002c6a080c7031a330404180091a9604bc90b85791aa61b247fe400b804e0634660822301d6351400581551ab500ce28b84e28017088c0fa800b1a9248bc338823e8017009c11180eb1a8a07d40058d5508d635740d780ef1ab20f046ad851d031a330490f8109018e017c0198353158e214c10d879e8067009c11180eb1a8a03bc6ac81f5001635546ad846b1aba042422980c7031a330402f90c91aae0874054400b82121d24013822301d635140778d5903ea114c063818d1982002c1df918d049a0d3c6af8d570aba51946a5825d0daa06bc0198134847f04243a48027044607d422980b1245e15748d884671aaa44cc1a741099ab6009c0c68cc1044608fc6a486c302123e1c6a3423f8d86009c11180eb1a8a03bc6ac81f508a6031c0c68cc1045e351c6a78d5b02aa3ff46a992171a960d6412e8d55077e00cc36a4223831a33046a6947b1a9a009601380b1004907d6005800f027d02de05b8d4c80e312042438b56804f009c0388d49016f06348c14071831a330401381f504a609c46a582331a8e07e40388d59010602dc035800b1a9e08fc6aa8261048a15ec111423f8afa08fc0c18d5c84c30634038834906d501c60fa82791abe009c0c68cc10466351c6a7835d06c635546a986b500e109160c68cc1046648b46a34223853e3fc20fac027004b06340128cc0804f353401381f51a9215f491741f584d635646a6802700da003c18681f507860ef46af8d5704de023406241f59a9a07d48428d5e83eb353411182611a9609741358d5929fe0634660805f03ea020c7d3870923421b7c3c9830d004e01b4005800f048a355c04680c504da35441598d41027e114c2358d5b29ae3572122cd4d044609846a5825d04d63564a7f818d1982017c0fa80831f4e1c248d086dd0e361b7c3e081f7058e16a413685e5048a0b846a841f59a9e07d46a6430d84c2352c12e818d1982353c1358d5929fe3534013822300be030c1dd83df07b20f846ae8d571abe0b1c01981b91a810b1e2d480830dbe1f043a6426184c23532135d1791a99009e8bc93ab1aaa088c0c68cc1001e3564a7f83bf058e355c8058fa30ec6009c6a5808b20263524186860907de45bc90b822f1a8d009e1638d571aaa35649d5800f069a352413591a3004d0d36111818d198209743fe8d4f03eb41bc0fa430d801e47a480a42c7a756003c04690131a9206346608d4f045e0a9c6a3426184d20a1a111d0851abe088c6a485631aaa088c6a490851abe0994007806d06ba0d646ac8d53058e40541308d4b1aba020c11f4261801e01b480a8d4b031a330401d8d5929fe356c1118d490aba0f0c186808d28660314235826d22ce098403a430d9ab20f0ca7f818d1982003c6ab8ddb1f520c042d4850d0a3a0ddc6a2875903da1b1c0a08ffc858f0f7c1ec8d5d1aae021411fc3591aa6356c0c68cc11fbe419a111c55d001e09ac9d58026840301347ca41f384b63e9a0c6c34d031a353410083691ab253fc0f98d45044635046ad8203877e06ac0a5845904060034a5b42038296080a0c6c1f31a8a538c11f818d1abd08fe1b48d5903e635140078361058e35543018d56831b0d9c6a983691ab207cc6a283611aaa06343018d5d1fda355a111d195047e07cc6a2800b001e088c0d781a91aba350c2358d550c06477c6ab4223847e088c6a6836706a20c346ae846b1fd90d460f98d4529c2355a186c2231a9a07cc6a294e3001e0b1c6af8361044635341b38d5303e606346a242c787ba09bca6f423f8016003ca69813884470d3411183671aa5088e17f83bf040253fc6a780650016003c0b1813908a60d2c7d18fa70102536a101c1ab08b208820e5c3bf2099060e91783df1a9a060c1aa8203044d060ea7f802f05fa0c3418a8d531aae0ef411593891a96357c30694be826b430c6ae4109807213ec6a2823301d63532038d22d00e103ce29e855a814306b405040a9835e461a050c2f103bd02660778fca80e7330403980990c363532039c0a1001e01cc1379024814302346ab83c522a50266035947a80e733046a682310d5e3522012d231074d002e01680a11aaa02a46a1810b021a002c1dd83cd07960f141df8d5f1aba355c6ac84ad07220e2c2d986490d3e1004907400b8396357c1118d490016357400f802500e635140f993d3231d01ce09a81cb1abe060c0058d5d013204240398d41233a03cc0d583508397002c6ae8135013204240548d43014235540398d41233a03cc00c801f004a003c0e58d4d205e356411f8d450356001466094df01ce0f6c7ca8d570282021436c423f826a002c6ae801f0396353401293ab22ed072e0508d55044601c60388d48826b04241118d49014235540398d41233a04d411f8d5f0ac647146a8826d1f4904d60618109044635240058d5d014235540398d4101e6026ca7f95091ab23534163826f04d2)) (q (ReplayFast.packedGroup 6 0x251a7bed23f18d53dde3208476966f071c8654a6594ca2cda7b0c6410c8e4d5a7acc1071fe53d5e90890bf0a5d3166a2f94ed0b712ae632c86531571048e9688c58823b0474091803097d3172c5f4492781da249a7a8c4bd1ec1080e06c82029e97197495a437f86fe50f278bc65529913a2604194689caf070c84e4e3b898e437a677c3c519dd1ac61ca86b084d7103c13545a780ce169a71cc3bf20e5376e064909e9ba7056c7cf4d97828e504a6afc455282130de33a8c36893f1a2424f4d5d8b864d9a6adc6832535356632790ea8f53170c3d445558b9615526abc64b21c535560a3939c986f194c61b4d53897a3faa35cc6b9274135462898eca9a9f037c86c423f895a08fa6a6c0551eed06c60d894509a9709d42db82509a93100419c83b084ef09dc1144d4783ae076c4a24d45898a0c8c2439474859f1d44167473d83b61cf26a1c4f91c424a3c87e41f98a6a07e493883429a830b4c6444d2d8e460ada67cc4d5192933de3268cf5850a4b6a672cfbd287d334e33193ec99833d448f744fd89fa429a64ac1db119d0ede2e483b69927077424491d8992348d4142912b1005323e2e98eb324c532261498886990f5104836844a990b0cbc2244c6d898206043c04c29a2da19e25f4c4c92571259629a86d50c1d256e325924a92af1cfc9a743a9a26a0ea487e49378a6a4c8a493c3d7014d24362429354919f3d5c91a48758a620d940b748538302315a3fec7fd1902176464347fd8ba2174c63e47f3990a322c2e78c888fe3170c4f247eba17612d23c3c38328ee10bc0948057009e395a3adcbf3091625ca3acc5bf0b7209d4302475181063f0a3a6d3851d991c6623b80fd26b91be62e9924f283615a215dc21f025a0aea37bce411be2052468846dd830207541698f7d0df250fa357c63f22611a8692c87a08d2b04b464945ad86e21e1c2d64567830250fa21ac5350685107e34a841f08f6122421a8567225e166448045678b32285a28ccf6f056d10d624484c30a320b044788595120610d44794519a092171c23d848911f60b042ca8f2b14321b74510441f8d2a1a84304850d0b3216545038a090c9a171c20f8a111e56159c2e68f6705a21abc30a85190a3a0b044ec828903d20be464a90108d5f1f3c39f82c111f227640ee82f88acf14d42e386110f921ec499189aa883f14d42e3865b0ba63acc30892b524c61f2450084cf09a61ec43358a030ace10a420f46958d42143437b84870d5e531c4ec8653090e19e43ed87e71e121cfc34a89aa8d5f1bdc24389d90dee4cf433784870c961a844d586590cf21f8c3f3870f0d7a1cfc38c86110c2a1abc2e6851d09f20be416886ac8e3318242e485c725fa27b450385910a7a0ce4504855b041a3c02357ca030d0e143499686ae8def1bdc38ac68913a51c260ed901a8def283c28694c50986193c35087091376130c32786090b222924144821f0d5e1bdc2ac922d1d0e3a24155843d1b7d1c2652185c70d5d1bde30485c925c603cc19c89fc8d5f44b43de851d25b11a8628686a10d5e0a14a6246f58d120a4c3e946dd8ba61a0c261864f0db9148e2e6860d0a461ab221ac6630a6a171c327868905261f5c43a84350d6d1abe23d86af050a276a357c489225e1aba36ec7bd10ee1ffc36e46f389f21bb621491068dd71a0c7da46dd8a26498a36ac7c90d6b1ec499146af850a23d2350c6090d3751b44ec469585be526c91a461b83e6190ca1541f988f607e230cc2d90d35181e20c86571ad500161df80048c07108c1c19477089d063629e81f301e6395c0fd8051031915de2bb94248bf319b427a85f90d4917b600d802b0251179613b907a8b5702c485645a98d121ef22d3c0e51eb1162e1e5851508aa0d2ca4a84908b134144354409f8e961b141a5809f00e9161e23c836b0b070f441c5457d878e45822bdc0c1015e187420a4571838245540f5456f8ed218c42a74565a20a3df22afc0ff2705141606f84e5809e024a271c42f085a3c7a233c5e90cde1a9a22ed38114e511069688c6c849f00bc124824f04ea482a205c383210d0fbe1f7840b19f208bc71f440b846608b467b43ef9c7633d41188e38877700ac00c8214876f0fa430743a78bd21a9a1bcc2d303aa1aca1a8c679050a3f921a6c5ed20e10d0e1919200861b0d0c22742c78c623c5a14fc1d520b509c60ea912884df0aa488a426b83c614ba130ca5314720fa44fe4245a40a0914245848d17d1095e2689196848b48141228c28849710041dc4245a40a12245f84223844626144b2847b12e108fe0e49320844b34b41128d9702a63392112c14d028e334a111c223266e256a111c48712ad08768e394ca84371084a3841f988320c8c264844083eb073c28441f3870616fa0c6c0910162038c7a9824a8307132c2638c02826b0ec47c283b682131a1c3279360816f0f040dd879e814f09ec8bd407381fe3e02013c0d703e50096486893705be0b84493400f81b2428a005c5fd0c0a0f742df40098012002c6a4825704ca35346af86190511002e00480a7004a354412c81091a99002605b800900e635540058d41004e02cc058818d1982003c07780eb0fd635646a28d5f07820ef40c181491aba355c6a4831520be354415985750c320d542828d5b02de426c28e8918816f002409a80b71a9104d6013818d198204d46a394f10307) (ReplayFast.packedGroup 6 0x20940e881eb1042209e46980bb015a01b40358069051a087c6f78e8b08b23a3a412c8231076007c05d80ad00da01ac0348067051a087c71f8def1d16343c0ed81d902de05041558e8f1cd211648b2907c904723a4142883a857b207441d82bd11d20a1441d881d10660af447488e7017602b4146859111c2171c41187370f8e0bcc30882d105be173498b88ec9047132c03580671b4e222464d822f1919208641d806d00d211cc27884cf119e23b240fc2c111cd207640e859310a12076419881b1076198c86a883690370af442c4817855205ba409d30524a51afe2e58d4485f311f435f84cb22650af6160801e843b019c034812502dd007e433806d00ce087400f82f9105a207432582bd102e207c32b881308a20dac84c9135080220ac410881b0cf2172434384bf1fad204e433821d05f220b400f881d102e207c32b831f06760cdc411881b2522209440991531ad2209a409c21d05f2219c416801f103a205c40f882f1d6a204a40bd07721524734a56881b063e4fbc41242bd843a007c17c881d1076212440b8cc5057a20bc2678c951025205e433821d05f220b4424881f0902195c41d81db1bbd0be617c90eb024a21a4431881690d343ac092801f107621ac8f6887905a6223240bc01f10ce232c09290ea803f219c00f88588f3314d443442f983de459a00fc21d10760be443d801f102e204a00fc849017201ac033801f1122207c23e91ef0f321f743f3876d0e7e132c0c282f3295e063c67882311c45224615e84f1099e47ac417487b85f2212421990eb0222218c23e91ef0fba21c63b6887a90c7019c0348175107601b487c886308e622449fb48639076218c438889185a62242431c4cf05a2074484d84e71142233c43150f983a220ec441c2f50e721f7c33c8fdb0d66440c9fb84f111051e6623e90f885f3121c286916d05f21e648818ddea2df0b4c17a4ddf907601ac03381ef1c8233ec1188fee8f33121c261806d00d211cc87584cf02221e6217cd16d090e143441d821d017202b4035806900ce07b44098ddf1c8233ec33d82b30fce1cfc11882f8a2db076c41d516780d2019c0ba514981a2034c7f74eb5907602ec05c82df05da21e210ec141017202b40f2806900ce0872705c2b324a5369622c8e9c90f301a443c8e0108b23b3243dc4cb295d21e6036806b00d2382a433cf2b0176166c056828d0b2a20ec05c806b00d20bb443d8da5107616542cd80bb01720bb443d80bd0c0a02b4146914910f2174c4338eb4a29320ec2ca859b017602e4176887b015a0a3416f916090f701ac43d88eb11c60b7c8a44da591060a146d25161850a3ab2705d2f31c154566206861e8c1f0f942e085cf0c1d455626085a8a2a701b403585430be649ba8a8d18b0c86441a899c47d23ad44c6116912f8466346a895cef31c1d44460929122a20b108c19b844ea207195c32c8870a1fb131c87050eb80ce01a40b950e38b7216fc13a919a9ec309cc7b050df89960454a5750d585a64fb488192aca1a74cf450a847d1409358e1cb87d88f773da43dd926c9167358c4594d6f811249326b1cd6f032e063c6b14221a96e003411050c9835606dc72f50c381fe477a85dc4a907b64e6a054c51701513f4e0c08fd2a16b0f341a74fdd8e6615aa77ac28514a530f6326864f18152ae632b8ab896ef0ef41cb83ed1fba023a122cc3d050a2dda111c24504453bce77a845f08ae3bca77acef508b23bea859c43d0b152d6620e8b589c07115470150b18c9242b6217842d0061429e5718ba505a62d0a097c1ab029604ba851c6a70a15427e1e1860d07e53fae7f58474a13b14c40e185289e73111c79c4dad897e14e42e78daca133445c2069358924f1aa429589270a5130ee060838a9803078c0784b478d061a245a3425d980231ac61d847b183507de0fb825d048136a66d48d2a97a313342638bd0a12b0f749f9508f885e043a693c08b1a4d3ffe0408ffea117115c0d840a9877a03640549008a0f34b2c62f507189964a7a833c38720cd41b68369071124611f448a507188fe122c55b506d92262a642428aa6a0cf13a425a506588d60daa7a1cf4303611ff604182551f4d1fce3fe87f2a02f33bc80b824ca0bf115422b8e0aa0b70ed490383b0a0af290c2e589fca0a34ce452145ad883a06042d64d8b8b96362a827c5c90fad4136a388643222140c632d84d31ed5146628c82f4a05f0da41dc46fd83ae1bf2812c1810e511bf624486fca04706047cf502185a64254a2b42bf9f3e0afca2b41ff8c9a07fa3e1c72b0f060b2c31c87c2913f07240c44109883606043448109113e14542b2472985a61ca47cf501994f2172c537461587d2185280ac4871125404e2948531099e404a1cdc66f09e21aa49eb839a91b3075417a48a19142220c46688d905a63f7a809c1d1119d402e16986b29ffb33540a68d989ff3364c0a88cc78296331a7edc2f51fb63f527f6c4c115dd3fae2958161037e3f0a7efc4cb0302106c252c4a5287d3f2e8a890529f8751540f2852a9f7f07449e04fb5898e4a727d4c4c716593e960ed8e1e9f3f0b4ca1f4f9b8996528a7cbc4cf02563d726b6c4e721e913e621484f91ada19bc818426384c626342e1899a9f0f1aa40e385889a8f373472981431c01098e2e385c11315097e131825f1d092e266a38b8903aa26027c2c98303b6))) (q (q (ReplayFast.packedGroup 6 0x339667588b519c913b6298852b09da22d26f6c4c11fa5377e9a3826a9b7317240104d878d062152598c6851661361673b948686e3076c1b84d83a4e645c49a74d6f81fe04a23e1c2e1279a134c0c087c30ffd35ae8018fbf1e21353694b87d49a4f0e242dc4887825a0a4c1708d27110d346e1708f091f7a346c3e24d45825a4fea693c7211eba1cac68dc4cf287e05e49094d19830213043eb8fbd0fa9342e7078d3702923982681c4d11eb533d6281858899d713dca5843718902224212bc37104ad20861d388210d491eb6a2c86a68b5f1e843d685ae99cb501c0624cd183aa33d2662c8a70895237e46f86a4998306047894c9b81623ca264ad1570d5532360df813c991302cc06081e4924f249c6448397072a360a644ced3073a3612493cd871dba0e6476a48ed85a607748de8c8891d7030430048e981c2025200bc0172375239e00b8d2691c7005c6b748e1802e42c246fc017124d237600b8d4c823b005c08e44e3802e138a1a6c0170699235600b8ff091a7005c7b24099802e0262053c017014d150600b85408be3005c2f848cd802e4e7a465c0172715232600b8e2e918f005c8bb48c5802e457a460c01722f922ee00b90da9173005c79d48b7802e3c7a062c017018922d600b8f0e8063005c01848a7802e3c1a450c1db1c652276142889b83aa0bea448c4d11981102e275942926d212d2104c5e90706102c8c582090c7a209613983a68ed71dac14986b68f2f17a481b86a50c7e18f4259828f280116ce2f484eb104a16cc81b863f28020a3ca1446359f3e0b4c0c982f48a3f132419185c70c6a1e5c3e3851f26320eda446cbe9248922260c082be910707eca00487b8c82191414c83a71eaa500243cd05b0e1a0242435c40721ea14c41bd80df207a416c386c01d0e1921a62a193ca90cf06047a8910b287d218e1698fb490b30b4c9ee485183023392426c053207920ee32c88a49043208413982091076512a410d087104250023ddc3710f75212631e83a6908300ac952483b8c7e4e6c85d9092906f17dc12448339f7a413a417c0971bee0144079482d802e42b4a0c80308b6713ac321863d096216cc412482b802e410a413c01709d62254493882589d61a92410c54726c5207e2f98fd8903b13ac295478189821e0240dc1bd03c90cce1998448827303f409c4817a71e04e2404c2ff065107b631486331ad502ee76c8e9d0ac63b9a05cc5cb004102b63238f7680d713446364069843e4822033cdbf19a208bc6dc401f9a1639bc74682331a31005e4048017003e02e4056806900ce02ec03582ab03ca336a036d32f1b9501ae05d80170172019c0358d0d00da07b4694406b80d6005c05c8231102e07b685781ec80d702ec4048017017201ac8e78e71215e01b474740bb802e02e405681e51012007c034806710360aac7fc80ba903707b4404806b00d2019c406c3ef28a605540a58ded045a33820f6c1ed222e47a20f6c809002e20ec05c80ad00d6019c42481ed03ba206c05d880d23c20fba40dc83b101221240ee80b9002e02b40f6806900ce340c66d91cf101a08bc71e4817901201ac40b814d1cf208bc747481780d601a46f4880f845e37ba406c2ab003d202600b880e893b0efc1a542bd89320e2a10ec647089d02f60968de4817701a40338d9319ba051c6654015893a0052036c06b00ce44c2010c68727c5005e00f806d0042005c15591191081005e00b802080bb3bcc708402389023302010c05d01762074056828d004600840368833003e20ec0358591043a232445a880923960a1426685c90cb2326c452405d81762074056828d00460084036883b017a01ac19c859101e6180410e88c92396231446382851d21008e010881d00da20cc00f883b017602b4035806700ba008c1c9828d057a203446488c110120a142e383ef2772196461481db03b21f9c8b583c30e7e0fb4179876705b6516a15ec021043907be18f913480472074010806d1066206c32586750cb219e43ee821d119222d441294a7099a256c463859d22a62332010c81d1066007c41d80bd017602e40568023004207440b381eb102e448c89c844b223211441c584170c8607bc2ca83630a52092426785bf13f2226c15e88d511c222743268c6c83df007c0b388171066207489c911908a20c7c0f7864b104107be00f881f003e059c40b8833103a44540f748258b8e172445b41ef803e0b040f788269043196433c87dd0fbe1e8c410882511764a4446f4825a5062132410c8e3117223742e484cd0add205e40e806d106620ec464801f03a20a1417d87390fbe4ee4404c2c111950af635982d3106d07be00f883b05820a14474406d90660af4036883b0cb207bc17d92330e7107be00f806900ce074440b406d857a2074419883b00d2019c26581ef109220840e882f102de0444036847d101252ba036c825114e01b40348d9d08e5208641982bd107620740f78849104211f4441883b05be209641d806d00d20a1445388eb09e211ca410c83b003e19640a0806d00d601a4033925305ba20840b388251b8a3a9c68d8df5022e044c8a480750d861b948fc81311d560be429393e4904b01a403382b3046233aa410c06b00d2391c1598de483df20ec03580690a1a121c0ed81ef1c8e382c6f242bd903a20cc00f82bd05822082411c09b00e9208605c80ad1046) (ReplayFast.packedGroup 6 0x151632c86850b8615147cd88a48a8b1c3432c86770fc61ecc34285c30fba31fc99287a31ed20c7c2e187b90d0a192c3de8b4d16f21364211837f223e2ca4705947706da45dc2a289e298ff31fc5c5506f91e6515c2c789028e1b165c3864335866a232a15dc29305751c3638689e112020de44e548978c7e1aa2386c6590d0a170c8ef867b258e225c3ee87e7063e1ee439f883b23da47bc8fb91bb080e51841b6926d0b9a187c13e8f8f01c241bc59590af01221c3435551f79b4e49944f651efa3d252928f6c659258e0c7c8f690a908a2445c2249099191210942c98354a3db1a142e191df0cb2225c41d867b0fba1ee4963831f23d22c7c8f3911f1d1a049c1b6926d0b9a100c1dc94d101c2187a8f4c67b0fce1cfc3ed871f0cb20b4c9f4822d05e5479e26689c0a3bf170c32c86850cee1f748ef91e19b4e2762386d3d10e19477e32c86770fba1e8c7b4831f0d0a170c63f89df0f72192c9bd94a70982277488f8e8d024e0db493685cd13ae46ec20392d30c3d472e8e58f9e98ff131c9bd4a7d94fa2a0a4c9c993235a31fa8d7c115099607b46d34af795ee22925f2c953235e2f928edc5c113cd47662e08768847b17144eb40fb8fe2369a00ac67b0fb61c7c3ee872b0cb2192c1498f9f1b4208f437a941d01f6005287ed0fd127d475e2e289a88563196429c85cf23b60ac42b451cfa26a245a8e6c40108920ec418d8528a397063c93f51c7a50e490c5c2430d8c8e0c32717c66f1c5d427e06d909ea1ab195486a4c8f8cb6323a163c629058d00ce1e0803292570364495400581a200127bbc6411eed47160e38188a37b171c8ee51bb880e0ee279cc4f329650c461888f389caf03b472b4c3d8c9630f28dcc425267d05ee040817a8adf19342b745658d1215928d8c3bd297d41d603093a2858f1a2c1634b0581ae5372007c1af001d00ce0d7803292570efc83a47a989921ea22aac4c90aa924a6494847d091624aa494c929090a2c128d7ca91235b075470f51a3899a254a8d0c14500493a9e746838d0182443c7534f778c8e3ddca14519d8626015c1a34bb3976635c28cdc33d0891465e2668a9696570bec59582f2a32b13345aa5133881a445c8998529191240ea595c1d500491ade2638b2a886f192c29b8d69086e1ada8c7d35b114946364a3942116c52c962608b2491fb130447e51898982229254dc4cb09822a6a7c3c42309d63e1ca14518789822dea8c1c4c1138d460641d8ac4a2fb131c4d84b2985320c34705844f063e2ca2186c2991c160c34465517b8a62088a5abcda716ad45de93685d113d52ece7ec8bb316924d9483551719b4e26aa5accb5916ad45b627593d527a1459e2658a06998b4dec45286570cb24bb42468914867b0cf41978e0b1989457e45286570cb226b28abc64b0ed222943d2862b0cae19642a78aae96633e7c0c9927e965319f43ee87a3166241e45e58b4d1ed2131c4c0837916512cc633e87dd0f461f7c325937b0ade2cc28a4c449229211428a9c3530ce2108438c911aa2931094705490da27a2432855c4c712f92f6e2668bda9323262c4a0931113212efe265895c898b309c2628bbe9d57251c4868b72957f3aac855452d89822afa1d4c4e7218a0ea4296838ca27b04eca138427089544ce89a913708464a64a3c832f071931b620e84d718d944c6016838ca1f32a942458920978713345e14af58cda209a54ed0f9090e12344894a9995322bd454e4a99890e120454c4bab899613342608baa9d570ff475590469767132c2668bb29ae3132c6b8510b899a2a32876caaf090a246a55acab5090a2482823d09b21da3fea755c40f06a6426c2788ffb208e11ca617cc0908fa30ba70cc6570cb22ad2595cac9171618d45954d759322246c16f89409ae313345da4c85866e0ee208ec44b190a0472610cc211d552bd623e8aac94cf299c57a4d659aea35946b88e188ee71dcc8704eb589963ad2881cab121c11dce31686590caa4bec3b98a8e97fb4aa45fe47738ee62b3a558c655156143e648c848b153943ae56384871541330620d8cc0a1b710a489e84b109564a3c23950b1867a0cbc46550ad8ce20d4c21087192229424e5aa82d3160541e626384cd151541ae26584cd17712d262658b48a087132c489503d8996131c54e4ff99366170c4db47f18fe249f45c94ff180aa00c278acf15140d3f6626584cd15092ac632b86591561310e25f84c518853f5e21388b69fa71f5c784923505be14548014f7789d63dda429c85316893dde59b86a8951313342608a88978713045e1451b85be44ea287c50f0a36233a7b2c0fd28153d763448685139d3d6ea7690a50d493d467aa8f3ba80641ac794c5f507153c7e9b8812895ef1a243428af69e2717244fb428b817e02bc1454f078162030c20a452d991214b25b5c48708fa2eea5adcf0713c52c265828481161101c60388b6b08fa2d6a787d2ff090e4c0a783c1d503b625fa779c4d118c93b7605980c103d53b6620c87729dab00bc00e82149d6b13345d74b318d122cc2755d07918813a9e90983db1d193a468cd838b0b793a3621194769d1702bc98d4447888e1922737c4230c9139a6705844e87ff0ffc20880c497fb4d045fe442d885a10bc1c690bf0969382e0938e0a9c7f435c17a475b8eb611f424289669c7b03fc0c54e2f89e2237a705c11f0061)) (q (ReplayFast.packedGroup 6 0x50ca00ac01502fa008448f848509162acc5519077215242b454894ad063e2b649488ad0804305f400a8659034a251433c87db0fce3c2439f826300422584243898109960dcc4cf8e1f24e648d49a7895b03a2133c30582b086e720a471742b18a5e10344cd402184c605f40d286590cf21f743d187df0c9641dc01094ad1315098e32c817d034a19e43ee87a30fbe0054325896d17da12044c0843712a600844c5833b226a25dc6dc8597133500864a985cb12a6468c010856f03de25da0d2c17d002a122c24681a504c62d845ff81d50d660b4416f909b1831098e0d28015091a05f413182b121520c7c3db86590cf21f9c39f9077215a52b45f28993252246b463b42b18cb219e43f3873f1712387c83b8c69179e350c2668c4525fe20ea131c17d20ee42b48548b51173652b418f92911725069600a848502fa2dc40cd8b1882fb005433a826302fa06948368a9d06e6246c82183a90b820ac21d4c81512b638bc492437382fa098c00a81a512262a7433a906d102a38bc6ae8924834b098c0be8685034a0dcc10d89110b8a13344528655123a0cec8a94373834a098c0be8685002a245432b833b226a245c2cb8ab50b8246220d2c26302fa246c1b981a50caa194c48e89250f6e24642639153063e07fa1b9c26302fa246c48a8657034b170c3428d69114a0c7c26091ce82fb098c00a8675091605f48368a71153a07540d285c30b822a7c158c59721f106964368685034a2a6c71784e708522aa4958849b15410696325895b20064d34554417d802a1214131817d034a52b4242864b03aa446419d8111226a2aac2608597156a17042b28a5e834b52b4539417d802a12342428263075205f415890a9063e1edc3259077215a4be433c8d690fba529c546417d891a121455681d502fa13342608a87226e2aaa0bed0ed0b8621bc43986850c96455c45287bd0fde400c18f862d0ca22ae439b86ff0f1244d422888df05f62aac08884cf04b21e042518373034a05f486843a994e629dc53c90a90f6e41dc856831f065e29bc53e83a90f7629d224dcfd50fb63c243ee87b90bb24a9c95d82e906da126c8628bfa85632b1455685c3215a42a48158ac684c7098c15886b70e1a196433c87db0e3e1f7434288f91b4e170483789068e1b196433c87dd0d0a240447c85c31b4d1ade15888f48a8b196434288a48563005413182b10a8a4d7c24586590cf21f9c39f839b235a28422a2c19b12510ac600a848b13b2098e00a8263056252b419d86590cf21f7432588fb294e120447b91cd11fd0ac613182b0886f0cdc8e642b18cb219e43ee86850c962404a5385c311ee20ec89b88fc84c7098ca568015090a098c32c86790fbe192c19d91350b2e1a145098a1d09824762131c6590d0a192c33c87dd0f460ac413190a9063e3da48549077065e4a8c1d48bc30f79098e00a8263033612144e242b1802a12342428a150d0a41dc95182b117964602158c6591c3635a2131c015090a196433c87dd0f46276c854831f1ed227820cdc6590cf21f6c38f829305a60ae40a586b2802b00544db8015120a00540cd827105a6273a0cdc01513c9066699382f2802b00544788015033219f43f3873f033622744dc419b802a06642cb8ff90d0a4dec33e87dd0f46192c8be89b322e209c4a5384c11ed226a44d7831f2376108c88f94cd1f16443ca144199934e005634286750586192c32c86770fce1f7c39f870d002a0a2447a89070b821da414282fb0326066c0cc8e271afa371c7c5910e802b1c3433a82c304c6005414482851d61005613185c1002a196433b87e30f661f7415893250b2246bc5af42b18cea0b0c32c86770fc61ecc19d94ad227a112448685911c0a105c1588b6e86f3075c4ef426384c61c341bc89d084c71c3400a86590d0a476c8c68675058652b489e8eaa808b25fc1f48950802b1c3432c86770fbe1a143258015008a10dc1318bbf0ed110de32c86770fce1cfc21b86590d0a2d745ca84cb0b822292022c0150e1a196433b87e70e7e1f6c78487e30d7a1ecc022854504c626344c88285264a0bcc308898905a2173498b4545808a196433b87e70e7e10de44e83791665011632c86770fc61ecc35b8b95264a2e4200ac6590cee1f7434285c3008a00546d388f8802b011432c86770b86151438687e70e7e10dc00a949d050a48a459582fb05e60f940e882d327a2528200ac5c30d0a20ec00a829313a110de0228659086e52742d8c4cb13b110de02286590cee1f742e185450e1a1db43428b63115e437c2658b73157e463a022c6590cee170c38687e70e7e1f8c35e87b30d0a011447a8437050a4c943088b2b05e6173416882d30d4e19b449844378cb219dc3f3873f0fba1cac49986351075011632c86770fce1cfc022889d0cb219dc3ee87a31ed20c7c29b864b137e1bd420b84488607529c57440458cb219dc3ee85c30e1a1cac34289e710762cc44e840158cb219dc3ee87a31ed2192c34285370fa60c0c8f180450f7216c43ed871f086e2c3c6a080148d6f250433a82c3215a24345b645458e1a196433b87dd0f461f7c342864b0a8a098c35b892f23c642ac3b4492f907647a4263892e8d6f1a1487e45458cea0b0c38681e90a8a2ca432c86770b861f9c39f8685113a196433b87e70e7e1f7439586b71075151633a82c303d21514594d1c71cb1) (q (ReplayFast.packedGroup 6 0x3ed489682d10a4506662e185c51519008600a80210872098c0d28021002a08f40cc848b107e196433c87e70e7e1f743b6872b14160c0c4e782d31f3e0bd40bc8181031e4b94a5793bd1435066611e82630042122c32c89f90c9619e43ef876912b619e43f3873f149a4ca452884eb03320a141688d771851122e2cb81a48607192c2d489ce84c70084131823d804227920d2c0210606069400a848b087208f2245c6590cf21f9c39f87db1e121f7439592a3147e273c20382d31f3e360c17a818114a207449e88a288873132c2608a0b222228a2181c1a50042098e51a89cf03b6402a11ec6591eba22920d2c02117261fc40d28659002a18d45b084cb15ed086e31a8014834b00845a88659034a2d8426483230cf21f743ef87a30add06960108b510cb200548888b7d099a229207dc33b23e50086010823d034a098c07d821b060610e432c86790fb63c243ee86851b4e1cbc71792e724e616447d544398cb219e43ed8f09141a4c442458a108607008407d82630436069432c823d0cf21f9c39f87dd0d0a151418185c11b4d0c0e4e8851b146d098e0d286590cf21f743428a3f1b4e0c0c0108015047a069470b848b04c50c0e00a8021047a069470b8a3f0cb219e43ee86851b4e10e4181448b908a38ba131c6590cf21f9c39f87db1e121f74395826306071a1491e883a84c716947cf81930935069632c823d0cf21f9c39f87db1e121f7439580fb00421a1400a848b043606942a28303134a1acc0ed8a3b1392098c6d343038cb219e43ed871f0cde163c18189c928ae28ca181c6590cf21f943ce83028a8b28144e1851b83b645ba24dc2f51c3e2d9a245c23d01f600843428659002a069470b8439114a170c78a8d670c1510e632c86790fba1caca5282d31f3e064c359426384c63c12181c48703b6204c29042638b4649ca11ec021002a385c13191db0479098e2cb80150042385c3f8823d8d0a19642d888a4834b44342038d6d21ea078c43c837a81f7008407d81a504c620520d2c0fb0042005470b86590c9608f418181a50cf21f7424584390cb219e43ed8f090fba1a14325883b0f02171497489f124e6106c2ec85a10dea163c4e6448b8cb219e43ee86850c964a8c41d843989961eea0d2c0150042385c5a481a48607139c86d4263802a385c1cd8bb2847b13c411e840d296508f633784f10b1103ee0108685002a03ec70b8828834b08f42a240fb80421a1432c801501f619ec3f287e70f3a1cfc70b8bad21c24bfc0ed85211c3e44a426792e905a2467a07dc6850cb208f45a690e08043005424d848b0d6e123424d8659004211f450b86850b8635a421c88a4804303ec24d801509161adc0d286590cf21f9c39f87db1e121a1478a88a500420c0c20084c104c614a2010c0fb0cb21a1424d801509161adc0d28f15114a21bc00a865901f619e424d848b0d6e06946b4831f00421f6c7848a110a362832437c4011af214a40e884eb0d660b4ca50486d942211f451043038cb2303418182df227630ba0d2c6b70d0a1964092912308a20c7c6b481a5107621ac51f483f824a444a35bd0d30c6b049489c448b8936005431a8f9309161714981847d13dd122e00a86b70c6a3e4c2cb848a8d6f126c34286b710533c3c5d6883a8d6f05f431ac6590cf21f7400a864b254618d435b87bba94e27b235bc6851b4d18d6342812525921ada2d2cb0f26222c4a24dc5a50c6a12343dd88290d1e169424d848a9053126c32c80fb0cf21f743b6872b0f7615142e092fd143a52bc8e589d0902b196434289f911491eee2cb86348f034c0c45246358f0228fc2a284cb01f6126c3c08a3f0a8a196433c87e70e7e1f74395863513851e062d2849b0cb21e043dd9167258e0c7c01047bb89361e0434786590cf21f7434291f68f03126c32c80fb0cf21f743b6872b0d0a20ec2e18f15142e272c8e594ae8b4b126c32c80fb0cf21f7439587bb0f02196433c87dd0d0a2294a4e88150b4a076c93f859713a1169650a89c90832169240ac9c3250228123ddc6590cf21f7439586850c16170c41d8781966252922d2c6590c9636842d286f48e1b0a3c355449b81f61a1432c8015024a126c8888451063e35a4386834110d628fc0d2915e8e1b049422891110f021c342e289c08e1b196433c87dd0d0a1c3445247818cb219e43ed871f05260b4c93f82b903a204ac43a470d8c96529c37fc4c115f91ade8888bc325462292316c3410c1f08441098016893700547c98015024a03ec24d860b94624a044e5449b8cb219e43ee86850c96170c29b92c7093620ea2f8c4c11881126e18f911f089e2c7c20b86f48917196433c87e30d7a1a1441d8d711756122c5d9448d8b220ce46a48401049650cc7e4836a891713ac57a85290c1e2ec21d4c3630a510c0e20088c3222e360c84e81d103c630342f8927484c713ac5fb41a5a246130451240fb8cb203ec0d282630d0a19e43ee91db23c1098e00a9111024a098c22883410c9619e43ee830322aa529c5a541a58b2e03ee1d48b6d034a2d7432c847d0cee1f7434280fa8753170c0d286850cb219e46b487dd13b22d5c438843f11490086a30840d04963f240104373a8660daa158cb6916b1069600a812508a2444432c831f0d0a35a48c381a484c708f441f8341209a46e47eb844e834b1fc4452417d9f260052010c36b0b26) (ReplayFast.packedGroup 6 0x3c1256cd4a51f362cc481e4ad78d1232d4568cb0908fa121c58a4ac78caa1964875488d8cea088c4464abf85a62b12290cb270a422bca55dc6870d12271a55ac6890ee52ace3b985cb138120862f48820911b2eb441887730d12272c3148689138222344e14aab8b8e2a744e8927f13712a8e32a8659159e18a432a865924f22b6a54ec1db14410d161a2890694c7279c2e389e094bb2cd458085cb14b9221e4438a1e91b31cfc46c419b8d1e066c54e49e5a032519c57985cb15d125d64f28a6315e1245e4e9890911da287a30dc98f15aa2cd44768c308a2308ec0bc861a8337172c54c88f71382066c4d4423d85ce245c97c87c3114a2d34962823d20f21444260819b12e92a7687085cb153209c447b4a4d987a0054828930b18ea2f646058c7115aa31ec52685d90992198c42a4a9ba99e172c54c934f13512a662e589d6952324a44a44a8b88063212543cc21206a27ce2e589f294fb295c53e864d14852a1616c82df14d129f65d48a29168e29243de87ff249e294a222c4cf0b9a45421a1c323088a0d0a539c8a50b8e29524bbd07112ed29c653881550296339a538ccfd029a378252ec93515f60a7c5804a5b9d6e10f46e44a5197520094242845c85f3264422e82f9175129365cb8ad505be31ea2c0c5431cee16042dd4a3f898228fc5c18b2505a62b0a51fca3f05be0b847f64a3f9fee29d251ac98f1816313459a93e1172d28a652985c71485267e0a78dd691ab235415747998fa21e644cf4a218b8e28da50dc1bf190d284e207853094170d8c298490da13a079429848b3824e2432457c8b3115d27ee9339260868b171c4804335868a0cd24fccd1b15d127c64f882e105be2ba24f8ca5b05b229ba0fcc91512262474488891b03f224624cfc1ff18f90e0648f899f18f1093e2a3824f070127965978b8f05a62b324e7c0b1016618124e6c54711f9117622e8b1c8d33197c34c8d2d1001117622e82e127022bb24e2ca070b9627b24dbcc0318360fa45db49a59836174460f499f8b8e172c5f3499b899626424c9c4cb09822fe24c8cb6713174de416c82df14b9260631e88fc92ef305c5f18ed9187125b634189618d1227523e1d4cf0b9627044d489f30f8627c213ac5bf04ea16e24acc83b1531254e7408d8f1dda0e942a689f492a303cc46690e2928b048c2808e371bb206546c84931995e4382497c64d0c9e2572494c1d703aa2e32375c5c70dd5247e2e485c717b1245e0f4868328623262486c8a7233524164c281db12911546326855091fb4e342dc48fb8bea1aaa46fc3891d19148e2918c0a91871a1c3448b229167171c48089cb140e289437e8a30915f241c4e88a0d113b28dc37e8a2a90f31a1c3448b2090e73f9c627400b8492002a438c389096d21be265895887030e042df486987d244b2418c8310b92171c4fa48319482172c4fd4441906231ea091d2d10882048c2688c3e908b36a47004831989a2cd468c8ad490532f44870481591ce4422409c72f19851fc68d987588f7733341168cce8f03179c434472f916608bc6b246ffa42a38722bbce770aee500a36acc4d09ae30c235bcfcd14ad19f674e814d1be119ee90a860a8017002c2dd427584ea0922305c5bb0b7a023441545c5843e35922d8c5b123aa34341188e788b633a3c8978e708b4b015c78f406d8b4608c403645a39b8a05146fa40cb81963e422d0c02d003a04a22b7c0d103bd15161ea852a8a4b508ca1d86a88a472cd456a8fdf1899146e0618fba85df073c0fa80c305dd0ede36a83b68937103488b909d215d122e6218bc509762f3221cc4cd13d905f6886840702fa42747b9437b88a2112420690f321324274786426b977a11f45d74263899a13044f8423d899a1bfa0d2c4cd09822d2a0ccc4cd15fd05f6203837b21e900860c08b7a802b005401089b6802b08f421c81a50042066400a826302fa0ce4200824b1e722a6c27393bd04d6024400c818488730694010817d1fb106960cc8263073608f401084390d0a164497c81a484c708f40cc817d0042098c2468fd884c71a14010843925be098a21cc597047905f60be823d802a00840cc823d0872122c1cd851b0d1e1a1424d8fd48a37132c554448b802a00840cc823d08721a3c342848b157219e424dd1710fb9122e54d8fd909d6496a21cd111024a44e454444099ef60244204853086071334537423d8332008411e839b06062b5c7fc895a860706641cd80210b86256c4de423d847a1a140108303155e2a7c7fc8d5886071a1401085c304c7229432b89ac847b00540928451063e385c34280211ff2455a10dc4c11575066610d8021002a066431a903c843706640108015043620fc1318021002a066410d883f07261a1433e937b0fca1f9c2e0879d0e7e26ac4d38831106a26c40ed85210a4a0bec17a83c10376036c13f900684370084342821b1ff2098c9bd421b843606620d2d2df11490666010907903321a1401081a5060608f42e28021114a19542c890ea8607008434291d726f506960cc80210d0a005409291d7114a069488e92ee834b44744528ab90b2e06920ccc02120f2066211eca85090e2a2a10ec21d055d066601081990d0a4dec11e8263973226c211ec0210d0a066445280151c2e195c01089ac834b192c3b487df0cf2195c32887d10d7a1fbc3ce92ed1c322a1c1f483b703b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1641dcc015122d08963f78dce80b317a41fd83bb1daa0894201861f1f6245d41dc80590c150fee2f482110a7a500c1fd83851301095e11182c304ae0054971856484af08342a8844f04ad15465fa8223115e15443b5444f849e0a24111922d0586084478e887927320bae825902e84af088c0f492ab05d6223478e8051005a062c44740519e764d8c78c91e50d5500a6161802900a2113c31583bb031618b481982570bde0e42316c1e9255623ba315c21104260cec00b444f805217a411282579516100c7d8861e844b208446f863d1105014601481e90586089402880150d0a095c9718971259e075464b8876805300a476a42258c5a1672028c59d0422084c78e8f3b002e3c6447d401d85860abc0288ed5005200742cb844e803b014416182af1daa00a4016813b0a7e0074017824f070a18ac78e91b32866165c175822506d22672112c65105860894437892d11ee22921c0c2851fdd01460288381002a2ca4484444f802a283c971864f0ee10e06028801505860abc1c09119077604ec88b890920aa08921c0c0152232085621b838080a30b0c157844f0a7a152410a805900a216748dd88de889f113c16182af104a235410a83bb00b20144218864904962bfa46ac2c3055e209446a43fb91be0feca0093bf1e99235678e943310f223544cec36b1293503448648d58802160a43cc3391ea223ea412c1fb042250042ce444f85860abc41286430c7a14f42a4844f07762352412c2c3055e209488c821500b21142412c2c3055e006c01581fb081228d23f8d09b277a071c7e547ef90f21fc23b8c9930d0a1fbc3b888250d0a264c43b42eba52a0baa12bc25712910e063428909070227a458c864d04c621da4cbcabf164d24b634386891259263e214928892f348ec2e1924692ef308c09689788213230c0c187690d2204243f74523989a30c429184d118b91e26574855a8edf30f451487690ede283c51c9145143d04263b787890e6225dc4c78109161e265a084c98f132e04240c08f9f1595265e6119145188d263e5f88bf927e2300a4bbcb111636451459649239686429c571856718a9148e5cb8b510a4520964a487f1132d102689c83370812092a2b2ccb30ac91a9e3538825074d15960c189a115f62a445c087f10ac921e61118923133a07546da476b945230f44618993131e21dc4a48a81173e2bec5b28b690fe2265c33185350ed5219e41384eb103a18fc7e181bd09651fc64a4811516c90bae4dd89d3141e27a44848a2d05a6219a13dc27b05d513b6a4584ec8f3319343cc400b8016030c3f846a58c6221e22aac68512ee27f42aa8a0e874f17a435283a696b32bcc0ed8b2696af2cec628902315b921464618bd9172e2cd463c8ad5189a2d44428904e96a32cd41698ad4930b3b744c24aef8d0e1a245774b4b8e2a0982599c5bf0b7217dc7a64b319d4e46a47464917922e27a2583c1110db92bf605780b319e921e634386890c6621e457e8343160d28d63058f290b7d263e618898f146a11fc60549a1918621da4cecaa717e22c444768c02932f2dd443f8b64930b3cd49ea4971934225544cb897112f226144ce841d09a236b248bc9bb122e28e2216c6891f69102e2d9881d09d63224216840b09622cbe89890be9653283c08a86dc91d704f435580bf11d516b62e785ac963b18fca14425797462d4c5ba8a91171a095c5c046858d121a1459f46a9a12e1aa2353cf1b1e7e1a9a58cc1d5162b313459a902515a9248e4c289231f69186e30d8b9689e3411c84d84f10182414a587c10917192bd659682d3159521de5878af520051a560f4864d1862471c4c7869515a9098613088768d5b09247aa80bf018617dc3564b0f961e2c22356d0a30d592c3e0ea89229613400c4e982d313751b764f489d3121226ec36e8a2c8c37186c62e4aff803a18f456b8aff22d216ec49a86aa95ff007400d85f70bea09241c585be8d533f1c3544af78312071c0e486a88e1b1c3425949359eaa09cc172802f1875248e49a82d312452bd60ea890895e3429c0d04385870a17d42dc46a5a0f61a92576c33525ed23de47b85c9120d2ba618991fa95b3191c32090e3061e3ddc1c5944d0182162256bc69f26c616e247dc38b289a23ea543c34d0b752736a76943313991a768e98c370cea19dc3ed8f09150e2c7c62481a505b21a72543cc3721c22aac5438f0a9557533c52242eba4f60bac259408b8c16022c4158d270061237e2f488df1042187c31e93b128010fee2f4840707f62604a00863d074e520435249819e9a3d5405f8503206d237e41085831301222e46f8e0a906f14c4294836b07be40ea276c0c503c213b232bc7330fad18ae4158031235216e441b85be8aa3222c43c90e10cae195461645338c56154213ac53304e915a629a85689547171c52349c38996270a501c4cb0982280a1b9c37307612a3e325883b0ed222943d2862b0caa4bec2a78323151d28c67bb881d104e0abc510c63f218250a2503c01515ae1bcc5fa8abb15462aac5108a31090e281a510c5c71442121c5064ac79396171c4e84aab958e2fd44524aa395b22a8c8708a63155628c494089b295b34dec5318aab13952b5e5588ad721a6192c33b87dd0f062b645fa87bd14c62aac51889cb25022af49f88aae95b31cac00a864b15b21ef45318aab139626cc288cf9f0a22) (ReplayFast.packedGroup 6 0xdaa045ca53149214e42e789bb14720edc4fe405980b200540c18a0f0d0a4b8c3d6405981e60ce4028cbad0b52012e07983390aee0a2455886790fba1f7c395816f0c59007600e808b055e02d402882b1187a167440983bb0bd201643cb862b09fe012c09f816d1936409c7af861e8563167489c91110cf505c65588abb06a101462cb80b501160abc00e8051107e05c4130876b14a627a40c18289050a0a1e650873c82e300543b5822480a3022c05a801d00a244445d681710b5109763b88bad085905c65588bad051208e4143825d1052355c344873f02e22be2143cbad050e01c412b88a4850f438434489bf04af0a1465142399562058c12e86770fce1cfc4f381718e5e28da0b1cf130b9226a44e090d513ad014630380b501160abc88c8f1d00a246a432880290aa2095c03540b581160abc00e80b5077616740b1840702e245b42f893d082e30a1c435416381160abc05a859d1daa0eec0b184eb0b661d7487484b682c7007405a86230b3902d62cb808b055e007424680b502c6225427584e3096212cc8a681710a5242fc016929282c70054955828913d2294c1428ceb0312389c6e381951af902d6a4f8f1d02c609842468ab11e3a0db4a4f853d22320834028948b005a0e1467580c5027e17dc0b881732806074403785a70d56133c5d586790fba1f8c3f387830e1e1cfc11c838715de0ac445284a3016a2dfa1c3c2f5050a1c320b1c4eb09c60e1c2f785f709d9022e00e808b0bea1bc440a8163041200548288685222230f41c44163902a007404585f5222230f40b18813802a414434283899376274c4f488631471058e00e808b0bea1bc43f685e9104a20bc1c38389040a2124153879709fe08fc409816300f201dc84780c50c16091c0184813902612b43cb484991d2489430f4205844e39dc1029400905f17a42b88c9b1ebe40dc813861e904b17a484385b90c7a1a9a40ac5970de3167400e808b0bea1bc400a92e30d0a1fbc41f8a0f03061eb23f7c0150d0a4b8c5e99111141e1eb632787bd0f5e1cf400a8a81173e2e949928ba28e7b005434292e316123df40ed8af527b91bc604586f1031b0ce40c646f1803a022c2fa9111175a1bc42d4c9e90ee210b62a885a91836429c5a18c6b0c9e10b22d4c551050a28e40ed873d05f626dc1f487370c9e16a4580477184ba15441428a3903b6406c4db83e908f62f02397c1db07020bd4386c9b905a62742378c01d011617d45589111051215dc33c87dd0fbe1cac0b782a70c5b03cc1b385b082df192c5d6825d15a205bc34487688beb17d420684eb0a5117d62ce84eb0a4612342758827103a33ac294863f0fd60ff459794288a470a9c1d480f28117022c2fa862d0cf61a5400a9139187a148c50792bf0de22e045408b9f16ea2bec5c686630a6a340a378c01504ad1a562f484030c3e4eac7c78503211240da33dc6070bd2208431e94010b7224d481b83db26c6140c01780bf049118b600e808b0c47181c143c7ed0bd20a1c203861f275635e4672908310924eca143c5e9104218f420693bf0c3e522c143461b959622246314607802a09822b2c565167d17d62cb808a8acb314c4448c7c8a7f27a49678a291186290c32681db1611022e045859c8817298c5bc88a487f70b4c7bf43519062098c452426193d2095e4dd8a4913a622245164225841a0054558853d16660db433c87dd0f064b3455886790fba1e0c1128a2b146e3c0c50e4225956219e43ee872b0eda434c558838106a2076c2b28a05136227248e5889280d7230c5c08b6516ea2bec5c682b10c9e01aa014cbad0cf21f743958abb114a05bc12e8029146e076c4f3416f975a17244eb90d3135227044f789ed2396181a045c2a7011503c65fc8aa71822222458840b58b9208e414289d68117007404580b501e20ce42ad863d0a7e2bf44c28f6301223f2400c816f027e3fcc05f87ac81e3022c05a8015259e4b8c99489e914a603ec507864f0d222c243988b5701e2173c13040f183b6319a05ac289293e03cc1b183670aee446419c8331175a20bc79d80b507f603c40b784ab04ae155488485cd0bee17d48508af10816193c3118225176d155649a88fa881715445a543fb8aa2230c5d681d11dba326c79a8c950b9a27a4584864f0c46300c5db8c1b044b2a9c1db8c10816b434c14485b08117123404580152232283c327899325c64ca44f48b0903a2522c6758095031202d40b1813f198600ac113872e816b14c41b4816e811703cc1b1948b091a0cc4294909d1e764d8c40a401d816a007416182af041a0fec20581e901160eec09d862d002a186c34290510d2a155488282230449155600a912304461552316c5e904124aac31592c3044618b2315c3bb0cf5022e157840b0422084c1dc93430bd21e5c045943b047e423a205c4eb0b2e0eec20584070de245b42f8d0bf16390fee16182af016a00741fd886707720eec2f88383096e190c59945f1a2461c321fdc2c3055e02d400e85f103d218ac111870d0ed600541fd8e051212373c0a18e588ed70e0c78e470d84464aac316c1e91b12373c0cb8e588be302d4433801c8bdf1c34a0140b58112021c05580b503ca0b0c4774565935e087c513455193fa1724529444f898e17c21fdd423287623aa12bcacb0b8a318a014ca1d1456224451b401d85860abc00e802904ae)) (q (ReplayFast.packedGroup 6 0x27644f1883d0526060437e841b202a087c86e87d3022e044c185853a85a70a1417d82f305a6076c4e4437185ca2aec1bf816306e10dfe2458a89163e43540d243718c961da43ef93b9114a19544da4351884214f4a4f8aed251203cc1529114849f093c33c42e587360072139cacb171a300c3278858844b2cb47d48b43166a2bec0ed8cf6842b21645704205899a13045e3401d803a164c1128215003a09cc2c88a29040909ce144866d002a150c2f98d850b1a09cc8c58bad05ca0d741a8868913a21a245688cab197a183465f435192b24dea172c591106109ce00a8d85051217cc33685430b1a16ec86986ad03f60d842d84225842a0074336882704e60054529899325c61a14507864f13d226ec42c89d2842b00742c9821506a2089410a82e506a24b8c34292cf122e04941b88a430c9a1f5c7de8923227228e44f489fd050a21a21b8cf93122d085600e866d05ca17e41a8837f042a04946758c87089611442c4864310ea078c1b893170bca0d642c643718bf60dc210acf8704290dfe2c8801c86e321740624351802a0b9600e866d05ca1a9c70e42e5803a17cc33685431b0a1634144835906c244d4a4286ad03f6114409282c31a0909ce40f84f70be64c5c172827329110c361868a6b152a2b040c0930129310c3629b864f00520c341b8829306a21efc5cf872d16ad0dc6191853716762c6c591821f23ba1ea480287a108aa3f721a8c2930c9e14e437a87bf0e421e14a2b8cc117010c365808bdf16a622245e342a1850a1c22078c015279e41c40148685016a4af4327806b01e214e41508ab714d62b8c54a85ad15810a861508293061903c65ef80f119010c3610f85390c761efc2e7872d12450a8659d8b430cae4c9212bc8b50a6108262e58bb481e32e7c4198b56816b03c45b2407180e22cb2045d0b1089901c65c6861b188d00865588021011601c41498af316b21aca045c44f14f2022c562407180e202d42408b6d162e435461640b58cee1f6c38f82b7043e49545c84071970a316c86a8b268043113c5588071004229e4045cabd06e22aba010c021090202d2010c6770fb61c7c0458021016b2db41698b1680431f943ce87dd0f0613447f4852105a60082045cc4b1642515c5bd4071932e2e12014c029156e198456e40298cc6199461a401d80520074323808b00e2082405a837f278e0c3419f408b80520074320820900e2022c12b84fd05420cfe61e88128543005414d8647096e0e3c092891684af022c104867a81170824038801517a61a1401492a31486022c3cc89fd0646283c112d111122d082600e8f77016b181c038c029003a21ec2ce4029803a00a4150864524ad00a600e82a1005200740388597016a0a6c14c8645002a097445888c90ab507b604587ef058502d600a86450ab6217419a408b802a022c035407185360a6432286410c8e03cc19f8950805300a4150801c805300740148f770c0d00a63228ad901e5007605a8029044a095c61e8071003a0824409401d844a095c00e8111070a02d4014807103da0cc682b8205987a0ac20f6c015041200544129433175a08142f48ab1066207b45fe8ad10d122a3a0f6c773156a32dc64f8cb10ac607b45864331938a0aec5fe85cb16d50aee33b87dd0eda52bc50b8be913dd01c612b8225016a0074088807103061c543b7407184ae089405a8385003a0444503807084af089401480b5070a00742cb818c847300543428a0f0c9e0e220c6c1110472095c0c689e904bb060c507864f0e79095e08882390306154412b8b8d16ea2bec5b2864f1016451212bc11104ba08e600a818d00e32ac45d6823904ae01c4870868903da2baa12bc289114a1a2412b89d0849f1f6c38f8406844b02d400e8125122e007405a8029044a165c09284d9024e047c00a8ab1041217a43cb888b1056500426784ff048e0ffc30f827d049e0aec5a688a50d1226fa15dcab10cf21f6c3f3871f0e7e0bec0ed82ba849f1a3c1278a99170a471c0118b6c849f19e43f3873f05f6471c0ed89f2844b167409283b909b2222c108817d867603ca014c0b500520d4433d406b802a2b842b28ba2805302d41c2801d022205f40148c3d00d6281c514810880d730f45fa88310d4a04244ac9102805305f405a801d0222089408d8029049e0054971806a849f527c12788b7067100a60be80b5003a0444014855100d70424035864f01e100a60be80b5156200a2112c0b5122e00740be85ed0b420cc405a8015044a0ce2198c111076e3cec12480c30bee0e2c884417d8b3a007419d812502220e1c1db40b5803a02d440e8a21104d02d600e817d02360484216840d222e14a47dc84f5016a22a44358ce510564efa05ac0b50c0d05f6198859d081205f420685e90936187a204c331081200742f6859d0b42044446f83b6881300740938409003a044421683b710421fb42f488250c7e18f445985bb089200bc2aa442d8b3a0cc6246801d070a0cc43038895103a28c486084e328510cc61c2801d06620ab4518440793ce2744523945713710ce619c80f2876f005436e4387855a03ca198c01d055a14f407983110c920cc41b18ad70a510e16154801c857723fc5198a1513620aec4e443518d2a181a158c9d30d120e220b7cc5d03b62e5a0b6cfb914263e5205ac7ed0bd2209441585bb286624d481b840d289a) (ReplayFast.packedGroup 6 0x8149a591d3044619343eb871f04722adc6368ac084730a4c1708d1912ee0ae2111d1d308822b5462686d50c4a0b840c084a483c300840288125027607840928111003a1b742c98ab90c960b0c17391d31062088c7008263121633148708d6b04b9088e55c91d3147e294487041e18b220082028c021003a01442c881e120e2415c2c9820b97522d1c61e817b03db3c844f441e180b2164c55c810913362eb48358fd91ae22d248f586b3050a45ac0c6c4cf21e1042655c896d1149016e532845d13220be46ac83230d061a2458140598b2620c2028c2af05860084888801d05ce474c0c58051040a2ea402c9057148627a432687d71e1226ec52b86b7246901662c791f3051205ec6fb8d7f1c5206546e44051803a164413180151572474c225863f00a220c445240518f0211e4a2f4029938217244e8402180a20074339802100b601640c689e9003a2ea45a39071005230f40848330831b007455c82e70ce64674a398111299a25b41548ec51cf6360407d88a517623f645a483a321aa270207dc68f138a15341d2826b057503c609485ed009201ae11382c305ce53349108e7a80b3007417380f1003a19cc010805100b608942bb853d01e60484324836304e6082c2cb824700b206347ab906709d901662cb80f306c614f40b380591eae14bc833806a80b7049c737882b16610146010801d055e016c0288c3d01f62d0419f8015005241c45d48171821227a207dc021055e016c0288c3d003a03ec014905720e22d1c5d489e90562042682b8d6b14ad03ee00e8021055e016c028859d021203ec04b8fc9244a212400d89cd06d503ee01082af00b60074028859d1572533407d8bad12da229400e82af0042016c0288ab905ce1674a66810901f6434c4a9410995720c7ca66896d01f62eb48ab8aab138a440450b8a150d7e27ba07dc96d081a14a426791eb20d62aac452405180420abc02d80fb00a20054970823880a3165c02840fb80420074173807101e300545d48597051217f40bd87f31d8101c600e82af0ce614f432485970a7a007429184e900d712a43ac405ba2220b0a010c02100e201ac02d8111003a19cc173859d01e203ec09094cd04464eba010c05b024a01c40358021002a2c1a010c01d024a05c4093867310561924212831102123e541b480e70c3e173448b80210d3a294411e41098b0e16e462c828681e31404173801525c22ea40918cbb021101de9d8861e80d701c402d801d23a619cc03b859d01e2048403580fb90560c82078c01d025210340248057106d01de00e807100b619cc09281270b3a01dc324882b226501de00e831106f501c602d801d0ce601c4169859701e101c60938541088e156a02dc18b003a19cc15782c303c209a407d81ed08a20cfc185882b0a8e01dc038805b244a0daa134c1e1055e0b0c0c5801d0ce603ec0b881ed08a20cfc190882b00ee20ac2da884900b507b6173831f1bee07b45d4894483db474c01087c304c6455a0b8c17105c903ee0f08597055e007433981ed01f60b4a0f0c2af003a474c13482d70b3a0bdc0f0806b802a29349518a0f257a0c3403541e1803a0b0c339830b0a8e377c88b840d03c214a41a693630b790c2e32493a50b7d0bde13482d70b3a0abc161844b08a2190c17b813f10ea078c543860685cb081453e4269803a19cc16b859d05ca09a418583218c9210c442091a911f90c2e17285490b6a4ec48ac4269855e0b0c22584510c8609a2172cf1b276a4562134c2f7027e21d40f182e5069a09a48ac42d78b2e0b5a17bc1e12962073443a42e5827e21d47af81e30bd6031216bc01d0ce6446416980f085ab02bc98a42d38a7a1e22143c61706d5082e2a0820b11c109ce2a088e084c3412c1b483b284bb23d424289da82db01240b642258a7a16940794215815e4bd20ffcf07216d060e7368d17045a34920bdcef513d105be08d8121006101c6a198070822f16bc8f14071a9da16f200ec01d09f201c42c9860700e2007433783a708ce17a408b826d0806187a08bc66f1041044e32c829310ad02d65ee85cb18dd01c600e80710226045c05a80150d0a25e48538ba518f219347da839b18d5044e08989e902de0e4c0898117003a01c405a89790d0a0b941129077187a060c10a87bd0d221cdc3e38701050a2164139887d15aa2a9c0ed82f703fe4a34896861105aa0b5c1928321041e0f9c1f586cd02f638ea0b7c01d00e2045c05a811302de2e8c5cb8b53099a07fc18f832316ca4c7c856416f822e044c48f801d00e202d4342825d17a608940b78c3d0ed208543d28859152a2b54a4c8aa682df00740388113022e097405a84f904c219340b78b1484c31a1448f822508422f4c3b4821510a21e947b4831f089a42b212ec91f1ff61edc3f885cd0be641c461e93290f7a093e3e3930e822f1644038411380e2007400a80b58a8617cc6c2928480e301c400a8a5300e200544f4801d00e213c400a8289050a097470b84f905864b3c14340718226007408b811313d20b94089801d049e2f4c13084f900e202d446181db0c9e2c22130c2e50226007427c83510a7e01c2127c551022f1bcc1304113822626e432c824e8227007427c837105ca2aec00e845320ee044c4d589b1136a269c0ed84870caa0e02089c64b0cb24ee43ee87db0fce1db43c1871f0e7e0b4c4df89dd13be))) (q (q (ReplayFast.packedGroup 6 0x4240878a9702e21964260867917921f743d1817a821f002410680511062043a0bdc20d03de155a028c04b0012083416380150cea0074028817b152e20ec83584c125662f245f092c30dfd05ee004820d021f3f544ad87dd0f46155c156831f021e447c13140518cea0074a678fd50fba1cac0284171952e41ac41d404b801208342e584cd0211002633a800b0096213c004406b8c961cdc39c806b0f79043e0b8895a80b317348ac404b82f6043c02581990cb219e43ee87e70e561cfc33a801d02fa0b7c17a819300b1066633a801d152e3f645448fd522221f9c4f888d91221012e33a801d02f6012c0bec8bd0cea0022025c95b1faa1f74395800b0095043e0bd8a6f021e2d547ea817d0fb62d244fc81a482fb2a644ad417b899a172c33a895b003a00820b9c23b26fd05c6265843882df10941994163a7b200720b0c6831ad504863418fd2823b03647914113860246c2087c6750039043662b9155168904261638533114903ee12d83f08097014402540f3881e01e460040f18c96256c9dd87bc8183033c5bb40978a8a14c2045ce6d0306342203bc509276e0f8c30f407182ee05cc0df813e80d718a4919405b8706462c3ac89cf07ae416a02cc9a913fe1f544e040298b56505a005c6750016002419c80148017527c00a40098012002c014405190624a8c2e589c11352519ca37823b1c3a27da025cfd50fb6194c3418059114a20c495189cb13660b84025402193aa1a240104029803a01440148fd5299a1f748f5872b099e016c7ec82631a9a270a02dc01d299a47ac2678fd50fb60b9c70b82c304c6484c2558e0123ce346c18188f11fb6052c13840599786066475a8d1b22150146014895b08a6533432986831faa0ba48f587dd0fce0f3c395873f00a2066c54c85cb153605044e089a904fe0a0c0898cc90fa901464188015139626cc025cfd50fb61c7c3ee872b05d247ac1e786090ca6167ca37829328ce0adc10c871c80532aac0148bdb232a465c83586590cf21f9c39f87db0e3e1f743d18e1721520c7c2ab89d5165608b49f4402993aa1a245558021914a006632c89bc8017006400e800b004200543298679299a0ba43ee85cd0e56500c2cb823b28ce3f644ad89b90b22058a010c5970052270c4ad40198012114c00e8019028227544de80150b3e196414986790fba1f6c395871f299a044c16482cb056e06c43738faf03ed006600a8577058603cc2cb836705123412005c17d0029002600c800b0012008402540098016012c00c80090c8e00749ed8ba905ce415c5a382c3195a297410289bb110e2422005c01d0032002c0048645066a156a025c01d14ae006600e80090c8a006402886470522012c02c805b002a0b9c14d82991faa256c3ee87db0fce266c7ec8b491d6a2eac3d1871f0e7e21c47a7934f02de08b421c8557087e36ea02dd06b157225844524059803a2ae4a668aab00b220c4347868b002a19e417491eb0fba1734267872b0b7608ec4f282c91fb6074495b8ad115662d62028c04b0012191c045404b8032002414d801d0096016c028859301e101460048299002a007400c804b00b6190402887811c3a179c1ae807680a3002414c8645002a007400c804b00b623f416182e7053604ec11394cd286637346578e011d263b1c0288ec500d6025c6c0819d00e1025e4748fc91a0901c616182e7299a32bc123406b95722aac4e2819b087a1f343fd856329710146466804d00d5012e00482a3058642c410e401980120a6c14c8015119203ca004c01d00a2002400c812080434d2c1988c3d003a2ea45a3907102e1006600e800900a2002e8388b4705ce2ea42cb828902f6154465281ec80130144010801d023a046c0058e250012164c1738831051204244cd8b491ae20a1421c8a5b23fd0026028800b003a16740048bad20d63f645a4840d2025002600e8051023a008408d800b1c4a006404b82e7299a25b455c804b001236ec6e880fb1149012e028811d0042002c00e811b055e1674a66896d0ce62ae44528e25002a0b9c0a08019012e00b455589c505d247ac2e683cf009612ac08680710932254c21e847d090e38240dc86b880e3062405f80c11d21012e00c809700e2043c8478643009501c60b081a0809700b401588fd0b76160c9df82488017008408e811b002a0144015801d0a7a03cc2cb8591001601c4025411d80a2008408e80190056007400a81e11c4a088c02d82c3044e01ac7ca80e50822039c8bd8e7c83c308942c88672823b0b0c1574051804200ac08f8427055e04741614021803a00840f080510b22048652b905720e2082c9a59057187a2ea48388f11099e43cc198405183c2014408880210aba007455c823d024200542cf8591047209744cd8fd916922eac33c82e923d61f743f384cf079e1cac39f882d05e607c414289c30e3a517212ec01d0222164411c86830b2620c4123cab9114908e68358aab157221b411c423d8252015c11142398c9619dc3ee876d0f7a1a2431984431625088e00e801501e6164c02dc2c305ce20c4144805b12b6266c6b891611691016e1738ab920d61d6c02d893083c30144010801d024a04ec0f085910446295c4e99057168e0b9c1618ba91c0232b4a1c84cd1376346c3eb42238446164c0104223804201440f08423024a0b0c14480150b0234141b39134840b) (ReplayFast.packedGroup 6 0x3a5a03bce9d0d861d241818ea101d2344402f80e31af601fc0768e4101de3a1c05783c5049a510c582845308aa15747498e9f20d21a8c2098076863303a468880ed1c820c460aa8e9c86073a740778e8704b603a4688805f01c635ec01a807f01da390406384fb0d860c0c74f83cf035e1e7a181c0e901c635ec0768e411a2200d427d8303061b064471143038d8603bc743825b01d2344402f80e31af601fc0768e41018e0c0c582879f1d2606ac185d0fb1be10c0e1e683c91d2e3a6420291a485f304e46e042f79c4612ac6f842e59c82344437b814f203a3702069c75f0e06034c28e81df050a48e212ec25d1f090a6e0eb829a85bb1a0c96042d79d9e3b1c22a8ecc85a711c4239842b20890b3e331865b15cd0b2e7548ec3046234f20c1c1830b61017602e912a859311546af874f0efa1252163c4ad26c50aee72b82188573020c84042b78bb60dda158c4990a0109ce092827308950a8e32f82b726e61f1214dc489021d0a669fc8618850f08bc2b4427585123a1a139c63f224d09a67ba89e083fb19240fe810b11a5068606a80d11cbd04f607e831311b901260a0904b027a012407481a0809304f40a08f95009237340a88ecc83430d841b38ecd1b023b2c76290ff1d8d04f60e881a0827704f409d80af211906860a082a904d24ea4139904b034109ce138913f1bad09c60a8815519a909ae75e8ea5046234da134c2690286052c6eb42699b320544707425d83ae07545c5417f926605fc4a342479a5e1284678420f841e3084619423d88f6135426184191e9611843ff88050eda1e74989887e84770d4c338871883970e7479281ca819b03343fe4239877a0e543fc42258dca1d2422f83cb296a47e2111c03b00ea52340688e44841f3084439419b841e23d20c1c19b04460894116818308b23382112cd0908b2337a111ce6d046608c46f3421d8382070c920421b82a61fa40a68d948433336c6c982191aaa054466e42199b26331c665420f850a241a0f9c1f31bf637f46b090ff1bf107ce0a581f284170c647ad419b833611646f4880f19c508165388d0a80bb417c02e41f786d614a41ef931c83e7393c6b98e4b21fe39320f7c80d0b61064e0c989da83db199c2c441e19ce63ff40a9814719cd07667ce80bf1e4d069605790ca82c3197c0b0419b830639d20c9c2851439060613b94251ecd05ee1eb860482e33a5c1e58e9e821f44947b68892821b196c37c406b880214a421b909d00d6142a084cca9194d03c626384cb140901ae059837d07f2416a02dc6a123790146a49880880974ea423a402186c6112200cc675003a014402580190041012e33a801d00a205c432691d30096016c32c86790fba1f9c395873f00d6171c0f087bc80d72d144298f9e80b7014433a801d23a6012c0b880150b3e1934572888114da2b0c2e3828503021304348806b0f960bec179912d114a0424398826703b206b41e1862f041e0b3a025c1710cea007454186590219008633a801d02e219e43ee872b0f46012c00a805b0a8607cc11d8051034a066c9ba84cb00410146087801500b6150c0b8854b01e20144563918312b503c60878fd50fce1cfc3ee817101e205ec0c98f7f0a59043e7ea87db1e12005402d85430cea0074025918b021e1734211842905d20be422e831f1e963d4c200897483c328fc7bf410d974e2e0c2e3918880b719d400e805b02e24be433c87e70e7e1f7400a804b0c9a27ac0d289bd03c2474c0868a7307f62c920f0c6790fba1cac28889d4832719d400e817105b207da0bdc64d14ea29fc52c85c722a903c60b8817a80b707b43418675003a05c497c86790fba012c2a5805b0816064c16f86b3153a05f4078419382e2064c0bd405b802a0e0c02d8643220e50ac0e481e083db012c20081ef0cea007497c86790fb63c240f682df246a43bc35941ed83da19d400e817125f219e43ed8f0902f614b451f924f136907be0f686830cea00740b892f90a96298c4d386790fb63c2400a88a5147e07ba0f6c04b0cea00740b880152242016c3219107099e47ac20091371ea60c7c17c41718b26081433a801d25f219e43f3873f0fc61ecc30480150b3e05c44de89eb1476292c42f8861043e24dc0ed8f170d660bec1e682dd04ce0a0c8304171840a19d400e92f90cf21f9c39f87db1e12012c20181ed0416360c0f68205041619d400e92f90cf21f943ce87dd0f061db40258171136226bc819907703b60db48cc89ac841719d400e92f90cf21f6c78489df13c62774a669030840b19d400e92f90cf21f6c38f8205137a53345258cd313a9081633a801d25f219e43f3873f040a53348f58fbf05e9081633a801d25f219e43ed871f134e53344f18cd3137d07b600a804b0706517c201804b002a0e0c33a801d25f219e43ed8f090fba1cac82d80af040a082c28881ed13a9082e02580150cea00741c181e113d5081633a801d002a012c1c181e1137907de8e98a6914da29842e38653231107be4f589bf28d6150c02841eda4e6111491a41e1a99a36743f541a58d161a3c539419b88460e0c30184b7063e00ac13a854e83331d048044193898e086a0bec4c1098e288a0bdc95b0b8e26e20b8c9b1135626bc24390151aa6063c892410fa316441c2e6917e80a33f543ee872b115a4e5ca33404b8a96002410682c7009619d400e80511062)) (q (ReplayFast.packedGroup 6 0x2bc0cb83ed1b820ef407440c1807e344474e803509f61b2c3b380771d36147400380af0472065c07640b786423702054ce9909320ef40cc91f4807f00fc1b08e96807f03746bd80e51c823a7400380771d3600fc74a80a907260e5c74c830f058e0c32054c0771d3603947208e9d000e24ac3b080138eae03746bd80e51c82065c6e080af0026028e0c8849900e701cc711403f81ca390406e8d7b00ee3a6c1ce804112561d8c7d18747281e20249958df1086648646e0402da89e3a62009c0af032e33bc076400d81be39040708e8701ba344403b8e9b1d2e0efc03280c7016602c401d88d100ea157436186cb0d8e1d043b3800d0c12183475090690c023a4c2cf81ad29b21ac474285b71d31003603b8e9b0e9238e422980df1c82038474383bf00ca031ca0f83f31d32143411f8e23010206a458280270ffa3a4c75080e31d09001e03b8e9b1d3e001c2898e9c800f3a7c0518e97000e35ec0168e4101ca00340608e98801b0394688800d00ee3a6c1e080c700260fb43b086cf0fb1004e0758e8701ca344403f806500ee3a6c1e080c7016602bc1c9839d022e3a54742830f236609541c6859f00261c5c7d7871b0d8e1b5c8d58ddb036a37c40a093a71c45004e12a830f00ca09048a781f1002639ac469842f007e03340da81b91c4604146f8403f9f460d2c229845f218e469c6f8402d80fe019403b8e9b0782031c0d7803f001e3e9c3af802d07da34441ce83671d2900fe00680771d360f040548d1101ce3a1c12a8e85016e1d8c3b08fa30eae1b3c01f8e99060a0e5c126857d06ea117c0a7ce23093249a46f8403f80ee3a6c05885b7022e00fc1288e6a822f0e4c1ce9095061e3a5205bc0771d36031c1f683f307260e5c30481fb1d3102a60d7800d0b9a01dc74d83c1018e02cc64e8c9f005a1d8c3c683ed07260e5c1cf83a1073a3a6474a830f2366425424c825f09c2137c32e8854805b00d4363834c801b019403b8e9b0782031c750800d1d0e03ac0738e411a2200b474c8305072e0fb405487630ec202dc3ab82b6805b3a840068e8701ce34440758e4100ca01dc74d80af005a045c3fb87630ebe1b1c05b878b1bb6177c01981410dee053c22982f8822f003474380eb1c8206bc0738d1100ee3a6c1e080c7016617542eb81cb1d2a02dc3b1878d07da13841c98499236502de0578fa30d8e42d4a7a8ddb08a637c40a0814f05f100b668880351c8201fc03b8e9b001e1b0c1a6400d80fe019403b8e9b0782031c12d909f0ebe1e7c05b8fff03723a4c1858e22800f028c74b80651d3e01dc74d80e101be3a1c72080071d3202140068ea104b6183408e400d9d320c1406f8e4101c23a1c06e8d1100ca01dc74d8e9f0782031c2e6800d1d2a37dc1c983ed01521d8412c87571d264f148738e22801b00ec11c83950ec61d8405482330e8e1d5c12a832b022e1ac2003c0df1c8206bc0708e8700ca01dc74d83c1018e001c36186cb0d8e1d243b387fd005a0fb484f8e8505fa0e4c84a8ea0800f037c72081af01c23a1c03280771d360f04063800d07da0fcc84f83930c123a840fd8e850ffa001c7d1802c83f7425491185732351001e06f8e4101ba3444003834c805b01dc74d80e11d0e427c75083c1018e0fb41c983f30c12037c72081af01ba344405980af06961f84229845f0aba37c491189cf1d0a1a4c744878f09c212641c5802d027d003606f8e4101ba344403280771d360f0406387630ebe3e8c0fd800f066a3ffc00681410dee388c1a584532759028e74f831b06723a640518d7b03f703740708e8704b609547508e851a963412051ce9f06360ce474c80771d360f0405186d10da61b1c3b383331d0e03ac073835281473a7c18d83391d320c5405580a31a22039c0728e871c82096c12a8ea11d0a42542db83931e8e00fc0cb8e6b1b82518c0fd8ff081470ce474c833f1d0e03ac051433f862a096c12a8ea11d0a42541c987d881470ce474c80a300ee3a6c1e080c71c820cfc36186cb0f161d9c1f683f3072611e424c84df09c2114c2eb94331d4215fc257830c867f0d44720433980ee3a6c1e083390ec61d843638757067e3a1c07080eb01ce35ec1a9ce411a220d4601a834d89f63a7219fc0771d360964749833123ea126425091c51c450ce603b8e9b018e0fb41ca8330863701dc74d8e9f07820c6c6bd80dd01c2037c6888e8706720ccc74c835904723a5219ccd111c8201dc74d80c706220cd2199c0771d36031c1f6839306650cd602f87630ebe1b1c007800300e90cce23c80771d36031c1f9909f0c123a842ba90392866263c4e7431b80ee3a6c74f83c1018e01fc18d8df100c206e43cf86df0ebe1e4c1f68393072e3a6423c849909be115c74e431b80fe01dc74d8e9f0782031c18d8e4101ca344402f83331ffe02dc71190fb1d250cce03b8e9b018e1d7c1f6839d06630d6474a40c19a2200d403b80c11d350c6e03f80771d363a7c1e083310636003a198c0771d36031c361875f07da0e7474a8e9d06b6344401a83f48637017c18cc3611a2103b66e080e986423a62071c5b71ec20c6c2b691b680ef031c07180e91af6344401a831900ea03b472080e31af601dc192c1971b8101de74e86c30e92038c6bd80ed1c8202bc03b835d1d2e0d8c74a8d5f1d3e0c860c890c31c450c0e91b8e2280ef3a6403b80ef86ba) (ReplayFast.packedGroup 6 0x2bc00680051af6037401f80051af6037468880e11d0e000c74f800d1c8201dc74d80c70072001c742403980be06bc28b83c101060954744811d0e0e0a140ef4007800e02c401c403f82820b92002c03f1b8200347208005015e0644039403f801a00c60cb8e40801b003436880af016202cc45d8d7b01ca344401a800500ee3a6c06390bd1ac6023c74a8e99072646ca006c00d1b8202bc05880b3117635ec0728d110d8e376c009c1531d39003600382a501ca03ac68240058006001c32384b3034a001a001c0051d2a01dc01880a1007e344411186cb0ece1b243838007000639040568e9b018e02946bd80e11d0e003410a850d213e077c75082f108de3a4a006c0a51af600c472080131c46063c6e0804f000e001474a80a1007e003403b8d1104461b0c3a08e9b015612648fa8e99062a232a009c0051d2a01dc01880a1007e344411186c30e82001c74d80af02163e0491b8012800b00140508d10814b001c0188e41015e064405240ad835a06ac7498f591be100160188e4100ee3a6c0568df11d3a001403c40b7832e02da002c459000903060c78e22815b001c00180af020e04fa01fc0310006001c3228641015e050440b86f68063000c00386450c8202bc0728d11007e02b474a80ab016602c44638e87015e22ec6bd80e51a22001c320864700ee3a6c6ed86c30e263dc41c983971d320c3c16393091c46167c0ca8dc10202015c01888dd040e39ac8a78e84815b02cc05880af117635ec0728d1100ee3a6c1ce8f71015e03946888003000e1914320803f8282205c33e401389320302001c00700ee3a6c22980031d2a004c0508d11291a1b0c36587490dca1d043b38e391d2e11ac74e8df1007e06c47498e23291e042c6e080ad1c82032e2af8499095a03068fa8e98815b147411c92371d31028606e80e51af639040cb80a11b8102968658e22814306449088e22802702840728e4100263a5c2358e9d029637c2009c0031d2a03746bd80771d360e742298e3900261d2a050c141000e028408390968143344405080ad000d0286235867c800701dc74d8003077e01e61ac8e968007000c74e4039840e0922001c0391a22000c0aa867d02a639043858dc08073001c320864700720d6c23b4039800e1904323810708d601e49ae40038006114c03b8e9b1a2200e4720851d014237c42358e97237e1df424a8675003a3e22050c0771d3600e4720851d05a2114c0638c9d193e06ac01f86ef0dd21d9c3bf870524720fb424881df0b9213249ee403f88a6001c0d8915b1c4500e62298007016602bc05888bb1af6376c36186e5007237c40d88b371c4500e60038107212e078c2b8400388a6001c32286410c8e02cc05880ab1d26000c6bd80391c8203944638d111d0e096474e803f036606dc7118df108d63a5c0508ddb0d861d241268e9903fa3412050c1532182370201fcd1100be01fc00380c70f3e1b0c6828ddb02a60a946e040399d263a7401c8d1101ce3a1c1788259035a000c6bd80771d3602bc28e803f028205440a58dc1203a37c201fc07f019622ac0798818807306b40018d7b00fe114c03b8e9b018e017c01a8e9d005a13ec36186e50f3e0b6c0c8918505ed000e03b8e9b018e037407080df1a223a1c72082f1035a3a74016800301a500b628e81551f8213ea003c0771d36031c0038e9d007e34440168d7b01c2037c7438e410a3a05540528e950142038c01c80c109f63a4c36482f1035a511a071c3c3077e0ef47508e971d32118c23483ad21c90306050802d1af6029474a80531d3a00fc68880df1c82055403b8e9b0a3a03847438007018e00e427d94bb0d96182430687671d420fb48348393232215b201cc0a108a6029474a802d1af6037c720803f1a22001c03b8e9b015600dc01c8dc11cd6030474b80051be211b4232813c81433a7401f802d1af6037c72080771d36038474380af01823a5c0508ea104b6080c9138df0814301dc74d80c11d2e0efc0168d7b1d3a00fc68880df1c8203847438007014213ec00180d301c63a4a069c15500be06b458280d2814301dc74d802d1af63a7401f8d1101be39040aa851d01c23a1c00380c70d921c1c07180a11d25038e05986a30a6207d2060c331014b3a7401f8d11005a35ec06f8e4102aa01dc74d851d01c23a1c003800d04461b2436587070ece427c11c8ea11d320ccc052856f05e23a4c3518f88805b00fc6888e9d000e01dc74d80af005a3a5406081410cfa054c87f8dc11d2e11ac09c40c1818200fc7b88d10805b030401f8d11005a3dc2066c3bd1d3100b605580b3000e02c40168e41118e00fc6888e9d015e050433e81531b8204e407e846d08ca0c4c46e8d04818302ac0598007016200b472088c71d0e00fc688807f00be133c03b8e9b018e32741c98397073e0e841ce8e991d2a0c3ca1782c70b3e388c0608ea10786096c30680cd1bb61b0c3aa879f0bc617840d9865b1e21033601f8d111d3a050433e8153019a3702060c393000e01dc74d83971d320e7474a830f058e388ca17859f289a42ec05580b3016200b472088c71d0e00fc688811720723a1432482550d3e030412187170d8e376c68281410cfa431c066c0af20390306162827b1d2500b601f8d11006a3a7400380771d36147427d86cb0ece064471180c11d2a03341c983970059033603b8e9b018e)))) (q (q (q (ReplayFast.packedGroup 6 0x24aa066c0010a1a0354054801307d901de74e80071f461b1c126845301be3444007cddb001d01460018051061e05bc74c90d91af60e5c06583671a2101462198e97000e000c06683671a2201dc06a8e9d077e000428680a907da35ec1c98050819b10cc74b8e9d077e0f94000850d000e114c24887790ef61d243b1824d1d32037427380cc81bb4a2c29740cd87b64d8c8da83931af6033c1f640cb800e3dc2054c3af1d36000c27280010a1a0354002408f8932062a03bc7630d8e038201ac0010a1a001c065403386ca3442002c393075a03341f6400180660004001800507561392002c001000a0da468840059af601fc000803307a2001474a8007000601bc02f8ddb01921b0c363874906ba3a7474b8035082a187430b8e871d42096c1e68fa720e6069c229845901ba37c40ac9260806b001c1c98f70806700cc007c00f1af500ce001803300f600146888e951d32001c1cc8f7080673a640028e950002001c0018df106ba0da474e8e971a22116401d804f049a35ec3a7875309ca15e43658393036213ec80b8e23006a3902016c393073243346bd400586c6000674d80051d3a14747208001005a3a7a002c0011d3e0014016c1c3000607aa009c3971af500160198e9506ce0012008c7490dca0d2c0088130800b3a6c72080d900023a7c0198e9500ae001c688800f1af600b46ed81750d9607343b383211d320ef4002400f80063e62000ce9b1d3a144c26780331d2a015c0098007001e39047968df108ae0004688835b02ca11cc4b54001800e000403c40358932157a000c0d503720004112907e801f3a6c74e8513099e00cc74a80570026001c0078df108ae00d44b58d6f08e6388c1ad80e3211500d60e8836702e900b60098d6f0619003e0d78e9b01b20f0474e851300663a54003800300f6344402f80770fee0fb4304839321b235ec03f80351bb600b4361808f001d01de0d780d9000e1d8c3b283350d8e1c1c6ed907d0ade35ec13f8e6b1f623a1a019ce9d1d36001c00180771d3e144c1e080a91c8200cc6f8807b1a22032ea4686cb0ece03b2019c1af01b20f04289800708ae03a401984df093203e4711908b0dde1d9c06540f9800e03fc0528f8107da071c3b190751d261ba4171813281d303643c78765019702941f640a99d3601dc74f83c11d3a144c0038003015237c422b80cb0372388c2af81bd0932079c26f81650f1a3444363948c819701dc74f8e9d1d3602a46f88457000e422c07485791d2e1b24a4683188153000c0ac90b880ef02a47208fb900060c7c0548e4101f237c40e18e9b000e3444a4681e70d861b943a080cb1c4606c4229800d00ed03e68d3807b20c902a674d8e9d0a3a036405280f31c4603fc0e4923701523e02079c0030322034a076c0a50ff103a67a18e38814b000c1c980a481c7344400380030af21b24070cddb01a73e646bd408f84a60a041468e8680ef140424c80071a225234361874123ea3a641ed936f24ce1422020c51522ca13ea009ce9d00263a6c02080771d2a44d40698e9706d6023c06fc45901ba056c6f840d3800e0d84688948d0d961d9c06982391d3250cc23c857507263a841e187f8811f01dc89a8e9500823a740098e9b0866001c0478e9706c23444a4686c90efa1244069c51d0a26390474f83df1e69023e03b8e951d3a004c74d8433000e0d2471c836b0e9e1df4248851d0a26390474f816501a501de0208e9d00263a6c2198003066e0cbc1b383591a223a5c0508051800e376c365876700a2115422c8e9f1be2469c72081911256388c1cb82c71d3101460038ddb0d921df436186e5009e124474c851d0a26390474f91a7058e01dc6f840418026023c74b907708a63a7474d8433000e000c2728d7b00823a5419783671a2246fc02785790efa3a64248851d0a26390474f81c3058e079c7118159036237c2020ce3900820e74028408fa0ee3a6c219800700060d841ac8d111d2a44d401d948d08f213943628e99124e1d1404740dd88aa116474f8f651be1034e0e19434815b52341ca830123921b12052c39d014313946bd4013824a0d8c0528e99215244d474e8e95002610cc00380ad01423cac06980dd1af60e644a7848112a90376009800309c9034e4a6896881433a7474c8007000602b41b4835d1a223a5c05083c51d3e0f5479b85031eca105472081a70af637c42f480d11d0e1164750825b044102b6003850112f63a7a052c01307a20d8c89a939b08910286182800708aa162c0278e410a0a35ea009c01301dd023e180832880273a741c98433000e004c72083371d2a112489a82ff0842162c74f83f70a06069c0e481cd1c4637c407c845902621b9c37787450efe0c9c00c849280ef06c47114013866e004a039c459009f407c6ed40139d3a001c74a8449226a108479b855f234e3a7c7118df108ae3d0c6af400d9e560072003c0030282001c720800d00263442006c00d007f0da474d400d800e39040a0800303ca00340a0904b000e39040df8df1001a34440a28f7b1b81003601f800d0cfa3442006c00d1d2a05040018200807f001c72081410073000c8204013a08219f2006c00d1a22001c72080131b821c2c33e400d9af60d8474e90ff1d2d001e0a08003062234440038df102863e846e04007800e37040a88e9c800f0c44688800300f500161cb83ec8007) (ReplayFast.packedGroup 6 0x3a7474f800f1d3202140008dc10006017c688803701a200fc12f805511cd017e00180311f5a35ea016c02d006235ea01fc05f007d00b60208e9304ce06b474e800f1d3202140008dc1005a344402f803701a200fe7c684fa805b00b474a80411d26099c74e835b1d2e019401f8047875e3a6a01fc00f1d32021400180d90a3a011ca2d4005800a4362016c0411d26099c0d68e9d001e3a6404280011b8210f40288d11005a01846f881971af601ec0078e99060200046e0804306521d0c3a083750932063c9348e22805b003c74c80851d3a010474981ad04ce0144688802d01b200fa016c00f1d3202140d6826700a2344418080011b8210f40218fa70e8e00b4194405180be03447c6805080833a7474f800f1d3200046e08003039e01041ea88c51d0a01dc74a8043087a0c040468d1100be034402886c30d8a1b1c3a0874506520e646bd808711723a8415c87f5035206ac0a7408d86d2010203dc393219901de0008dc10082014e1d781971af5010674e800f1d3200046e0800700063a6c01880d90a3a35ec0208d11006e004c27d8e950d96011e0298767000a024a020c0311af63a7474d80d91d3e003c74c80011b82011c74b83671d2a0e5402083952655011e001808711723a840e7800f1d320f7c06288c504da3a14743860d02260d6c74a403180020c92008c4990721003e0008dc1006235ec03b83ad1d2a0eac74d800f1c4603dc00180910002370474e8007008e004203bc0311af6000c04a400f801e0232020c7470ec624aa007c0411d3600c46bd836d1f92344406a800e808300c46bd83ab244900c60008dc100620db403b80411d3e070c03d8e23095a062203bc07706be01dc1ec8e9d0002370474d81951c463cf46f8808d019e0f0422b808e80ef0da474b8e9d000237040038e9b019e06540ce8e231e7a37c405180a51d3e144c03b40a5895a0f6c0c38f40814700046e080070a1a01dc046ce9f095a227a03bc459077e06e411280770ebe1de41f983ed092a17244ad40419a220324007ce9d1d3202340008dc11a2200dc02f80070006028c74d8513078201d4a5d86c30d921b2c3a486e50eaa1df43b38d9707da37c41c980a9014a3a5421e8d5f09223a5c229928f08f250cc2cf91230aba15d40208ea1018a094ca1684db001e22fc3cf40a98f161d241e085131d3200046e0800707b20f7474b8ea108aa42d42b085d3093a124424a85d50cf21374183843b1ffe129a052ce9d01463a6c2898d110782001c0008dc1006e01d4365876707da0e4c8d984991a223a7474d80011b82001c01b80750d861e2c3a48513078252ec1ac8e9708aa12741a784df09ba0c240dd810c808300046e081bf038a0102051cd1106c63a740008dc1006e001c74a80750d861d246af80ee8143407c03a408f80fe00046e08007000603d40dc86d904a6238c018407b800206546e0407781ea117c8f891f880af115474e400f86b2003a02ac0011b82070c0e4804181823902009d48d200208e2007c0011b82003c6f880f51d2a3a6c74e800706c20046688948d0d8a1b8408c400f801e06fc7e78e951d3614340038d11291a1b2c3b382391d3250cc2ba85931d42427c13a400f9c820004007836102ed003e0008dc1275a0302000c0030002004474a800f1be2004c74d80a50082486402a4041a152469c2984013802603ba007c0131d2e003c01ac35d1d35003e0208d11001e03fc71180131d2e004474a8007006a52341e186c31d421b942c2845303610106007800302363e82007c0411c46003c0798e40801f004474a80010006003c74f85271d3602947dc80559a22032c069400f8082388c74e80070006422c2bc86c9001e3edc688400f800e003a020d0c124223a7c74e84570256004c74b80111d2a000428680071c8214bc1af8d1102ea00ec02880410d921df42488433002a04a40c5878700aa0022028c03b09f5004e0088e9d0002143400380130866112408180511be21164a2287790e921b94112824d03623a7c1818e9880a3004c0088449020644d485484331d2a0bfc74e80070006469c9348e411c46162c74f940b02b6344401d80d100ea1b143a2880903220e4c05040138006034c02880010026100474d40519d3a004474a8007000613946bd80511d320e6402b8df1243234446ed804f0d86114c22a8741234e3a7c6778e41039a028a02bc0511d320f1400184e51af6004474a83991d3a001c22c9073202e1d3c24c8579036238f47114051800613946bd80131d360d2400080571be201440b885271c820644a418e2280af004c74d8e9d00223a540008007243234446ed86c30e92357c74f8527039a02dc72040519d3a004474a80010a1a001c22c90730e9e15e43c781b11c4603fc91b8e9f0372023c26f40139d3a004474a80010a1a000c1df80a5019e00d41f68d110ec601ec7d1940f1be1004600883631d3500461ac8e971d3a001c00183bf00261d8c3af86c700ee3a640288d7b1bb6344403d8fa102ca37c4720845903560042028c3ad09c9004e1ac8e9700a2004c74e83bf00ae0004286800701ba344406a80a9019a0fb46bd8e990726376c1a386c90efa1564004849508a6115422c8e9f1be20b1c8d38e230322390206ec3e50002000c7d081650a61004e74e83bf00060c3c2d08e9900ee1d8c0668d1102ca0cb472090d90026)) (q (ReplayFast.packedGroup 6 0x19c3dd8233046236da037c09100dd017e29a805e81230e6c007406f801e058c037808786d22522037c00d003a003c0b182a90cce1654105809305121664292806b006a16c40c1819300de24b4437892f068a25bc018893c80df086c8e8406b803a16540c0400f803a4f640074045a022226a007c0a1013200742ca81810b323cac0498667008a083415583bb0d52003c0378831010e27d41348a3d13663c0403587110f9d021e04389f71206278c1f482850121021e8b987ab0f461c443e38087043e08d404a819a810f26a404389a6812b08dc11a85a3083e0a14241911b13b501be00e86671e56166402283bb0d520aac10680a1012620c404c8595148e26e44838a410a6a451c10f86630f421eac3998711126e15ac11b85cd069201bc95782bb06d5003e0498a37261a007479585990b2a024c022820d0cce0eec35482ab0512060404a8a33001e26c204acac512fa316c10f8dbf1d1e051c6f74045812600742ca81810512011404e409183ba406a022c01d1e560aa400e836120960da405080990b2a1664049866708a2025404885250089025600e904b013211441b085950302024c333809f1c422bdc04a409f803a024c0cd80a3209616543338525014e097404f80a502f2291c4dc82bf13a1029e00e80930b3209a40cd80a10126007434d8193050a11fc4ef851f13ad02960cd825d0d36064c23f925c81470874a1a404581e220c414481e9014a24bc47981f9014e1a2408487d128fe01143d38941127210d449d409583d20252048c01d0cce0d847108af703d20264228904b012616540c08091012b066c34d80a3113a0252048d04b051207a40488d9e81430264175801d0cce0284354859907761654049828903020272053c17f130502960f98e511bfe050c6e540a18142026417540a3850a277c4ee86fd137d02860f480a301420864049819a8147007479582a9003a07a404c85950302024c89c821901460974490899512c6087c6d58e43087a391a051d1390146024c14481e9083e024472840a383d2028410c88fe814300741548f2a813f2e2c5b98a7f090602f204cc01d06ce16540c0809301320a2404ec1e901220fba04cc01d054e3caa04aca690b8a2ce2049c59b0039024604888f503b623fa048c1d506f100a66448028811f1934806408d866e1144200816d06e5022619e9148810f0a1403540858e4e1abc89c407b84de412203cc115053501de1b38260800f073400340738d122162035c5c90c29017e264834280af4124298852b06d227ea02acd450c721dda029d3771ede3502027c2891d59011e39581728087188496e40418682229c734402da0ee00b201fc9570fcd00e664582d9174900d640e84eb006a12d425881bd0c7e162201ac4eb006a4abc00e403589d60f7401a8039015e07b400e4039912a13ac47180a7112e50a201ac4eb27be0072019c28528f900c6348912d0e7e0f9486b82fa805b44dc0354013803a322a007d33322e500261df81ca800f1194a2040058caa0b3a001c4890049000600183311d3a00046e080051a2200dc001800f1d32001c21e80ad006900161b08003806600b474b80051c82003c74c80011b82001c0018e9b00123cc4688803701aa0282004c0031d3600cc74b800f1d3214340048fc91af6033c1cb94908013000c74d800f1d323a5c1e280131a21000e019802d1d2e0014720800f1d3200046e080070006143474e803102be34440278d7b049a0ebc3a78e950efa4572001c033000a3904016800f1d323a5c18280011b82001c0018f311a2200dc74e804f1af6093404f83af0e9e1d1474a877d265610f41c9849325420022019c0051c8200b40df800303d63a5c74e84551d3e0014720802d001e3a641e2850d0a4e3a6c0098d1102be00c2009c0051c82003c74c80011b82001c01b80d5002601d474a86cb0ece0fb41c983971a9e35ea018c00500723902016ce971be236940078e991d2e37c4016824d0002370407a800f1d320c141e2800700061d2c3a787570af20ddc8fc81b1291e3a7c7118e93011222e41478dae805b00046e08df1001e3a6474b83c5000e0e4c0168e95073235ec8668d111b4a010c839874f0ea615e43658823274100b66f8802d1d363a5c0188d7b0066003c74c800700e63a72018c047005b0e4c0078e99000a39041cb83951af6353c74a4005805a00fc74d851701b2003c74c83c7000237040028e9500860c041ca83ed0ec61d1ca028e9c800b01e401f80311af600b474d851701b2003c74c8003060a010474a8e9d08aa12747d180048083003c74c8305005a00fc74d851701b20f1c1ca83ed0ec6014c7d1849c800b1d8c002403f9d3a003c74c8085007e3a5401683c7035e01040288d110002370421e8301000e0d7c2c58e9680a7015c0164041808200b41ae80571d2d010604e80411a2200046e0803f1d2a010c016800700ea1b243be8e9d0a2a4572020c00f1d3200fc74a8301005a00046e0800706be3a5c8598e9c807f00040298dc0805b003c74c802d078a0ef474b8e9b007e0d5c74a403f9d3e003c74c802d077a3a6c1e48ea11d3a00046e0803f1a2200dc27d86c50e8a1b0c3898003087a0c04194839307320dbc6bd818f010e388c0e488e701323a14743914f254239aa01fc00f1d3200b41e28e97077a0d7c74d402d805a3a840208e93035a) (ReplayFast.packedGroup 6 0x12005c68301fe0384005864d000a01ec06c80c1200619747da81d11e224f0406e4039817e3de2009d2b11f2e235a002c0050196038402180ab01d2193c084800d00261a0c01c8f20808701fc070800501aa276400680d3050a032402180331fc617343138c3d0e6e011ca0140d581b2001400681011b4e1cdc07d8f7e80ff003406b807f0196034c082804393b2038400280c901f20a14021803280ff035c07080050c9e03542e880ed00fe093a076c0ed01aa193c06c80e1000a00ca06fc1210769032e06c800501c205243418597187a1ef439b800d0196037420680fb1c7d032e07d8fb4800b0014083859701fd0016006800501be002c2e180d70196030408180cd01aa100c07d8ded0242046a081c0d5000a037406680c101b2045c14c40c5863e0492002c0df0206003406f800b0b86035c2c9810d000a14d406680d502220314149868d043e334c1518721099e127c05e40df8b2e032e0a780de807300e4065414f81b2003406a814f021a03ec8e0414f8b8e164400541459432135c779412582420ec203dc08100f64454210812480f701ec070800b021a193400b80ff02921a0c0a24125824a08ea00ecef7003a299a0a4c00d01a905163b487a521520c7c8ee40978a56025c099413d83d2250c5ad8483025a3794a1d8e6680ab120c26a82df00a904e600c844a826b0f4415e40b7803202da099c4990a1504c624c8506825312640c4402d896600b2093c4b50059048e25c802c82430e0c016411f89ce00b206dc429005902a692f80a880af036c02b40b98c9a02e208ec5c7261d038e0068c0c8103166404040cf8a1e048202bc3c300ad0026067800881c31334071801701c1046ea3083b5109a282a070c4cb01c1045e0ed80d882273ae471484a11d7d002e0058a428103002c0404039801600e2009c00b002504460058d20821b002c524410b80160b22084c00b1de9041e0058550820b002c4d24103801628a2080c00b168d03fe005905681f7002c5d440f980164e4207bc00b092503ce005849481df002c24b40ed80162bea074c00b1749038e00589fc81c3002c50740df8016294a06ec00b1471036600589e881af002c52740d58016295a069c00b183d033600589d28197002c5a140c980162c42062c00b137503060058a1e8157002c60d403f899e14a200cc4230059002e06280c1001a4be40058019136a00fc4f14019801600640608597002b291c14289e28017006400580150aee02ac06480190b2e26e414289a68193031495687e70e7e1f8c35e80190016083406480cb019a26e44d385d324d6184c0c68e32819b4ab43f3873f1372269c45089b08197165c00c40c5801a03144de40c9843e3f9495640c5801a0064005820d018a087c95687e30e1e08d42cb809e818b292c060c591003102f6376802c816f12c401640b3801a27aa056c9f12125023e239808986ba14ba00cc019011d021616f816080b304546d1847f02ad010676b8ed3094238b2011c2850e763dfa00bc085015a016400c913720ee0034011800d20ee0cdc9e48591209a19cc10882130082229c00b8135063a3cca02cc635015a44dc83b800d0a02048c161808903d2396a011c059089e083c5628aaf14f2076c01140af9c22398c0a48d388147171c104408f80b226ca031c64d0dd500b60318595014628940318a270b3628ac0068a2f0ba6277401685c7001a28bc341808f049d00c6142803080c7018c51640a380c6166451640638032018c02c8abc80c7165c515800d00c628bc3298683114a171c4e38a250b22289c00f89ae80c70034016c17d04c600b450140598032278400c8059001a291202cc05905be005432c867905d247ac3ed87e70e3e1cfc179825b079e0b7c2cf8e1f035e035c0318f7f0bc1018e3e087910142028c03182b480b30b7c05780b304fa02dc02c82e8816f02cc00c8268807f00fc33c40b385be196435d40af8032196433c87e70e7e3e9432c86790fce1cfc3ed871f0fc61ecc16f82e90bba47ac46d8e1f05e607540e980270dd2087c9b682b50c6e0a5c8fc856a815b0034016408d9c661cfc04640ab843e0a9c00040a99e8a40b2053c2930545015e02b80fa80a3015c028402780ae009a052c05723f9028e02b91aa8143015c36f409f94aa0a144f5409d8b8e19346684099801a0b9a04ac00d1599020e26984d71559020642e833b0106049c08f8f830a82109404040838676183c8f94081916e156a02bc08301021f7402b93b9001a2212041c0810fba3f5402b4081801a20e4395883d0102020c166886080ff17049834057907a20d442d807f058202540e881db00ae212a04ac0810e5220e203fc00d10c2020403f881103aa20d470f87370df6068c0cf84c10996044442391231085024e1608056811b1934924408b98c2087c564408992522412037c229030501ae646943b0a5500d62ca90a4803f0b84034400f863e003a00ecefd1dfe158c754400f889203c2006c00d054e0074007816300d600d4286867500de10cc3db913d0b2a0234044890d06d20d8c1ae83fd012a11249cd801e81130074007806f0f6e199c0b18595011a44f4219806b006a14340498675015602c405780b30112095c0178f2701ca3d6c1c5801f8b62022c0c1848f0ef21d24126801e80df003414e806e812b007486790851ecd02463bf86e280cf))) (q (q (ReplayFast.packedGroup 6 0x3be41ef859520b9013621e8119012203ba01bc69305ce01340128e5f1baa00dc69a904b032e363201bc69305ce01340128dd501ea397c47990c9019a068401b817900ea1b0c36486e50e0e04bc6cb856f246a3f847cf404d828e052c6d940438d26032c06982e70002010c79e8f2f1c1a366c026898b087a384a021c6930196034c173807f008632340df845301aa030c6ea8d3501e600dc3be86c900ea031c0f240d5800a0004646866b208a1664349802513161654a1b80d5022a336206ac1531b8608bc1dd8dbc808701fc7068d9b008633a2069c00500020aac7dc870b1bd633a4119822f0b2a37f49178df281970014173807f0002032c15580d301aa03f480e859b212e0a2c29789751a6a39fc1198eba81ab01fc6f18e0d19d2055401240d3800a00046e9909102d237ac6fe80b1045a16541148df28197032c03f82e701a6012429889748093012472f40d3a09600947068e5f1baa4ea445140cb85ce01fc0658d3519b234040a8802481970b9c069807f01964ea406640d382aa054c6d940cd804a397c6ea818f1c69032e03f8e0d04320092062c07f1f89030e0618e0d1e7a1c2c69a81531ba9030e0a3814d0296375469a8fb91cbd02f603a916301ed02de002801908920cbc03d8595006a50cc05b40bb80a604e2051cc89038604ca041c4d5027901a64ba806880e32994034405385520002004c9d90012014c502807119f226aa038c00d00e201fe00282c1000101c655489d900a62814004896711da2c4a029c00d14220014006800913b2197402980010582244c0ea8991000a165455089d905ea470439a8aa51e12103401f8f6a80a7001400082c111f20014004859513b20b7c0ea812d1c3e014c39c8723056a087c58640138b563c9a004c00901e213040288a0080130024038804f153e010460489d901c60b7c7bf87370e560a1444c8c0724a2004c50280510ace2c2a009c00501c6276416f8069180a150c33584d301b61924148801280e32fac027c59900090026002804f140a0024160864d13b201c42e3828500fe1a0c16e809d122501fe00289d900e2013c5028009058200345f9896700a21a1c04e407180822832028c005209219ac06d811f1fd5013e0278051001a171c4ec81db011a38cc15086870c624d4439b83e507d21e8c5dc80c5245501460278005001a166c60e404f93b2076c326854b008201445f78aa5119e356c26784d3009d014634189d903b60232027c0a3247a02f460a40418b360012019c65b0cba2862015c03311e500468e08fb31709000604c80050b36001404a800100fe286400880c10082013c1398ecd005611ec75689d9050a303a027c04100fe02540008011009e0304004800d0106250c4ca8ecf050a3a2c1468eac809f0254000807f143203042418ecc80830254000800918c203045c38285009d00ae06090b71e4e1d32000c005209200142ae80110182003405d859b0002181428d83e307c20b5a000c0bb0022157411480010182002400680c3286600ac17783df0a124dbc7688ecd1d9241740d38e5304ca0f24762805106c234aa015c55d0176030ca19801101820034015914d0bfe38ac7648ecf0942049a015c0bb0186157406080cb00563b3470084571d9d00ae008822900020994a198009001a146c176835520ba069c0e381c1062e048c020802b1dca3b7c72d836107920144123402b801a00ac03840cb9c0e3ba422b8ee6818700442ae822900020304004800d27ea17fc17780c28177157405d800500220304004800d0b361814017817b0a360f8c06640bb81760014008855d045200040608009001a166c177802f27ea0f7c9b7835d0e9902ee002855d0182002400680bb0b3600bc06580d31dca14741ae8ee281a7145428b835d1dc1032e002859b00221574114800101820d841ae80cb019b3b3c6a88ecc819700440068f8905da0a340e08e49046233ea05dc005002215741148001018200240068edb0b3600bc9fa80010176145417681c11caa158c72e40c3800202ec76d84571c05004604c8010810725fc4cc84d5143101fe82480048073087c492890f23822482008c0050182002464d8e530b3616547669049002202fc0608009001a00e47678515005e115c22a8e011d8e4534a209433024500be50c8aad184e01a46154011800a030c05f80c100120034098807f012a02647678011209200aa008c00520920042015c00d010500460028095017e030c00680090262030400082771cee09e4113801b005600bc30581850b3604fc1aa8011015502562ca80048127252c14289a28107087c0a2407f800a412405f80c3001a0024098807101820264767407181064b5c04a400981820014049807106d20d9c1b080990b32166c03f86810cd248b40a0850d001a00047668ec71d8a3b2c08580091af240fc1254009a19a36041ce8009043e2a5c5498c8f151901c600280930b320014824807f07760ab40384093801a0b9c00280930b360a22049c00500fe412406582ad012604ec646937c8197001475680c98b36066a049c84520aa351a03fc005001a166c34082e70c820abc14480c100fe00140b681650125030600694cc81570a2402e8193022501fe6958e7b04663ab2023c48309a2399a021c1530049002e30e81fe800b002c0408004801703640a4804300160b640664043802e) (ReplayFast.packedGroup 6 0x29403d847f08b9029602981e080d70034173800700fe01ac23f845d19ce014c646801880d70034173807f00d601ec6734089801a0b9c003804100fe02540128d3900ea115c22a8ce71a6632340444075801a01d204bc04f00fe015c016869712363acc490400b801a01fc04a80970016029423f897f0147028c4c340a580fe002c0068095185628640168aac8017002c49f40a3805a2462014c02d1229001e0208289000e00a42d84007800e003404a8277284a34dc69f8a6700ae27aa003c041000e026469b4007801a001c14280c4814329ec1428ada800300040664035800200d2001c0010005025e0008a04812300040784081800224ba03dc001132101be0008e2480cb00044ec405d8002257a025c00112cd01260008912808f0004504403b8002303a017c001182500b602b821f05be49cc34c88010c6e1ad2010c5c712c9006600c82711b62054c67e40199a6e267c73040098002002200bc0570125004e04a85ab0451003e00089d9050a3072005c00113b211fc4ed40078db62a149b54005803a012c0164001801a001428680a900f6001428680a1002e001428682e700f6000400392f10082008400582d5003210949c384d309a204d41228112800f0004002807b08ba134405d4001800a0b9c03d801302720004007800705ce001403d801302720004007845d0906075c733400fa5e2003c1b480ae80270014173807b0026050489e802f25e20da4102402f80f6004c002845d03ae011a009c00505ce001c007c50d00f610cc9788efb1cc60da469c80d106c6114477780010076017405e400780fe0092002c00f00f6117404a89750026445c298852b000a0d8c010836908a200640038097017e0a2c0244013801e25d403d845d012a02c4051844908a2010431f8647018e05b400d81f70b56004c1ae806e804f34e46738d9719a9003e03d806513b6020404a8017143202440178531184a2ab46158bbb0c9a172c99a80271b0e12fc00c800f00821312017c09500f6028c2288041018e02dc017409180f6019404a801705ce0d8c1ae804106d20084228802f00321094000840f026a02440a082051036149c0554091812a019403d804100eb286403f89db12de47044b9406585ce01ec032807500ba00041b1845080bb005c03d835d0082464c02e407586c60b9c03a852b000a01ec22884490002006404b80bf1fea02541b480498452006c0c1400580f60d5c024800480eb025429380b100ba0f4c03a406580ca02540528529012202dc06480a306d502de04a85290122028c48680e506d5029603282e70162028c04a807b0892006476e82b100ea0172032c53100f60194050c2b10175019603f807b227a272434482e700ba02dc20e8ded159a0a4c03d8acd0102025400b933518be31945ea80c31b15018602b80951369015e01385d3008226e2013c0270ba601044f34027809e174c01380411481009e29a82df0cb6087c013806100ca525a013c64d0a6a009c0678293043e0b7c2e98057056a0284069812d00fe23ca050c12b0c9a14d40678297043e0b7c2ee85df0cb6114c03d80b90ad61ebc3da87b30eda1cfc40182f305ea48d414181d1035e029426780a10286052c0ee879309be224c0478a048173114c095834908e6133c46791c303aa029202bc64d0a6a009c0678293052a087c01b82df0bb217742ef865b0aba1c8439286c10e461e8c3d988070e72532491a82f305ea0d242678283035e02843a8875301aa114c03d847101b602e4818805700060d2c1b4836305fe154c1198d150456347a06ac5d303a248d406992d527822722069c0411439033e32d86830fa61c849b6402785be177432d8639043e4db415185190e4a1c8c0d787b30e7253241798065060e116c9018026819b00944c8848912e9028e03f81e900a604e403d800d01460ea2000c15d0001032e7e88000819305ac0004037806e0002063c167000103161448d28818712ec25f8bd480c710643ba8c9280b70a2c9a9400f80b6003c03140b180f6286a056c0ad13e22a5a054c07f03d1026e06d847481230f7c03ac07b06aa4174024c425089100d60ee848913b1001601a8004807b3abc00240378cfe001200ec66b0009006e15580008007014c002801b20b201fc01b801d000632e46ea803d1cfe01241b385991dd610f403a40498186012203ac9d900fe244c4ae854d019d00f6002800120523d2402480c91d750076349801d13161a4c03f8025022a377201bc037007a34f4761800504661654165922d1d0500f6002905900063aec69a8233046239fc7518595245900de82c803d000634d400082a7006d000e03f86930006262a01ed05900fe143401e807d00863bdc732869300fe075c012404381d602a201ec69300fe41646ee8d3d1dee468470a4029854e000200dc6930052006c00ec2e71ded006e3498001054e001403f801d0b2a3a0c114922f044e02c4761801b04663e5469e401d85a200142ca8e831d5208bc1168d3d1d860d840739085003900a600082a9005100de0028e7f046608bc75d8ea30b2a48ba014c005008601fc349800105ce00dc01480c3028e05344c58cd908fe1174335836105a6070c062402985ce00946ea80f5009a3bac04880f30ef21df437286c9274206c404d8e350052363401e80751a6a03941004091800a114c22c84571de2)) (q (ReplayFast.packedGroup 6 0x2003c001000e002603f8086800f013c001807f000e1a0c0488c5b12fe0104013400580fe25240004003812a00140018006800b0104001800d13d6000c006809f0015000e020800106c20014004800f0022004c00180570cb6323c34b8801100a1ec43ce8937192629fa001c00106c2003c008801300fe412c1b4800306ce02540048015173a0fa45a7807706da005c2e88b9b00f2049200bc001012a29ec32f8369000a002434b87ff0f061ee4718926d01be2e6a00ac00106c200440098095000a0024649879b0f2a1af4784923500c2047456d4011812a00242868011143208f426a802500c60182008c0950066002402b823d13b600b40ee934914bd003e000807f06c20254002850d003a004426a8013001d004632d807f0021004e26784d301b600f2008c097191e251a007ca1913b601fc0144005809e001404a8acf0082005a002c005001e004402a8095005a2862008c04f0012276c04a823d00ae2e42007c04f00fe2402002c04f012a01040028019004100160278041012a1a4c0028b9100e22e52002c0090912025432f850d01220b7c01681dd2282134c0024001812a013c0078011003e01040238001002a004c010c07f1311005603f89948027171c03f804d123a008c4a140018022278c00880011432193c00f8041001e1a0c02884bd0026133c92d8021008a013c05a85c70b922f5a009c04f097a193c00a801323862a8c5674021809e1a0c050828505be2f7405a829e80271a0c042803115b5000600f8011000229ec02c8fbf10c90006027841908fe0044007802100022b3c2658683013900060008453003e01040298141001e1a4c16f877727823234009806d00b60292010c00108a6007c0208053028200440078adb11ca0b7c3bb93c1007e323400983fd00da2304052401f80820044023804f001e007c04880110d06008462d8b87004f02746304021802200844f1402594f6050422980828043007c008800f0042286402a80610479008600f8115001e0044048801f03ba122401b8693021e036ca0a802115b6197c16f9141099e11d4173805f04d50086341809109120774087808d000b013c06d81dd02822b3c32f82df2282133c002401f8022003c020807f003b013c0488081128626244ca85c700550066027807f0d2625044c68d7523810046000800f0022010400b89b90cb6015c2e3801922961f1c3e487a30f620a1c8b94019846208cc8a14017809e1a4c53c8ad314ca4702008c00f00020104008802d043e015c49b87b10f92279c2e391430466452a008c04f001e01040168b95003e2bca007c00f001a010452a400f800e02cc142800b801a26f481089d4800f013c006802f0c9e2e846398adf0996010464185c700e62cf2000c04101320044005850d001a01fc0038095001e085c11494250002497c6918d3b003233f4049806111e61454053400f8132004403f8095003a003c4a18995009a0a14691400f809e001c0058095001a0074012847b001e01fc00b8d75004e015c01a890f128e323c2898020804f003c00e80270022003403f8093124a0acc6874035806e01fc014865b012e133c269809a804b003403f8065009601740168048803b0044007800b0a1a01fc003803503d200e200cc099001e0292008c00d05ce001c005850d001a01fc0008041009e001c04a922f001e002c286800d00fe07645388cfd002e145428e8943132a266448e89890b8e3242007c00b0a1a003403f800705ce01f4000800f008633f428e91791a69003e03f800d0016143400382e70002348c020807f001e0034005850d000e000404a8037286e005c4a182851329003e006807f05ce002c2868007000201f404a8489006a019467e925f1e8a010c02086051a4634ec142800f00ae00ea005c04f001a01fc04a800b003a010400c801b004a0b9c4ba94371a26022c02f8d23045a0a145c78011170d017e006807f05ce0a2c0ec8088804b003417380950032006c006897500fe07a4102401b801a01fc4bf80a3127d0066005802500ea023c0338d79003643dc00c401b800e0074006809519ba08640a8801b03de09dca0a8ce7082e017c03d4019809e003403f800705ce04dc80e806f003201ec53280ad064633fc0a88cd680cf002c0128075011e02a403580ab037e019a055c0c119cd019e027800700d6007403f8095286e04dc80e806f077603046988067087a0022054c04f00d60104006807f012a496c27784f30b56181411480a9026e0eeca668d231a2608b468340a9801a02546768ce3002a015c04f408f80820a22044d01d0031017e027800d14ce299402f80ac80eb0304095800d05ce0292035c07f019500e610c801b07dd00960058453000e03cc3bc86e50049005e006807f012a00e4689805b0a36418c68780171a39009e006807f012a3384013804d043e243c4928061124233b4142900f19c50136006807f1286266416f891c804f003403f809519ce00e402d894327fe2652012c04f00fe010400e800d012a0b9c012802719ce50dc6898039128626544cc891d1312171c011c02324a20f9401f4027801a01fc01282e708a6001c09581b119e6013404790c1004d01362798129023d002e006807f000e0254005804105ce01ac012808900ea50ec0298ce719aa03d422c804d1a660d64698406b801a0b9c003806b0256) (q (ReplayFast.packedGroup 1 0xc0068a77171e02540208b8700d22e2a003c095000600240068a3b009e000c0038009001602443418041005a2b1404e8ac88017000c00d40098012) (ReplayFast.packedGroup 0 0x4002800280030da40004003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30712 : (runProg 6 (evenMask 217) (s30712,get4 s30712 0) p30712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h64 h84 h90 h91 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s30712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R Z5268 u22 22) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z2067 100),Z5771,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2874,(R Z7248 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4365 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1191,(R (R Z5441 u91 91) u96 96),Z1191,Z1191⟩,⟨Z2248,Z5866,Z2248,Z2248⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7535 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4778 u22 22) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z5540 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2448,Z6788,Z2448,Z2448⟩,Z3458⟩,⟨⟨(R u14 Z609 14),Z4885,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1903,(R Z5630 u96 96),Z1903,Z1903⟩,⟨Z2652,(R Z6992 u28 28),Z2652,Z2652⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5284 u22 22) u86 86),Z943,Z943⟩,⟨(R u121 Z2112 121),Z5790,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2933 57),(R Z7303 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4418 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5468 u91 91),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2310,(R Z6493 u28 28),Z2310,Z2310⟩,⟨Z3255,(R Z7596 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u90 Z480 90),(R Z4810 u91 91),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1720,(R Z5560 u93 93),Z1720,Z1720⟩,⟨(R Z2477 u64 64),(R Z6829 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3574⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4901,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1940,(R Z5646 u96 96),Z1940,Z1940⟩,⟨Z2720,Z7055,Z2720,Z2720⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4214 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),(R (R Z5300 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2157,Z5817,Z2157,Z2157⟩,⟨(R u121 Z2957 121),(R Z7413 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4566,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1436 90),(R Z5486 u91 91),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6713,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3339,Z7704,Z3339,Z3339⟩⟩,⟨⟨Z546,(R Z4832 u96 96),Z546,Z546⟩,⟨Z1755,(R Z5583 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6884,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1986 7),Z5723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2774 62),(R Z7097 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4251 u22 22) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5423 u91 91) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z5844,Z2212,Z2212⟩,⟨(R u57 Z3032 57),(R Z7457 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4686,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1566,(R Z5504 u91 91),Z1566,Z1566⟩,⟨Z2425,Z6751,Z2425,Z2425⟩,⟨Z3413,(R (R Z7759 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z578,Z4864,Z578,Z578⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5613 u96 96),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2630,Z6906,Z2630,Z2630⟩,Z3690⟩,⟨⟨Z791,(R (R (R Z5241 u22 22) u86 86) u96 96),Z791,Z791⟩,⟨(R u71 Z2022 71),Z5746,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z7193,Z2848,Z2848⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3918 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5272 u22 22) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2071,Z5776,Z2071,Z2071⟩,⟨Z2878,Z7257,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4372 u93 93) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5456 u91 91),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2255,Z5871,Z2255,Z2255⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7580,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4782 u22 22) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1675 1),(R Z5544 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2452,Z6799,Z2452,Z2452⟩,Z3501⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4889,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1914,(R Z5634 u96 96),Z1914,Z1914⟩,⟨Z2658,(R (R Z6997 u28 28) u108 108),Z2658,Z2658⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4036,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5288 u22 22) u86 86),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u121 Z2121 121),Z5800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2938 57),Z7344,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4440 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5472 u91 91),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2332,Z6515,Z2332,Z2332⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7623 u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4816 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1734 u36 36),(R Z5568 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6835 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5211 u22 22) u86 86) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1951,(R Z5652 u96 96),Z1951,Z1951⟩,⟨Z2735,Z7068,Z2735,Z2735⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4226 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5305 u22 22) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5822,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7434 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4578,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),(R Z5491 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),Z6732,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,(R Z7735 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z4836 u96 96),Z551,Z551⟩,⟨Z1765,(R Z5598 u96 96),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6888,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),Z5731,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2786 62),Z7119,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4320 u91 91) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5428 u91 91) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2232,Z5849,Z2232,Z2232⟩,⟨(R u121 Z3046 121),Z7490,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4722,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R Z5510 u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨Z2429,Z6759,Z2429,Z2429⟩,⟨Z3425,(R Z7767 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z586,Z4868,Z586,Z586⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5617 u96 96),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2635 u52 52),Z6923,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3706⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z5245 u22 22) u86 86) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z2044,Z5754,Z2044,Z2044⟩,⟨Z2853,Z7204,Z2853,Z2853⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3983 u22 22) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z899 90),(R (R Z5276 u22 22) u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z2075 100),Z5781,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7262,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4386 u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1235,(R Z5460 u91 91),Z1235,Z1235⟩,⟨(R Z2264 u36 36),Z6031,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7587,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z440,(R Z4802 u91 91),Z440,Z440⟩,⟨(R u65 Z1694 65),(R Z5549 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2458,(R Z6808 u28 28),Z2458,Z2458⟩,Z3515⟩,⟨⟨(R u14 Z654 14),Z4893,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1923,(R Z5638 u96 96),Z1923,Z1923⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7006,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4193 u22 22) u86 86) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R (R Z5292 u22 22) u86 86),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2131,Z5805,Z2131,Z2131⟩,⟨(R u57 Z2942 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4464 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1355,(R Z5476 u91 91),Z1355,Z1355⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6543 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3321,(R (R Z7693 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z515,(R Z4821 u93 93),Z515,Z515⟩,⟨(R u100 Z1741 100),(R Z5573 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6848,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3596⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5215 u22 22) u86 86) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5712,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2744,Z7073,Z2744,Z2744⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4234 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1075 u93 93),(R (R Z5309 u22 22) u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5830,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3018,(R Z7440 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),Z4610,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R Z5495 u91 91),Z1553,Z1553⟩,⟨Z2402,Z6737,Z2402,Z2402⟩,⟨Z3375,(R Z7740 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z559,Z4854,Z559,Z559⟩,⟨Z1791,(R Z5604 u96 96),Z1791,Z1791⟩,⟨(R Z2582 u52 52),Z6892,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3649⟩,⟨⟨Z758,(R (R (R Z5232 u22 22) u86 86) u93 93),Z758,Z758⟩,⟨(R u71 Z2007 71),Z5735,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2827,Z7137,Z2827,Z2827⟩,Z3833⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4334 u91 91),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u71 Z1167 71),(R (R Z5433 u91 91) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2236 u108 108),Z5855,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3058 121),(R Z7497 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z386,(R (R (R Z4769 u22 22) u86 86) u91 91),Z386,Z386⟩,⟨Z1614,(R (R Z5514 u93 93) u96 96),Z1614,Z1614⟩,⟨Z2433,(R Z6769 u28 28),Z2433,Z2433⟩,⟨Z3439,Z7777,Z3439,Z3439⟩⟩,⟨⟨(R Z595 u108 108),Z4874,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1879,(R Z5621 u96 96),Z1879,Z1879⟩,⟨(R u116 Z2643 116),Z6933,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3713⟩,⟨⟨Z811,(R (R Z5260 u22 22) u86 86),Z811,Z811⟩,⟨Z2054,Z5759,Z2054,Z2054⟩,⟨Z2860,(R Z7217 u28 28),Z2860,Z2860⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3997 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),(R (R Z5280 u22 22) u86 86),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u57 Z2086 57),Z5785,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2911 116),Z7294,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4404 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5464 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2295,Z6315,Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z7591 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4806 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1701 65),(R Z5555 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2465,Z6812,Z2465,Z2465⟩,Z3522⟩,⟨⟨(R u14 Z665 14),Z4897,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1931,(R Z5642 u96 96),Z1931,Z1931⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7044,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4199 u22 22) u86 86) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5296 u22 22) u86 86),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2147,Z5812,Z2147,Z2147⟩,⟨(R u57 Z2947 57),Z7398,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4534,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R Z5480 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),Z6581,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,Z7699,Z3328,Z3328⟩⟩,⟨⟨Z541,(R Z4827 u96 96),Z541,Z541⟩,⟨(R u100 Z1750 100),(R Z5578 u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2518 57),Z6853,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5219 u22 22) u86 86) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5716,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7084,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4246 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z5837,Z2198,Z2198⟩,⟨(R u57 Z3022 57),(R (R Z7449 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4646,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1557,(R Z5499 u91 91),Z1557,Z1557⟩,⟨Z2417,Z6743,Z2417,Z2417⟩,⟨Z3385,(R (R Z7750 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z573,Z4860,Z573,Z573⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5609 u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2602 116),Z6896,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3665⟩,⟨⟨(R u14 Z772 14),(R (R (R Z5237 u22 22) u86 86) u96 96),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u71 Z2016 71),Z5741,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z7142,Z2836,Z2836⟩,Z3854⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4350 u91 91),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u71 Z1174 71),(R (R Z5437 u91 91) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2240 u108 108),Z5860,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7518 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4774 u22 22) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5518 u93 93) u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2439,Z6782,Z2439,Z2439⟩,⟨Z3451,Z7788,Z3451,Z3451⟩⟩,⟨⟨Z599,Z4881,Z599,Z599⟩,⟨Z1897,(R Z5625 u96 96),Z1897,Z1897⟩,⟨(R u116 Z2647 116),(R Z6942 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3725⟩,⟨⟨(R u65 Z840 65),(R (R Z5264 u22 22) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2058,Z5766,Z2058,Z2058⟩,⟨Z2868,Z7240,Z2868,Z2868⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5269 u22 22) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z2068 100),Z5772,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2875,(R Z7250 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4366 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1199 20),(R (R Z5442 u91 91) u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2249,Z5867,Z2249,Z2249⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7557 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4779 u22 22) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1668 1),(R Z5541 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2449,(R Z6789 u108 108),Z2449,Z2449⟩,Z3469⟩,⟨⟨Z625,Z4886,Z625,Z625⟩,⟨Z1905,(R Z5631 u96 96),Z1905,Z1905⟩,⟨Z2655,(R Z6993 u28 28),Z2655,Z2655⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5285 u22 22) u86 86),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2115 121),Z5794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2935 57),(R Z7322 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4420 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5469 u91 91),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2316,(R Z6495 u28 28),Z2316,Z2316⟩,⟨Z3257,Z7600,Z3257,Z3257⟩⟩,⟨⟨Z481,(R Z4811 u91 91),Z481,Z481⟩,⟨Z1729,(R Z5564 u93 93),Z1729,Z1729⟩,⟨(R Z2478 u64 64),Z6830,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3575⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4902,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1942,(R Z5648 u96 96),Z1942,Z1942⟩,⟨Z2723,(R Z7058 u28 28),Z2723,Z2723⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4215 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u22 22),(R (R Z5301 u22 22) u86 86),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2159,Z5818,Z2159,Z2159⟩,⟨(R u121 Z2961 121),Z7415,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4568,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R Z5487 u91 91),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R u62 Z2360 62),Z6715,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,(R Z7723 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z547,(R Z4833 u96 96),Z547,Z547⟩,⟨Z1756,(R Z5584 u93 93),Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z6885,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1987 7),Z5726,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2777 62),Z7102,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4314 u91 91) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5424 u91 91) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2226,Z5845,Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z7458,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4698,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1571,(R Z5506 u91 91),Z1571,Z1571⟩,⟨Z2426,Z6753,Z2426,Z2426⟩,⟨Z3420,(R Z7760 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z580,Z4865,Z580,Z580⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5614 u96 96),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2632,Z6918,Z2632,Z2632⟩,Z3691⟩,⟨⟨Z802,(R (R (R Z5242 u22 22) u86 86) u96 96),Z802,Z802⟩,⟨(R u71 Z2023 71),Z5748,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2849,Z7197,Z2849,Z2849⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3922 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R Z5273 u22 22) u86 86),Z859,Z859⟩,⟨Z2072,Z5777,Z2072,Z2072⟩,⟨Z2882,Z7258,Z2882,Z2882⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5457 u91 91),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2258,Z5872,Z2258,Z2258⟩,⟨(R u62 Z3181 62),Z7581,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4783 u22 22) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1678 1),(R Z5545 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2453,Z6800,Z2453,Z2453⟩,Z3503⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4890,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1919,(R Z5635 u96 96),Z1919,Z1919⟩,⟨Z2659,Z7003,Z2659,Z2659⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z5289 u22 22) u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2125 121),Z5801,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),(R Z7353 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4441 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1328 90),(R Z5473 u91 91),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2334,(R Z6519 u108 108),Z2334,Z2334⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7627 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z493,(R Z4817 u93 93),Z493,Z493⟩,⟨(R Z1735 u36 36),(R Z5569 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6839 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3591⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5212 u22 22) u86 86) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1954,Z5709,Z1954,Z1954⟩,⟨Z2738,Z7069,Z2738,Z2738⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4227 u22 22) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),(R (R Z5306 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5823,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7436,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4582,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1470 u30 30),(R Z5492 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6733,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3359,(R Z7736 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z553,(R Z4837 u96 96),Z553,Z553⟩,⟨(R Z1787 u36 36),(R Z5600 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1995 7),Z5732,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2789 62),(R Z7124 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4330 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5429 u91 91) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2233,Z5850,Z2233,Z2233⟩,⟨(R u121 Z3047 121),(R Z7491 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4726,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5511 u93 93) u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2430,(R Z6760 u108 108),Z2430,Z2430⟩,⟨Z3427,Z7771,Z3427,Z3427⟩⟩,⟨⟨Z589,Z4869,Z589,Z589⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5618 u96 96),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2637 u52 52),Z6927,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3707⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5246 u22 22) u86 86) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2050,Z5755,Z2050,Z2050⟩,⟨Z2854,Z7210,Z2854,Z2854⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3990 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z910 90),(R (R Z5277 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2076,Z5782,Z2076,Z2076⟩,⟨(R (R Z2903 u52 52) u64 64),Z7267,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4392 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5461 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u36 36),Z6173,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3211,(R Z7588 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z447 14),(R Z4803 u91 91),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u65 Z1695 65),(R Z5550 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6809,Z2459,Z2459⟩,Z3517⟩,⟨⟨(R u14 Z656 14),Z4894,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1924,(R Z5639 u96 96),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7038,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3757⟩⟩,⟨⟨⟨Z35,(R (R (R Z4194 u22 22) u86 86) u91 91),Z35,Z35⟩,⟨(R u20 Z982 20),(R (R Z5293 u22 22) u86 86),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2136,Z5806,Z2136,Z2136⟩,⟨(R u57 Z2943 57),Z7364,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4468 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5477 u91 91),Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6553 u28 28) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3323,(R Z7694 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z518,(R Z4823 u93 93),Z518,Z518⟩,⟨Z1743,(R Z5574 u93 93),Z1743,Z1743⟩,⟨Z2507,Z6849,Z2507,Z2507⟩,Z3613⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5216 u22 22) u86 86) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1973 u118 118),Z5713,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2757,Z7077,Z2757,Z2757⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4235 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5310 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨(R u57 Z3019 57),(R Z7444 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4614,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1554,(R Z5496 u91 91),Z1554,Z1554⟩,⟨Z2404,(R Z6738 u28 28),Z2404,Z2404⟩,⟨Z3380,(R Z7742 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z561,Z4855,Z561,Z561⟩,⟨(R u100 Z1799 100),(R Z5606 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2584 u52 52),Z6893,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3651⟩,⟨⟨(R u14 Z761 14),(R (R (R Z5233 u22 22) u86 86) u93 93),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u71 Z2010 71),Z5736,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2830,Z7139,Z2830,Z2830⟩,Z3835⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4336 u91 91),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1169 71),(R (R Z5434 u91 91) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2237 u108 108),Z5856,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3069 u91 91),(R Z7512 u28 28),(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z387,(R (R (R Z4770 u22 22) u86 86) u93 93),Z387,Z387⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5515 u93 93) u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2434,Z6770,Z2434,Z2434⟩,⟨Z3443,(R Z7778 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z596 u108 108),Z4875,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1885,(R Z5622 u96 96),Z1885,Z1885⟩,⟨(R u116 Z2644 116),Z6935,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3715⟩,⟨⟨(R u1 Z814 1),(R (R Z5261 u22 22) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2055 u36 36),Z5760,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2862,Z7222,Z2862,Z2862⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R (R Z5281 u22 22) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u57 Z2089 57),Z5786,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,Z7296,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z304 7),(R Z4406 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5465 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2297,Z6407,Z2297,Z2297⟩,⟨(R Z3234 u64 64),(R Z7592 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4807 u91 91),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u65 Z1703 65),(R Z5557 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2467,(R Z6814 u108 108),Z2467,Z2467⟩,Z3524⟩,⟨⟨(R u14 Z667 14),Z4898,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1934,(R Z5643 u96 96),Z1934,Z1934⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7048,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4202 u22 22) u86 86) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5297 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2149,Z5814,Z2149,Z2149⟩,⟨(R u57 Z2948 57),Z7400,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4542,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R Z5481 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),Z6589,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,Z7700,Z3333,Z3333⟩⟩,⟨⟨(R Z543 u91 91),(R Z4828 u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u100 Z1752 100),(R Z5579 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2522 57),Z6855,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3617⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5220 u22 22) u86 86) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1977,Z5718,Z1977,Z1977⟩,⟨(R (R Z2767 u118 118) u125 125),Z7086,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3805⟩⟩,⟨⟨⟨Z87,(R (R Z4247 u22 22) u86 86),Z87,Z87⟩,⟨(R u7 Z1139 7),(R (R Z5420 u91 91) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2200,Z5838,Z2200,Z2200⟩,⟨(R u57 Z3029 57),(R Z7450 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4649,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1558,(R Z5500 u91 91),Z1558,Z1558⟩,⟨Z2420,(R Z6744 u108 108),Z2420,Z2420⟩,⟨Z3386,(R Z7751 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z574,Z4861,Z574,Z574⟩,⟨(R u100 Z1848 100),(R Z5610 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6897 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3670⟩,⟨⟨(R u14 Z774 14),(R (R (R Z5238 u22 22) u86 86) u96 96),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u71 Z2018 71),Z5742,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2838,Z7158,Z2838,Z2838⟩,Z3858⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4358 u91 91),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z5438 u91 91) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,Z5862,Z2243,Z2243⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7522 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4775 u22 22) u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5519 u93 93) u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2440,(R Z6783 u28 28),Z2440,Z2440⟩,⟨Z3452,(R Z7791 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z602 14),Z4882,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1898,(R Z5626 u96 96),Z1898,Z1898⟩,⟨(R u116 Z2648 116),(R Z6961 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3727⟩,⟨⟨(R u65 Z843 65),(R (R Z5265 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2059,Z5767,Z2059,Z2059⟩,⟨Z2869,Z7241,Z2869,Z2869⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5270 u22 22) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z2069 100),Z5774,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2876,(R (R Z7253 u28 28) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4367 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1200 20),(R Z5454 u91 91),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2252,Z5868,Z2252,Z2252⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4780 u22 22) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z5542 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2450,(R Z6796 u28 28),Z2450,Z2450⟩,Z3471⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4887,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1909,(R Z5632 u96 96),Z1909,Z1909⟩,⟨Z2656,(R Z6995 u28 28),Z2656,Z2656⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z5286 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),Z5796,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2936 57),Z7334,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4432 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1322 90),(R Z5470 u91 91),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2318,Z6497,Z2318,Z2318⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7601 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4812 u91 91),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1732,(R Z5565 u93 93),Z1732,Z1732⟩,⟨(R Z2480 u64 64),Z6832,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3577⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R (R (R Z5208 u22 22) u86 86) u91 91) u93 93),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1943,(R Z5650 u96 96),Z1943,Z1943⟩,⟨Z2726,Z7059,Z2726,Z2726⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4216 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,(R (R Z5302 u22 22) u86 86),Z1049,Z1049⟩,⟨Z2161,Z5819,Z2161,Z2161⟩,⟨(R u121 Z2962 121),Z7418,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4570,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,(R Z5488 u91 91),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z6716,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,(R Z7733 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z548,(R Z4834 u96 96),Z548,Z548⟩,⟨Z1758,(R Z5585 u93 93),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6886,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5226 u22 22) u86 86) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),Z5727,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),(R Z7103 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4316 u91 91) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5425 u91 91) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2228,Z5846,Z2228,Z2228⟩,⟨(R u57 Z3034 57),(R Z7479 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4700,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z5507 u91 91),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨Z2427,(R Z6754 u28 28),Z2427,Z2427⟩,⟨Z3422,(R (R Z7763 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z583,Z4866,Z583,Z583⟩,⟨(R u100 Z1857 100),(R Z5615 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2633,Z6919,Z2633,Z2633⟩,Z3692⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5243 u22 22) u86 86) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2030,Z5749,Z2030,Z2030⟩,⟨Z2851,(R Z7198 u108 108),Z2851,Z2851⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3935,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5274 u22 22) u86 86),Z864,Z864⟩,⟨(R u100 Z2073 100),Z5778,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2888,Z7260,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4382 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5458 u91 91),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2261,Z5987,Z2261,Z2261⟩,⟨(R u62 Z3188 62),Z7582,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4799 u91 91) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5546 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6802 u108 108),Z2454,Z2454⟩,Z3505⟩,⟨⟨(R Z651 u93 93),Z4891,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1920,(R Z5636 u96 96),Z1920,Z1920⟩,⟨Z2665,Z7004,Z2665,Z2665⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R (R Z5290 u22 22) u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2126 121),Z5802,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),(R Z7354 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4444 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5474 u91 91),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2336,(R Z6533 u28 28),Z2336,Z2336⟩,⟨(R Z3263 u125 125),(R Z7688 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z503,(R Z4818 u93 93),Z503,Z503⟩,⟨(R u100 Z1739 100),(R Z5570 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6844 u28 28) u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3593⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5213 u22 22) u86 86) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨Z2740,Z7071,Z2740,Z2740⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4230 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5307 u22 22) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5826,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7437,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4586,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1471 u30 30),(R Z5493 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6734,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3372,(R (R Z7737 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z555,Z4850,Z555,Z555⟩,⟨(R Z1788 u36 36),(R Z5601 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2579,Z6890,Z2579,Z2579⟩,Z3645⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5230 u22 22) u86 86) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1996 7),Z5733,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,(R Z7128 u28 28),Z2825,Z2825⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4332 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5430 u91 91) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2234,Z5852,Z2234,Z2234⟩,⟨(R u121 Z3055 121),Z7494,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4730,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5512 u93 93) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2431,Z6763,Z2431,Z2431⟩,⟨Z3428,(R Z7772 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z593,Z4872,Z593,Z593⟩,⟨Z1871,(R Z5619 u96 96),Z1871,Z1871⟩,⟨(R u116 Z2640 116),(R Z6928 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3708⟩,⟨⟨(R Z809 u96 96),(R (R Z5258 u22 22) u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z2052 u36 36),Z5757,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2855,(R Z7211 u108 108),Z2855,Z2855⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3992 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5278 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2080,Z5783,Z2080,Z2080⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7283 u108 108),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4396 u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u57 Z1250 57),(R Z5462 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2267 u36 36),Z6307,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3231,(R Z7589 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u14 Z453 14),(R Z4804 u91 91),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1698 65),(R Z5552 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6810,Z2461,Z2461⟩,Z3519⟩,⟨⟨(R u14 Z657 14),Z4895,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1925,(R Z5640 u96 96),Z1925,Z1925⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7040,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4195 u22 22) u86 86) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5294 u22 22) u86 86),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2138,Z5809,Z2138,Z2138⟩,⟨(R u57 Z2945 57),Z7365,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4514,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1362 u28 28),(R Z5478 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6555 u28 28) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3326,(R Z7696 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z519,(R Z4824 u93 93),Z519,Z519⟩,⟨Z1746,(R Z5575 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6851,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5217 u22 22) u86 86) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5714,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2758,(R Z7078 u108 108),Z2758,Z2758⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4240 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R Z5311 u22 22) u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5835,Z2194,Z2194⟩,⟨(R u57 Z3020 57),(R Z7446 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4642,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1555,(R Z5497 u91 91),Z1555,Z1555⟩,⟨Z2407,Z6739,Z2407,Z2407⟩,⟨Z3382,(R Z7743 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z564,Z4857,Z564,Z564⟩,⟨Z1817,(R Z5607 u96 96),Z1817,Z1817⟩,⟨Z2585,Z6894,Z2585,Z2585⟩,Z3661⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5234 u22 22) u86 86) u93 93),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u71 Z2012 71),Z5737,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2832,Z7140,Z2832,Z2832⟩,Z3837⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4340 u91 91),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1171 71),(R (R Z5435 u91 91) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2238 u108 108),Z5858,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z7515,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4771 u22 22) u86 86) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5516 u93 93) u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6779,Z2435,Z2435⟩,⟨Z3446,Z7779,Z3446,Z3446⟩⟩,⟨⟨(R Z597 u108 108),Z4876,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1893,(R Z5623 u96 96),Z1893,Z1893⟩,⟨(R u116 Z2645 116),(R Z6936 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3716⟩,⟨⟨(R u1 Z817 1),(R (R Z5262 u22 22) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2056 u36 36),Z5761,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2865,(R Z7223 u108 108),Z2865,Z2865⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z924 20),(R (R Z5282 u22 22) u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u57 Z2095 57),Z5787,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2923 116),(R Z7297 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4414 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5466 u91 91),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2302,(R Z6409 u28 28),Z2302,Z2302⟩,⟨(R Z3235 u64 64),(R (R Z7593 u28 28) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z470,(R Z4808 u91 91),Z470,Z470⟩,⟨(R u65 Z1704 65),(R Z5558 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z6817,Z2472,Z2472⟩,Z3525⟩,⟨⟨(R u14 Z670 14),Z4899,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1937,(R Z5644 u96 96),Z1937,Z1937⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7049 u108 108),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4203 u22 22) u86 86) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,(R (R Z5298 u22 22) u86 86),Z1041,Z1041⟩,⟨Z2151,Z5815,Z2151,Z2151⟩,⟨(R u121 Z2955 121),(R Z7407 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4552,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1366 u28 28),(R Z5482 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2354 62),(R Z6675 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,(R Z7701 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z544 u91 91),(R Z4829 u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u100 Z1753 100),(R Z5580 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2538 121),(R Z6874 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3618⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5221 u22 22) u86 86) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1981 7),Z5719,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7090,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3806⟩⟩,⟨⟨⟨Z88,(R (R Z4248 u22 22) u86 86),Z88,Z88⟩,⟨(R u7 Z1141 7),(R (R Z5421 u91 91) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2206,Z5841,Z2206,Z2206⟩,⟨(R u57 Z3030 57),(R Z7452 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4674,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1559,(R Z5501 u91 91),Z1559,Z1559⟩,⟨Z2422,Z6749,Z2422,Z2422⟩,⟨Z3388,(R Z7754 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z575,Z4862,Z575,Z575⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5611 u96 96),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2613,Z6898,Z2613,Z2613⟩,Z3677⟩,⟨⟨Z777,(R (R (R Z5239 u22 22) u86 86) u96 96),Z777,Z777⟩,⟨(R u71 Z2019 71),Z5744,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2842,(R Z7163 u108 108),Z2842,Z2842⟩,Z3859⟩⟩,⟨⟨⟨Z194,(R Z4361 u91 91),Z194,Z194⟩,⟨Z1182,(R (R Z5439 u91 91) u96 96),Z1182,Z1182⟩,⟨Z2245,Z5864,Z2245,Z2245⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7527 u28 28) u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4776 u22 22) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,(R Z5534 u93 93),Z1659,Z1659⟩,⟨Z2441,Z6784,Z2441,Z2441⟩,⟨Z3454,(R Z7823 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z603 14),Z4883,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1900,(R Z5628 u96 96),Z1900,Z1900⟩,⟨(R u116 Z2649 116),(R Z6982 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3729⟩,⟨⟨(R u65 Z845 65),(R (R Z5266 u22 22) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z2061 100),Z5768,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2872,Z7243,Z2872,Z2872⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5271 u22 22) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2070,Z5775,Z2070,Z2070⟩,⟨Z2877,(R Z7256 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4368 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5455 u91 91),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2254,Z5869,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4781 u22 22) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1674 1),(R Z5543 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2451,Z6797,Z2451,Z2451⟩,Z3472⟩,⟨⟨(R Z647 u78 78),Z4888,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1911,(R Z5633 u96 96),Z1911,Z1911⟩,⟨Z2657,(R Z6996 u28 28),Z2657,Z2657⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5287 u22 22) u86 86),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2119 121),Z5799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2937 57),(R Z7343 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4434 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5471 u91 91),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2320,Z6513,Z2320,Z2320⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7614 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4813 u93 93) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1733 u36 36),(R Z5566 u93 93),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2489,Z6833,Z2489,Z2489⟩,Z3579⟩,⟨⟨Z705,(R (R (R (R Z5209 u22 22) u86 86) u91 91) u96 96),Z705,Z705⟩,⟨Z1949,(R Z5651 u96 96),Z1949,Z1949⟩,⟨Z2729,(R Z7064 u108 108),Z2729,Z2729⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4223 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1062,(R (R Z5304 u22 22) u86 86),Z1062,Z1062⟩,⟨Z2171,Z5821,Z2171,Z2171⟩,⟨(R u121 Z2963 121),(R Z7419 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,Z4574,Z334,Z334⟩,⟨Z1464,(R Z5489 u91 91),Z1464,Z1464⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6731,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3353,(R Z7734 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z550,(R Z4835 u96 96),Z550,Z550⟩,⟨Z1763,(R Z5586 u93 93),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6887,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1992 7),Z5730,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),(R Z7118 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4318 u91 91) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5426 u91 91) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2230,Z5848,Z2230,Z2230⟩,⟨(R u121 Z3045 121),(R Z7483 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4702,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z5508 u91 91),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2428,Z6755,Z2428,Z2428⟩,⟨Z3424,(R (R Z7765 u28 28) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z584,Z4867,Z584,Z584⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5616 u96 96),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2634 u52 52),(R Z6922 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3696⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5244 u22 22) u86 86) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2038,Z5750,Z2038,Z2038⟩,⟨Z2852,Z7202,Z2852,Z2852⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3982 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z868 20),(R (R Z5275 u22 22) u86 86),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z2074 100),Z5780,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7261 u108 108),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4384 u93 93),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5459 u91 91),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2263 u36 36),Z6029,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u62 Z3191 62),(R Z7584 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,(R (R Z4800 u91 91) u96 96),Z436,Z436⟩,⟨(R u65 Z1692 65),(R Z5548 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,Z6807,Z2455,Z2455⟩,Z3512⟩,⟨⟨(R u14 Z653 14),Z4892,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1921,(R Z5637 u96 96),Z1921,Z1921⟩,⟨(R u116 Z2693 116),(R Z7005 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4046,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),(R (R Z5291 u22 22) u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2128 121),Z5804,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2941 57),(R Z7356 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4460 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5475 u91 91),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2339,(R Z6535 u28 28),Z2339,Z2339⟩,⟨Z3319,(R Z7692 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z514,(R Z4819 u93 93),Z514,Z514⟩,⟨(R u100 Z1740 100),(R Z5571 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6845 u28 28),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3595⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5214 u22 22) u86 86) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1963,Z5711,Z1963,Z1963⟩,⟨Z2741,(R Z7072 u28 28),Z2741,Z2741⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4232 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5308 u22 22) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5827,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7439,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4595,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u30 30),(R Z5494 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3373,(R Z7738 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z557,Z4852,Z557,Z557⟩,⟨(R Z1790 u36 36),(R Z5603 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2581 u52 52),(R Z6891 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3647⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1997 7),Z5734,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,(R (R Z7133 u28 28) u108 108),Z2826,Z2826⟩,Z3832⟩⟩,⟨⟨⟨Z141,(R Z4333 u91 91),Z141,Z141⟩,⟨(R u71 Z1165 71),(R (R Z5432 u91 91) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2235,Z5854,Z2235,Z2235⟩,⟨(R u121 Z3056 121),Z7495,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4732,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R Z5513 u93 93) u96 96),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2432,Z6764,Z2432,Z2432⟩,⟨Z3430,Z7773,Z3430,Z3430⟩⟩,⟨⟨(R Z594 u108 108),Z4873,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1874,(R Z5620 u96 96),Z1874,Z1874⟩,⟨(R u116 Z2642 116),Z6932,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3710⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5259 u22 22) u86 86),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z2053 u36 36),Z5758,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2859,Z7216,Z2859,Z2859⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5279 u22 22) u86 86),Z917,Z917⟩,⟨Z2083,Z5784,Z2083,Z2083⟩,⟨(R u116 Z2910 116),Z7293,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4400 u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u57 Z1251 57),(R Z5463 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2268 u36 36),(R Z6309 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R Z3232 u64 64),(R Z7590 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4805 u91 91),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u65 Z1700 65),(R Z5553 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z6811,Z2463,Z2463⟩,Z3521⟩,⟨⟨(R u14 Z663 14),Z4896,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1928,(R Z5641 u96 96),Z1928,Z1928⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z7043 u28 28),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4198 u22 22) u86 86) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5295 u22 22) u86 86),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2141,Z5810,Z2141,Z2141⟩,⟨(R u57 Z2946 57),Z7367,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4530,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5479 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6567 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3327,Z7697,Z3327,Z3327⟩⟩,⟨⟨(R Z540 u91 91),(R Z4825 u93 93),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u100 Z1749 100),(R Z5576 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),(R Z6852 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5218 u22 22) u86 86) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5715,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2761,Z7082,Z2761,Z2761⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4244 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5312 u22 22) u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z5836,Z2196,Z2196⟩,⟨(R u57 Z3021 57),(R Z7447 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4644,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1556,(R Z5498 u91 91),Z1556,Z1556⟩,⟨Z2413,Z6740,Z2413,Z2413⟩,⟨Z3384,(R Z7745 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z569 u28 28),Z4859,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u100 Z1845 100),(R Z5608 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2586 u52 52),Z6895,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3663⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5236 u22 22) u86 86) u96 96),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u71 Z2013 71),Z5738,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2834,(R Z7141 u108 108),Z2834,Z2834⟩,Z3839⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4344 u91 91),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u71 Z1172 71),(R (R Z5436 u91 91) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2239 u108 108),Z5859,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7516,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4773 u22 22) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5517 u93 93) u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2437,Z6780,Z2437,Z2437⟩,⟨Z3447,(R Z7787 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R Z598 u108 108),Z4879,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1894,(R Z5624 u96 96),Z1894,Z1894⟩,⟨(R u116 Z2646 116),Z6937,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3722⟩,⟨⟨(R u1 Z823 1),(R (R Z5263 u22 22) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z2057 100),Z5762,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2866,(R Z7238 u28 28),Z2866,Z2866⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z926 20),(R (R Z5283 u22 22) u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2105,Z5788,Z2105,Z2105⟩,⟨(R (R Z2928 u118 118) u128 128),Z7298,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4416 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1316 90),(R Z5467 u91 91),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2308,(R Z6411 u28 28),Z2308,Z2308⟩,⟨Z3254,(R Z7594 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u90 Z476 90),(R Z4809 u91 91),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1712,(R Z5559 u93 93),Z1712,Z1712⟩,⟨(R Z2475 u64 64),Z6821,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3572⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4900,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1939,(R Z5645 u96 96),Z1939,Z1939⟩,⟨Z2719,Z7054,Z2719,Z2719⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4204 u22 22) u86 86) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u22 22),(R (R Z5299 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2154,Z5816,Z2154,Z2154⟩,⟨(R u121 Z2956 121),Z7412,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4563,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1367,(R Z5485 u91 91),Z1367,Z1367⟩,⟨(R u62 Z2356 62),(R Z6699 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,Z7702,Z3337,Z3337⟩⟩,⟨⟨(R Z545 u91 91),(R Z4831 u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u100 Z1754 100),(R Z5582 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2541 121),(R Z6880 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1984 7),Z5722,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7096,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4249 u22 22) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5422 u91 91) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z5842,Z2207,Z2207⟩,⟨(R u57 Z3031 57),Z7456,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4682,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1560,(R Z5502 u91 91),Z1560,Z1560⟩,⟨Z2423,Z6750,Z2423,Z2423⟩,⟨Z3390,(R Z7756 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z577,Z4863,Z577,Z577⟩,⟨(R u100 Z1851 100),(R Z5612 u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2629,Z6900,Z2629,Z2629⟩,Z3689⟩,⟨⟨Z783,(R (R (R Z5240 u22 22) u86 86) u96 96),Z783,Z783⟩,⟨(R u71 Z2021 71),Z5745,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2843,(R Z7192 u28 28),Z2843,Z2843⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4364 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),(R (R Z5440 u91 91) u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2246,Z5865,Z2246,Z2246⟩,⟨(R u116 Z3106 116),Z7534,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4777 u22 22) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z5536 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,Z6785,Z2443,Z2443⟩,⟨Z3456,(R Z7845 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z605 14),Z4884,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1902,(R Z5629 u96 96),Z1902,Z1902⟩,⟨Z2651,Z6983,Z2651,Z2651⟩,Z3732⟩,⟨⟨(R u65 Z847 65),(R (R Z5267 u22 22) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z2062 100),Z5770,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2873,(R Z7244 u108 108),Z2873,Z2873⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30712 ok30712)
