import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s10706 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 14564253833) (lf 954863185621057590) (lf 77978150488493595035746308)) (node (lf 10134659219) (lf 1777753) (lf 8633886968994110799916) (lf 10134659219)) (node (lf 121506572181645) (lf 56631493189671) (lf 1053954470105088076) (lf 121506572181645)) (node (lf 12550840499) (lf 3391797) (lf 8781650082664010203198) (lf 12550840499))) (node (node (lf 10000375941) (lf 936861435992506508) (lf 9329049700) (lf 10000375941)) (node (lf 99516339626131) (lf 15101272277) (lf 963864885774172204) (lf 99516339626131)) (node (lf 123156108116112) (lf 62129856929895) (lf 1008923970986836054) (lf 123156108116112)) (node (lf 1107989974220161174) (lf 3514795) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 221195) (lf 1008921229322190992) (lf 810731502521712664) (lf 221195)) (node (lf 1237015) (lf 15101304989) (lf 954862083760619572) (lf 1237015)) (node (lf 810742502000967812) (lf 1108019663920054450) (lf 8456700006) (lf 810742502000967812)) (node (lf 8523341883) (lf 3359103) (lf 8523341883) (lf 8523341883))) (node (node (lf 1433745) (lf 121510599237781) (lf 8265105198911463276568) (lf 1433745)) (node (lf 5972893705) (lf 123710025179297) (lf 837769592960401462) (lf 5972893705)) (node (lf 1417261) (lf 17181868252) (lf 7969849206241004863510) (lf 1417261)) (node (lf 15235342531) (lf 963856091224653852) (lf 15235342531) (lf 15235342531)))) (node (node (node (lf 1597573) (lf 1777873) (lf 100064618741814) (lf 1597573)) (node (lf 10403111059) (lf 66526963769431) (lf 8633895976193365557292) (lf 10403111059)) (node (lf 2214846487) (lf 130857655943338) (lf 112158240014412) (lf 2214846487)) (node (lf 12282388643) (lf 3375445) (lf 12282388643) (lf 12282388643))) (node (node (lf 1105927) (lf 5436465223) (lf 9329115236) (lf 1105927)) (node (lf 117108525703317) (lf 14966939803) (lf 94565517000748) (lf 117108525703317)) (node (lf 11476967587) (lf 16040935630) (lf 117655798054998) (lf 11476967587)) (node (lf 8120623157) (lf 3391859) (lf 8120623157) (lf 8120623157))) (node (node (lf 1663115) (lf 1745107) (lf 8633895965198249279512) (lf 1663115)) (node (lf 118209782145171) (lf 1826911) (lf 963869283149594676) (lf 118209782145171)) (node (lf 1368229) (lf 8523817079) (lf 5903633718300100444168) (lf 1368229)) (node (lf 69823216705591) (lf 3506559) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1433735) (lf 9003002017000365523092) (lf 1008889886126374936) (lf 1433735)) (node (lf 972861642219094152) (lf 141302345375905) (lf 1053942375477182518) (lf 972861642219094152)) (node (lf 96768634421388) (lf 2105568) (lf 8781505950983259668512) (lf 96768634421388)) (node (lf 1613893) (lf 954857688062918700) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597579) (lf 129206375243971) (lf 963886877550231636) (lf 1597579)) (node (lf 1220629) (lf 53332287332377) (lf 918828888695078956) (lf 1220629)) (node (lf 6509830169) (lf 876621) (lf 963886876006727764) (lf 6509830169)) (node (lf 1387137825643986964) (lf 3539285) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 1368199) (lf 14966972619) (lf 9329115248) (lf 1368199)) (node (lf 99516339626117) (lf 120960373571738) (lf 94566053969964) (lf 99516339626117)) (node (lf 8338730055520019054755) (lf 679987) (lf 123153356292192) (lf 8338730055520019054755)) (node (lf 991285) (lf 3375481) (lf 991285) (lf 991285))) (node (node (lf 112711552868493) (lf 14430134467) (lf 837753102030815256) (lf 112711552868493)) (node (lf 1253401) (lf 15101321423) (lf 98962892423220) (lf 1253401)) (node (lf 96768164659336) (lf 8523800663) (lf 7969714090555602108424) (lf 96768164659336)) (node (lf 12819284142) (lf 819738704125280280) (lf 12819284142) (lf 12819284142))) (node (node (lf 1140957193) (lf 103367511432038939215151174) (lf 83570937593880) (lf 1140957193)) (node (lf 102814874558611) (lf 6913040483) (lf 1053942375879884854) (lf 102814874558611)) (node (lf 16040452267) (lf 3211529) (lf 8781505954281794551846) (lf 16040452267)) (node (lf 117111747289283) (lf 819754097288069172) (lf 117111747289283) (lf 117111747289283)))) (node (node (node (lf 7158066364012550996100) (lf 1679437) (lf 1008923973335646294) (lf 7158066364012550996100)) (node (lf 46732801122309) (lf 119311441764505) (lf 954857685714108460) (lf 46732801122309)) (node (lf 123705863905425) (lf 925741) (lf 1008922872817385556) (lf 123705863905425)) (node (lf 1098977826827436180) (lf 3211615) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 1122437) (lf 12396716465226540220432) (lf 7895981166252251250712) (lf 1122437)) (node (lf 7822122132367603810436) (lf 1810637) (lf 918833286741590068) (lf 7822122132367603810436)) (node (lf 99517413499043) (lf 2023603) (lf 8053981284) (lf 99517413499043)) (node (lf 104466155454618) (lf 3506553) (lf 104466155454618) (lf 104466155454618))) (node (node (lf 7526974222789667537028) (lf 46734814781461) (lf 8265096191712208519192) (lf 7526974222789667537028)) (node (lf 1677910025) (lf 1843297) (lf 98964503035956) (lf 1677910025)) (node (lf 6862972516324592599178) (lf 206716307161176) (lf 8781505944386189901844) (lf 6862972516324592599178)) (node (lf 14161584323) (lf 83571944226840) (lf 14161584323) (lf 14161584323))) (node (node (lf 14027071633) (lf 8191327264458147414166) (lf 810733701544968220) (lf 14027071633)) (node (lf 1279039888305586188) (lf 15772442787) (lf 102262635266106) (lf 1279039888305586188)) (node (lf 11879686289) (lf 3277079) (lf 7969903271426765963326) (lf 11879686289)) (node (lf 56630687883331) (lf 98965107015732) (lf 56630687883331) (lf 56630687883331))))) (node (node (node (node (lf 1106053) (lf 1712325) (lf 1008906381149601846) (lf 1106053)) (node (lf 10403094675) (lf 53332287348821) (lf 810742498443296812) (lf 10403094675)) (node (lf 990879889489084556) (lf 61029808136231) (lf 112157703045196) (lf 990879889489084556)) (node (lf 12148170915) (lf 3547567) (lf 8191327255104513048646) (lf 12148170915))) (node (node (lf 11074183301) (lf 990906280989769868) (lf 8053882887) (lf 11074183301)) (node (lf 117110136283283) (lf 14564368537) (lf 963864886311043116) (lf 117110136283283)) (node (lf 123156108083344) (lf 69826572574827) (lf 1008923971792142422) (lf 123156108083344)) (node (lf 1107986125593821334) (lf 3391845) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1155211) (lf 1728595) (lf 810731503327019032) (lf 1155211)) (node (lf 84022336846697872777953286) (lf 14832804045) (lf 954862084565925940) (lf 84022336846697872777953286)) (node (lf 12282290339) (lf 2007253) (lf 128650914431082) (lf 12282290339)) (node (lf 8523341879) (lf 3383707) (lf 8523341879) (lf 8523341879))) (node (node (lf 1695889) (lf 9003002018649834406084) (lf 963853889852588056) (lf 1695889)) (node (lf 88520954929301) (lf 123709890961569) (lf 837769594302578742) (lf 88520954929301)) (node (lf 96768634470564) (lf 1720444884563640414) (lf 8781505945485701529622) (lf 96768634470564)) (node (lf 14161633475) (lf 85770967646236) (lf 14161633475) (lf 14161633475)))) (node (node (node (lf 1204359) (lf 14564335753) (lf 100064618807350) (lf 1204359)) (node (lf 12013723795) (lf 53332287348761) (lf 819749697698054188) (lf 12013723795)) (node (lf 6375596059) (lf 129207784521898) (lf 112158642667596) (lf 6375596059)) (node (lf 12282388627) (lf 3391829) (lf 12282388627) (lf 12282388627))) (node (node (lf 73735) (lf 7449747535) (lf 9060728932) (lf 73735)) (node (lf 99516071190661) (lf 122060556353738) (lf 94566053871660) (lf 99516071190661)) (node (lf 11476983971) (lf 16040935598) (lf 117656200724566) (lf 11476983971)) (node (lf 450585) (lf 3424627) (lf 450585) (lf 450585))) (node (node (lf 1155085) (lf 14295916739) (lf 819738702581776408) (lf 1155085)) (node (lf 819738705199775878) (lf 69825498701911) (lf 963869283820683316) (lf 819738705199775878)) (node (lf 1450151) (lf 8121147495) (lf 7010438362724686807048) (lf 1450151)) (node (lf 105015911309487) (lf 9060679691) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 1695879) (lf 9003002018649834291348) (lf 1008889886931681304) (lf 1695879)) (node (lf 972865490711134344) (lf 9445746397716005191888) (lf 100063075139638) (lf 972865490711134344)) (node (lf 12819243183) (lf 3162371) (lf 8191327234213792120864) (lf 12819243183)) (node (lf 11953940561512599404548) (lf 963864887317676076) (lf 11953940561512599404548) (lf 11953940561512599404548)))) (node (node (node (lf 1335443) (lf 15772262603) (lf 1008922873824018516) (lf 1335443)) (node (lf 46732801122323) (lf 66526426865689) (lf 8633995055385167888428) (lf 46732801122323)) (node (lf 6509830161) (lf 876589) (lf 963886876543598676) (lf 6509830161)) (node (lf 99517816152213) (lf 3408215) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 1630343) (lf 16040714439) (lf 9060728944) (lf 1630343)) (node (lf 117110136348821) (lf 122059885199514) (lf 819754094939258932) (lf 117110136348821)) (node (lf 10773132750418740527108) (lf 1666396739890462770) (lf 8053899364) (lf 10773132750418740527108)) (node (lf 991257) (lf 3408249) (lf 991257) (lf 991257))) (node (node (lf 112711552835717) (lf 14430134419) (lf 918817893578801176) (lf 112711552835717)) (node (lf 18143619768341) (lf 123710025162959) (lf 1053941275965554740) (lf 18143619768341)) (node (lf 58827831877675) (lf 7986798679) (lf 7969849198544423469064) (lf 58827831877675)) (node (lf 516129) (lf 954846692946640920) (lf 516129) (lf 516129))) (node (node (lf 9731940489) (lf 103367511432038939215151126) (lf 1053925883742339096) (lf 9731940489)) (node (lf 12550643867) (lf 6913024067) (lf 100063612108854) (lf 12550643867)) (node (lf 12819226791) (lf 3227913) (lf 8191327237512327004198) (lf 12819226791)) (node (lf 14295867589) (lf 918833289090400308) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 872488965) (lf 44535388921869) (lf 117656804687958) (lf 872488965)) (node (lf 86321931657363) (lf 15101272279) (lf 954857686519414828) (lf 86321931657363)) (node (lf 88521156264080) (lf 827469) (lf 116555749556308) (lf 88521156264080)) (node (lf 134152566636692) (lf 3408225) (lf 134152566636692) (lf 134152566636692))) (node (node (lf 10268844169) (lf 15101206735) (lf 774702705502683160) (lf 10268844169)) (node (lf 7822230218758660702340) (lf 1810589) (lf 918833287546896436) (lf 7822230218758660702340)) (node (lf 12148121765) (lf 1859795) (lf 8456700004) (lf 12148121765)) (node (lf 102816283967642) (lf 3187075) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 81605370723245044590002182) (lf 1531272257522516036) (lf 954846690597830680) (lf 81605370723245044590002182)) (node (lf 5972893719) (lf 1585320401457315920) (lf 1053941276368257076) (lf 5972893719)) (node (lf 8633859947400709554314) (lf 2105589) (lf 8191327227616722354196) (lf 8633859947400709554314)) (node (lf 15235326147) (lf 83571944390680) (lf 15235326147) (lf 15235326147))) (node (node (lf 1543675923) (lf 9076798002144061571222) (lf 810733702350274588) (lf 1543675923)) (node (lf 88521223397525) (lf 128658095751330) (lf 102263037919290) (lf 88521223397525)) (node (lf 3959857203) (lf 3195163) (lf 7969930293024530235454) (lf 3959857203)) (node (lf 14430036163) (lf 98965375451188) (lf 14430036163) (lf 14430036163))))) (node (node (node (node (lf 1204357) (lf 1777861) (lf 100064618643510) (lf 1204357)) (node (lf 12013707411) (lf 66526426882133) (lf 6863008545114027376684) (lf 12013707411)) (node (lf 990878240020267148) (lf 130857656139978) (lf 112158239916108) (lf 990878240020267148)) (node (lf 12148170899) (lf 3178821) (lf 12148170899) (lf 12148170899))) (node (node (lf 13221666949) (lf 990904631520952460) (lf 9060679780) (lf 13221666949)) (node (lf 86321931657349) (lf 15101272217) (lf 1008900882047959084) (lf 86321931657349)) (node (lf 2617548835) (lf 69826572574823) (lf 1008923972329013334) (lf 2617548835)) (node (lf 1107989974220062870) (lf 3285391) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 1269899) (lf 5839167571) (lf 6863008534118911098904) (lf 1269899)) (node (lf 100615582834835) (lf 14832803997) (lf 8265105214304626065460) (lf 100615582834835)) (node (lf 12282355879) (lf 2007221) (lf 128651317149802) (lf 12282355879)) (node (lf 8523341871) (lf 3408255) (lf 8523341871) (lf 8523341871))) (node (node (lf 1433739) (lf 9003002018649834406036) (lf 963853890657894424) (lf 1433739)) (node (lf 119307817394325) (lf 123709890896033) (lf 918834386253217846) (lf 119307817394325)) (node (lf 96768634470540) (lf 1720444884563640382) (lf 8781505947684724785178) (lf 96768634470540)) (node (lf 15235375299) (lf 85770967695388) (lf 15235375299) (lf 15235375299)))) (node (node (node (lf 1335431) (lf 972891882010476680) (lf 100064887242806) (lf 1335431)) (node (lf 12013756563) (lf 66526426882073) (lf 819749698637578284) (lf 12013756563)) (node (lf 1318945) (lf 925803) (lf 8265105231896812109908) (lf 1318945)) (node (lf 1482805) (lf 3424597) (lf 1482805) (lf 1482805))) (node (node (lf 1122439) (lf 16040730831) (lf 9060679782) (lf 1122439)) (node (lf 117108257235077) (lf 122060556353690) (lf 1053936878321745964) (lf 117108257235077)) (node (lf 12013887651) (lf 16040706222) (lf 117655798153302) (lf 12013887651)) (node (lf 991287) (lf 3506547) (lf 991287) (lf 991287))) (node (node (lf 81000834017446539126980612) (lf 14295916691) (lf 819738703521300504) (lf 81000834017446539126980612)) (node (lf 963853893275631750) (lf 12913153249393488019486) (lf 1008905279289163828) (lf 963853893275631750)) (node (lf 1351817) (lf 8121147479) (lf 7969669054559328321544) (lf 1351817)) (node (lf 12819316918) (lf 774702707851493400) (lf 12819316918) (lf 12819316918))) (node (node (lf 1695919) (lf 1761367) (lf 1008889887468552216) (lf 1695919)) (node (lf 972865490711117960) (lf 8302034753247350751392) (lf 100063612010550) (lf 972865490711117960)) (node (lf 11745452199) (lf 3260675) (lf 8781505953182282924068) (lf 11745452199)) (node (lf 13758931139) (lf 94567328940076) (lf 13758931139) (lf 13758931139)))) (node (node (node (lf 1597587) (lf 15772246211) (lf 116557293060180) (lf 1597587)) (node (lf 46732801155093) (lf 66526963769369) (lf 918828889500385324) (lf 46732801155093)) (node (lf 88521223381137) (lf 925797) (lf 1008922871475208276) (lf 88521223381137)) (node (lf 134152566751396) (lf 3424599) (lf 134152566751396) (lf 134152566751396))) (node (node (lf 9739988966106397196292) (lf 16040845519) (lf 9060728952) (lf 9739988966106397196292)) (node (lf 117110136283269) (lf 1843421) (lf 8633895980591412068404) (lf 117110136283269)) (node (lf 11611185315) (lf 2023651) (lf 128650377511012) (lf 11611185315)) (node (lf 105015911211163) (lf 3424633) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 112711552966797) (lf 1728707) (lf 918817894384107544) (lf 112711552966797)) (node (lf 1677910037) (lf 14967038159) (lf 98963563511860) (lf 1677910037)) (node (lf 129204227498147) (lf 16577650871) (lf 8781505937789120135176) (lf 129204227498147)) (node (lf 13356277955) (lf 963853892201398296) (lf 13356277955) (lf 13356277955))) (node (node (lf 14026940557) (lf 135804653068487) (lf 83570937692184) (lf 14026940557)) (node (lf 837755303000948874) (lf 6913024035) (lf 100064014827574) (lf 837755303000948874)) (node (lf 16040583343) (lf 3244301) (lf 8781505956480817807402) (lf 16040583343)) (node (lf 13758931077) (lf 963869285364187188) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 2483101701) (lf 5436448837) (lf 117656804851798) (lf 2483101701)) (node (lf 99516071190675) (lf 123709622509721) (lf 954857687056285740) (lf 99516071190675)) (node (lf 1008894837687255184) (lf 827437) (lf 116556286427220) (lf 1008894837687255184)) (node (lf 1499191) (lf 3440993) (lf 1499191) (lf 1499191))) (node (node (lf 1253513) (lf 15101206733) (lf 774702706307989528) (lf 1253513)) (node (lf 7822230220957683957892) (lf 15101305045) (lf 7896161325630509187124) (lf 7822230220957683957892)) (node (lf 12148056197) (lf 1859763) (lf 128650914381926) (lf 12148056197)) (node (lf 1564735) (lf 3219847) (lf 1564735) (lf 1564735))) (node (node (lf 1187979) (lf 1531272257522515988) (lf 954846691403137048) (lf 1187979)) (node (lf 2214797321) (lf 1585320401457315872) (lf 1053941276905127988) (lf 2214797321)) (node (lf 8633913990596238000266) (lf 2105565) (lf 7010483406417541988374) (lf 8633913990596238000266)) (node (lf 13624729795) (lf 83572212826136) (lf 13624729795) (lf 13624729795))) (node (node (lf 1812127763) (lf 9076770979996205891734) (lf 85769960849436) (lf 1812127763)) (node (lf 121506572230805) (lf 6778560549) (lf 102262635364410) (lf 121506572230805)) (node (lf 3557187619) (lf 3522845) (lf 8781587032269226901566) (lf 3557187619)) (node (lf 14430101703) (lf 98965107179572) (lf 14430101703) (lf 14430101703))))) (node (node (node (node (lf 1335429) (lf 1613961) (lf 100064887078966) (lf 1335429)) (node (lf 14161191059) (lf 48934106603545) (lf 819749696892747820) (lf 14161191059)) (node (lf 990879889489035404) (lf 130857656139946) (lf 1053954471044661324) (lf 990879889489035404)) (node (lf 12550856883) (lf 3178833) (lf 12550856883) (lf 12550856883))) (node (node (lf 13221798021) (lf 990906280989720716) (lf 8053882891) (lf 13221798021)) (node (lf 99516339658901) (lf 1008925627905638552) (lf 1053936877919043628) (lf 99516339658901)) (node (lf 2885984291) (lf 69826438324327) (lf 117655261184086) (lf 2885984291)) (node (lf 450613) (lf 3359091) (lf 450613) (lf 450613))) (node (node (lf 1400971) (lf 14430150867) (lf 819738701776470040) (lf 1400971)) (node (lf 118209782161559) (lf 14832738461) (lf 963869283015376948) (lf 118209782161559)) (node (lf 819750800901554310) (lf 2023543) (lf 8456700016) (lf 819750800901554310)) (node (lf 8523341855) (lf 3441023) (lf 8523341855) (lf 8523341855))) (node (node (lf 1695883) (lf 9002984002601856041108) (lf 963853891194765336) (lf 1695883)) (node (lf 720660063086346376) (lf 141302345441441) (lf 918834387058524214) (lf 720660063086346376)) (node (lf 95119165653132) (lf 1720444884563509310) (lf 8191102054232423186464) (lf 95119165653132)) (node (lf 8338874188302428700867) (lf 918828891312324652) (lf 8338874188302428700867) (lf 8338874188302428700867)))) (node (node (node (lf 1335435) (lf 13758980291) (lf 112159514984524) (lf 1335435)) (node (lf 14161240211) (lf 66526963769429) (lf 837764097147093036) (lf 14161240211)) (node (lf 6509830173) (lf 876645) (lf 963886875201421396) (lf 6509830173)) (node (lf 3557187605) (lf 3490133) (lf 3557187605) (lf 3557187605))) (node (node (lf 1237127) (lf 13893198023) (lf 9060679792) (lf 1237127)) (node (lf 117110136316053) (lf 122060556288154) (lf 1053936878858616876) (lf 117110136316053)) (node (lf 15235113123) (lf 7584211025) (lf 123153356193888) (lf 15235113123)) (node (lf 434201) (lf 3252619) (lf 434201) (lf 434201))) (node (node (lf 112710479126669) (lf 1761491) (lf 837753101628162072) (lf 112710479126669)) (node (lf 7896026202252887867526) (lf 15101321431) (lf 1008905280094470196) (lf 7896026202252887867526)) (node (lf 1450121) (lf 8523800679) (lf 7010483398720960593928) (lf 1450121)) (node (lf 12819316910) (lf 810731504870522904) (lf 12819316910) (lf 12819316910))) (node (node (lf 927837190414745734) (lf 52232641372183) (lf 83570400722968) (lf 927837190414745734)) (node (lf 10404098780955983101962) (lf 9445746397715736690848) (lf 100064014663734) (lf 10404098780955983101962)) (node (lf 12819226795) (lf 3449251) (lf 8191210143922015158310) (lf 12819226795)) (node (lf 14295802051) (lf 94567329038380) (lf 14295802051) (lf 14295802051)))) (node (node (node (lf 1597603) (lf 8634004080183119200394) (lf 116557293224020) (lf 1597603)) (node (lf 46732801187861) (lf 14564384981) (lf 7896161321232462676012) (lf 46732801187861)) (node (lf 123705863938201) (lf 925773) (lf 1008922872280514644) (lf 123705863938201)) (node (lf 134152566751380) (lf 3490135) (lf 134152566751380) (lf 134152566751380))) (node (node (lf 1188963496369373188) (lf 1712209) (lf 7822194189957278826520) (lf 1188963496369373188)) (node (lf 6641530511650192507012) (lf 1810645) (lf 819754095744565300) (lf 6641530511650192507012)) (node (lf 12148056227) (lf 2023635) (lf 128650914381924) (lf 12148056227)) (node (lf 104466155454634) (lf 3449251) (lf 104466155454634) (lf 104466155454634))) (node (node (lf 6346382602072256233604) (lf 1728659) (lf 7896161310237346398232) (lf 6346382602072256233604)) (node (lf 2214797335) (lf 123160269340878) (lf 98964100382772) (lf 2214797335)) (node (lf 129205167038635) (lf 16577642678) (lf 7969849200743446724620) (lf 129205167038635)) (node (lf 13624713411) (lf 1008889888475185176) (lf 13624713411) (lf 13624713411))) (node (node (lf 11879587985) (lf 9076798002144061571270) (lf 83571340410904) (lf 11879587985)) (node (lf 1286173) (lf 15772442819) (lf 918836586081779770) (lf 1286173)) (node (lf 11879702701) (lf 3162383) (lf 8781541996272953114686) (lf 11879702701)) (node (lf 14295801989) (lf 1008905281637974068) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 9463472261) (lf 990906280989769924) (lf 123154362990688) (lf 9463472261)) (node (lf 117108257235091) (lf 14564384921) (lf 963864884968865836) (lf 117108257235091)) (node (lf 123156108116120) (lf 630829) (lf 116556286525524) (lf 123156108116120)) (node (lf 855784546461073558) (lf 3490145) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 106507) (lf 15101206673) (lf 774702706844860440) (lf 106507)) (node (lf 7822230220957885309060) (lf 15101305037) (lf 8265096207105371308084) (lf 7822230220957885309060)) (node (lf 99517413499013) (lf 1728691) (lf 8053981286) (lf 99517413499013)) (node (lf 4228341815) (lf 3416479) (lf 4228341815) (lf 4228341815))) (node (node (lf 1187975) (lf 1531270608053633044) (lf 954846691940007960) (lf 1187975)) (node (lf 5972959257) (lf 1585320401054597152) (lf 98964100481076) (lf 5972959257)) (node (lf 8633913991695749628042) (lf 2007261) (lf 7969714098252183502870) (lf 8633913991695749628042)) (node (lf 14161600707) (lf 954848891969896476) (lf 14161600707) (lf 14161600707))) (node (node (lf 5570224147) (lf 9076798002144061472918) (lf 810742497637990444) (lf 5570224147)) (node (lf 121506840682645) (lf 1603336999258325028) (lf 102263038083130) (lf 121506840682645)) (node (lf 12282405043) (lf 3195173) (lf 8781623061066245931070) (lf 12282405043)) (node (lf 963883583311200390) (lf 98965107228724) (lf 963883583311200390) (lf 963883583311200390))))))
set_option maxRecDepth 524288 in
private def p10706 : Prog := (q (q (ReplayFast.packedGroup 6 0x4dc09e80188b3b0d542ce45ed836213322d8c1ad090d12ce0d681b1096513060d884c0891706b424544af863a0c3c257446185260a1423040f1802603c21bbc5b106cd05be0b7830d06260c3c2544231857603cc1bb823105610e160798384815307cc05445eb828207fa1d2c0f3074917a60d684028bc70c4428445a584a20d021d2c181070b0e941c3434f85960d3a1b5c1bb0b4a06e20f5c36b070a07aa118c23105ad1686016802f01d514d6017802d01d112b60c080b3032d03c6078815a820b01140218104894f048c081426b894e0c4c2d040a9858a02a4151826a894f150c18c84ae82df05bc18c8315094d05be29a831d0959056e0dd81b902de056a290c33d036d124e0d884d289030c742404331862612aa027c04f0206178c08241918662064223fc30f08fd07962f4849283c7078c0f24501850a0a3c290447f862611fa249c501063a0c6c2494501894e0c7c28045e986220c3c189849086df0dbc16e45e7836214da275c1ad09d5179612880188bc7045405d4107858e0ecc1dc838b073e041a13bc33b066a09da198c33104b912d60c384b481f3043c07c434f869e0c941b1425384a60d022e1c5c3036217860d3840a89f3070427c45df871e0ee414b439b8506025c087839b0b65176618785d889db06c40d384ec8bbb06c429c45db836214ea1b2c32506c917661868538896b06b425a44b7896e06b426f44578512115a2ebc543062a14da2e1c3fd09b706b41f843438686134c18684d486870c5418784da81170204045416b8686170a092c01d024901de0b5807687570af41d545d585761752113c2c7044d0bb615d82ec86e70c7c1b945d581e60aba2e9c33f0345174601180bc8b9f0af4132407386a60d341a88540803f01cc00f432b85ee08441824329865201b41954519850e0a2c14685188823173c20982890821173e147828508311736161826887370e2c1cd82de84470ae41114587868a161a2e5c2130609089e02a82268b9302442e3c10d01cd17160de838c8b6f091412d456f838615ba2a4c0db0a910bae018802f02fe068a0f2c1e5068108ee14d82eb0b6e08ea225c1b30895170e12383550681103e1aa8276807f0afc2074001800200fa207c0490086103a2e0c2c70445092618f82488b7f00f4075440f847a088a1b9c31b07d9092618e840e81a7012402282b704920ac201bc13b02cd00d6024804501a5006e00d803506e600da1cac043008a0b0408b8102825f0e541e3412d825a04bc1a045bd87360b72092c12502650ec6055819a86cb0d3c1b243af875e0ec22ddc1fb003116de01785b685db093c17645b98b6a01bc02281ba8b6f00cc13c45b5808e05bc0374027804e00620a9c153064615d22d9c245050609721c6c24507190f0616583c10b630b741cf83c8871b0a0c1e0825d071a0f1a2d7c0a7032d16b612782ac8b57020c07a45a98492167a2d2c16f03a1164612482628b1b0adc1248264878706040dd43bf8302065a1dec17f074d0eee1aa81a0876f091c13243ad82fe06621d5c2a104c50e9e1aa80c703410e8612e838f07720d621bcc2b904260aaa1bbc2bb05d90bbe1aa80c7053e09ea176c0f305590a5e1a48358820f0a3c12e825b012207a40838227021a08dc16f41db815209920ecc157036d04a6094815a80b30ae4158401f803e0162044c08901e90696177835d05d90236046818101e9023e07a808f0555067e17c837682eb0d141b0414183c2077c1a040bf82fe0652042c0b9017e02140ca411d852e091c2cf4109846a0422000c379000104260ba832c8117004c0458197028101e603c811c81df076c0ec8340818705d40e8404d833e0ce40d2403f8212030a01bc03f009900ae0158036808301040774395876e0eaa1c1c3b707290dae1dd836a86fb0e0c1be439f87420e7a1cbc3a1072d0e3e1d0838e86db0f0c1b6437f877a0dfa199c3ad06650db61d3833280030db4000436b86d600021d4c0470b2106661a28198842f012410b415f808e057a0acc04702b1056e023815a82bb011c0ae426586860992065c02f01950166021805880af010c02b40cf805e033a066c02f019909ae1a1826a84cf0d0c13342638686098a134c34304d1065e1a2819683370d140cd4195868a065207ac04501e90e1e1a2858c825700c409540e3805e038c2d2437785ee006211cc36906c107fe01981fe81a7093c15840c380f6034c061407780ee01ba026c01b0099016e02d837707760e1c11c4375877e0ea41994035805600d21b9c37306e90ed61db83b48b370e5c1d083c887170efc1c543c186a20b2c1b343af87860f042cd4373875e0dca1bdc3bd06f5169e0b581ce8b4b020406545a382e6068a2d0c30d0961167e1a181f30586098a2cec0c70345166e1a4836687030efc1c04599814e165e1a2859686df0e741b783b506b1165e0bf81968b2b06c423f45938686091c14c82c5015209921d5c3ab06650e361db838c8b2305bc0ac458f8572084c10f43a5837206ec023812902de056a1bcc3a506f116360c0819480cf019c03580188b170afc1114589810202e2174c2bf044d09fe02f812084f309fc19b827885cb0ba417283608b0f0b1c1b043a3877e0e8a11fc2bf06c108ee11d823f00dd16161e183c08a47161428b82850a451616144828f0a21051e125824d003104ae095816d028d) (q (ReplayFast.packedGroup 6 0x69c0d884f286470c8c29f83270a850c8e19183250a790c862a08547064215121aec30b060a05c4196435b8586098a076c0a701d90cc614183c084bb097420780c90b75021e04385e4865f005c0ac815d02e20caa181c17f01560662180c17f0b390ba60bf85ac852314641488293052a1432148c5190522149216ec23d05d10a4628c82910a2509c6138846d08be0a0c233427184e2118422c4271851e115a0d0c337067e0682091c12304e10b6e14c83b685170ae40ba427f82ae0c2a112c213061501d61ae821f044a01d402b41c384fe070c145402781de009a16ac5db09b10b3614982950a290b1614f85be837f13bc0df84fa855b070c0e084e0852f121424681bf091d0a2e1c2827f888a1132138c2710aa203642af427181c21522136c331092d099622883ba84bb0d5413d4071858e087a00dc071003502f601080bc820b02cc162810484b7029c082425380ba048211dc245050a097201bc043008e00da118c043008e059a0b2c043008e0592117c3dd03561032115c049008e0c2a022c047008a0f0a10ec13b0749016600a825501ea01620ffc31d087d07e618a852c83b706cc0d88440838f07f413e41c586be0d6c03782d30475068e147829308d50676149846282f305e40b4417d84a600620b6c2130ba9056e1238355018e09f2027c351009e0d9a097c083010e0ab2096c2c504d1048e06b80dd01be1532089c12d02b1023e0da808e822304b41d440f18542173a05dc22f03ba07fa05bc21300b1020604080ce812b031c075407f8902006404e819680f704bc1b3406b84ca08c2020c2cd00820dec1cc4069842a0aaa02fc2a50349016e023816d00dd00a62128315085d00060148001006200bc0d8805b035a068c1f8405b80d200c40d683f1030e0b52014c001006200bc0ad84e3030e068a000c05b04fe03940008029052a0a3c140800b0006168405b858d07a5016e0008029066e016c072829505120a04208807f07a9016e072800100520a541478355035a10042c983d080530ff40728001050200bc016802904fe0a5c20e828b01d60f6a014c001066e0f5c14080e5095a0a2c03f83da80030fd40ed825b079603941a38029086a00041f18417048a09c41c9839707060e2c1e4839d0b6e0d9c1b182dd05b608740e281c7065e08ac089805a8003076c12d83f5017601ac13682d701ca017c018800100f60a8c1ed81230222159a03dc3f504b6076c035826d05ae000403d8031005e10d41fe80e5005a105c04a80f1037a0132078c3c10b920e3203dc43500d200c420581d10add00061fa825b03b610d41fe80e507c6105c2f0824507960d1c014819d085a07e4181830106c603c41e283c907160dd41cf85b300f605f416e809900010f8e0ed825b07ea02ec15181db07fa06bc1ed40bb80d609b416b843501ca0cdc02f8033006202ec2c18573082e0fdc1e4839f0a560f8c03f83db0246128a1fac1db07ad096e0ed825b07af0ff420e829786aa178212dc1db01ca09b41eb41db8362076c07284db06aa096c1fa41db806200bc0d881ad07e201341ff81bd052d01fe16281da80f701fc03d825c84b70b2c1ff40bb848a00cc018802d0ae6160c1fb83c507920e2c1cf825b05b607a411b820c812b03941eb806b05ae107425684170016000c1ed80bb054e02542ad43f7868e0d8c181842c87af10d4165841c81cf02f407440e581ca1064073840306aa0bac2dc436d82f60db2073c1ad083d039620f83d7083e0fdc2e0841f01ce03942e185e881cf1704140841f069a00bc01680e7012202bc209824504ba0e3c1dc8359083d170e017802d01ce166413f45c1883e17041ebc1b307ad1706017802d01d603a42dc80a704fd16e620f83f783620fda2c8c245074112b61368411082e0a0c20f42ed80aa0bb215ac2b509590ade15b85908b5b04ec0ca45a5830a065a224c1b30891166e18a84e88ad704ec1c3452b821e0b72283c03d018e0a7c07443af875e150c18b8506875f0c342f14297875e0a5a253c0450086129a27fc04300920892129c45104a513d606281a289c711fc2e144dd86aa09f2269c33d066a0682098c143026111160e0844484a309440f344b5830e1672257c3550b490a1e0398286895b0b3c2d644a780ba129a0ebc04903ad12160e181c10909128e088856a83af075c00c449d867e065a24bc4ff037e13d2129c35504a5124e05080188903060c0c2801888a30624228447f806201a416a44518316006221cc0550b8110de063804c874b029c0cd41a5822e06921c2c1bf08a10cc60e181c109c50bb6163822485ab00bc0e7804c850f0d2c2954273851a1172132c265050a0a4c21c4265892e0a3421b4231893a128c143843e842f032c13e41a98bde06520adc5e107f903c61a8804f06c500361628264800f00340788537092612b400680f10352056c2748187074a001a0adc00d01e214dc1d2815a835306a40c380f1001a14dc1c28492835303c400684e90a6e08c419f838502b706a426940f181e200340ad821701e2003418981b3087606c42cc847e842f003407883850965072e144850e82b7061c0c084b281e30cc4006c00d036212ba006c30f001a060425a84dc809f166c139400d8be20e141878480800f03c4079824f05da0aec0dc815b05620b540e58007001a005c10b804f0b7117c60d8826a8bdf) (ReplayFast.packedGroup 6 0x9402e819b010a008416e813e8117022c06e40f182720b1202ec36905160174069c179062e0c54282405d84f20c54123402983fe11c200fc10b054200a400f813d027604dc0a682a103260474149835700ba048c07880d303dd03c60a3807900b20f7203cc33b0456051a02ec34504ca01e4078805d023501e615085eb00f2083208ec11d027d042e085801f027a04ec09b8177032e034c1818147005f00bc09f41778326034c14a81768217042c0cb826106d205d208fc05904d5042e08580d30529042e00f813b03260cfc2e6813e803f065419f8183044e007c11881ee803f066c0ca80b5043e042c0408227067e167c08f801f029e05a208fc11f067e167c09181f0844f065410f833f0b3e04fa085c0d30215087e1a2819b04c20a8411c40cb83020efc041836a8117022c06541f1864e0c5c18d846e83930c5418d84e70a16072427b40298052065a070c0e10ac203642a940e181b603842a540dd83e2037406b854a83e3157406c854e83af06040f8832f03ad06b623881ad088d075e19e81b703e1074614d810a8377053410640bb845605f2033c2f70176019c19641b784220c2a0d5c16f09fe03920bcc509063614e209fc13f06320c5c18a8490827f04fc254831f0a0504fe18d831d092904e618c831d0a7102c618c831d08dd00b60588139027e00b2071c0e30b4a032a0bbc49d04cd05c60248211006505660b8815881770c1c184804901c901e61728078810b02140cd4023832a065c0118588804b00940cd405b8a0e031c1aa8187096a06ec0a1805b010e067202cc1ad00b2166c27840b3847a00f410680bb043d01660d681b7016606b40bb8179061e101c13d821d0ad616b4055805903e105e618784b282ef06b4187831109c9041e1228106811b023414c416785b612f414484be82bf089c0eb843882170ce40e881fb03e102ce0d6844903660c3c223404d83020132020c10b008100960128084801b02cc12b800c80a301440bc400382ce000c0bb815e83330cfc126824b035606620fbc1bf063a0a5a0f7c0f1075504b60328290806707c40194105820a04b2078c1f703de0c0c0a380f081db0a9408b80ec806701fc00980328527033c040824d0b9d013602683be84e709cc288829308c90b6e14782850989072e28081ca859b0b3419842998b56065a096c0b3025a065c14ac1f703de07c2146c0b1027a04dc01640ed807a03b20e8c33f030a085a058c195033602c40f8402d83e200b40cb41b7836e121c1878488836f0c4c18e84e8825307440c08387025206da123c1ad0895027e14c8247058600bc04f82da84f306b40d984468483031c13c41a38346145c14a845c838f01840368240833b0a7c0e3412180c60482060c28d033a143a027c2450596013c1c68377012203042e3433188d20a3c22d4323836213220e5c1cb0a290c0e05a8302812b0a6c01e811701290c0e0518018851b0a34142845a8317062c27a42f58362131a179c1b108f10bae0d884d4855f04f418140b983621342041c08301710a8e10a8304849f0da42c34089856a0b3c044824e84cb018c08d425781661272000c00104ad05f6000817c82b700040ad409f8002027a12ec00104c9021e0008086844b000412e40278002009a0e2c001038901fe000807e83af00040eb41f1800212020dac00108a106ae00085ee835300042da4077800201da037c00100dd00660008018828f00040a3416d81220eb20b3c05502cd055e0ab852104fd02de08481b5016d042610981090611023e1bc816d06760ae41098225011e0aba034c00104ae01a400c419f83620d0a072c001033d013604e8033800206a2018c001026e17bc17b8322805f07c41ad402d800202c42494029867e173a001c05502d1000601481ad0002102418a8404800300b4018802f009a0bd40de803300060a8c15280e50002166423f83bf012206ac1f083df071a0f920d5c10f06ce0ba40d5831508660cc41bd41ab88560cc420a4003805a00bc01882f5005206c40d582eb000506ae0168535012200bc01882f5006600a41a381ab015e0ba41bd82f3050a16421bdc3e9063a10520d5c02d005e00c417a80290362000e00080030b3e0fcc18d83f8806700cc017829f09b900b601681b3005100b60d583db03620f3c17483cd063a0f62001c02f005a000c075412d816612740964003822e000a1b3c2e905e70fac18e841a835706ac0d681b307a106ae20581ab07b507ae17981ea86830a142db41e583ca044e182830b02e2044a192c18b074d0a4602281ce82fb12bc0be4271852209c2191c34104af095c12a8018864306c419241af88ea06bc26f42ef8a4614c429682830a3d09ee09d819a84e70a14139424f849e09ea162c4ab062a12c20aac323064104c60aa82f90261098e15185a882b7091c16d829902b6027c0ea826282e7031c16240e785920bba005c35502e5000e001800b005a039a0b9c27d034205cc17a426580ca11441aa85a304c90d8e18a84ba86bf13340878478869306c425c421b862a0c3410d432788a60c5422a43258366110a156c5dd09a906fe15681be8437179c1a140f583b611c40d784d68037086c00d40ad81ea0ac204fc09f015a006202cc20f00b1056e14c815a80b700c402d408b800a022a143c349050d0bd619b85d283d70bc417a81ea84f30a7413c41a7896e))) (q (q (ReplayFast.packedGroup 6 0xc5418e84828023084c13f81570676004200bc1430b3900360d8800c802b0c540d3400d801a135418b84b880270d440274011816e023a006c31b06c500261a6834b0645000e2ec85d68003000c174800101e1001e27c853a800b14a428e85b30a5d000600082e90005000600e817f000a001c00080bf026e0024006801105f605aa006c597026e028c1aa817f068a009c14082b68013007400280070b2e028c05a817f002a05aa003c16f000a004c09e813700f20004140801d0b2e001c0518009005e0c0a004c12d045603342694007803a007c002c16f000e00040028387077e04f40068009002d0036022800d0519002604182b501820c541394007803a00140228387027a166402682f7027e05c4195835d003608b402b81ed044100161a2801d0002001c004817f002604dc09e80bb05ee001400a401783460c541664005800a03241dd825d039d0026035831904e5001e00e817f068a0abc0098137002e027400383bd017604b407240078002001c00440178b2e0072004c0170395001e010813e8003000409f800705860022003c001015e001a00fc0af0b2d004e05f801c800300740008599000d000600080078366008a000c01d055e004c1df809d070e04dc022800102de04fc003817106f2172c11a835c80270074015828706b20ecc1c5816f027e007c10982b9066e0cd40098028803f04fc0b7801d006200cc18c851b0a4e108400f4033803a0fb424c801f093d00c618a831d093612841f7801f8476007c0b6402b877a0c040a281ce803f084c09b8029055e05fc1a280310002031426983790222042200ec01f0056007200bc315002e0c74147849a805b0824102858e80570c5400f400983e6002200fc5b1063213aa00ec31d0915004e00980ac801313fc0044017863a0c54252401585f2001a004c19904d1001e02380e48007000c0c085ad02de000c0c0801d008a0a3400385ad0055000e003801d003e0164001828d072a08ba001c007003a03b400b801f000609ec0ae805904da073419481550ab20054004811b019e03542b14003803a007c02c8007002e029c004802d00060eba016c05904da07340aa83290102158c16c80f702ba046c06d802d01ae082c10085690afa15dc07d82e1045215942c0807d04de0102004c01f00b2001c13681cd065205540048011002e074414d85ad0afe057408d80db01be038c2b4402d8ac603642aa401f803a00b42d680070066007c146803f027d007e1ab85ad068a03bc0f1801f027d00ce00e8007058200cc01a828c8067007401681970142065409e8137000e0b0400882cf00d100b600e833d04560a3400481850306001c1608069042a0b441ae402b827e07b4108823d00e1003607982bb04aa08541584007801a01140c0801d051a16b4003802b065604fa015c00d003a0efc0c0834506d2030c0dc80fd06c1003600e800d051a00b4163803700710036015801d002e0034195816f000704ec001402b805601641d7402b801a0bdc151400d803a0034119802b051a0194196402d84b6129a015c329001a078400e802b04660d72015c04903ba0a3200fc2c709fe0bb414682f7065e06da006c01d049e003200dc06100c60cb2006c01d001a007c2d7833f043a0cf41a2833903c9003609f85ad067a0cfc019801f003a0034103814f03ce0594016400d86d200342d6833f030a0ce410b827104f602040b081cd0056080c0ba80ff0202048c0e1801a80570834116802a8067007402e80330519017615d84a68067007c00e832905ee0414153820504a100ae0e3832c803f0074024828d042a0ca200ec345003e017400e80450ad60134015803300ce075403a823f003a06041a28045003e0134033814103be00cc015856b00da0ae413a82aa80cf00ac00e8045003e01341c3806700fe08f40f681ba807700ec08c80ea80ff019c152801e80cf00cc015801d008a007c026856b00ce01b615c825505560b5c0368235065604a2033c03300560074022801f009a005400b83bf0ad6017404381ed03ce0ae40d5403380560074022801f041e0132015c01d0ad604fa00dc5570af615e400d8552804b0c5418d8508803b007c012813b02c20734068818d00660164136803d02aa0ca42b68555003a00ac1b8837f026604940938571025615d2019c01f00ba009401b80330b5a0cf419f8215060a0d7411a808d0565008602e8171007e0084019813705ee00a202ec13d076100860cd819501560cfc19c833d0041009608f813f003e009409e813702e200a419e82f7032e01fc04e8047808e0194033403984920dcc1f34029861605641824025832a007c0cd80ab067a0ce419f8025027e00841354025867a0ce419f8059027e00861a281710225007e00f8021070e04f40654023816210f418a843a8043017400f8023027609ec012808500420b740f8805d003e008c09d802504f6021401082dd007216b40e680290102022c04480e081170174011827b0b5a007c09d8085007200a404081cd0216022c06e410b85ce0b8c0ba408b80ba008c13d801f02760094042802105ba02260e481be80530ce414d80888047008c0148247062a06b2011c11f003e01740e6810b03ee04f41a2813f057e00fc1b081d70046053404582e701c1036e02c832902aa15fc06d8562823711cc2278475087e054c23b410b803e) (ReplayFast.packedGroup 5 0x8405981e903e607b40da801105aa000c2608341050a177a001c4d708fa147404b824504be0e242c28365000606f40ec8006800b006c01180a90012086401082d50012007c1a9801d055a0d3c1e283c7076a00140138358800b0e2c1a984d7084e108c28e80050506091400940238036002413182ad003e008400e835300460bcc01384c106b209141d983b907420e2c1cf80970b6e0d7c0f482df046e163c10d402389ae11f428e839b012e08dc2d9839106fa03e4025822304260c3429b4021817214ca00fc2f50a5100762f6852e8037002407a4017801a005c15e815a803303c400482eb06321652009c0930132063c2db81eb06e9004615282c1047a0082004c0090002004418a81ae8023002400883150861004600980290012009400880028027007c00982a5007a002400b80f1003a009415f800b016607b40fc824500e606d400083150006137c27e853f0a8e006c0bd81c105e2006403d80c5059204bc0744021822e015421c81a50552040a00bc095002d007618a851e8027007400f80090046007c010803d00020c5400484df0a62147c29f852d05de0bc41a985470596004c17e81d3005e16f2014c00901e1008618a801d003e0004004853f0042008e006800f005603c2010c2f10012147c29884df05de14b412283530b6e0e241c7836d09fa061c0788003066607640c785c50a8d007e131801d8012009200dc1350261005e063829d007600a40a2806f05a607f4120400f818e0d54283829f0136029400c808703f609f2006c189002d002600080090362006a005c05303ea0b72004c009005a000400f8021058e141c0b9809b014a03ec08a800b001e13fc101815e80170a7c063800b06aa016c037819d039e0682005c25d03f6002a004c001004200b4011800100120c54006801d058e01541ac80310362133c2658107098500c608b823d0b16040c154805e805f0e2c1c083a305fe06440c7825906e900b600f8023000200b418a8321005700bc0b981190052052c0a48145028605a40218053005500a601e8029096a10dc2d38150805f00040b9850704a60484017814b029205a40b18051017a06a4192402f82e600f4014843700ee0542016c01f00460004004802d057e0c5419082a5016607a400e835907660e2c0d884cb0682130a00ec1b1003900b60008009003e008c013835907660ee41c5839f004e0c540d884cb099e11ec1a184c30b6e043c0f482df046e163a015c29b00de071416981fd044a09dc19f817c80530d54000850703161742013c1b102cd008e000801f0b5200b40cf4021862a0c8200fc001001900560008014803b130c14284ca8037)) (q (ReplayFast.packedGroup 2 0x24002800705d50016001800f001a002c004809f0a0e05cc05c85ed000a0244086834b051e0e841b7824301cd003e005800903b5002e0698003001203d4006800f0012000c07a800d013e00ac00c400380120ab4001800901a6001e18b8348800b130428e4003803600640048005057e0a9400582ad003e) (ReplayFast.packedGroup 1 0x28001000e135c00184ec800f000c2594005802a000e000800300120fec0d884288007000400180050012005c07a40058016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10706 : (runProg 5 (evenMask 217) (s10706,get4 s10706 0) p10706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h84 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s10706 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u100 Z1853 100),Z4330,(R u1 Z18 1)⟩,⟨(R u65 Z415 65),Z2242,Z5204,(R u65 Z415 65)⟩,⟨Z696,Z2629,(R Z5739 u114 114),Z696⟩,⟨(R u121 Z1268 121),Z3564,Z7795,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1973 u118 118),(R (R Z4684 u114 114) u120 120),(R u65 Z66 65)⟩,⟨Z472,(R u100 Z2279 100),(R Z5282 u120 120),Z472⟩,⟨(R (R Z808 u79 79) u96 96),Z2826,(R Z5796 u114 114),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1390 u92 92),Z3763,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z2080 u120 120),(R Z4793 u114 114),(R u7 (R u1 Z205 1) 7)⟩,⟨Z493,(R u126 Z2390 126),(R Z5376 u114 114),Z493⟩,⟨(R Z915 u114 114),(R (R u121 Z2964 121) u125 125),(R (R (R Z5868 u115 115) u124 124) u127 127),(R Z915 u114 114)⟩,⟨(R u32 Z1557 32),Z3880,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u71 Z321 71),Z2175,Z4869,(R u71 Z321 71)⟩,⟨(R u28 Z566 28),Z2487,(R Z5425 u114 114),(R u28 Z566 28)⟩,⟨Z1076,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7261,Z1076⟩,⟨(R u65 Z1701 65),Z4086,(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u116 (R u100 Z1861 100) 116),(R Z4358 u120 120),(R u65 Z23 65)⟩,⟨(R u65 Z424 65),Z2248,Z5218,(R u65 Z424 65)⟩,⟨(R u7 Z710 7),(R (R Z2769 u118 118) u125 125),(R (R Z5750 u120 120) u124 124),(R u7 Z710 7)⟩,⟨(R u121 Z1276 121),Z3707,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z88,(R u7 Z1984 7),(R (R Z4688 u114 114) u124 124),Z88⟩,⟨Z479,(R u109 Z2336 109),(R (R Z5300 u114 114) u120 120),Z479⟩,⟨(R u65 Z843 65),(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R Z5805 u114 114) u124 124),(R u65 Z843 65)⟩,⟨(R u28 Z1398 28),Z3835,(R u28 Z1398 28),(R u28 Z1398 28)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 (R u109 Z2115 109) 121),Z4809,(R u71 (R u65 Z233 65) 71)⟩,⟨Z535,Z2401,(R Z5385 u115 115),Z535⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u57 Z3019 57),Z6749,(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1566,Z3885,Z1566,Z1566⟩⟩,⟨⟨(R u71 Z328 71),Z2187,(R Z4883 u114 114),(R u71 Z328 71)⟩,⟨(R Z596 u92 92),Z2500,(R Z5495 u114 114),(R Z596 u92 92)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z7460,(R (R Z1128 u94 94) u118 118)⟩,⟨Z1712,Z4214,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1903,Z4554,(R u65 Z30 65)⟩,⟨Z440,Z2255,(R Z5262 u114 114),Z440⟩,⟨(R u32 Z777 32),(R u62 (R u54 Z2780 54) 62),(R Z5758 u120 120),(R u32 Z777 32)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3715,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z2018 71),(R (R Z4724 u120 120) u124 124),(R u71 (R u65 Z126 65) 71)⟩,⟨Z483,(R (R u109 Z2346 109) u125 125),(R (R Z5310 u120 120) u124 124),Z483⟩,⟨Z859,(R u57 Z2947 57),(R (R Z5850 u120 120) u124 124),Z859⟩,⟨(R u32 (R u28 Z1407 28) 32),Z3858,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩⟩,⟨⟨Z289,(R u121 Z2123 121),(R Z4825 u127 127),Z289⟩,⟨Z546,(R u109 Z2429 109),(R (R Z5403 u114 114) u115 115),Z546⟩,⟨(R (R u84 Z1017 84) u92 92),(R u57 Z3030 57),Z6789,(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z3990,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z2210,(R (R Z4892 u114 114) u124 124),(R u7 Z335 7)⟩,⟨Z631,(R u57 Z2509 57),(R Z5503 u120 120),Z631⟩,⟨(R u71 Z1171 71),Z3352,Z7604,(R u71 Z1171 71)⟩,⟨Z1743,Z4254,Z1743,Z1743⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1924,Z4594,(R u65 Z34 65)⟩,⟨Z460,Z2272,(R Z5271 u114 114),Z460⟩,⟨Z802,(R u62 (R u54 Z2787 54) 62),(R Z5772 u124 124),Z802⟩,⟨(R Z1339 u94 94),Z3752,(R Z1339 u94 94),(R Z1339 u94 94)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z2053 u36 36),Z4775,(R u100 (R u84 Z183 84) 100)⟩,⟨Z488,(R u126 (R u109 Z2382 109) 126),(R Z5367 u114 114),Z488⟩,⟨Z895,(R u121 Z2957 121),(R (R (R Z5860 u114 114) u120 120) u124 124),Z895⟩,⟨(R (R Z1496 u94 94) u125 125),Z3863,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨Z295,Z2145,Z4861,Z295⟩,⟨(R u28 Z554 28),Z2454,(R (R Z5407 u114 114) u127 127),(R u28 Z554 28)⟩,⟨Z1070,(R (R (R Z3092 u52 52) u58 58) u64 64),Z7144,Z1070⟩,⟨(R u65 Z1694 65),(R Z4026 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z369 71),Z2237,(R Z4946 u114 114),(R u71 Z369 71)⟩,⟨(R (R Z678 u30 30) u46 46),(R u121 Z2551 121),(R (R Z5575 u114 114) u124 124),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1220 84),Z3427,Z7783,(R u84 Z1220 84)⟩,⟨Z1779,(R Z4290 u114 114),Z1779,Z1779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u116 (R u100 Z1856 100) 116),Z4342,(R u65 Z19 65)⟩,⟨(R u65 Z418 65),Z2243,(R Z5205 u120 120),(R u65 Z418 65)⟩,⟨(R Z702 u94 94),Z2632,(R (R Z5740 u114 114) u120 120),(R Z702 u94 94)⟩,⟨(R u121 Z1270 121),Z3620,Z7827,(R u121 Z1270 121)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1974 u118 118),(R (R Z4685 u114 114) u124 124),(R u65 Z69 65)⟩,⟨Z476,(R u100 Z2283 100),(R Z5283 u124 124),Z476⟩,⟨(R (R Z809 u79 79) u96 96),Z2827,(R Z5799 u120 120),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1391 u92 92),Z3776,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2083,(R Z4796 u120 120),(R u71 (R u65 Z221 65) 71)⟩,⟨Z514,(R u126 Z2391 126),(R Z5379 u120 120),Z514⟩,⟨(R u84 Z945 84),(R u126 (R u121 Z2997 121) 126),(R (R Z5869 u120 120) u124 124),(R u84 Z945 84)⟩,⟨(R u32 Z1560 32),Z3881,(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨(R u71 Z322 71),Z2183,(R Z4870 u114 114),(R u71 Z322 71)⟩,⟨Z573,Z2493,(R Z5429 u124 124),Z573⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z3232 u61 61) u64 64),Z7264,(R (R Z1124 u94 94) u118 118)⟩,⟨(R u65 Z1703 65),(R Z4114 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z1862 100),(R Z4362 u124 124),(R u65 Z25 65)⟩,⟨(R u65 Z427 65),Z2249,(R Z5219 u120 120),(R u65 Z427 65)⟩,⟨(R u7 Z720 7),(R (R Z2770 u118 118) u125 125),(R (R Z5751 u120 120) u127 127),(R u7 Z720 7)⟩,⟨(R u121 Z1277 121),Z3708,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1987 7),(R (R Z4690 u114 114) u127 127),(R u7 (R u1 Z89 1) 7)⟩,⟨Z480,(R (R u109 Z2342 109) u125 125),(R (R Z5301 u114 114) u124 124),Z480⟩,⟨(R u65 Z849 65),(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R Z5810 u115 115) u127 127),(R u65 Z849 65)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z3837,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩⟩,⟨⟨Z247,(R u121 Z2117 121),(R Z4810 u120 120),Z247⟩,⟨(R Z540 u79 79),Z2407,(R Z5387 u120 120),(R Z540 u79 79)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u57 Z3020 57),Z6755,(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1590,(R Z3967 u124 124),Z1590,Z1590⟩⟩,⟨⟨(R u71 Z329 71),Z2188,(R Z4886 u120 120),(R u71 Z329 71)⟩,⟨(R Z597 u92 92),Z2501,(R (R Z5496 u114 114) u120 120),(R Z597 u92 92)⟩,⟨(R u71 Z1163 71),Z3317,Z7483,(R u71 Z1163 71)⟩,⟨(R Z1735 u36 36),Z4218,(R Z1735 u36 36),(R Z1735 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z1905 109),Z4562,(R u65 Z31 65)⟩,⟨Z450,Z2258,Z5264,Z450⟩,⟨(R u32 Z778 32),(R u62 (R u54 Z2781 54) 62),(R Z5759 u124 124),(R u32 Z778 32)⟩,⟨Z1322,Z3718,Z1322,Z1322⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z2022 71),(R (R Z4726 u120 120) u127 127),(R u71 (R u65 Z127 65) 71)⟩,⟨Z485,(R (R u109 Z2347 109) u125 125),(R Z5321 u114 114),Z485⟩,⟨(R Z885 u20 20),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z885 u20 20)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z3859,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩⟩,⟨⟨Z292,(R u121 Z2125 121),(R Z4853 u114 114),Z292⟩,⟨Z547,Z2432,(R Z5404 u114 114),Z547⟩,⟨Z1032,(R u57 Z3032 57),Z6852,Z1032⟩,⟨(R u32 (R u28 Z1612 28) 32),Z4010,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩⟩,⟨⟨(R u71 Z361 71),Z2212,(R Z4899 u124 124),(R u71 Z361 71)⟩,⟨(R u109 Z635 109),(R u57 Z2521 57),(R (R Z5506 u120 120) u124 124),(R u109 Z635 109)⟩,⟨(R u71 Z1172 71),Z3353,Z7627,(R u71 Z1172 71)⟩,⟨(R u100 Z1749 100),Z4270,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1928,(R Z4598 u114 114),(R u1 Z36 1)⟩,⟨Z467,(R u100 Z2273 100),(R Z5274 u120 120),Z467⟩,⟨(R (R Z805 u79 79) u96 96),(R u62 (R u54 Z2789 54) 62),(R (R Z5776 u114 114) u120 120),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R Z1340 u92 92) u94 94),Z3759,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩⟩,⟨⟨(R u84 Z184 84),(R u100 Z2061 100),(R Z4778 u114 114),(R u84 Z184 84)⟩,⟨Z490,(R u126 (R u109 Z2384 109) 126),(R Z5370 u120 120),Z490⟩,⟨(R u84 Z901 84),(R u121 Z2961 121),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u84 Z901 84)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3866,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z2157 u46 46) u58 58),(R Z4862 u114 114),(R u7 Z317 7)⟩,⟨(R u28 Z556 28),(R (R Z2475 u46 46) u64 64),(R Z5412 u120 120),(R u28 Z556 28)⟩,⟨Z1072,(R u126 Z3200 126),Z7167,Z1072⟩,⟨(R u65 Z1695 65),(R Z4042 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u1 Z389 1),Z2238,(R Z4949 u120 120),(R u1 Z389 1)⟩,⟨Z679,(R (R Z2556 u114 114) u115 115),(R (R Z5576 u114 114) u127 127),Z679⟩,⟨(R u57 Z1242 57),Z3443,Z7787,(R u57 Z1242 57)⟩,⟨(R u100 Z1793 100),(R Z4292 u114 114),(R u100 Z1793 100),(R u100 Z1793 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u116 (R u100 Z1858 100) 116),(R Z4346 u114 114),(R u65 Z21 65)⟩,⟨(R u65 Z421 65),Z2245,Z5208,(R u65 Z421 65)⟩,⟨(R Z703 u94 94),(R (R Z2766 u118 118) u125 125),(R (R Z5741 u114 114) u124 124),(R Z703 u94 94)⟩,⟨(R u121 Z1271 121),Z3632,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1975 u118 118),(R (R Z4686 u114 114) u124 124),(R u65 Z70 65)⟩,⟨Z477,(R u100 Z2286 100),(R Z5295 u120 120),Z477⟩,⟨(R u1 Z814 1),Z2830,(R Z5800 u124 124),(R u1 Z814 1)⟩,⟨(R Z1392 u92 92),Z3823,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u57 Z2086 57),Z4799,(R u71 (R u65 Z231 65) 71)⟩,⟨Z522,(R u126 Z2393 126),Z5383,Z522⟩,⟨(R u84 Z948 84),(R u126 (R u121 Z2998 121) 126),(R (R Z5871 u124 124) u127 127),(R u84 Z948 84)⟩,⟨(R u32 Z1562 32),Z3882,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u71 Z325 71),Z2185,(R Z4873 u120 120),(R u71 Z325 71)⟩,⟨Z585,Z2495,(R Z5458 u114 114),Z585⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z3233 u61 61) u64 64),Z7369,(R (R Z1126 u94 94) u118 118)⟩,⟨(R u65 Z1704 65),(R Z4118 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u100 Z1866 100),(R Z4364 u124 124),(R u65 Z26 65)⟩,⟨(R u65 Z430 65),Z2252,(R Z5221 u127 127),(R u65 Z430 65)⟩,⟨Z758,(R u62 (R u54 Z2774 54) 62),Z5754,Z758⟩,⟨Z1288,Z3710,Z1288,Z1288⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z2013 71),(R (R Z4702 u115 115) u124 124),(R u71 (R u65 Z115 65) 71)⟩,⟨Z481,(R (R u109 Z2344 109) u125 125),(R Z5307 u120 120),Z481⟩,⟨(R u65 Z854 65),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R Z5814 u120 120) u124 124),(R u65 Z854 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3840,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩⟩,⟨⟨Z270,(R u121 Z2119 121),(R Z4812 u127 127),Z270⟩,⟨(R Z541 u79 79),(R Z2423 u45 45),(R Z5397 u114 114),(R Z541 u79 79)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u57 Z3021 57),Z6760,(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z3982,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z2189,(R Z4887 u124 124),(R u71 Z332 71)⟩,⟨(R Z598 u92 92),Z2502,(R (R Z5497 u114 114) u124 124),(R Z598 u92 92)⟩,⟨(R u71 Z1167 71),Z3323,Z7538,(R u71 Z1167 71)⟩,⟨(R u100 Z1739 100),(R Z4232 u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z1914 109),(R Z4566 u114 114),(R u65 Z32 65)⟩,⟨Z456,Z2261,(R Z5265 u120 120),Z456⟩,⟨Z795,(R u62 (R u54 Z2783 54) 62),(R Z5768 u114 114),Z795⟩,⟨(R (R Z1336 u92 92) u94 94),Z3719,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z2023 71),(R (R Z4730 u124 124) u127 127),(R Z163 u36 36)⟩,⟨Z486,(R u126 (R u109 Z2377 109) 126),Z5323,Z486⟩,⟨(R u84 Z891 84),(R u121 Z2955 121),(R (R Z5857 u114 114) u120 120),(R u84 Z891 84)⟩,⟨Z1487,Z3860,Z1487,Z1487⟩⟩,⟨⟨Z293,(R u121 (R u109 Z2126 109) 121),(R Z4856 u120 120),Z293⟩,⟨(R u28 Z549 28),(R u109 Z2438 109),(R (R Z5405 u114 114) u120 120),(R u28 Z549 28)⟩,⟨Z1056,(R u121 Z3060 121),Z6855,Z1056⟩,⟨(R u65 Z1689 65),Z4014,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z364 71),Z2232,(R (R Z4901 u120 120) u124 124),(R u71 Z364 71)⟩,⟨(R Z646 u79 79),(R u57 Z2522 57),(R (R Z5508 u124 124) u127 127),(R Z646 u79 79)⟩,⟨(R u71 Z1175 71),Z3375,Z7659,(R u71 Z1175 71)⟩,⟨(R u100 Z1751 100),Z4278,(R u100 Z1751 100),(R u100 Z1751 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u54 Z1936 54),(R Z4614 u124 124),(R u1 Z38 1)⟩,⟨Z469,Z2275,(R Z5275 u124 124),Z469⟩,⟨(R Z806 u79 79),(R u62 (R u54 Z2790 54) 62),(R (R Z5777 u114 114) u124 124),(R Z806 u79 79)⟩,⟨Z1341,Z3760,Z1341,Z1341⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u100 Z2067 100),(R Z4781 u120 120),(R u100 (R u84 Z187 84) 100)⟩,⟨Z491,(R u126 Z2386 126),Z5373,Z491⟩,⟨(R u84 Z904 84),(R u121 Z2962 121),(R (R Z5864 u115 115) u124 124),(R u84 Z904 84)⟩,⟨Z1553,Z3868,Z1553,Z1553⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z2159 u46 46) u58 58),(R Z4865 u120 120),(R u71 Z318 71)⟩,⟨(R u28 Z563 28),(R (R Z2477 u46 46) u64 64),(R Z5413 u124 124),(R u28 Z563 28)⟩,⟨Z1074,(R u126 Z3202 126),Z7193,Z1074⟩,⟨(R u65 Z1698 65),(R Z4044 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u1 Z398 1),Z2239,(R (R Z5045 u114 114) u124 124),(R u1 Z398 1)⟩,⟨Z685,(R u54 Z2579 54),(R (R Z5584 u120 120) u124 124),Z685⟩,⟨(R u57 Z1244 57),Z3458,Z7790,(R u57 Z1244 57)⟩,⟨(R u100 Z1796 100),(R Z4306 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u116 (R u100 Z1860 100) 116),(R Z4348 u114 114),(R u65 Z22 65)⟩,⟨(R u65 Z422 65),Z2246,(R Z5216 u114 114),(R u65 Z422 65)⟩,⟨(R Z704 u94 94),(R (R Z2767 u118 118) u125 125),(R Z5748 u124 124),(R Z704 u94 94)⟩,⟨(R u121 Z1274 121),Z3689,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1976 u118 118),(R (R Z4687 u114 114) u124 124),(R u65 Z71 65)⟩,⟨Z478,(R Z2291 u124 124),(R Z5299 u114 114),Z478⟩,⟨(R u1 Z817 1),Z2836,(R (R Z5804 u114 114) u120 120),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z3833,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z2112 121),(R Z4807 u114 114),(R u71 (R u65 Z232 65) 71)⟩,⟨Z529,(R u126 Z2394 126),(R Z5384 u114 114),Z529⟩,⟨(R Z969 u115 115),Z3018,(R (R (R Z5872 u120 120) u124 124) u127 127),(R Z969 u115 115)⟩,⟨(R u32 Z1563 32),Z3883,(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩,⟨⟨(R u71 Z326 71),Z2186,(R Z4874 u124 124),(R u71 Z326 71)⟩,⟨(R Z593 u92 92),Z2499,(R Z5461 u120 120),(R Z593 u92 92)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z3234 u61 61) u64 64),Z7420,(R (R Z1127 u94 94) u118 118)⟩,⟨Z1706,Z4212,Z1706,Z1706⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z1902 109),(R Z4532 u114 114),(R u65 Z29 65)⟩,⟨(R u65 Z431 65),Z2254,(R Z5234 u127 127),(R u65 Z431 65)⟩,⟨(R u32 Z774 32),(R u62 (R u54 Z2777 54) 62),(R Z5755 u114 114),(R u32 Z774 32)⟩,⟨(R u28 Z1291 28),Z3713,(R u28 Z1291 28),(R u28 Z1291 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z2016 71),(R (R Z4722 u120 120) u124 124),(R u71 (R u65 Z125 65) 71)⟩,⟨Z482,(R (R u109 Z2345 109) u125 125),(R Z5308 u124 124),Z482⟩,⟨(R u65 Z856 65),(R u54 Z2881 54),(R (R Z5841 u114 114) u124 124),(R u65 Z856 65)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z3854,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩⟩,⟨⟨Z288,(R u121 (R u109 Z2121 109) 121),(R Z4824 u124 124),Z288⟩,⟨Z543,(R u109 Z2428 109),(R Z5400 u120 120),Z543⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u57 Z3029 57),Z6784,(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z3986,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z2207,(R (R Z4891 u114 114) u120 120),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z621 u45 45),Z2505,(R (R Z5498 u114 114) u127 127),(R Z621 u45 45)⟩,⟨(R u71 Z1169 71),Z3333,Z7602,(R u71 Z1169 71)⟩,⟨(R u100 Z1740 100),(R Z4244 u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1920,(R Z4582 u124 124),(R u65 Z33 65)⟩,⟨Z459,(R u100 Z2270 100),Z5268,Z459⟩,⟨Z797,(R u62 (R u54 Z2786 54) 62),(R Z5771 u120 120),Z797⟩,⟨(R (R Z1337 u92 92) u94 94),Z3722,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z2030,Z4774,(R (R Z165 u20 20) u36 36)⟩,⟨Z487,(R u126 (R u109 Z2380 109) 126),(R Z5324 u120 120),Z487⟩,⟨(R u84 Z892 84),(R u121 Z2956 121),(R (R Z5858 u114 114) u124 124),(R u84 Z892 84)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3861,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨Z294,(R u121 (R u109 Z2128 109) 121),Z4859,Z294⟩,⟨(R u28 Z552 28),(R (R Z2452 u79 79) u127 127),(R (R Z5406 u114 114) u124 124),(R u28 Z552 28)⟩,⟨Z1058,(R (R (R Z3069 u115 115) u124 124) u127 127),Z7005,Z1058⟩,⟨(R u65 Z1692 65),Z4022,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z368 71),Z2236,(R (R Z4903 u124 124) u127 127),(R u71 Z368 71)⟩,⟨Z652,(R u121 Z2550 121),(R Z5539 u120 120),Z652⟩,⟨(R u84 Z1209 84),Z3382,Z7781,(R u84 Z1209 84)⟩,⟨(R u100 Z1753 100),Z4286,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1971 u118 118),(R Z4666 u124 124),(R u65 Z62 65)⟩,⟨Z470,(R u100 Z2277 100),(R Z5279 u114 114),Z470⟩,⟨(R (R Z807 u79 79) u96 96),(R u62 (R u54 Z2792 54) 62),(R (R Z5786 u120 120) u124 124),(R (R Z807 u79 79) u96 96)⟩,⟨(R Z1388 u92 92),Z3762,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u100 Z2074 100),(R Z4782 u124 124),(R u7 (R u1 Z195 1) 7)⟩,⟨Z492,(R u126 Z2388 126),Z5375,Z492⟩,⟨Z907,(R u121 Z2963 121),(R (R (R Z5866 u115 115) u120 120) u124 124),Z907⟩,⟨(R u32 Z1554 32),Z3875,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z2161 u46 46) u58 58),(R Z4866 u124 124),(R u71 Z319 71)⟩,⟨(R u28 Z565 28),(R (R Z2480 u46 46) u64 64),(R (R Z5415 u120 120) u124 124),(R u28 Z565 28)⟩,⟨Z1075,(R u126 Z3205 126),Z7198,Z1075⟩,⟨(R u65 Z1700 65),Z4082,(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u1 Z402 1),Z2240,(R Z5202 u114 114),(R u1 Z402 1)⟩,⟨Z691,(R (R Z2584 u52 52) u58 58),(R (R Z5586 u124 124) u127 127),Z691⟩,⟨(R u121 Z1265 121),Z3489,Z7793,(R u121 Z1265 121)⟩,⟨(R Z1817 u115 115),(R Z4310 u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10706 ok10706)
