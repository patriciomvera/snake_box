import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s27239 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263641866298) (lf 90117) (lf 90117)) (node (lf 12416589989) (lf 98964100350004) (lf 12416589989) (lf 12416589989)) (node (lf 1477224663142154248) (lf 8191246156226359771144) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3187075) (lf 1044949473765752868) (lf 3187075) (lf 3187075))) (node (node (lf 1187979) (lf 126453166162020) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8855419042361449857082) (lf 3154468903) (lf 3154468903)) (node (lf 12618104419007622332438) (lf 7453250294686092181516) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178801)) (node (node (lf 1515681) (lf 864776897073512476) (lf 1515681) (lf 1515681)) (node (lf 101167217918116) (lf 119853210615894) (lf 101167217918116) (lf 101167217918116)) (node (lf 9076843046387410583718) (lf 891809487940616212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408231)) (node (node (lf 53330676293663) (lf 94566053642284) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211743) (lf 936823494652624904) (lf 35738356211743) (lf 35738356211743)) (node (lf 132507192074417) (lf 1044949472826228758) (lf 132507192074417) (lf 132507192074417)) (lf 85770967646236))) (node (node (node (lf 89070240874630) (lf 1053947873035026443) (lf 89070240874630) (lf 89070240874630)) (node (lf 58827831877675) (lf 864791190724673590) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663117) (lf 855760899175251980) (lf 1663117) (lf 1663117)) (node (lf 3178765) (lf 7674755353052736733222) (lf 3178765) (lf 3178765))) (node (node (lf 1140957193) (lf 1080992560946429963) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 105559559307328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332690034775) (lf 1044939576550342668) (lf 53332690034775) (lf 53332690034775)) (lf 3162431)) (node (node (lf 120409073901723) (lf 85769960734748) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925158) (lf 119854821277786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407411962027) (lf 127556636950548) (lf 131407411962027) (lf 131407411962027)) (lf 3457393)) (node (node (lf 2885984291) (lf 1080958476085919788) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 6125012661583527231496) (lf 12819325087) (lf 12819325087)) (node (lf 9445818463007429755056) (lf 936849887898239002) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 94567060504620))) (node (node (node (lf 1122313) (lf 9060679752) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810634) (lf 981884781036519478) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 6051225687487578062860) (lf 14027448523) (lf 14027448523)) (node (lf 3211543) (lf 936849889374634032) (lf 3211543) (lf 3211543))) (node (node (lf 14026940553) (lf 7084360458003596869660) (lf 14026940553) (lf 14026940553)) (node (lf 16174686381) (lf 105559827939392) (lf 16174686381) (lf 16174686381)) (node (lf 7181459523) (lf 1071939182068416532) (lf 7181459523) (lf 7181459523)) (lf 3260743)) (node (node (lf 88521223397517) (lf 8634112140179386712092) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 131949449314400) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129856929871) (lf 7305631311597431685142) (lf 62129856929871) (lf 62129856929871)) (lf 3187075)) (node (node (lf 55528894275619) (lf 8633913994989921583156) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 6493992579054663139336) (lf 106115691323553) (lf 106115691323553)) (node (lf 7986798647) (lf 7305658338692754096160) (lf 7986798647) (lf 7986798647)) (lf 98961818288139))) (node (node (node (lf 80999653353768227677749252) (lf 119854821228555) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1080963974181027894) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 7010501415318493364236) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227941) (lf 127556637884486) (lf 3227941) (lf 3227941))) (node (node (lf 29139004465171) (lf 8486322014807327686684) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 8053768264) (lf 12148170915) (lf 12148170915)) (node (lf 128108608643239) (lf 1071944679626637332) (lf 128108608643239) (lf 128108608643239)) (lf 3359063)) (node (node (lf 6375596059) (lf 8633895976193365557292) (lf 6375596059) (lf 6375596059)) (node (lf 12953559227) (lf 6493884492663606050824) (lf 12953559227) (lf 12953559227)) (node (lf 16040943847) (lf 7674638250666331865110) (lf 16040943847) (lf 16040943847)) (lf 85771235688476)) (node (node (lf 10847144912193109417990) (lf 1080962874132201524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47833655337027) (lf 828759097586614280) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248936159) (lf 1044939577892519968) (lf 17248936159) (lf 17248936159)) (lf 100064618528822)))) (node (node (node (node (lf 155659) (lf 1080966172666970123) (lf 155659) (lf 155659)) (node (lf 15637717129) (lf 98964100382772) (lf 15637717129) (lf 15637717129)) (node (lf 12175256455500754599946) (lf 8191291192222633558024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 131948912345099) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1053944574500405306) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 828759097855049740) (lf 52232909840411) (lf 52232909840411)) (lf 3375413)) (node (node (lf 50031738724379) (lf 864776898415689756) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 128649974775894) (lf 30239992635415) (lf 30239992635415)) (node (lf 16108036326) (lf 1071953475719790612) (lf 16108036326) (lf 16108036326)) (lf 3391851)) (node (node (lf 10625756950164884652048) (lf 981879283209945132) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11732417495893667069982) (lf 5682272789415183171592) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 132507057856721) (lf 6272613645666841002010) (lf 132507057856721) (lf 132507057856721)) (lf 810742494416699403))) (node (node (node (lf 1409392645) (lf 105562176946240) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 100062269603894) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332376204) (lf 999876089398591500) (lf 129756332376204) (lf 129756332376204)) (node (lf 3326221) (lf 7305703380186586021930) (lf 3326221) (lf 3326221))) (node (node (lf 2214731785) (lf 6641602571436743295004) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 105561169920064) (lf 62126769446957) (lf 62126769446957)) (node (lf 12913148743045081579550) (lf 1044946173620207628) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 8634058096983858167836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653868811560468630) (lf 119854821310554) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1071986469458690218) (lf 1071967769371164692) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3391859)) (node (node (lf 11208532131) (lf 1080958476622889004) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 6125039683181291503624) (lf 1581121) (lf 1581121)) (node (lf 811059) (lf 7674737332057157451802) (lf 811059) (lf 811059)) (lf 1035922479140667403))) (node (node (node (lf 1188989885118226438) (lf 9328951382) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055131685) (lf 100062269800502) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 7305604284502109274124) (lf 13893198023) (lf 13893198023)) (node (lf 3326231) (lf 8191246178216592326704) (lf 3326231) (lf 3326231))) (node (node (lf 7674638256168252833928) (lf 810733701276532764) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174817457) (lf 105561170116672) (lf 16174817457) (lf 16174817457)) (node (lf 128658297348258) (lf 855768595756695572) (lf 128658297348258) (lf 128658297348258)) (lf 3457353)) (node (node (lf 87971467575436) (lf 1080949680529866780) (lf 87971467575436) (lf 87971467575436)) (node (lf 11584834533905444192282) (lf 128650914381924) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13503521126143666995278) (lf 6493992586751244533782) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 100064618266635)) (node (node (lf 10773348923200854310916) (lf 8043645206227906461748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557105825) (lf 828753600028393480) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577781943) (lf 7453250305681208459296) (lf 16577781943) (lf 16577781943)) (lf 98962757812235))) (node (node (node (lf 11611021453) (lf 6711672843) (lf 11611021453) (lf 11611021453)) (node (lf 103915460010125) (lf 864793391090106426) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 8781388846397831544844) (lf 16174948497) (lf 16174948497)) (node (lf 3260711) (lf 127557308973136) (lf 3260711) (lf 3260711))) (node (node (lf 47832446984211) (lf 837755297430192156) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388627) (lf 119854821228616) (lf 12282388627) (lf 12282388627)) (node (lf 135805324288199) (lf 792724797103849492) (lf 135805324288199) (lf 135805324288199)) (lf 3318163)) (node (node (lf 10805829787) (lf 8633913990591875072044) (lf 10805829787) (lf 10805829787)) (node (lf 12953559221) (lf 7674476113383164837896) (lf 12953559221) (lf 12953559221)) (node (lf 16040911055) (lf 936849887629803542) (lf 16040911055) (lf 16040911055)) (lf 85768618082311)) (node (node (lf 12282355879) (lf 1053941275965440052) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 8781442887394336833544) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847487) (lf 1044946174962384928) (lf 16577847487) (lf 16577847487)) (lf 100062269456395)))) (node (node (node (node (lf 548883) (lf 105562176553024) (lf 548883) (lf 548883)) (node (lf 15637880969) (lf 8855491096656953032756) (lf 15637880969) (lf 15637880969)) (node (lf 14698537163) (lf 675616911396077580) (lf 14698537163) (lf 14698537163)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 1302663) (lf 9329115236) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 1053944574500438074) (lf 12819243183) (lf 12819243183)) (node (lf 14899962010) (lf 1044931879968833548) (lf 14899962010) (lf 14899962010)) (lf 3506485)) (node (node (lf 85232590957989897410068490) (lf 85768618442780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503578646) (lf 8053882966) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630363545429098570) (lf 114361557975060) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3162479)) (node (node (lf 12953329823) (lf 8855419034664868462636) (lf 12953329823) (lf 12953329823)) (node (lf 106115691372703) (lf 6272568599774962565128) (lf 106115691372703) (lf 106115691372703)) (node (lf 141303419314353) (lf 1044923084815204378) (lf 141303419314353) (lf 141303419314353)) (lf 94567060275244))) (node (node (node (lf 73735) (lf 9060483144) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 981884780365398070) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 6051207673089068548108) (lf 6376005711) (lf 6376005711)) (node (lf 3260687) (lf 936849888971980842) (lf 3260687) (lf 3260687))) (node (node (lf 5436088337) (lf 774704904257503260) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 1053947873035206720) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332689952801) (lf 1044957168736649228) (lf 53332689952801) (lf 53332689952801)) (lf 3473729)) (node (node (lf 18143888236557) (lf 1035913683048071196) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526455) (lf 1080983765390327898) (lf 12953526455) (lf 12953526455)) (node (lf 16175177963) (lf 130857453862932) (lf 16175177963) (lf 16175177963)) (lf 3252619)) (node (node (lf 11476983971) (lf 819754094670823476) (lf 11476983971) (lf 11476983971)) (node (lf 1441187619047604256) (lf 7010483398720960593928) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2023603) (lf 6272631663363885400096) (lf 2023603) (lf 2023603)) (lf 94567060668460))) (node (node (node (lf 221195) (lf 119856096346202) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 100063611977782) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 6493974566855176880140) (lf 16040714439) (lf 16040714439)) (node (lf 3277083) (lf 1044949474571059248) (lf 3277083) (lf 3277083))) (node (node (lf 3422724115) (lf 8855247889082935050268) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 105561170149440) (lf 1466419) (lf 1466419)) (node (lf 195719848542244) (lf 765699900402040852) (lf 195719848542244) (lf 195719848542244)) (lf 3244363)) (node (node (lf 103364831715468) (lf 810742497637990444) (lf 103364831715468) (lf 103364831715468)) (node (lf 103916399583387) (lf 1080992561483350122) (lf 103916399583387) (lf 103916399583387)) (node (lf 13503521126143398363182) (lf 7305658333195195957270) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 126452897726475)) (node (node (lf 12148121765) (lf 8855301945472603127860) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595545776) (lf 7674593206973476683784) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 3080313) (lf 7674638256163890004000) (lf 3080313) (lf 3080313)) (lf 1053941278180196404))) (node (node (node (lf 647185) (lf 128651921014880) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 1035930175722291258) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 7453232280287582666764) (lf 5839151123) (lf 5839151123)) (node (lf 3195179) (lf 7674737351848366751806) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279781031942) (lf 8486340029205837201436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 131948912312392) (lf 1482805) (lf 1482805)) (node (lf 127008828350631) (lf 936839987327189012) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)) (node (node (lf 10671579287) (lf 864785693166534700) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 720650709317615624) (lf 12685058205) (lf 12685058205)) (node (lf 62129856716849) (lf 7674701301061115166742) (lf 62129856716849) (lf 62129856716849)) (lf 1035913685262712860)) (node (node (lf 12416508069) (lf 8486484157588052852788) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 936849886690279432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140753999085758) (lf 7453250307880231714852) (lf 140753999085758) (lf 140753999085758)) (lf 1080963975187660854)))) (node (node (node (node (lf 1335431) (lf 105559827677191) (lf 1335431) (lf 1335431)) (node (lf 1044936279761125512) (lf 837769592691966006) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1053962173398212746) (lf 747674506507747340) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 3227913) (lf 7453376409769309945894) (lf 3227913) (lf 3227913))) (node (node (lf 1695903) (lf 126452897874022) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1053944575440011322) (lf 16040452267) (lf 16040452267)) (node (lf 745501) (lf 999900281742016524) (lf 745501) (lf 745501)) (lf 3359035)) (node (node (lf 120407060603027) (lf 981870486714236956) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 119853479100506) (lf 105015642841239) (lf 105015642841239)) (node (lf 13355938164155175485482) (lf 936853181466918932) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3342703)) (node (node (lf 12953329809) (lf 1053936877919010860) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309487) (lf 7453160220494521352200) (lf 105015911309487) (lf 105015911309487)) (node (lf 9445818464107210014896) (lf 7453250302382673575962) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 94567060471852))) (node (node (node (lf 1122439) (lf 6711476235) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 1053942375477067830) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 7305586270103599759372) (lf 7449731147) (lf 7449731147)) (node (lf 3195157) (lf 1044943976610185258) (lf 3195157) (lf 3195157))) (node (node (lf 11879456909) (lf 8855211860285916020764) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 8486484164185122619456) (lf 16174686383) (lf 16174686383)) (node (lf 6913040483) (lf 891795194289242132) (lf 6913040483) (lf 6913040483)) (lf 3457347)) (node (node (lf 18143888187405) (lf 1035913683048103964) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 8053882976) (lf 12953526453) (lf 12953526453)) (node (lf 16175177901) (lf 8191048005539336503318) (lf 16175177901) (lf 16175177901)) (lf 3449251)) (node (node (lf 15235113123) (lf 837768491569725492) (lf 15235113123) (lf 15235113123)) (node (lf 106115691421873) (lf 8191075019440519381000) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121147495) (lf 7674584212968361459744) (lf 8121147495) (lf 8121147495)) (lf 864790088797028363))) (node (node (node (lf 1269899) (lf 119856096378970) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 100063612010550) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 7453205258689818394636) (lf 62127843434569) (lf 62127843434569)) (node (lf 3244321) (lf 999903583229689918) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 819740899860201500) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 1053947873974894656) (lf 3557187603) (lf 3557187603)) (node (lf 13208400242012121219142) (lf 891800691847462932) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244369)) (node (node (lf 4228128799) (lf 819749695953223724) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844221082) (lf 5903588682303826657288) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 132507192090799) (lf 7305676347593705472022) (lf 132507192090799) (lf 132507192090799)) (lf 810733698323546123)) (node (node (lf 56628540137507) (lf 98962489540660) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602263833815416992) (lf 6494019600652427411464) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17181802684) (lf 936849888300892192) (lf 17181802684) (lf 17181802684)) (lf 98965107179572))) (node (node (node (lf 385055) (lf 8053850123) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 102261292974138) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907479) (lf 6494019602851450667020) (lf 65427317907479) (lf 65427317907479)) (node (lf 3391789) (lf 1044949476047454278) (lf 3391789) (lf 3391789))) (node (node (lf 1319063) (lf 864776895194464284) (lf 1319063) (lf 1319063)) (node (lf 1387137825643986964) (lf 8053882952) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135805189808295) (lf 101166478606356) (lf 135805189808295) (lf 135805189808295)) (lf 3457381)) (node (node (lf 14966579351) (lf 94564443029548) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 101164196724744) (lf 35738356244535) (lf 35738356244535)) (node (lf 202317723467824) (lf 8191246163922941165590) (lf 202317723467824) (lf 202317723467824)) (lf 1053928081825431563)) (node (node (lf 15637815463) (lf 98962758172724) (lf 15637815463) (lf 15637815463)) (node (lf 15436669062) (lf 7305766411889671651336) (lf 15436669062) (lf 15436669062)) (node (lf 2105585) (lf 936849888569327652) (lf 2105585) (lf 2105585)) (lf 102263641669690))))) (node (node (node (node (node (lf 155653) (lf 102263910301754) (lf 155653) (lf 155653)) (node (lf 15637815461) (lf 1035926877187637300) (lf 15637815461) (lf 15637815461)) (node (lf 180325276262408) (lf 1044943974328483848) (lf 180325276262408) (lf 180325276262408)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 1187975) (lf 128649974808587) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 981886981401952314) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248573974) (lf 7674611223571009454092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211569)) (node (node (lf 1515657) (lf 8486367050803601473564) (lf 1515657) (lf 1515657)) (node (lf 103366241173668) (lf 119853479051350) (lf 103366241173668) (lf 103366241173668)) (node (lf 9076870068535266164902) (lf 909823886718533652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424615)) (node (node (lf 53330676293661) (lf 94564443144236) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576148527) (lf 999873890375335944) (lf 34638576148527) (lf 34638576148527)) (node (lf 141303419363537) (lf 1071984264730230806) (lf 141303419363537) (lf 141303419363537)) (lf 85769960259595))) (node (node (node (lf 872488965) (lf 1053947875249963072) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 8633941017687197483062) (lf 58827831894059) (lf 58827831894059)) (node (lf 1941713) (lf 891789696731086860) (lf 1941713) (lf 1941713)) (node (lf 3195149) (lf 1044946175365038118) (lf 3195149) (lf 3195149))) (node (node (lf 2214731789) (lf 1080992562758418538) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 105559827742784) (lf 1450033) (lf 1450033)) (node (lf 53332690034767) (lf 7674737324360576057356) (lf 53332690034767) (lf 53332690034767)) (lf 3244351)) (node (node (lf 120409073868947) (lf 981870487116922908) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 1035947767908565082) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407411765419) (lf 1071965570347876372) (lf 131407411765419) (lf 131407411765419)) (lf 3482023)) (node (node (lf 2886000675) (lf 94566053871660) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 828747002958528520) (lf 12819292335) (lf 12819292335)) (node (lf 974947) (lf 127555698114586) (lf 974947) (lf 974947)) (lf 94564711235595))) (node (node (node (lf 1188959098322862084) (lf 9329115208) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 8634058111277509328950) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 6272586616372495335436) (lf 14027448519) (lf 14027448519)) (node (lf 3227927) (lf 127555698294832) (lf 3227927) (lf 3227927))) (node (node (lf 11879587985) (lf 810733699665920028) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 1035933474257371200) (lf 106114751766673) (lf 106114751766673)) (node (lf 15772475619) (lf 747682203089190932) (lf 15772475619) (lf 15772475619)) (lf 3293511)) (node (node (lf 103914654638235) (lf 1035913684256079900) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414164371814629418) (lf 1053968763756265572) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 62129856897071) (lf 7674566193072293806102) (lf 62129856897071) (lf 62129856897071)) (lf 3219847)) (node (node (lf 29140078338053) (lf 837768494790950964) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744817) (lf 828752500516749320) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986667575) (lf 7674593220167616217120) (lf 7986667575) (lf 7986667575)) (lf 981883680853491723))) (node (node (node (lf 9887580933094851559428) (lf 119856096542810) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 864793388808405050) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716465226540187664) (lf 7453223273088327909388) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3162407) (lf 1071965575314260038) (lf 3162407) (lf 3162407))) (node (node (lf 1243008891726479364) (lf 8633895967397272535068) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12148170899) (lf 119853210615880) (lf 12148170899) (lf 12148170899)) (node (lf 135805726957799) (lf 891802890870751252) (lf 135805726957799) (lf 135805726957799)) (lf 3490135)) (node (node (lf 4228112407) (lf 819749698234925100) (lf 4228112407) (lf 4228112407)) (node (lf 12685107381) (lf 828739306377019400) (lf 12685107381) (lf 12685107381)) (node (lf 131407411994831) (lf 855785094336987158) (lf 131407411994831) (lf 131407411994831)) (lf 981870490002604060)) (node (node (lf 88859811120685952352403462) (lf 98964100153396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56629748359235) (lf 7305703361494888349704) (lf 56629748359235) (lf 56629748359235)) (node (lf 17248936127) (lf 8191246169420499304480) (lf 17248936127) (lf 17248936127)) (lf 981884783653765174)))) (node (node (node (node (lf 286731) (lf 1080966174479351866) (lf 286731) (lf 286731)) (node (lf 12416589961) (lf 8634112153373526245428) (lf 12416589961) (lf 12416589961)) (node (lf 12175328513094792527882) (lf 1044949471886704648) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935))) (node (node (lf 1302667) (lf 131950724382820) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 1080966172667281466) (lf 7449600047) (lf 7449600047)) (node (lf 12765570287405265141786) (lf 7010555458514021908492) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391797)) (node (node (lf 50031738740763) (lf 85767678918684) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 8053850198) (lf 34638307581975) (lf 34638307581975)) (node (lf 1925227) (lf 104465953177620) (lf 1925227) (lf 1925227)) (lf 3441003)) (node (node (lf 10625756967207516225552) (lf 981879283478380588) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11732412989545260630046) (lf 5903633718300100444168) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 132507057856689) (lf 828750302701420570) (lf 132507057856689) (lf 132507057856689)) (lf 837764097751072812))) (node (node (node (lf 2483134469) (lf 105561169854475) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1035927976699035702) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 127552744226828) (lf 1695823) (lf 1695823)) (node (lf 3162383) (lf 7674638261661448142890) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 6715389547731715719196) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 981890277923536960) (lf 62126769446929) (lf 62126769446929)) (node (lf 14967070927) (lf 8191291194421656813580) (lf 14967070927) (lf 14967070927)) (lf 3375425)) (node (node (lf 8043618172539877081226) (lf 8855419025868775440412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288719541) (lf 1035947769116541018) (lf 106115288719541) (lf 106115288719541)) (node (lf 1071986469458493610) (lf 999913472794427412) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473779)) (node (node (lf 11476967587) (lf 819754093060210740) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 6272613635771236352008) (lf 35738356162593) (lf 35738356162593)) (node (lf 679987) (lf 8191246166121964421146) (lf 679987) (lf 679987)) (lf 1053936879865249836))) (node (node (node (lf 1187977) (lf 126450683002891) (lf 1187977) (lf 1187977)) (node (lf 26941055131661) (lf 1035927976699232310) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 6051252709085342334988) (lf 14966972619) (lf 14966972619)) (node (lf 3162395) (lf 1044943977012838448) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 810733701544968220) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 1035933474257403968) (lf 16174686353) (lf 16174686353)) (node (lf 23891583074) (lf 891797393312530452) (lf 23891583074) (lf 23891583074)) (lf 3490121)) (node (node (lf 103364831715482) (lf 810742495758942252) (lf 103364831715482) (lf 103364831715482)) (node (lf 105016045559979) (lf 131949449314404) (lf 105016045559979) (lf 105016045559979)) (node (lf 13503521126143666995246) (lf 7305649325995941199894) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 9060286475)) (node (node (lf 11611185315) (lf 864790090944610356) (lf 11611185315) (lf 11611185315)) (node (lf 141300197695665) (lf 7010510420318724866056) (lf 141300197695665) (lf 141300197695665)) (node (lf 25233924214) (lf 1044928582776078368) (lf 25233924214) (lf 25233924214)) (lf 98965375451188))) (node (node (node (lf 11611119757) (lf 9328951392) (lf 11611119757) (lf 11611119757)) (node (lf 6936768500368374268044) (lf 102260353335354) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131955422773392) (lf 6494001588452941152268) (lf 131955422773392) (lf 131955422773392)) (node (lf 3309863) (lf 1071971072872398928) (lf 3309863) (lf 3309863))) (node (node (lf 47832447049751) (lf 8043618171436002656284) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 6711672904) (lf 12550824099) (lf 12550824099)) (node (lf 128108608413863) (lf 101166210138132) (lf 128108608413863) (lf 128108608413863)) (lf 3342687)) (node (node (lf 10805829783) (lf 837764096744439852) (lf 10805829783) (lf 10805829783)) (node (lf 12953559213) (lf 8190984947447971807240) (lf 12953559213) (lf 12953559213)) (node (lf 16040911023) (lf 127555698081814) (lf 16040911023) (lf 16040911023)) (lf 85770967482396)) (node (node (lf 15503646887) (lf 98964100268084) (lf 15503646887) (lf 15503646887)) (node (lf 56630687948871) (lf 855785093397463048) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577716415) (lf 1044949473497317408) (lf 16577716415) (lf 16577716415)) (lf 100064887078966)))) (node (node (node (node (lf 548899) (lf 105562444988480) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 1053941276905127988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15772278987) (lf 693631310173995020) (lf 15772278987) (lf 15772278987)) (node (lf 3383707) (lf 127555698212902) (lf 3383707) (lf 3383707))) (node (node (lf 1433735) (lf 1053968763756265483) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1080966172667314234) (lf 16040468655) (lf 16040468655)) (node (lf 122060489179290) (lf 891813890684928012) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 102815008792731) (lf 1035913683047874588) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437512780695877238806) (lf 126451891093590) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630363545429098538) (lf 15570763796) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3211631)) (node (node (lf 10805813393) (lf 981879284820557868) (lf 10805813393) (lf 10805813393)) (node (lf 12953575607) (lf 6493929528659879837704) (lf 12953575607) (lf 12953575607)) (node (lf 132506789224625) (lf 7453223280784909303834) (lf 132506789224625) (lf 132506789224625)) (lf 94567328710700))) (node (node (node (lf 188423) (lf 9328918600) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 100062001283126) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 6124994649384040972300) (lf 7449747535) (lf 7449747535)) (node (lf 3293455) (lf 127555698245674) (lf 3293455) (lf 3293455))) (node (node (lf 5436219409) (lf 774704904525938716) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 105561170034752) (lf 11879702701) (lf 11879702701)) (node (lf 6510223393) (lf 747680004065902612) (lf 6510223393) (lf 6510223393)) (lf 3506497)) (node (node (lf 2214830107) (lf 1053928081825988636) (lf 2214830107) (lf 2214830107)) (node (lf 12953526455) (lf 126450683117664) (lf 12953526455) (lf 12953526455)) (node (lf 1941739) (lf 7010456384819777716246) (lf 1941739) (lf 1941739)) (lf 3375481)) (node (node (lf 12013854883) (lf 819754094939258932) (lf 12013854883) (lf 12013854883)) (node (lf 1441187619047604256) (lf 7305631303900850290696) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859763) (lf 6493992592248802672672) (lf 1859763) (lf 1859763)) (lf 94566053412875))) (node (node (node (lf 352267) (lf 119853479051271) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 1035927976699265078) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 828750301761896460) (lf 16040845519) (lf 16040845519)) (node (lf 3326235) (lf 891817192172601406) (lf 3326235) (lf 3326235))) (node (node (lf 5570207763) (lf 810733702887145500) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 8634112159970596012096) (lf 3691421747) (lf 3691421747)) (node (lf 23891583012) (lf 792721498568917012) (lf 23891583012) (lf 23891583012)) (lf 3293515)) (node (node (lf 1302559) (lf 8486313016404165951532) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 630578715964833800) (lf 105015911276715) (lf 105015911276715)) (node (lf 132507192090855) (lf 7674593214670058078230) (lf 132507192090855) (lf 132507192090855)) (lf 131950455947275)) (node (node (lf 98967590576290) (lf 864790092555223092) (lf 98967590576290) (lf 98967590576290)) (node (lf 9445602264933595545760) (lf 8191102041038283653128) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2105581) (lf 1044931881311010848) (lf 2105581) (lf 2105581)) (lf 1080962875676033076))) (node (node (node (lf 253963) (lf 128649974775819) (lf 253963) (lf 253963)) (node (lf 8707709974640019669132) (lf 1053944574500208698) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 7674593209172499939340) (lf 6107586627) (lf 6107586627)) (node (lf 3244331) (lf 1044946176975650878) (lf 3244331) (lf 3244331))) (node (node (lf 12282159251) (lf 8633913981795782049820) (lf 12282159251) (lf 12282159251)) (node (lf 29140480991253) (lf 8053850184) (lf 29140480991253) (lf 29140480991253)) (node (lf 135805726941383) (lf 127554489204756) (lf 135805726941383) (lf 135805726941383)) (lf 3375461)) (node (node (lf 12819095707) (lf 8633941012189639344172) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 738665108095533064) (lf 12684992669) (lf 12684992669)) (node (lf 202317723713616) (lf 8191210135125922136086) (lf 202317723713616) (lf 202317723713616)) (lf 1035913683047514123)) (node (node (lf 15637733541) (lf 8634058110177997701172) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821735768159698950) (lf 999900281473581064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140753998954686) (lf 1044928583044513828) (lf 140753998954686) (lf 140753998954686)) (lf 100064618807350)))) (node (node (node (node (lf 1204363) (lf 105559827677195) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230536) (lf 837769592960401462) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1712331) (lf 765688905285664780) (lf 1712331) (lf 1712331)) (node (lf 3260681) (lf 7674737338654227218470) (lf 3260681) (lf 3260681))) (node (node (lf 1695919) (lf 126451891093515) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1080966173204283450) (lf 12819226791) (lf 12819226791)) (node (lf 794653) (lf 127555697999884) (lf 794653) (lf 794653)) (lf 3391803)) (node (node (lf 120409073885339) (lf 85768350122012) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 1035947767908532314) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407546245323) (lf 909835981346619412) (lf 131407546245323) (lf 131407546245323)) (lf 3375473)) (node (node (lf 864779649745649808) (lf 94566053838892) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911309471) (lf 7674521149379438624776) (lf 105015911309471) (lf 105015911309471)) (node (lf 8892402629997261095088) (lf 7305703371390492999706) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 94564442800139))) (node (node (node (lf 1237127) (lf 9328951368) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 1080963973643943990) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 7674521151578461880332) (lf 6375989319) (lf 6375989319)) (node (lf 3227925) (lf 7674755355251759988778) (lf 3227925) (lf 3227925))) (node (node (lf 14026940557) (lf 774704905868115996) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607919) (lf 8634058116775067467840) (lf 132504104607919) (lf 132504104607919)) (node (lf 7181475939) (lf 909809593067159572) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 2214830101) (lf 1053928081826021404) (lf 2214830101) (lf 2214830101)) (node (lf 1515701) (lf 1053968763756265568) (lf 1515701) (lf 1515701)) (node (lf 1941677) (lf 6051252714582900473878) (lf 1941677) (lf 1941677)) (lf 3473785)) (node (node (lf 8338730055520019054755) (lf 8043618184630142189620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691421857) (lf 1044923083607244808) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121147479) (lf 1044925284241145888) (lf 8121147479) (lf 8121147479)) (lf 864790093830291508))) (node (node (node (lf 1400971) (lf 1035947767908483083) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 1035927977907241014) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192777) (lf 7674566187574735667212) (lf 62128917192777) (lf 62128917192777)) (node (lf 3277089) (lf 127556101013566) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 8043600157037493141532) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 6443155528) (lf 3959873587) (lf 3959873587)) (node (lf 13208400238163494748198) (lf 909815090625380372) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260753)) (node (node (lf 6375612447) (lf 8043600165833586163756) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 6051162634893771505672) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16175194343) (lf 7453250300183650320406) (lf 16175194343) (lf 16175194343)) (lf 810733704162213916)) (node (node (lf 56628540203047) (lf 98962757976116) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033746499) (lf 828755799051681800) (lf 5033746499) (lf 5033746499)) (node (lf 17249001711) (lf 127555698163744) (lf 17249001711) (lf 17249001711)) (lf 98964099989515))) (node (node (node (lf 647199) (lf 9329115232) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 102262635151418) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 828755799320117260) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440941) (lf 1044957172628963398) (lf 3440941) (lf 3440941))) (node (node (lf 1237129) (lf 864776896133988380) (lf 1237129) (lf 1237129)) (node (lf 169328347742228) (lf 1080990361923141704) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076870068535266394310) (lf 909820588183601172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506533)) (node (node (lf 14966841503) (lf 94564711465004) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244527) (lf 855758700151996424) (lf 35738356244527) (lf 35738356244527)) (node (lf 132507192107241) (lf 1044943975268007958) (lf 132507192107241) (lf 132507192107241)) (lf 1080949681536499740)) (node (node (lf 12416508041) (lf 1035926877187604532) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1044939576281907208) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105537) (lf 7674737337554715590692) (lf 2105537) (lf 2105537)) (lf 102259413696523))))) (node (node (node (node (node (lf 286725) (lf 102261292744715) (lf 286725) (lf 286725)) (node (lf 12416491657) (lf 1053941275965554740) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 8781541966586139164680) (lf 1663051) (lf 1663051)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 1302673) (lf 128652189450340) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 102261293056058) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 8191120057635816423436) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 101165808402568) (lf 8633941003393546321948) (lf 101165808402568) (lf 101165808402568)) (node (lf 103366442524836) (lf 1080983764853276758) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076870067985174806694) (lf 936845484885409812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 53330676293649) (lf 94564711579692) (lf 53330676293649) (lf 53330676293649)) (node (lf 34638576148511) (lf 127552475791368) (lf 34638576148511) (lf 34638576148511)) (node (lf 141303419363505) (lf 6051252716781923729434) (lf 141303419363505) (lf 141303419363505)) (lf 85771236081692))) (node (node (node (lf 1409359877) (lf 1080969472745799744) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 100061330079798) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712269) (lf 909804095509004300) (lf 1712269) (lf 1712269)) (node (lf 3244301) (lf 8781559997477323096102) (lf 3244301) (lf 3244301))) (node (node (lf 3288473613) (lf 128651921129578) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 1035933474257174592) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909938767) (lf 8191246158425383026700) (lf 52232909938767) (lf 52232909938767)) (lf 3309887)) (node (node (lf 6862900449933387776138) (lf 981870487385358364) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076626847213796245654) (lf 1053962166686482522) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 129207851638955) (lf 936859778536783892) (lf 129207851638955) (lf 129207851638955)) (lf 3539313)) (node (node (lf 3422871587) (lf 1035922480349102124) (lf 3422871587) (lf 3422871587)) (node (lf 12819292319) (lf 7305604282303086018568) (lf 12819292319) (lf 12819292319)) (node (lf 974899) (lf 8191210137324945391642) (lf 974899) (lf 974899)) (lf 94567328940076))) (node (node (node (lf 9740205138888510980100) (lf 9060483158) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 8855419040162426601526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 828747003226963980) (lf 14966989007) (lf 14966989007)) (node (lf 3277079) (lf 7305766433879904206896) (lf 3277079) (lf 3277079))) (node (node (lf 14027071633) (lf 810733700605444124) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 1053947873035288640) (lf 132503030833297) (lf 132503030833297)) (node (lf 15504007331) (lf 765696601867108372) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 103914386186381) (lf 8855491083462813499420) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814629402) (lf 126451891093604) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61030076833871) (lf 1044923084546768918) (lf 61030076833871) (lf 61030076833871)) (lf 3416479)) (node (node (lf 55528894341157) (lf 864790089333997620) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744801) (lf 6272640657369000624136) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023655) (lf 1044926383752790048) (lf 2023655) (lf 2023655)) (lf 981883684142137396))) (node (node (node (lf 9887652990688889487364) (lf 6711672839) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 864793389747929146) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771728) (lf 7674584201973245181964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3211559) (lf 936859785516154954) (lf 3211559) (lf 3211559))) (node (node (lf 1243022085866012676) (lf 8855256896282189807644) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12550856883) (lf 119853479051336) (lf 12550856883) (lf 12550856883)) (node (lf 131407277777095) (lf 936838887815544852) (lf 131407277777095) (lf 131407277777095)) (lf 3391835)) (node (node (lf 6375596055) (lf 837764093523214380) (lf 6375596055) (lf 6375596055)) (node (lf 12685107373) (lf 7305541231908302716936) (lf 12685107373) (lf 12685107373)) (node (lf 16040943823) (lf 891813891356016662) (lf 16040943823) (lf 16040943823)) (lf 85770967449628)) (node (node (lf 12282290339) (lf 98962489655348) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 7674638242969750470664) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248805055) (lf 1044943975939096608) (lf 17248805055) (lf 17248805055)) (lf 100064618610742)))) (node (node (node (node (lf 548875) (lf 102263642062906) (lf 548875) (lf 548875)) (node (lf 15637881009) (lf 8855473082258443518004) (lf 15637881009) (lf 15637881009)) (node (lf 12175328519692063694858) (lf 1044957168468213768) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251))) (node (node (lf 1433739) (lf 9060679780) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 102262635233338) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 7305703363693911605260) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 981870486714122268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65424633159703) (lf 128649974808662) (lf 65424633159703) (lf 65424633159703)) (node (lf 61030076801099) (lf 108863999754260) (lf 61030076801099) (lf 61030076801099)) (lf 3457387)) (node (node (lf 10805829789) (lf 8486484153190006341676) (lf 10805829789) (lf 10805829789)) (node (lf 106115691405495) (lf 6051207670890045292552) (lf 106115691405495) (lf 106115691405495)) (node (lf 132507057660081) (lf 7010483408616565243930) (lf 132507057660081) (lf 132507057660081)) (lf 837764092583575563))) (node (node (node (lf 2483200005) (lf 105562445381696) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 1053942375476953142) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 1071933684510261260) (lf 5436465227) (lf 5436465227)) (node (lf 3211535) (lf 1044931881982099498) (lf 3211535) (lf 3211535))) (node (node (lf 5435957257) (lf 774704902646890524) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 105559559422016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967070879) (lf 1044949472155140108) (lf 14967070879) (lf 14967070879)) (lf 3408193)) (node (node (lf 1286173) (lf 981870488727535644) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 8855491117547673960538) (lf 12416639157) (lf 12416639157)) (node (lf 1062978719843958954) (lf 127557308121108) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506547)) (node (node (lf 12013838499) (lf 819754093999734836) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028272) (lf 6493974564656153624584) (lf 175926223028272) (lf 175926223028272)) (node (lf 1666396739890462770) (lf 1044943975536443418) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053936877918584843))) (node (node (node (lf 1138699) (lf 131950455947350) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 1053942375477149750) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 6125039685380314759180) (lf 16040714443) (lf 16040714443)) (node (lf 3195163) (lf 7674755358550294872112) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 8486313007608072929308) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 1053947873035321408) (lf 132504104607889) (lf 132504104607889)) (node (lf 195719848542244) (lf 909811792090447892) (lf 195719848542244) (lf 195719848542244)) (lf 3162443)) (node (node (lf 846764701413228684) (lf 8043591158634331406380) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105016045559963) (lf 1053968764695822438) (lf 105016045559963) (lf 105016045559963)) (node (lf 110620845065368920025317422) (lf 7674584207470803320854) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9060401163)) (node (node (lf 12148056227) (lf 864790091213045812) (lf 12148056227) (lf 12148056227)) (node (lf 141300197630113) (lf 7305658325498614562824) (lf 141300197630113) (lf 141300197630113)) (node (lf 25233924214) (lf 828759099197227040) (lf 25233924214) (lf 25233924214)) (lf 1035926877187244043))) (node (node (node (lf 774704907479523466) (lf 126452897726560) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 102261024423994) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 828753600296828940) (lf 6107619411) (lf 6107619411)) (node (lf 3326247) (lf 127558248497246) (lf 3326247) (lf 3326247))) (node (node (lf 10256632915856606773254) (lf 837755299040804892) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 126450683084872) (lf 12550824083) (lf 12550824083)) (node (lf 131407143526599) (lf 891803990382395412) (lf 131407143526599) (lf 131407143526599)) (lf 3440993)) (node (node (lf 12819112095) (lf 864785692227010604) (lf 12819112095) (lf 12819112095)) (node (lf 12953559197) (lf 1044912088490803208) (lf 12953559197) (lf 12953559197)) (node (lf 8855513644349823500462) (lf 1071957876451164182) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 85768618082315)) (node (node (lf 8486322024707295297670) (lf 981883681256456244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 891813890416492552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040845503) (lf 828753601907441700) (lf 16040845503) (lf 16040845503)) (lf 1035927976698888203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105558888153099) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936280432230564) (lf 1080962874669400116) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772377291) (lf 720652908340871180) (lf 15772377291) (lf 15772377291)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 1695879) (lf 1080990363466727526) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 102262635266106) (lf 11745452199) (lf 11745452199)) (node (lf 14698496154) (lf 909828289194442764) (lf 14698496154) (lf 14698496154)) (lf 3359031)) (node (node (lf 120407194837147) (lf 1053928081825792028) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 128650914381910) (lf 105015777091751) (lf 105015777091751)) (node (lf 1630363545428901930) (lf 130854232637460) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3285391)) (node (node (lf 12953329821) (lf 94564711661612) (lf 12953329821) (lf 12953329821)) (node (lf 12953575599) (lf 828744803935240200) (lf 12953575599) (lf 12953575599)) (node (lf 141303419117745) (lf 828753601236353050) (lf 141303419117745) (lf 141303419117745)) (lf 94563771711499))) (node (node (node (lf 319495) (lf 6711476231) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 100062269718582) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 6272568601973985820684) (lf 5302214727) (lf 5302214727)) (node (lf 3326223) (lf 7453376411968333201450) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 8486276978811053899804) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 981890278326222912) (lf 132503030849709) (lf 132503030849709)) (node (lf 1585320401457250336) (lf 765694402843820052) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522881)) (node (node (lf 15944730714125) (lf 1080949679992864796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515703) (lf 128649974808672) (lf 1515703) (lf 1515703)) (node (lf 15906726061) (lf 7305604289999667413014) (lf 15906726061) (lf 15906726061)) (lf 3408249)) (node (node (lf 15235080355) (lf 8633895980591412068404) (lf 15235080355) (lf 15235080355)) (node (lf 175926222913568) (lf 7453205256490795139080) (lf 175926222913568) (lf 175926222913568)) (node (lf 16510632114) (lf 7010501426313609642016) (lf 16510632114) (lf 16510632114)) (lf 94567329103916))) (node (node (node (lf 614411) (lf 119855827943514) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 1053942375477182518) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 7010483400919983849484) (lf 1712209) (lf 1712209)) (node (lf 3178785) (lf 909831590682116158) (lf 3178785) (lf 3178785))) (node (node (lf 1812127763) (lf 6863008536317934354460) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 1035933475465379904) (lf 3959857203) (lf 3959857203)) (node (lf 1892455) (lf 101165807435796) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 2214846491) (lf 8633886968994110799916) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 5534653800828964536328) (lf 105015911211163) (lf 105015911211163)) (node (lf 16175194347) (lf 1044926383081701398) (lf 16175194347) (lf 16175194347)) (lf 9060679691)) (node (node (lf 1368103) (lf 98961818452020) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 1044926382142177288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2105533) (lf 891813892027105312) (lf 2105533) (lf 2105533)) (lf 1080962874132037643))) (node (node (node (lf 385035) (lf 131950455947360) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 102262635036730) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834326425623) (lf 1044926382410612748) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260715) (lf 1044946177512521798) (lf 3260715) (lf 3260715))) (node (node (lf 12282224791) (lf 8855274910680699322396) (lf 12282224791) (lf 12282224791)) (node (lf 169328347856932) (lf 128649974808648) (lf 169328347856932) (lf 169328347856932)) (node (lf 135805726941351) (lf 1071947978161569812) (lf 135805726941351) (lf 135805726941351)) (lf 3391845)) (node (node (lf 14966579355) (lf 864785694508711980) (lf 14966579355) (lf 14966579355)) (node (lf 7084401006900703232156) (lf 747672307484491784) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 202317723713584) (lf 7453376400973216923670) (lf 202317723713584) (lf 202317723713584)) (lf 1035913685531148316)) (node (node (lf 12416589991) (lf 8855419039062914973748) (lf 12416589991) (lf 12416589991)) (node (lf 13826056326) (lf 127555697967112) (lf 13826056326) (lf 13826056326)) (node (lf 140753462083774) (lf 7674638258362913259556) (lf 140753462083774) (lf 140753462083774)) (lf 100063611633675)))) (node (node (node (node (lf 1335435) (lf 105562445217856) (lf 1335435) (lf 1335435)) (node (lf 1044936280432214152) (lf 837769594302578742) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027415693) (lf 792710503452540940) (lf 14027415693) (lf 14027415693)) (node (lf 3293449) (lf 8191246172719034187814) (lf 3293449) (lf 3293449))) (node (node (lf 7600842271574581133446) (lf 126453166309478) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 105558888218688) (lf 16040452263) (lf 16040452263)) (node (lf 191321466421276) (lf 7305766414088694906892) (lf 191321466421276) (lf 191321466421276)) (lf 3440955)) (node (node (lf 102815008776339) (lf 85768618557468) (lf 102815008776339) (lf 102815008776339)) (node (lf 135801968320663) (lf 1053962166686449754) (lf 135801968320663) (lf 135801968320663)) (node (lf 131407546245291) (lf 936857579513495572) (lf 131407546245291) (lf 131407546245291)) (lf 3408241)) (node (node (lf 1335331) (lf 1035922479141126188) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 1044917586049024008) (lf 12819325111) (lf 12819325111)) (node (lf 9445818464107209818288) (lf 891813891624452122) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 94567328907308))) (node (node (node (lf 1368199) (lf 128651921014856) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 100063611895862) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 1044917586317459468) (lf 7449731143) (lf 7449731143)) (node (lf 3277077) (lf 891813893100847152) (lf 3277077) (lf 3277077))) (node (node (lf 10805715081) (lf 6715425576528734748700) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 8855419045659984740416) (lf 12953460909) (lf 12953460909)) (node (lf 6778806339) (lf 936831191234035732) (lf 6778806339) (lf 6778806339)) (lf 3211591)) (node (node (lf 2214830093) (lf 1080949679992897564) (lf 2214830093) (lf 2214830093)) (node (lf 1581241) (lf 126451891093600) (lf 1581241) (lf 1581241)) (node (lf 1957999) (lf 6125039690877872898070) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 1351717) (lf 837768493180338228) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 8781370829800298774536) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121147447) (lf 6494001599448057430048) (lf 8121147447) (lf 8121147447)) (lf 98965106786356))) (node (node (node (lf 1663115) (lf 1035947770391609434) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 8855491097756464660534) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 1044923083875680268) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326241) (lf 936857586492899398) (lf 3326241) (lf 3326241))) (node (node (lf 12013756563) (lf 819740900531290140) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 6711590984) (lf 12282405043) (lf 12282405043)) (node (lf 131407277777123) (lf 936836688792256532) (lf 131407277777123) (lf 131407277777123)) (lf 3293521)) (node (node (lf 2080595991) (lf 819749696624312364) (lf 2080595991) (lf 2080595991)) (node (lf 846779546229620890) (lf 6124949611188743929864) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16175194319) (lf 828759098526138390) (lf 16175194319) (lf 16175194319)) (lf 819740903416971292)) (node (node (lf 10846928735012479320070) (lf 1035926877187407924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11880144581317376917571) (lf 7305676339897124077576) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 17249001695) (lf 1071957877122252832) (lf 17249001695) (lf 17249001695)) (lf 98965375615028))) (node (node (node (lf 647215) (lf 126452897726564) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 981886979791339578) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672326) (lf 7010528436916257636364) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3457325) (lf 1071984267951456326) (lf 3457325) (lf 3457325))) (node (node (lf 1515671) (lf 8043645193033766928412) (lf 1515671) (lf 1515671)) (node (lf 846777897163571364) (lf 128650914381896) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076870068535266394278) (lf 127554757672980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539301)) (node (node (lf 1318945) (lf 1035922479140896812) (lf 1318945) (lf 1318945)) (node (lf 35738356244511) (lf 891787497707831304) (lf 35738356244511) (lf 35738356244511)) (node (lf 141303419363561) (lf 7674755344256643710998) (lf 141303419363561) (lf 141303419363561)) (lf 1080949681804935196)) (node (node (lf 15637880999) (lf 1053941275965521972) (lf 15637880999) (lf 15637880999)) (node (lf 180325276262470) (lf 7453376393276635529224) (lf 180325276262470) (lf 180325276262470)) (node (lf 17248952513) (lf 8191246171619522560036) (lf 17248952513) (lf 17248952513)) (lf 102260353220619))))) (node (node (node (node (node (lf 548869) (lf 1035930175722176523) (lf 548869) (lf 548869)) (node (lf 15637880997) (lf 1080962874132430900) (lf 15637880997) (lf 15637880997)) (node (lf 58829174300739) (lf 7674755336560062316552) (lf 58829174300739) (lf 58829174300739)) (node (lf 3260675) (lf 7305703377987562766374) (lf 3260675) (lf 3260675))) (node (node (lf 1433745) (lf 131950455947364) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1035930175722487866) (lf 4228243495) (lf 4228243495)) (node (lf 6107586587) (lf 1044928581433901068) (lf 6107586587) (lf 6107586587)) (lf 3309873)) (node (node (lf 1269787) (lf 8855301932278463594524) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 6711672918) (lf 1499191) (lf 1499191)) (node (lf 16175145191) (lf 127555160375316) (lf 16175145191) (lf 16175145191)) (lf 3359083)) (node (node (lf 10625612834976808796176) (lf 94566053756972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893935505438) (lf 1071931485487005704) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 132507191877809) (lf 6125039693076896153626) (lf 132507191877809) (lf 132507191877809)) (lf 810742499986800684))) (node (node (node (lf 2483101701) (lf 105561169854471) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 100062001168438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1941645) (lf 936825693675880460) (lf 1941645) (lf 1941645)) (node (lf 3260685) (lf 8191291208715307974694) (lf 3260685) (lf 3260685))) (node (node (lf 5435957261) (lf 131950456012912) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 1053947873035092032) (lf 35737416605713) (lf 35737416605713)) (node (lf 12913153249393756454942) (lf 1044943974596919308) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326271)) (node (node (lf 8043492070650799079562) (lf 8486484144393913319452) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651826838) (lf 1080983764853358682) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1071986469458690250) (lf 127556905418772) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3359091)) (node (node (lf 6644097059) (lf 1053936878858616876) (lf 6644097059) (lf 6644097059)) (node (lf 7084410014100092207262) (lf 6051252706886319079432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 811091) (lf 7453376403172240179226) (lf 811091) (lf 811091)) (lf 1035922481355735084))) (node (node (node (lf 9740205138888510980100) (lf 6711590923) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 981884782378696758) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 7010456379322219577356) (lf 16040730831) (lf 16040730831)) (node (lf 3293463) (lf 7674737344151785357360) (lf 3293463) (lf 3293463))) (node (node (lf 14027202705) (lf 8043591149838238384156) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 1080969471202164800) (lf 12953460881) (lf 12953460881)) (node (lf 15772442787) (lf 792718200033984532) (lf 15772442787) (lf 15772442787)) (lf 3424585)) (node (node (lf 103914654638221) (lf 1053928082765594652) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414162721943142426) (lf 1080992560946430052) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61030076833839) (lf 6125057705276382412822) (lf 61030076833839) (lf 61030076833839)) (lf 3383707)) (node (node (lf 55528894275589) (lf 864790090273521716) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115557171377) (lf 6494001586253917896712) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023607) (lf 7305676353091263610912) (lf 2023607) (lf 2023607)) (lf 98965106982964))) (node (node (node (lf 95118293082253) (lf 9060515936) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 8855301948771138011194) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948559) (lf 1044925282898968588) (lf 16174948559) (lf 16174948559)) (node (lf 3227943) (lf 127556906319946) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 819740902141902876) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1053962166686400584) (lf 12282388643) (lf 12282388643)) (node (lf 131407277777063) (lf 765703198936973332) (lf 131407277777063) (lf 131407277777063)) (lf 3178845)) (node (node (lf 6375858207) (lf 837764095402262572) (lf 6375858207) (lf 6375858207)) (node (lf 12685107357) (lf 7453115184498247565320) (lf 12685107357) (lf 12685107357)) (node (lf 16040943791) (lf 909828289865531414) (lf 16040943791) (lf 16040943791)) (lf 85771235885084)) (node (node (lf 15503515811) (lf 98962758090804) (lf 15503515811) (lf 15503515811)) (node (lf 56630151028807) (lf 1044931879700398088) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847519) (lf 7674755349754201849888) (lf 16577847519) (lf 16577847519)) (lf 100064887046198)))) (node (node (node (node (lf 286739) (lf 102262634921995) (lf 286739) (lf 286739)) (node (lf 15637815433) (lf 1035926878395613236) (lf 15637815433) (lf 15637815433)) (node (lf 99740291233317385788735498) (lf 1071984263790706696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3482023) (lf 936849888703545382) (lf 3482023) (lf 3482023))) (node (node (lf 1695883) (lf 8053882891) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 1035930175722520634) (lf 11879702695) (lf 11879702695)) (node (lf 14899962058) (lf 8191147079233580695564) (lf 14899962058) (lf 14899962058)) (lf 3473717)) (node (node (lf 85232590831888008332066826) (lf 85768350007324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503578662) (lf 131948912345174) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61030076604459) (lf 111063023042580) (lf 61030076604459) (lf 61030076604459)) (lf 3539307)) (node (node (lf 106113677910173) (lf 8634058105779951190060) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 6124994647185017716744) (lf 12953575611) (lf 12953575611)) (node (lf 141303419314385) (lf 7305631313796454940698) (lf 141303419314385) (lf 141303419314385)) (lf 864785690750451723))) (node (node (node (lf 1105927) (lf 9060401224) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 100063611781174) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 5903633720499123699724) (lf 5436465223) (lf 5436465223)) (node (lf 3244303) (lf 891813892698193962) (lf 3244303) (lf 3244303))) (node (node (lf 3288604689) (lf 8043555121041219354652) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 105559827857472) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610177917086) (lf 8781587004781436207116) (lf 122610177917086) (lf 122610177917086)) (lf 3440961)) (node (node (lf 18143888236565) (lf 85768618639388) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 1053962167626055770) (lf 12416639157) (lf 12416639157)) (node (lf 1071985919098699946) (lf 1071971067906097172) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539315)) (node (node (lf 15235063971) (lf 8043600170231632674868) (lf 15235063971) (lf 15235063971)) (node (lf 175926223028256) (lf 828750301493461000) (lf 175926223028256) (lf 175926223028256)) (node (lf 2023651) (lf 6125057710773940551712) (lf 2023651) (lf 2023651)) (lf 1080958477897957420))) (node (node (node (lf 106507) (lf 119853210615815) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1080963973644025910) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 6272613637970259607564) (lf 14966972615) (lf 14966972615)) (node (lf 3244315) (lf 1044946176036126768) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 8633886960198017777692) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 1080969471202197568) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 195719848542244) (lf 747685501624123412) (lf 195719848542244) (lf 195719848542244)) (lf 3195211)) (node (node (lf 103364630364300) (lf 810742497369554988) (lf 103364630364300) (lf 103364630364300)) (node (lf 103916399648939) (lf 1080990362460094566) (lf 103916399648939) (lf 103916399648939)) (node (lf 13503521126143666798638) (lf 828753600967917590) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 9060483083)) (node (node (lf 99517413499043) (lf 8633941016587685855284) (lf 99517413499043) (lf 99517413499043)) (node (lf 7121298999747529801888) (lf 7453232278088559411208) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 25233924214) (lf 7305703374689027883040) (lf 25233924214) (lf 25233924214)) (lf 1053941277911760948))) (node (node (node (lf 253969) (lf 126450683084811) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 102261292859450) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 7305658327697637818380) (lf 5839151171) (lf 5839151171)) (node (lf 3162411) (lf 7453376422963449479230) (lf 3162411) (lf 3162411))) (node (node (lf 10256777031044682629126) (lf 837755299309240348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6863008549520194945170) (lf 128649974775880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131407143526567) (lf 909818389160312852) (lf 131407143526567) (lf 131407143526567)) (lf 3490145)) (node (node (lf 14966595743) (lf 8043645201829859950636) (lf 14966595743) (lf 14966595743)) (node (lf 12685058221) (lf 675614712372822024) (lf 12685058221) (lf 12685058221)) (node (lf 1974385) (lf 7305766419586253045782) (lf 1974385) (lf 1974385)) (lf 85771235917852)) (node (node (lf 11879637157) (lf 981883681524891700) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 909828288926007304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140753999085790) (lf 7305658340891777351716) (lf 140753999085790) (lf 140753999085790)) (lf 1053942377691824182)))) (node (node (node (node (lf 1204359) (lf 105562176749632) (lf 1204359) (lf 1204359)) (node (lf 1044931881714614408) (lf 837769591081353270) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 129207314800843) (lf 738667307118788620) (lf 129207314800843) (lf 129207314800843)) (node (lf 3211529) (lf 7305766428382346068006) (lf 3211529) (lf 3211529))) (node (node (lf 1433759) (lf 1080990361923141643) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1035930176930496570) (lf 12819226795) (lf 12819226795)) (node (lf 794715) (lf 936849886958714892) (lf 794715) (lf 794715)) (lf 3522871)) (node (node (lf 102814874558611) (lf 85769960620060) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841255) (lf 131949449314390) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630361895557480490) (lf 891817184522125332) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935)) (node (node (lf 106113677893777) (lf 1035922479141093420) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 7305586267904576503816) (lf 12953575583) (lf 12953575583)) (node (lf 9445818464107210014928) (lf 7305658335394219212826) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 981879286095626284))) (node (node (node (lf 581639) (lf 9060515912) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 1035927976699150390) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 828744804203675660) (lf 6375989323) (lf 6375989323)) (node (lf 3178773) (lf 7674737340853250474026) (lf 3178773) (lf 3178773))) (node (node (lf 10805715085) (lf 8633850931400998748188) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 981890278594658368) (lf 12953460911) (lf 12953460911)) (node (lf 1859683) (lf 101165136265236) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 1946378261) (lf 85769960816668) (lf 1946378261) (lf 1946378261)) (node (lf 12953526453) (lf 131948912345184) (lf 12953526453) (lf 12953526453)) (node (lf 1974509) (lf 7674539171474529533974) (lf 1974509) (lf 1974509)) (lf 3424633)) (node (node (lf 12013887651) (lf 819754096281436212) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421881) (lf 7674566185375712411656) (lf 106115691421881) (lf 106115691421881)) (node (lf 2023543) (lf 7305649331493499338784) (lf 2023543) (lf 2023543)) (lf 837768490630152203))) (node (node (node (lf 1155211) (lf 119853479051275) (lf 1155211) (lf 1155211)) (node (lf 1351106279510409228) (lf 1080963973644058678) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750412361) (lf 7305631306099873546252) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211553) (lf 936853188446388286) (lf 3211553) (lf 3211553))) (node (node (lf 5570224147) (lf 819740898920677404) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 8855491103254022799424) (lf 3557187619) (lf 3557187619)) (node (lf 61029808136231) (lf 855771894291628052) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)) (node (node (lf 2214846487) (lf 810742498980167724) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221098) (lf 5682227753418909384712) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 132507192090831) (lf 828755799991205910) (lf 132507192090831) (lf 132507192090831)) (lf 774704900767711243)) (node (node (lf 30239724199971) (lf 981883680853655604) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933327044768) (lf 8781397851398063046664) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941693) (lf 909828290536620064) (lf 1941693) (lf 1941693)) (lf 1080962875944468532))) (node (node (node (lf 385031) (lf 9060679776) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 102261024538682) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 8781397853597086302220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309867) (lf 8781560015069509140550) (lf 3309867) (lf 3309867))) (node (node (lf 819742003734659206) (lf 837755300651417628) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 169328347856916) (lf 131948912345160) (lf 169328347856916) (lf 169328347856916)) (node (lf 131407143297191) (lf 792726996127137812) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 12819095703) (lf 981879282807144492) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 792708304429285384) (lf 1564735) (lf 1564735)) (node (lf 1657386792661942320) (lf 7674737329858134196246) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1053928083772227612)) (node (node (lf 11879637129) (lf 981883682867068980) (lf 11879637129) (lf 11879637129)) (node (lf 126457663250566) (lf 1071957875511640072) (lf 126457663250566) (lf 126457663250566)) (node (lf 135255903944894) (lf 1044931881579446308) (lf 135255903944894) (lf 135255903944894)) (lf 864793387331960843)))) (node (node (node (node (lf 1335443) (lf 1035933474257109003) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8043645207327418089526) (lf 1400875) (lf 1400875)) (node (lf 1941707) (lf 101164465160204) (lf 1941707) (lf 1941707)) (node (lf 3326217) (lf 1044943976341749798) (lf 3326217) (lf 3326217))) (node (node (lf 1187857) (lf 1080992562489983082) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 981890277923422272) (lf 16040583343) (lf 16040583343)) (node (lf 1826911) (lf 7674701295563557027852) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 120407194820755) (lf 1053928081825906716) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 1080983764853325914) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131407411962059) (lf 999907975236206612) (lf 131407411962059) (lf 131407411962059)) (lf 3441009)) (node (node (lf 2617548835) (lf 1053936877919043628) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 5903651732698609958920) (lf 12819325103) (lf 12819325103)) (node (lf 9445818464106941382832) (lf 909828290133966874) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 94564711235591))) (node (node (node (lf 1630343) (lf 131950455947336) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 981884780768084022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 8781325796003048243212) (lf 7449862223) (lf 7449862223)) (node (lf 3162391) (lf 909828291610361904) (lf 3162391) (lf 3162391))) (node (node (lf 11879456905) (lf 6862999529118679597084) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 981890279936835648) (lf 11879686289) (lf 11879686289)) (node (lf 7181492323) (lf 127553415331860) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 1946329101) (lf 85769960849436) (lf 1946329101) (lf 1946329101)) (node (lf 1531963) (lf 128650914381920) (lf 1531963) (lf 1531963)) (node (lf 62129856929895) (lf 6493974572352735019030) (lf 62129856929895) (lf 62129856929895)) (lf 3539321)) (node (node (lf 29140078338083) (lf 837768493448773684) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691389089) (lf 6272631650169745866760) (lf 106115691389089) (lf 106115691389089)) (node (lf 7986798679) (lf 828753601639006240) (lf 7986798679) (lf 7986798679)) (lf 98965375221812))) (node (node (node (lf 1155085) (lf 119855828107354) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 1053942376416755766) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843385361) (lf 6272631652368769122316) (lf 62127843385361) (lf 62127843385361)) (node (lf 3178789) (lf 999907981276201030) (lf 3178789) (lf 3178789))) (node (node (lf 97866870866067) (lf 819740900799725596) (lf 97866870866067) (lf 97866870866067)) (node (lf 12550840499) (lf 126450683002952) (lf 12550840499) (lf 12550840499)) (node (lf 128108608643271) (lf 127554086502420) (lf 128108608643271) (lf 128108608643271)) (lf 3342673)) (node (node (lf 4228112411) (lf 819749696892747820) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 6272523563778688778248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175194287) (lf 7305703369191469744150) (lf 16175194287) (lf 16175194287)) (lf 85770967253020)) (node (node (lf 10847144907794593103878) (lf 1053941275965325364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 17249001663) (lf 7305766425083811184672) (lf 17249001663) (lf 17249001663)) (lf 100064618414134))) (node (node (node (lf 81605370723245044590002182) (lf 126450683117579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 981886980059775034) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 7305676342096147333132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522861) (lf 1044949476315889738) (lf 3522861) (lf 3522861))) (node (node (lf 1319049) (lf 864776896805077020) (lf 1319049) (lf 1319049)) (node (lf 103366442524850) (lf 131949449314376) (lf 103366442524850) (lf 103366442524850)) (node (lf 8781695141208057757862) (lf 101166881308692) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079)) (node (node (lf 35736342749213) (lf 1053936877918814252) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211759) (lf 909801896485748744) (lf 35738356211759) (lf 35738356211759)) (node (lf 132507192074449) (lf 8191291199919214952470) (lf 132507192074449) (lf 132507192074449)) (lf 85769960259591)) (node (node (lf 15637733513) (lf 1080962874132398132) (lf 15637733513) (lf 15637733513)) (node (lf 180324806475784) (lf 7674737322161552801800) (lf 180324806475784) (lf 180324806475784)) (node (lf 3162371) (lf 1044943976207532068) (lf 3162371) (lf 3162371)) (lf 981886982677020730))))))
set_option maxRecDepth 524288 in
private def p27239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16b2373c72d0b591ae639585ac8c0f1c9c2d6449d8dce12721eec6b907b9005630380148c0b181400a46038c0600522ffc5ff00293dae05480311ed53c0601a8f009e2b03540198f149f6f05547db4edf86c63b7a765c05b1d953b3602d8ecc9d8f016c7634ea1807e3a827dcc0c51d5107b601e81ec848b016c122423d80b608f211fc05b047d090602d82409d2f016c74b424380b6090a07bc03b01ed049e02c8126824b016409243f9807e0fe2742c03d1d093dae7b580429f6f0144067812f02193ed60128f4181563d0431cc6170e8618e40714fb384aa3d96347867d8e4619f2748c0ab1e8119c61b58e908c87057c01a830b1ec918b624b818880ff19cc33887310e86190c316807f01dd129679286a280ff129403f4fb186ca0d6a352c5550ca317e42fa426584ca19421ebc6e90d490f3e1eb85d5079d1b5635486d48c971d043254f059e0a078a7d7c0cd01d93eb602c81751f493eae28385989f5303cc06f4e9980b63a6277dc07f0ae23bea0efc03503bd18c6318807e9e77028c79d4fa7818e110c04e4fa5818e3e8e222809c9f433ce403242b7856e02727cfc2b9013918f638a863c9f3b014c7a74f858d761852305c03100aa182c7c247258e4a1adc35a83b49f37193435e4f99866a0c82317c3db00fe18bc3164f9780ae0174214440f87b6103a790cf2100fd3c061408f009f2b031c79146cf8e861b3a791c05b051a027235fc2c5013918be3a186cf081118ae03f8f2301dd011e03f862b0c5e1d0439886150d7e011c1f6441980ba10627c9c03d051e02727c6c15f00a23e327c8c57108c5011e00380469f1f0c2c3354f8d81aa0c2c7a74f8b804601927c4c6190ce53e16216803107b63e127c3c0311f0b0fec1f746358c6a01fa7c1c07f0c561d0430a80469f0300c4077440f8a1e103a7bfc62b00fd3bee77d82b09efb0fec2304f7b9e0a077a394c7450e5216b27bbc0311eed3de630c8684809300c40244f77804e010a7bac0a904f619aa797c0311e313c3e1d582b08cd700c479786e90cd6077400780051e1d3cbe018861d0c8e3cba790cf2103c13dce792864e9e23005403f8f110c0519de37486769ee306ac13846c58d521b1279ccf3900fd3dbe316807e9edb3d8c1da4f6b9ea2061a7b4c031014201840228f678c3218927b2c0d501d9089e02982268d371d1434d42658e2a19d2036c057017209940364f638e6e1aba304c6090dbd1b963a286e48e6f1ce439b46338c6601fa7b0c2d505ed3d7e19883d08d570eb434cc6ab0d313d760f783209de33bc417a4f5b85aa0bd2309c2d5068a184c34c4f59888e02727abc0b51e393d2e16a8f4a9eab08a403f8f110ce119be3a0866e9ea7068c26b81e28ccf1cc43334f518cb2186639886189e8300d47a04f4f806601fc79180f09e9b1a041584f4b85ea3b941a24f498e8e1a627a3c04f049e01927a2c2f51e873bc42e64f298ce23ca41574f41804a010a311c7430c453bf677e82ae9e67014c01a81a31e6608a43328f3f8e8619c2790cf210ccd3cf601a8f329e770554098807f00c63ce631587410c413c7602b806c8cc722d446681c51271182e362860980fe182c31a46018cc619ac30086090c2a1b0c78e4f378c5e01fa78ecf1d008d3cd639886be9e67068c0ef4f3187b611dc1f94f2f8086000c0764f2d80c20ab4795c6231e531d0c3414f278882027278fcf1f00fd3c9639886429e47190c790c7310c5d3c7e3188eb901d91a1e30486869e3b001c1f7463f8e8218fa78dc033004e02a478cc0430e4301fc39086149e2f1c543284f0b9e16198a78ac15d01d93c4e3a086628c9b1d0c32646bb8e821aea788c7430c5919a632a81888253016409446458c8a1c543344f0f81da010c786c63f1e171d0430a4f098e8618e2781c05b1e053ace02e8eb29e0f182433547098e8a1c22782c66b00fe18243194f03852e0902095c05902553c060d181dc825703640954eff855a3bf603f8efb8d021c863a0862a8c1f183c3904ef980b204aa34bc5f90ab617c2308c6110d2d3b967728698836706cc0da85b49def16e42e54ed79dae1a6277ac2d51de7173c17b8ef18e6a1a2e3a2868a8c1b1cdc30686af07591b8637086138c261ccc2e74eef85460eb2776c3710bb13bae2df83e908f93ba616e82fe8d57184c3554ee7875e0c4435586958e8e1a52771c3631dc53b963a386889dc70cec76f4ee185a60bda76fc2df05fd3b7624d88b29db7125c4c54ed988d2167276bc7470e653b563a386e09da70d641ad82eb047d3b4676785b48d1b1ce434642bb859a0aec04e457b8af61762767c01f09913b3614b823c9d970a5411f4ec986b20d7402d81ab052e08fa763c1ab04be08f2762c38f06b13b0e33187410d013b061b2835c8d431d043504ebf8bf63af61b585d887eb00fc1fa4ebb8d823ae638a86449d6f023c04a8020835b06b40d785b49d6b00fc22483f49d67112c20c4eb188a60272757c4451d5b05bc2574eab810602440cd4ea9888a11aa753c09703353a9606182ce9d47171428443f7807e0fda750c44307e93a7e29d8e9d86e6176274dc36d0bb13a6614c82409d2f06c411e4e958b9a1334749c7350deb1d1437a4e918a761762747c5bb0b9d3a362de85ce9d17173c2d282f49d130aa42bc4e8785b60de41a14e8583620a540f64e8385520942740c3e907f9) (q (ReplayFast.packedGroup 6 0xd40cf85fea12710e41ed84d707e5424606a862aa11f015421b86f0a11b02940578b58a11705cc1aa8124a113030c0b6809ca10f030c0b7809ca10b11441fb5083851a0964840c1ab047941960b69064a0ff326c0148d12a0fb0ebc35686af0d1641ee39b8e8aa0f3134c83bce930b9941d625d84d0a0e7417404e805906b9403e8078512a0e315d4837c60f0e7541b68108e8c9f0b3e141f6506b818a02dc61343f1885e0fec7c283f0a0d309ec13f8cf4a0cf057406a810ca0cb0a441d350639e661892830cf7f0c49417e7b38060a00b02840119005025a018a82ec05b052e027282dc5330a51416606680d51825415e3018616a0ab010c829c6170c461c52315c0330c553e267c48226a0a3092c827c1a3044d413613c81a1049208a2795cf2b055d412e2b882b0a09305c406c80f6a08f11241fb504585ba410e1b882fea08305cc1aa8297074d40fe1aa8ecca07b0ddc10f8356a0770e341728356a07301ac0a850378972133281ac6ff0de540ce15e83d885fb074417e433986720bfa818c5310bb140be26586f70e1540b634982f4a05715fc293502980d6226e08d814e91270da42ec487f85ba0c02437c11b10b7105424a484b846a3b02403c11b09211fb62eb85d50b2d1ea62fe82c907b11dce3b9869d0dee1cdc44d887f0b96168c265477390fe1ea440387350e121bd43b987ed10b6178480888930f52174c20a8527103f12dc265480791363a3c42547738ee6216c3f6c49710dd1dce3b988930f9b105424747738f5221bc2fd881f0baa0144029850b09361dcc248811b100e3a1c1a387ed05a20b542e387cd0b6a0c0c0d784c88f531ea4437451580aa014c28a46bf856a1afa813c55f013940962dd90238b9e40867b183aea03f0aa4129501d8a76406e1b285d8a0330d342ec4897846a14a23d4c89700a2013c029849b0ee617641b8837306ce1f343d4880705aa0d1c34f867d04aa071443f501785aa3d241a35015846a0d5a809c2d5068d404602a80532011225e2eb8055009e014c29b853b0a66225c3d4889310fe12ec28b870f0cfe095412981bd038a0aa43e6881f066f0cdc182500f8e6e1c2a806c2bd07a1402e2f58358a01312ec28b5007806a1b0c79a8f071b4b3cdc00581de9ae7015421c86f09a73015c05b809c9a6734cc0ae8d729a6734e469981651b4934e60b1815f02ce34e2802c0c5033535ce0b0815f1ae5400e0b780c51f45400601984770e5e3aec0784fff8986149a7fec3ef1f0b3e140224ffb9ff62ed40508c589ff702a40518b669ff305c406c81249ed70eac0ac8f6a9fef058c18580ec9eeb3dd414081a3004a3a4406686150c2e3c4c3378f091e0208ac1858f4b01c93fd624781289e5309240d08f2889e7131c01044ed89da13cc2da4ff3899216d21e6c2670bb10f261e683c90bb10f0e1dc83c30bb13fc62ae85ee9e17067c7bb8f0b03b93fbe16e82fc9fdb3d941284feb807605dc04e43c7878e17622c2c5370b0a17627f4c5330a593f9e1de83a69fcb14c47f1c5550a5516562ca858d0bb13f86050802300853f7e0bd83a69fbb14dc7edc5f90bb13f66148817b1f493f5e29b85d88cc30684114866103913f56261852c8d73155c04e46578312018c311865687bb0f7435c4eb1853e3ac27e9c44f07ed3d467a881889fa3113c1fa4fcf8c96043a7e6c2d506853f2e18383a69f9304d4071458f85ea1a2c35683ac802b03bc75c80148b13163c2c485d89f8f18547484fc588ee03c2334c6f10cd13f0e2f285d89ee703bc7b9810e84df09bc1d34fc181c618f400a4fbf8a5a131c0e94fbd867e0e9a7ddc1ad03a53ebe30c80449f4f091c78e8fa1825a038a7bac0ab04f209247ba4f8d8c0e1a22137c29f0bdd09ae13785d704d53e2e2f1852a9e5309e4794822884d302dc1348f87828e3c72373c5330bb11b8e37186e69f030cfc1d483a69eff18640214f7b82aa04bc0128f6a9eeb068401382291f12010a7b4c0250c7318e40214f538a6a09c2799c63b01c53cc678680429e5b05843784f2180863c3478a46618cc219ca78dc0a50056093c78d43278c2e188c031431f863e16c4193407f82ca01fa78dc04f1e593c3e0278fa08e8f00d47bd4745806a3c82309c5bd0c25182e21a860a8c0300dc300474382ae3c6a3a0c27d1e1d103e02a840e8e730a1c7c64731806e3d4a397c4371e611cb60278f688e57055c7d74727807e3e9a391c1571f011c660ab8f748e2f10bc7c34715809e3e2a388c2811e65010e0188042808b00c4022410d80a204320eec03503b9019602780648453014c114410f80a2043a088c05102210fbe01b83ee80c3013c030440b80aa102a1f6c03707d90fce01b83f287e300dc1f841e3806a078a0f0c03503c103c601980f081df00cc07740ed806603b2204c0550811103602a840c80c7013c031422b80a608aa381c7390e051b1e39c86c68def1ce437b46798e8a19e2302c7310c09198639886608c771cc431d46f18e823dfa2ffc7410bfd1b363a087108d6f1d0436646b58d6e1ad2349c6b70d2519fe35b867e8ddf1bc437746e38de21b8a365c6f10d950f7639183dc8e1b1c8c38647058e461c12364c7230d911be639186f88c0f1d1c30347078e8e1c1a37fc7470dfd1aa635487188dd71aa437546df8d521b7a374c6e90e2d196e38a865a8c071d0c30145ad8e5e) (ReplayFast.packedGroup 6 0xfc00b8025019a1ddc6f1877b194a18f4096812f1b56108424781268c7b00f401f8e1d004a038c31e861b1eee3a446fe82011c911dee09c90628eef076422d845d01d2040422a8095012212bc3bb88870fa617642fc877a910f00943c5c12d0c711dde2eb8083110e1ddc2108f1d06ca1e2a3bbc03f0852123420a8777112b22546c7813518ad225609c812f18911dde3c0876b0f421dda443c5d706ce1e2c426c48d0fe310840a447d38a6e227c45388870f4312ec3c3d0d10ba11d4e20a852683b3116c0748039007e30043a9803d179a00ec5cb845708ba0254048802f02022df45d980cd02ae1e8425784850f0e3c7c79b8f6f0c6a0c2418586cf0d522fe42f68c050a9e154425f81d90dc611bc302840900522ff42108b648f0f00f401f80390f0e2f323d0c039007e00ec5cb8157019a00f45e6862b0f0f0a241438c050bda2fe23a9c039007e0154028875317fa2e9429b848d0ea317e43d040e98f0e3ce422d87510f0e229c1fd803b00720404426833d0676083419a910b0fa61fc40748b9305a6335c1d58b8a81d31d4422d83350fe20cf488583e1114e174439f86b50e6a1a2c1fd803d007203a45d4830b075d03a622d8753005e221c19e833b066a442c3e987f103060b4c07482f705ea00b40e08fc0901b067c773478788b61d441fd845708ba00e46068bf5220a2e140668039007a0fec5ea91050ea600fc080884d1cf60fa40ab8895101a17145df85028ea30fec22b845d00721e1c5fa875118192efe14385ed17f51d4601c803d07f62f5488284550bf204045c28e7b019a055c5ad875117f617b429b85968ea300bc18582871e3e443c1f4875096b7171487b480d807200f45ea802f1e3e18d418586a917f615442f68c0e8f0f17e43c3462f80aa18ba3ecc3db08111ec626b85508f4f057484847a18122005c09390db1df10dee1bd83428f17024400b84950852051409247878a6e3ce41fd8455012600e400c85d9222a0dcc1b38371047a083410385070b3a1e1c3c585d10e6a1bd43d087b117b209345b084b3028e2eb23d0c7a722261e823d8c24f04922d7c0a384b317551e2e3d887d9038a22323c3c039178200e400c837301260d9c11e8bbf0f0e1cd42e8880d0f6208842aa88a48f0f00e400c837301260d9c11e8bbf06e21a2c5ad87871eb61e2a5adc24b16b6051c2598ba6a22f1a2c17a511589361e042e887350ed61bd42838771222712e426550b1a16217425abcb5716b204d45cf4b57827204bc5ab510d838a134a79cc3fb08ae11740488083007a00ec01c802f002e2f245ca8b792222444c88a85fd221a14dc86685d906d60db478e812516c62e8c014813500c6057479c511587f64444889845b007600e408281950ef7126c3bd5113807200ec5ca8b79019a00f45e4845708ba116c0179113114e442c2e881050e7e05f435a83af02c60c2c1438f1ea22700e401d8b9516f2033408285f91d5604b48898b630052418e8318062a227051c7eb51118072013c02a8b6308422fba887c74d0c554436144827b17ee16045f0510b902e116c412510980722fd2883c03917093ff600980051ff9441601d8039173939ee01c8bba913f14dc299889e981b00fc01c8e7b07f630322c7c2d30b1d440e8169036a203078c32280f0a1ff176487ec095010614dc2354eed8a6e3bb287dc0190a76074a81cc373207143e61b3811b029543de01f803d0ab6140a87ac3630bb143ce37784b48dc716fc3718eea8ecf02540418766a1e300f401d8393063d43be30d86c107f60fb400380449dcf09ec3a346018c02077a0afc15d02be3b9a876c245047e0b94875c36506b143a60cf8faf8512077a230c4611f5e1b6275bceb707ed439e261852e9fe317e47f850e581860f040cd50e3819e04d408750e18b8e17c286fc27f014a3cda86ec40b0a9a1ba436950db86ce176286cc4890221059e0b3828b0715435e0ae80d501e1435605b81411e39167e14081e28b37166c2e9859e9ee7057406a812f1ee54296852854ca04340842e850d3820e0d1281dc3612075434639a90cf8dea132a866c3610bb1432e2ad90c98b8a17ba863c4bb099543161979044a137171c1c9909aa187174c2098428a05f12ec8178510a1830b8c18150bf86e614ec03582709fab017402d8fd4a17b380c706850f1c2942ee25d84cd205b40b437e50b9896e3a5285bc1d106091ffe4018497213e1ffa85ac3770d2f171434b50b386ee17c23b3c57f08d50536859814d0ece12648598851a13e21426c6c5311b1942ce24d909f029a125c3b1414d80ae01640a650afa13e42bc3cb50b18e6a1a2c7b050af892e1e72856c4cd21571be434750a980ae01640a747e38fce427c24b87e2a14f10e42a890a58dd218ca7a6cd731e99428e3468f5aa1431cd43458f5a998b016c66290a1026204d466850a1998a015c02d8c1b025e313a84fc05d00b2125284dc5fb0be53f8e26e85b498ab0dbc62a4d8984420d1c289870d0d3d331602b805b00b2310c6c481391989363602e805b1fc531560e88272988f31546234cd78b7a184262ad09b19ae04d462a4c47988e3632308c3110b9e184439f509d88d610a2829c02320a601120a6c36d032a0532819c36b206533262aa859c988f332409c8c46a13704bc0988c208b4f168c2d3847ca13306dc0dc85b4a12f16d40dc835ca12b))) (q (q (ReplayFast.packedGroup 6 0x119436b908f0de22dfc027842116a5227e3a6875100720fec0d384b1113d1d463a681a7007e1d4468e8b7d0962040466c4b7d807e00e45be8d21198600ec65c8165086202b401e8ced005e32dc79b86350cce1b7c232856f0a12135410381df033e338a665c19f03b9330e01e803f19da09ec1068d00996f00fc02780551846108468d4b7984423a1a412c091002e3be41b381268ea3069c24f803f012a020c20d8d1b084611ac24784550ea2217c41285d08ea300fc244875119951d366618039034e0254041803f007a00ec5bc8d0d196e33ac689846b0b261d3467f4cc782fa0412661c03f00722de468683fb1a211d3621d802f02ca11dc3a68cc1815609ec378862b0c2a000c0214cbb89ae43a265ac1a30e8d32ce85584d2994b0a0479e4c0f8ac23ffa606c0ab007e00f46f78c6f004e3016127905498030d9409243e784f6067c1278f0f00ca0f9c3128bfd8cce077a5e2c03d007209ec13c8bc497f716f47a18ee097b3046c172835890e337641fd8dd48a1b00fc01e87350dea229428285b50ac20b4443887290976219a281c3730f31069e28681a7007e00e45be85031a3a21dc3a780ad007a33b4017884510ce16ec2e587350e661bd476a85a708fa133c2378471004e067c82b8f768a0714340d3850308aa0254041846b0a0e21b443b85b9110f172c412c73b0d920ff20d3c50d012a020c01e803b034e0fec4438d2d1a2633cc65f874f08d6106c2128d27185610d45ad8023014221b426b88251a61221e0d383fb0a1a2f644438d2a97b30254041803d08d61d9c3d58d1519d6135c283886c910f0fec68888a7041a221c6824bc19e1a1c8a5dfc04f00aa2d4c2108b7e970700e401e8b7504f608345bb4b7b8b96181c39941a780722de40d3889f82022dc20d3c03b00722dbc0ab803d16ea2e0c286803f005e1d3c422887707d211d423d83e510da171444f8b810162172c39a86f5114a16d428282d10bda1ca45bd81a7050e0c2c78248a5896e132c433489f807600e45b78157007a2dd404a8083005e11ac2b7855b083610945c38b7f16a60a2405190a68a1b02540488083007e00f401d8039005e04c42868b8116fa2de45b78b8308d604045b88157095e121420d842516fe2d4c02a843507b6441c20480a30b261d9c36a8b7720d218d244cc6cb0e7920a63c08183105121f636786648eef0a1c7c7475589361e02376c5fd219914363bb8131012a020c01e86ed0eaa34b4679846b083610942b78d271856015421a83db004602845ad889f1a620a2426b90dd113214342e887350dea132c43e489f807632fc01e8cf3104b161c683827b104a040466f4825805e055c78c47558dda140e01f8d2089ff140c2d784fe8ddb1ddc0988095010600fc44f8d1d08d61d9c6918825007e34742c98d0101562efc28388990eaa1bb436383fc8eab1d5401e803f19da0a2401d8cb9096a1d0c24b84390a8a217c68d841511492efe013803d007e33b4144803b1972347401785d10e7a1bbc25a815709363ddc30a86171ae6188c68d8063083a308a412c03f1049227e3bb81310f56227c453c20719c9227e3e98d2b110f00f4678827b0156067c01d8cbd020233740ab8f771f1e185468c8f130bda077c26b8d2e8fa7083468247ab812a020c235876721fa164c2b7841b084a162444387ab113e3094694804f087a1f4a44fc88700aa10d43e9c89f02021f4a44fc091010600bc00b824706e60dac092819b113e334c60e8d09198e008c1448f3a913f00ec01780ab04f63bf415786830c461c5460a815718211eae0488083007a00ec017801719d232cc6778c19015641a421a80230f56091c1b9836b1e1e04940cd815d02ae361a3d5c03d19ea33bc0498019047a14ac673824b0a1e1eaa443c091010600f401d802f06ce0d941b0819b0fa6333c6748cb319de3064054815720d2015421a80231e1e3cec1258cc306a2339a3e9c03b005e1f4c6608d0919c234a461680ab04f6055c02a843500463c623e9c03b007200bc21e88871ff6336c65d8d03184a055c02780230fa5221e26b8289087a024c01d802f003201541ed90dd0a16143c11f8cb5183633dc66880230142055c3e9c0430c32437a3bbc131012a024c041803f007a00646888d0d19d611ac2b78d1308361d9c68785891a2a10d41ed828909ae4374285850f19f209141b2823e8c7b16242ca821a826300fc07481311a1a04c401f80e900722fb401d8d65007a382c22e845b01220094066863d0c2a185c30e863f0c463c243438ff71ca61ddc64987d3020a3e8487247d3807600fc6b280cd00722fb4012803d1c16020c71e827b1f4e0aba3bbc039007e2fb401280910032018c38a812d027204d41238dd51b3a40fc8728e2f049638f231ec039007e2fb40128042826303a422b845d012a024401f803b03b204c465c8d79004a12bc3bb84850022033c69a848d110e35d2098c45b08ba03a40ec810108ae115404a8091007e18f468f8d2119b212bc24281310fa6004400180d51996123468d888788123dfc36847d3807e33643e98f77104b081c67147d3890a055c01e803f19da00bc30a863f0c963fdc0878d17199617b42468d231a360a246b94131807e04b40c18825184604c4665848d0fa610a2412c0910106005c78e8421084e3afc24a8825024a17e480d463d88ba03a40ec81010122) (ReplayFast.packedGroup 6 0x39c4337908b209e38da0bfc1a7027204b423c80a9007e020c01e803b005e1c841848d651aa230e46bd8f1d0842091c1068d751abe2efc02a842d1d22185430e86f10d0e05fc1564309802e04b404881a708f21c8409281390c6200fc041803d0612382c6378e1f1e3a083421084271c0e386402a842d07ba2df41aa8def1c2e09f43a143dd841a081c136430982ae069c066812d002e11e4390812f027202a4012803f005e115c6498ca7041a32345df8e910e323e3c30a8617061a0c2464e863f21161c8c63f80531eea2dd4378846f080e13041ee44578c6211e40d380831e3a115c036825d174a00fc5e68421041a2e146ff8e3900aa20025e6c42d08422e1601f820d1ce9115e0ab801701220494054803f177e10845e68457170a10b473a4457977e020c78e853b0122005c0ab8125015200fc2ec8bcd170a115c219842d08b239dc2be8874979b014c02a8e3506aa3e3c7374bbf807e005c13d8287050239148458e28970b055c5c1c0a9004a00bc78c4721825e02a401f803d007600bc44a8d971b3a34d46d681570842369c1068055085a366c748827b0e41200614087428dc3055c3a846438b7611f6370847c8c63165423c81a7015200940498091007e00f45d28b850c86017c09c863117062dfc70d8da9067a0cd40218f210c2a0c2c3258e711f7a419a3e3cb7f0ec9190e2ca8ba5170a11e40d380a9004a024c048803f007a00ec01780430c2a186c31f864b0cb62efc3e38e1b1aee36a4395812f20ce3dec3218307067e0ea41d38e708f8f11e40d380a9004a010c30a864b007e00ec5bf833d06760cd440b87c70fca21dc16988011a6a335c0aa80cf025e0de408648018152009402186150c7e020c01f803d019a055c3a8812d025e3c746cb83651fee184c4004bbf8b2a2e945c28479034e02a401f8631112a328c0ab8b7f03112e1623c80a9007e00f45bb863102ae2e146378ca7041a323438c8307067a2ecc13d8f8f19392ece0498091069a0e9a5d2c03b007204125c2c1a702722ddc318815708f202a40128091007e00f400b8b8316fe386c5c2812506a20d3471b8e7105023e3a5c2c03d007e386c0ab80a90126024400c836706e60db411e8e3705023e3c3358fcb1ce12e0e0ab80a90ea118c60d3803f007635946bb8c3916fe18c25bbc0910106005c0a28c011e3918c6049803f0076006409c876506ce0dcc11e87991ab2092c1268d5f0402352a2cac479034e02540488083007e00f401d80170b2a055c0aa81591aa234d46b78b77069a04940a2846b0c6235ea5bbc59502ae00ec01f8095010611ac2c48d7a8b2b11e40d38095010611ac5bb8b83170a00fc2c48595004a329c7258b9796de2e1e7b38e90970b0254041846b21fa107401f85d90b1216542c18e7d051202a401f802f1cea392c6b98fc697070254041846b007e00f42c48e1e9703033405480250ef52dde04a808308d611e40d3803f007a10945bb85930c62382c7038207181918c62c9856f015200940498091007e00ec01780430c2a185c30e863f0c96188c3438b6f18723234395874104f60ac41838c9d07520e9c1a6833f0c612dde2128479034e02a4012803f194e2d968308b6e8c633edc6244479807200fc01d8b97034e2fb423c81011766055c06680ef1e4a19643208b7717fe02c45bf8189025a04e43188b6496ff12c40984631816200e401f803b172e055c06680ef0c8e1a1c75c803d179a020c0178f1d048e2e045ee8b7f04ba116c22c8be30e9e09ec3184b81816200e401f803b172e055c06680ef1e4a19643208f3f007a2f34048801700a60a040d1862b044e115c19f8189024a04bc5d24b77807200fc5d98b8100522dda5c0c623007200fc5b78b7696ff020c78e8247007a00fc01c8bcd04ba2f8c13d80af055d2dbe09c8b6e96fb020c1308f1c96ef10945b24b7580a6068c3014b7180522dbe0518062914f00a47e4489f8c76193a414c091002e050c1a681248caf04e432b47f380521af6051877a88f300e401f8bed012a020c0808bb308f21154235889f114e1004364873b0b12174419a803d007e00e45e6803b172e024c04887f306162fe41db86bd1051229e01c803f1805226639d85ca88f300e401f8bff17da00ec5cb81011766229c2588479113221da453c131113f21dc2dd88998b9622641ff47d3841a2eb23d5c30b0e311d467a880428e9b185402146bd86ce0e9a1f3c73b0ba10f2e01e803917a202c45d441a7913e00e43a8874d034e00ec1e5847716de32f43d58cbe8797227c0d3875108761d3401e803b16e21af43d58cbd19e205941e58c27084234941068d0500aa00bc66043cb8f560f9c3e943c787960f1a1f3c0a1004600f4678802f07ce229a35ecb7108760254041803d007600bc6968cf3197e106c212846b02ca349c615805507b61af48498d310b0e330468346bd8142015401e8cf3012600bc00c86bd1e6a1b3c3118f3708161c54140850b048e08fc67e4b71807210ec01d8b8116de2efc20d842502ca2dfc5a98b7117092dce080815096e30254041846b007200f45ba802f0ece164c5c38b7721263cd486f46098c12119244fc75107f61d3401c8b851706069c01d8b6f08ee059401e8b750876227c5b8856f08be142426a8207200e2dcc1f9819f001a1d1a5b8c039170a2e0c01d8b6f02ca00bc0808b710162)) (q (ReplayFast.packedGroup 6 0x25404886150c7e1adc0bf87231c4e0f841f28421095e3884242840887bb02a401283dd0086101c01783c907f6009406686150c7e1c8c1f08421041a39346fa80552129101e05483fb004a03340178e010086067c30a86170c7e10843918e7f07c2015430143dd805e0f241fd8207040239421e4c15701520334748827b0c2a186431f8f130e460fa41f28da487830fec1e08b81040e32b21e0c0cd170202a41fd803d18e631947bb86150c7e3c4c0bf87231fee32ac1f48c9f21d217b465743b3827218e2133c04f04cd0c361fd8025019a00f40178dc31bd60c3462d804f0142081c6dc8267833e099c7bb83e120ad0c3618682071b710c3601e8dc3004a00bc0cf8421041a379c6e8805507b6415c7484267833e013c0508f770c2a18fc789909501de0f8c03c81de84c30edc5d940e980da069c01d803904c22e54066826717e210bc88480e902ca11dc1868be1076600e413081a700762e54066826717e201b421780e902ca11dc1868be1079219047848ba5007200ec5ca80cd007a2f24048808301c604b40cd83c1063e2fac18587e0861b00e401d8b95007a2f2413d80b3222218aa074c261007201b41338bf1007a2f2401f803b17e603a418687e5063e17b42f58bf7064a135c2d9850510d90c3643b803917e600ec5ca803d179200fc185830d17d6172c39a85ed0bd61bd45fb84d710da229428243c984c200e4036826717e2069c01d8b95019a00f45e4803f1fee2fac0bf8bf301d221dc2f685eb17ee135c43685050b66229419286f90fca1cec18685ca876700b41018bc284cf069c01c803b04c22e54066803d179201b404a8083005e10945b1802908362fbc21a83db08d6075c5d783b30c823fdc1338beb02ba2e8c414863c8767013c01e80391792024c01780190d9e188c3018b750816067c5ed850b178608fc123825900ca02945f0426784c200e401781a7007a2f2401d8b95084a2d8c036841b17de10d41ed81d7175e03347fb80ef17d611dc5f98eaf092a179441490fe83af00a402780cd02ae2dbc05186250c423c9430286f103ae03b2130c06d07f6098405082671cd2109464d426784c202ac050806d07f6099c72084251911099e04a808304ce164c235426784c202a4050806d07f6020c01f8c9710e20ecc2c585910bb2099c7c343b3807e01b41fd82610142325c05488710126020c21383c9059e01ac7554261834e0094021806d07f6069c0128093007a00ec01780190c2a185c35b862304c2384c6b58e69019a106c2128e67193610d41ed840b00ca2dd42858247047e38ca130c6150c7e185c03683fb034e00f401d8ba5076635a470780cd1fee395c1ee81a700da0fec31180250122005c20f8421192e018c09681351d5636841e2826087bb069c03683fb007635a4066803d1c1e185c7848615004a00bc732805507b642545ba8df91c62038c072812d05e22df487d842887672e9430b86230c2a1b340d3802500da02540498083007a00ec00c84250766353c61b846b0ece106c2b785931ada01946b38d5d087a135c13f854d0a1e091c285823f1aad0ece30b8f09012a020c23585930b12069c0668025007a00e400c80e301ca04b41788eab06d6074c109417f82ca11dc077406d807e05fc0368e6084c34334092406d88f205fc01f81a7004a01b401d8d6507ba397405680cd007a382c01c802f00320ecc72f81650862101c2608e3d04f63a4430a86f100a6013c0288e2f192636741098261207d13060bf8479034e00ec01f8d65019a009403683dd1cba02b41d98e5f02ca10c4203809101060f043c5819a880f00ec01f8d65007a382c017831f1ca60a1c18587491e3d0ece0bf803f08f2069c012806d007635941ee8e5d007a382c24f813110ee101c1d9837706160c7c3f243b3807e38f40be8e530782205c1d984579ec61742203c479034e00ec01f817f1aca009403683dd1cba127c0988877015a033401e8e0b02fa00e4151827b1d22185430b861d042618fc7848687037a3fdc72980e520fa17b48258e6287bb00fc04a8091010610942358767192615bc2c98e630142010c71e827f0c2e1874311868705620ea48024061849e0182184c16501d905fe080806c81a30aa41da406d807e01b46ea80d11b9e00fc1068de481a3069c01f803b00da3504066803d1b8211e404880171d2209ec30a866f0c7e3fdc6ef80d1025a05fc62b8895211604946e3833f20a105fe0d3847900da00fc6ea80d1025a00f46e08e910c2a18743438f1304f602ac0418f1d048e0abc6f2803d007e37040bf82071b6d05fe2b7819f03be135428440d1807e00ec6a080cd007a3ed46e0406d834e11e4012803f007a00ec2ca806d02fe0c2403c815702b235446bb8d5f16fe3a4430a86171e263c24071800f01a2077466b8876861311e40d38025007e00f401d83091c3635dc72380cd1e810c2623c81a7015200945bf875082ff01b423c80a9034e009401f803b02fe2dfc18486e11ac90c260bf8b7f08f201b40d380a9004a1b8401f803b041a35ea0bfc06d0b2a11e40d3803b007e35dc06680a91ed101b62ca8479034e02a40488083007e00f401d8017025a04e4097817f1c3635dc6518da902ae3c740928247067e0c24036825d1bf638dc7bb819f05023e22184c0170122049419f803b007e35dc01e8e1b1c8e2efc7488f8f0c2a) (ReplayFast.packedGroup 6 0x3a4080803b0072018c03681a7012600f4017801900c22e3c5c581d9028e2e6c212841b16aa2e640148139086a0f6c5b786210c961adc204840b090a142c4128b89019e055479d810d05020cfc1228b90828f00e4031803b007a2e3c074806d034e10bc8828b7f0162081c5c6802d033e08345c9827b03ae2d545bb814717120dcc097876483af2dfc0d38139049e140c3e34061820200ec01283fb04c236041038d4d1a8602a47bb86150c2e188c0eb8f13007600f46a9819f04f6077c1f1806118762ddc69b8051019e4252030c13900c10986012803b012a020c01e846b020215bc21282611a7a3514617820d040e028469f8d3b049e09ec7958f4684c300ec2128025015209845b28c3c84c3109410682070ece09840548025007a00ec02186150c2e3c4c3118b6f186632ec61f4261804a00f401d8c311a8e2e5c6a4414783b2020c01d8039005e2ddc78e8b890842051c0678b9917160f6c0aa8f1083b3024c01d80390032014c027805117222d545c4826306a208f20ebc20d1ac1028e2488418812319940ef4063834e01b4074810104c20f8403180910146029c027842f08aa00e410684c1175a075c0b2847883af069c03680e904c20f8403181d903ad028e01e8039005e39ec0518bd4812301b40d380e904c20f84031842f08aa040401e803901220f2c5d48bcf16ba2f545bf8055061a08345e3430d807200f40808ba902ae033400b830d01de18ac792827d178a19645e58189025a04bc8458ba0861b00e401e8101175211dc5e9830d04fa09fc5e585ed17ad0c360ab80cd007a00e401783b31e3e062c0c4830707520eac0978bcb17422ecc2138fc284cf04ec0c441318c1a1742048c06d034e03a413083e100c610bc08080cd007202445da8e7b00aa075c098845d02ca11dc315827b0fa5075e036884510ee0fa423d84750b9621b42e2850c8123069c03680e904c20f840318b7f108a0fa423d847500da069c074826107c2018c5bf88770b961cfc35a886d0e9e02c40ab842f019a00bc43381d704ce0244406907884cf21dc2e5803904f60a241e48be909c614320ebc1a700da03a413083e100c62dfc0588157085e040409d87c7031240e432e82670dbe15bc23240918162055c21783b31e3e062c18583ac80c7040401c806303ae162c6038bb7012202bc1864091819a00e4048830d97ca0834605409182ae0f6c21a8055012a024401c802f04f60f7418684770d9e1654604458b8202018c0eb80cd012a024401c802f084a2d9c5ac8055086a0f6c2c5815716c202bc13d83dd061a11dc3678b6b0b2b164420441d7807a00e45e8842516b9018e066803d007200a403186bd1751018e014805f019a02540418039005e028c5db8bb508d610d41ed856f0b2a18745d6908d03ae05940ae816317722e7c5d880630bda1c4c3d88bbc8c3b00e41068bba8b2b09ec1448bad0b0e2ef2031c039005e005c3118b7500c62eac096908a83af00bc051802900be013c0668039002e3c7c186830b0c462dd45d88063175604b48458b56814700a402780cd02ae028c0eb8b6e8b231214257458b807210942c843e1883609840748101034e0334036803d007200bc210858b0b2a18743138bd1176e055c09c80a316e2075e31286231e4a0c34077807d07c2075a313c1a7005209840748101014e083473d815716fe195a30ec26101d200e42c845958072013c2c8c20d16d9162e210841b04c203a408080390b16013c5b48b5916fe1d3a2c5c42108360984074810100da069c0488039002e162c5db8bad16b210bc73d80b308f205940ae8bb9173e12344128151024d11e60148039007a2ea413d802f1e1e093c23c458b8842106c13080e90202069c066806d012200f401c802f002e055c2608b6916ba2d8421780b116fe09ec1ee83b308ee06245b5812d16ae143e24681268983055c13081a7019a01b401e8039005e00a409c80a316e2195c3118b7f061a2f4413d8be488f3081c5d3440786963b1a1eec157015e18aa1e4c03d00722f9c13d8bd4878f17e42f7430d8c820c347b743c1860e41021d9c6590caa3c94378830d87ca03ba133c09301060cf41674261861a109413081a7004a03a4080803d04ce37146268207014236bc1068c051b79099e130806d034e009407480cd07660404017820d18ba028413382011b750ece130830d01d2040403681a7076602840558c508767106c080809501060f041d9856f08d50f0601280cd005e31446e98267040e36ca1d9c025019a3a4413d86150c3a1a1c15783b318ba3164103805507b6425462543b3848e033474886150c7e3fdc30b8623004a00bc00b801904ce018c125812d026a0ecc1038d911bc240fc6e543b39b6a36c48458d8484c30c3403681a701d20ecc21280a9004a3cc404a8083083611ac87e802f07920334048817f0e561c8c7fb830707c20f940eb83c1095e12542fc85d9078e098464543c78b260f1c5d98ca0878332c42c98c8e87670c3403681a702ae02a4012803d084a106c1d98c751c4604e45b7843507b6188431386b70cb618b420443b3812a020c20d846b02ae02a401280cd007a1d9c2c9840707820ecc63543c1807a0f74054802507822e0a203c43d086a38921eec04f00aa31c21e0c03d04fe1dec63b430d80da069c01280e902020c3405483c107ba010c1fd803d019a)))) (q (q (ReplayFast.packedGroup 6 0x14dc2fc90db17b72f6c5d1c49b17452f6e58e849912652e5e4f9849713f92d9e24d89fc8ebf14e480d45b78922201c09085370bf218b45b38b970ebe406c29e85b717b6281450989df141627a425c8b9c97b72f6c5a489a7169a297c5eec1c516ea42ac81b4bdb97b6126c4a080631275238e24d88e297b72cfc59a8063167523fe24d89468243048447f85370bf2436c5e74bd78b922f5626285b497a72ca45e8c49716712f3e5e68b21093224da5e6c497093624b247fc8ff024214dc2fc90db176d2f2e0868356978f0d741ac8297047d2f0e4f7849713f12ede5db88c9093227b25dbc4970936231a5bfca49092e290247fcb7f024214dc47f84bb0bf218b486d901b1786125c4578bb7124d2f0e4588bb7126123fe090853716fe17e486d8bc291fb23f424b88fe9787249424b892e96ff14dc5e184bb024217e43168b672036126424d8989147e2dfc58d4bc382422f0a5e2c5b306ad2f0e24c849b16311bb629b86ec97731bdc2684bb78b72071474a47558eaa20c243bcac9093624223afc5f9203217ca090c80702422edc4528bc310ee201c20288bb038a12ec3af851117721c2a3afc5370ebd21de0908bb7100e22945e1849b1336071429b84bb080a2ee438588769787201c5dfc93f09362ce25dcc6f720e92ede5db87a117712ef637a90c69773201c5de8ef717712ef64038537080a1cd43848877097e2ee63168938976f1e845db4bb5976a1cd42e84bb7893614dc5db84bf17712eee19a8b70976f10145db4bb98c5a2cca5dbc5d10e6a1c2443b4bb58dea41d25b0c1eb065121de288875f8a7a2e5a090c49102422dac403805d0a720d94208875f10ee126c3c08b6090ef104429c83650242017443b8b60914b280424d88d28ebf12445b58807082214e41b2812100ba2ed424d875f114a1afc0108bb704da12ec5dc4bb5882214e41b2812100ba2ed425d8831114a1afc010826d177306f40d685b71d292ed6208812100ba219c4528bb496c322945b04bb78a720d9402e876b16c12ed629c836500ba219c5b04bb3815e20325d8c5c903b12ebe3468b748c1b18342e64bad85ca0d7a5d5d077218d2e161518b8497532cfc24b8b2e974f06540a84ba3892e24a25bdc2d316f52dc60f58b7097430e3c2ca4b9d87d22e725cfc12109212e762e7873b0e0a13625cdc4b90b723a525ccc2d30b82181a5cbc5f90ca240642484b9386ee3bba5c8c2c907a12e3e2e48324971b29445bb899a971707145b1cb631d192e260e28b8785a63d120d3c2c9034d2e160be83b497070b2c7cf4b8183d63e625bfc1c50b823a525bec4550a7a16725bbc1c516eb0b4c17a4b718b9214325b7c2d3037a0bd25b6c441089a16725b5c12309212da62d8863096cf0e742e385f296cb0b042d045958b2a17ca418c01910612d8e1698ef096c31afc1368b5d839600825accf6105ee0b4c50d4b5789721ec25aac37920d9229e00c884090230064408483d803220f2452c123112b08c40104875820e404a438cf6d0b9d1c6e383871a90db063404e48458bf617ba414c4bf0b722dea412c44d0831205e2e2850488bb14f422e480186461f960b880d9024d1f4e77885d08ea30e3c3a847c78e161cdc2e847c388b61c2438e857288af115c1da47518bf61d423ded0131dca3d6a3d8c3e909b11e660b4809c8f170a8c13a477b8d363a1a3b8c0190f791d7e00c875e8ecf0a642cc476583620a5412247518bea17cc2e283ca8e9f05a40cd4749857e09d2230c0ad08c11d0605690ee87e302b41f8473182ca4002305c0ad0c15098e02b8262812714d4049472f819e229a396c02b1e8d1cae01a8b748e43058486c471585224222389c36720511b860578740881f10d420746cd850a1cc235ec0370e5d1a1e011872c8a1f05d4287406d817201b232bc02916dd0ce61b483388c7b00cc395463981421c52318c3611d8911e62fd8478880f0a5c203462d8bf2432a313c2951d2d187630088048793135c1e4460180a2014c809459f88a60a6404e45958b620d5a2c5c1c504a9160e3d185351105143617283208a070a8c1ec44c1892e1f0a23dc38f0be111e61c990e088bb0ddc87044098af241bc2e843e18c2a01121e5c44d0532148c2b643c99ffa18021d9c1a30b3d0c361ae82591d9103a601180e884c700e405a8eb084c3067c14381dc83b316d40ebc4c50041069e2fe859c828f1394842410d83623b2a074c0a120be010a04ac1a903d9024e11a826c810706541b685fb07a501b612e8f1c80c716e425c90d10b99018626b8fae803300ec01c806301d201b400c8061010604045c5408380760254041809308d604042c48d4481270fec01d81011a85018600c803b00c603a403681a7007a05f4030802507f6024c0a8810d1aa6360461d820d16de2e1c6b0410d80760254041803f007a43f423585d90b12160c61e8d551b0613fc09c84d70ee1024e21280a907f600ec01e802f1aa636042138421041a17646be8d6100aa10d413d8e910c2a1bc40ac815b1ae217946bf4061834e018c01d803901262d5409c817d0032025404181510f8e2e6c235803900760182049c03900c600ec00c81a701262e6c5bf810d02761d92086c03900c600ec074801901262e6c882820d17262dfc213806b0bb21e642fc8875055217ec40b4093807200ec04a808308d601862c48b9c8033) (q (ReplayFast.packedGroup 6 0x345e0de84d29a2b15748134d118822123a687c293210d34361cb8395013930ee1b08c3a9a1314a431385049a0f2ba424b8af29a0b03cc1924d03829241240824d018b6616bc1914cfd83ca06ea10cc10101fe086267cc64d0c2d13d627a85b498d730fc635802099ef05a477c4cf582da0522679c467218533c60108117189933be1398275056a0912128c22104a133b622a8e8099d309241d64c7582fa31d2673cf5b04923f32672c05900b60d72671c5d502a1333e02e8020998717542cc4cc18232124265bc221068532ce0d582428d4f05cc77c454f8a9e1aa43534cab819a03ba617cc2f147d30166028956993b11dc3d34c97822a1242635c3671893045c06f80f9029530f62e48bf90b69302e0128044980b270c1108a1298070b84171802097f30b9c174802097e700d46604b91823212525c6c289015a3c2a5c4d0c106060b840104b8782a2053c0c68ef896f701ac214486d832621b2584c2d505a62862521ccb305e903a612780e88c1315c43044a31934a0714507488d837a084a433c4bb0a211ec629f87b090bf32dc12b485586ce0e8408983588e6f0e7c2af85f08107020c42a886710d630fc42a808306ce1cdc6028a488e6f020c42a8ce316322c1c2368b390b76334c59b8a3113f22cd44ca82d30b9e20a439b8b330b8a2e1c6248ac090ab020c42a84970c622c9242ac49710be22340418ccf10a9217e446808319c6125c42f8cc31481217e42f8083111a338c2de84970dda2c9c2e787350e12020c1b3838f170e0d5c2e2821f18ae2c8a446c0830c62223424b885590b2215461f488d86ce301404186311db6217c041863116fe125c6698ab7164e0aa45fc8e8c90bf020c5e98083111a22445218ce28107020c16f82e510be2c244fe8b3f13322e2c5264b09971218c458484bb10be020c1728b8d12ba26245bd8982971b07141f34b8981060b7c42f863116120b9416889b10b7a27b425d85cf0e6a1ca423689e49613217c04182df14022c244cd485f810616c442f8ccf170f17ec5c3485f8c62217c04182e5171a125c5c44b8d8c62217c04182e505be32c424b8ce4970f0d9c1c78c0d1806325c2f84b0981060b446574a438b6232aa42fc08305da0bac24b863110c6217c010463186ce046c24a8421029d020e0418631148626640e28b3f18d62c242dd8b87149916de2db84cc9487290c04186310976338c1b38b8d130626245bd8c0512b92dee2368b7a971b020c0e28a43097618c46358c0b1d29290e3188ce31642020c25d8b0b08da31ac5c64501898a1402041ca43071e020a521ca430c620d9c5188c3d1396253c4d88e8d19a61cdc62489fe948718c45008a3186ce0cec17f4631892e18c232ec6df0cb90f9e1f384cc935f0cc45c8463199122fcc6738ce3135e0d9c318838f1986044c1ab8a31193a08fc6748a43131d33a667490990b8a018c4c64ce9838a33624d7c9f30976330c4d790d11d192e462fe8b9099cf31ac6738bf319c62e265188b891756263a5c4ca31038a33645188a439712290a673cbf31912338c4a68ce5939226bc746873b0e7e334c30786b519bf27d466dc2a91d1212cc1da4ca78dee1a3417a84d18b5213425f9c49717e63224671899306ce33940e286310bf60e3c6618357148e0b4c0ca8cde97e72fcc635c367187914361ce85c70a192fce6448ce518d6046c4c98b2f157e071425d8bb917e6336a635c36706ba053c653821f00be264c52382d318d533964fb8ce38236329e1b38ca706b128c62dd85bd146133860e680208f530cf43d44cdf843e0d541ea82a31fda0bd265cccb91d0533762fc855b0c5a16647ec859687cf1be41f34cdb99a62cc25fcc73717f12dee2de8b7a99870e3c1b385c7066614325c6ca5119862e3266cc5cb1d2641d2669c5f919a314dc86d4ca7994e17ac4034cab823630fc6554ccf86ce046c6064bcb88aa10a2286c2e517961432661c5c305a63e325d7c1c5175d32fe36586fa997b12e43944c6b838a31aa65dc4bb0a2532e683a8cb78cfe1bf2658c497129932be0e290ba8e4b1c942bc4cad897e2672655c367194f425c5e34ca3889612ba650c11b09290fc623b83f0993f183c3584c9d81360a646464c978226323e22984ae991b17ec25785f499170b7c644c33b208531de1548574981b0e3c606450183ce1402041c33d010531d6083814898e7017c12a4c7185521832637d00f0b9931ae7d982f498cb135c7734c5d80ae0174040808f2139316e61f835698b311a42144c57897e14fc28949ad8b7a16ec4d64c51892e27d24ebc49713ad31361ac835b00b630fa625c05900b60d6a624c2a917f130fe17582ed004130f61728c05873a171c6024c0d86b60d6402d85b118192da65b48c0298770e3c1e94c3988b63a22619c2a9075930c6146823e985f11b45194c0d8bf60e3c769835b053217c2605c5bb0b7a28ca604c5d30be1301e04d84ae980b0d5c086832901fa1432601c5fb071e17ca5c0c5c91701300628084fd17ff11441fa4bf986ce19ec35783ad076a0ddc0be835702a2087c02f825297e70aa41b3867b0d5e3a0c12b821f00be0d5c0a8837702fa0ec25f8c2e5073a0d625f7c21f17d30b941ce835697cf0aa45d0c45b08111d461b087510bf62e825f2c2a9038a163a5f1ce950e6a16a488b4be1838a41e488685b78b4a40b2090c1210b6e) (ReplayFast.packedGroup 6 0x308a769c16b02d23b4c608454b8a963082710c43d0872388461141fb83f62d4a76dcec91839386e70d8c2a9da73c546094ecb9eee305a764c1f5183d3b1e3a3874d8de200143a64ec582ee03da761c27d0516307461680c7088e3e4a760c0ed02ae040460a4eb1866a307a0fdc1fb183d3aae60e8e97841a307a0f1c6e90aa1003e0b1803306163a5c79b8f4f0cce003c0f14e978012002c8804e958ae202cc13b829b052e306460d8e27182e329476182ae9d27078c32290d69d23139c6154e7f88ee39f62f68c28844f09e412482ad1f02089a73dc4771c9139de7f38c1e9ceb307c0f88c16840b081460b4e71a126106c61246c38d821b0c75c8f0701de003c0ef4e6f807202fc04e4e6582b209f43784d85879636142bf80c8885b10bc2168433184630946168e23208d397e13d8281183a3e5460d4e5d81f63042728ce41183a02cc01380450c2a1aec6a98c2d08a611346148c251a9611dc726c0f91821392e1248c1a9c8f02f48358b531c82009c7234e4981ee30425e3c43b178e30a2723c0ad0089391613e8c209c830fec71ec0ff16a51d7e2fc875e855f092415740f581ea0c8a2a5c315183d101e1a98089080e0a5c12c830d059e142c2b2856f0a9630b265ac053196938e660d8e37a082304a719c15b02b2055c0aa8c2918423044609803b00b203642f581ad004138c60f087451e2600043a64e279c52389a081c103183d38a6059828907f60f226a6c2490e212f1e21a842f184a309c02e8d4c8a9b09ec01a87470c66203477e819d03461ba460b824718361534203903f1d9a142c1a98bc69c4f2d4c102c205183d389675a8c229c4713946154e219d6a309270fc36702a1354e60e827f01660fec1e48c191aa638760f88c1e9aa730741fd842f0166305c01380450c3e1b7c6a94e1b83fa307a70cc0fd183d385e2f68c2c89c7138c7f14e0786e6019c0a84e018bf2027468a8ff1088a167267fc539058236e204ac0950439335625c84da830f02a40c34c47988e33fc6bb8cd499ff0eac6bb8cfe9bff02bc7944dfd887e1bc26fdc0a120a5378e6f1827296db154c5b6401180220fb26fcc9b112ba07145244df581ba04926f7c86b09361dba662c32f10fd1ebe11082a90d551df602b805902921df43d78cc49bd73a3476b8e8698ab015c02d8c549bc700746f14de786e242a26f1c2c103a5378602b805b0ba617541394ce586c233926efc05d00b6439a6eac2210d552e662368b989ba7016c02c82e51d813746046808b029a0e9a6e7c86b092e2162449c5fd1125372e02d8059073a2eb26e3c05b00b23ec2451c36106b5202e35e8f9b0e411ebe3d788a30442202a27dc5c5098613ea6e2c5370851370e0f582c10a0e0cd410a4dc183a234626dec5c517a935b62dd8baa956b12546b6848e912b01a41b2853b112a09ca476c8ed14fa126c47548ed8932125c47648fd91fa126c24c8ab49b770d94626823118b531360108123189936e61b781d104d90b6616c80e105ed18e67b386389b6f10144334db58a0a14226d9c44d091d36c637a84d1222d36be2468eac834b067c0d282f48c2f185c31186569b5b157c2cc4091816602426d5c5c9065136a616a8da784420d1a637c4bf0a7e31ba5b4c16f02d22da26d2c4c30ac214a26d0c17b095d32e61108cb89b3b17ec1b583932019366e1c783d09b2f0eb46c8c53d216513ee2b084fa9b1f02ac7bb4d0f88a6343a6c5c45308963ffa6c3cbf9176135fe1d5827d1e350ab61568f769af30b940918fa887230e441c990e1079e066468a450f8a6a08d41ad83570b660374287852c9aef35fc6bb8d789b0b16041e54d83865a3fba6c0c5531ffd35fe09c8d78879310f41e44d7d814201126bdc29904891aae74383790d5535e6629812f188935de09a8d8a9a4f349c2bc47b591221ed40e287dc9aeb03540874d73a13208f26b8d0991d990ab67bc82ac87df0f6c21a83ee9adf16f42dd8a24868b0b6c1a24d6d82ea0492621c05300a2310a048c27f1df5004e1408090801b003400987468e5700cc01a831281231cac0484be39e4a18142378caa8b6f2f8c2d1c5a30b6d2f8e5f185cc9ac306541b687a89abf300c17f430386c60c0a5b6c4c309f9155e5b685570a4d0e460c88391079d355e1b48d569abb070c7ad4d5986563ba26abc32b1fdd08b611c822d010535560b48059018a3c9a6a9c0b31f2135460188f829a9b030401c817b1f45352e21a83db07d90f160678155021d0906120823d0372149a1ddc3c5077617626a4c1651f89351e2aa85989a6334c43564d458aaa14a2446c2a3111934be01d80391a5d350e879873c9a8314e475f4d3f8b763bd269ec4c3112d34ee2d8811b100e0d9c8054d3786f234aa69ac2db21a511fe066847108fd0d661b383589a631a6c6954d2f832a0412696c1c5206d1d4624790cd0a6e1d42695c2d5068934a615e82129a4f41bc2e64d2585aa181a691c5c706492fb65e484d717d9347e2fc90e0861f0b6c1bc830e9a3b0d9480a48978a6a225a68dc299213243b261dc5fb18751cde2fc87369a330dc418248258a462092131c17b04c5024e1b280928e5b02943964c0d80aa429a3a0c0331e3d057e0aa815e80ff00cc03f472382ae32aa001c74107f63ae4391801100063e123d3c0510f4d0f561c783d50586303217ec36f05f915ae2e2856b0be1))) (q (q (ReplayFast.packedGroup 6 0x3864608847700c230b40ae8075006a178c25484850912309420c850b0a3608ac19f83a7076e17621a0c2b1184638646088061185a30741008e1b18320c2c61085ed185211dc777815d00ea014401982050c6a1bac2548485091230942918418840b38646088e1b183208041858c2100c230b415884eb1845080660e81111c3630641588c231c32304400b801b006a08046108205085610bc5e3809d20d62d4c38c8c14840b30741008c211dde01846168e191822057402882b1184601d40658e7f1e9d08060888eef1c36306422182b1184638646088017003600d4215842f013a309c060906b16a61eac60a41119dde01846168e1b18323864608815d0562308c03a80cb01360a7c14c8c2118360c2c1a0840d0886044421a8485184a159c20c40619c36306470c8c1102ba0ac4611807509ae10f40308201183a3bbc28f830b09ea3082100c06101360ac46118e1b18323864608815d019600d41468291183630840d1834106160e243668c290cca19342c8811080c30ac46118e1b1832135c70c8c110196005c00d803509f2018404f816b1dde13bc04e8c27183a0c2c22284411842307c6148c25077a3ef440540618562308c21e8e1b18323864608815d00a200cc03a86331e0e080460e820500c21d345a942019c32304470d8c19183e0ac4611843d02ba01d402880330c663c1c26b820121d2305a28fc2b1184610f470c8c1102ba01d40288e1b1832135c3a244f98562308c21e8e1b1832135c70c8c1102ba014403a83070e8a13be1588c231c3230440658017003600d404f816b013a309c222844118521cc461244eb887639f2221ce19182201440ae80cb00ea1d02158c3f9056230642758c2a8563386460882b1080f05947e88c288563006c70c8c1108860c2c610807507f2135427784f5060e00d460f82b1183a0ef41d38727184e05ac0198cb51836410460980510e8e18cc0cf86e9182e101c1fa42b197fe01d477784ef07f2135465a8c1b1c323044221830b18420c1c61684f90a9a0ac402883a91c6d13e661685711d42309a158ceef0a9a0ac40058bfd0d0913d61488297183a306c7778cb489e30c2c39c44ef88560fd2276ce191822005c00d80351fb2031c6108f9306163062221c3f907ea113c6148e19182210ac0b28443184e05ac03a8449184a015401986331e0e135461584eb03c23062253c045000a0772230c64507651036327866703460d2e18581dc840b3bbc26b880d04090c7672083c916a50c6e28f830d8bce16d20a9c017003600d404f816b013a111c613410d89e213e42da407584ee04340a98c2d003e01d4186856103d90c3603a8ec9183a09f42a5415382a601d2161c5331ffd043603a810d185a054e13f8eda821b01d413b80cb003e0434223845108a611346138c23185230940a981ed060e09641618c1108ee352475d8d4a8587007c03a827702a607b406c831d0636308468d8e5c84b30fec76941538ad2043603a8277002e006c00f8035013a04341228c1b04f2307474882cb0ad9043600d8277002e00d404e8075003e30fc03c81ed0ada0b2c1ce8e45183901e627784f480ef43ac086835e80eb09dc00b801b003e00d460c8289050e09ec1408c2d1842307460d8e5f184e01d438a8e6f182a2d4c03b8c3f06aa0d2c03c823f061a1afc60b85ed0ada009c61484b100fa13b461183fb08c101e660c828718420a246168e7d18320a0460d8289185a148c612850b050e308403b835518260cfc03e80cb09121c8432986d5081901de60c827b183a00d400d827700ea0a1c6108017013a0a0460d8289185a007c1228ecd05860e9c174852080eb30641448c2d089a30942288c2307b6114c61480171cbe309c1408c1b04f630741438c2100fa01e403b807504ee032c00f8565047e091412c833f06aa305c609819f09121c8432786530c0a1bac01384a716a612c40a94e5f851230b401a84471cbd14862f485210b693a4e2f785af0a4d1a8e0ef8f130c2a3dda1c4c28908ee135c7494315886610f421c8c271846309402e872683e330540ab8307013e020460e80350082032460f831518423b0c1d583890d4618640f88eca9cbb0a0c60d4e3d88660a2c79b4dfd85263d6239cc5ed18411b5e78383b2806b00d4611809907e905ae05680b11c79054e07f8c14806b37f46138739182205ac60a80b1085e05c4609805102a6386c60c803502ee308414386f10dae05e461484b11cba3df45a94e5d9cba1ce66fe8c27085e386c60c81530e7230540588efd08ee30a40bd81751842304c82c8287061601443a04efd9bfa309c39c8c15085e02c40018ed28e7337f4613842f1c36306407f816902de05b45a98c131852308405684770e7137f66fe8ed382062d4a755c43b1d56308a6fecdfd1d42308a755c43f028e30b26fecdfd184205cc609805102da3054054817b185205dc60890591856386c60c8153087611dc0bf8bf31d72307430d8f771e1937f66158eab1da630440b58c15015205c4609805102f230a46158099010a11ac70d8c19050e00d40a9856f0afe1b846168dfd0d013b4e70d8c1906160a1c6158f051da6305405487ab1e163bf2786c203182d3c163238f071c3630641858c2b02a61ddc13080ab1dfb305c1018c1c9df7161c2354ef5a1320912778c77718413bbe05780ab1c7b38f460a4ee787ea) (ReplayFast.packedGroup 6 0x1f431986f11e6e3c1c30a8f3518560fb473d8307094e103203ec15b02ca393460a407584f60a8c2268c2508a630a412c805502d610ac0818b53004e39446a8815b182901866158047183a307c03081fd1832081c0608b53182e009c13d808700e23054777857f088e01d40888c2300fa03c426a80450ada1854285866f01fa41346088c1b0e86361402a8c24822313941fb40f184f63bbc03e83e901fa30443a18f7700122f0203ec19f04f63bbc35140759d5630a400680fd182101860308c2a80e30314030c57f088e11aa023ce971855007660a8101183d005e0638dfc801b2d4c006873900e201ec01e800f8eee3062006c00f006a00341498fa4801f001c00e805d184a30ac21a8c2309ca3ada006cc1516a63074006842b006a02740078c190bda07c461083ab16a601c403e8e1d1856305c27382ad1d0a392a007c7ab0e71003614e829f18321eac61040078562308c0308c1301ba001c215843d087610d46168c29184a123418d8418800f01846098e19182201d40658017003600d40888c2903f6003c0038c2d0402114c04e800d184e41ac7d68c1507ba3072006c00f022230a40038c2d0402082c0fd8e19182201d4065800d182a055c315400d8562308c7208007185a044461480ff16a638646088075006607ec007820b040207b40234007801e0444614801700c2304c0788c1d1f5a309c1588c23000e306426b820b03f638646088075001a055c60a80ff063903c61588c23000e306426b81111852003c10581fb1c32304403a8017003600340ab8c1501fe400c5a98e29184d003e0fd800718320ac46118e19182201d4078828f185a135c0078c2105220a5c60e8c1b1d2a3294613866d0d8a39c2078c09b03f6001c60c811118520ac46118e191822032c037816b1dde309c60e84ed05260a340788c2d1836191c26b86d6851f07ec0038c191c32304403a80cb053e0a646108c1b02c60c2c7ce41fb800e30640888c290562308c01a828f02d63bbc1058c27183a026c2768293051a12bc6168c1b09ae0ecc43e81fa851f0ac46118e191822001c60c81111852018460980cb002e006c147815702c603ac60a8c2101fe17b45a98441185a309426b83db052a400c61387170d823ae47608c1e852b021c04d8ead072a04643a7428f800e30641588c23051e308414a8291052e0a7c60e8c1b185a014c0d18c64852b0e24100829518590e2670c8c1107120c1c1478c210562308c01980751e6e18642078007183201846098e19182200cc03a801f196a1d1c60d819f06aa40fc8208c172106091c1d48eff1839103e1f480491da50e261478c21022230a41c48e16851f0ac46118e191822001c60c803300ea0c2c1478389185a080479b86190cce103c1f48c2b04c2129c2068c16881f01d40038745183110361048b528713001c60c82b1184601d426b8745052b0ac461180071832135c29e811118520184609805300aa1dcc60d8c250896123420c8525102d0a3e0038c19022230a40308c130562308c04d828f00a6015460d8c250532123420c8c2d0a4a135c40b8772851f001c60c8e19182200cc03a8f370cce0a3c61682991e02306a147c2b1184601d426b81e0800f04446148007052a306c14e8c2d00a601d41478c1d1dde38646088033053630840b186350daa07ec04d8035095d07ee0308c130562308c242848d081e30920f6c1630e71001e0fd82b1184638646088389022230a410580750196007c206800702c630840888c2900c2304c06e801f0bd616d42218eb103d9110e2708c2a8883112c6d7440d822230a40308c13006a0154612844b091a12ba003c0330e8218d479783070d8a001c0f684d50e2d0e260888c290416018460982b118463864608803300ea005c00d8035184e400c2228c1502ae12bc242848d0c5e3092105c017003600d404f816b013a11146134205a08217ec86441118222054e70d8c188223044460a8205183a0ac46118153185a135c70c8c1100ea307c1c480a904150e260b28477001904461028c1d0562308c0a98c2d09ae103470c8c11006a0e2408884ef060e0c2c73b8c20881b0ac46118e191822032c14682911836308418584611a910e260a98c2d040a30741588c231c323044065833f07120a44610830b02ce12946a443898562308c0a98c2d09ae3864608816508ee01846098075002e04440b58c271aaa309436186bc82a7081460e8e19182205941588c2308ee01d4065829302a618ac100c0611826007c029805518360804612420b84162d4a1a0c4d70019081677781119c3230440b282b1184611dc0308c1300ea007c00684d7185a044402980551836309414c8201889a148c12281230831044670c8c1100ea05941588c2308ee032c315400da00e00341f94061822201846168e1b18323864608815d00a20ac461180750196005c00d80350526054c100809d018e309c2178c9d0e8213c4614420180c230b470c8c1102ba01441588c23006601d4215844d08a6111c31a8c251852309c3628200822301846168e191822057402882b1184600cc03a8c1d1dde081431a86c5022211342298447184a30a4613820187b611dc12c83ec822330747778e191822057403a80510066081431a86eb1ede3cfc70d8c190402307c1858c21060e04440308c2d0bda30a41a08c1b1c3630640d182b11846)) (q (ReplayFast.packedGroup 6 0x172a224c9fd0887116c4ef44398ae23772216ce890af2140c4e7442b8d2e282a20cc1070929103e2fe89fd09363f5c1b688ce881b0c8419187e500ed101e2e38bf105ca0e7440043d3a0e217321e8c53b1d1225521e4c379068a04bc83643c1897213621dfc45b1d010ef62238efa876710542e9852b0bc2123a1c4c4ad091d0e1e04e84ab091d0d2e0298f548683431c49f40138346004a19bc2b10be50c7629990da863717ec1b08d9a862f07146d843159976428c3854003885e000a181c4b90b7e16b217cc2d514850b7e2dc8f44856317ec1e983d11a1e17c2157c5bf0b4e136a14dc29b1fbd0ab62aa8478853f17142f9426f84de17ca14ec16d0336021c1d342958102022c0cd428f85ba2ec2132cc030b6909861bc8e870d320ec212cca6d144e2a8469b89d8849b14cc3a9424b882a3f92039c4c700e5092619d8d18844f217c266420b82f61a5a100c535046a0d9413941fb8aaa17c20f8c331064507b62fc82b91b5907862ac86b883bf0da419b41b18b762c020a5c373029506a61b781d11b05067e29d826b104a10a20c3c36905ba355c1958f5d07a1003e0078c9118ce0924643416b82ea328a0b0c36d02a1054e4bc810d892e25da023c03d008d040e16a81c51b5208842c5813505f103c67b282f481db14fc2b940c98b5e16c40f381bb09fe085c1608e9880fb0994087407b8a6a08d429640758042131c11d8073882a3fa2030c5330a76020a024c53b16f500d605780f0803b04e46bf400f801e38b41268df6801f093c1258df2801b05cc67a400b8526161c167400986d23562003c413058500060a98c1f000209ec60e820d1855000600e8001000e10b483540078002040c005801d0192001c61280091c49001e70c8c11020610e421b80068017000403d8e191822007404f808702062d4c01a80c7062a309c6168431001630a460c85ed1de1002e0048c23086210cc6148c2d09ee3f4a004ce1918220074081842f087a10ec613906b000f30b40068c28800b0b7c18140019c32304400480610012386460881651852002c0028c190002003c00383170092308c00e906b02062d4c6a98e16809338646088165185204347e94007803a002402486150cde3864608815d1826002c0028c190002003c60e809f010e040c5a98007006a01d460d80731ce901d68458197208101ce0d082268013002c0028c190002007404f810316a600c403a8f1880033864608801d013e021c0818b53000e00d4029805100e600040048c1b1826010c0d883552116185481f87650c7e14d40768e0707763f2a002c00b1c32304400e809f02062d4c03e83a9000a186c0b0865b182a055c0c3849b0315001600e809f02062d4c0218049000200120b0c3bf183d01f603e8c1d00163864608801d02062d4c0b0800502ca055c6148c1520d605ac6118e291c2d05ae70c84071821012600e8e191822055c60a906b02ca30a404f810316a601247208fd11845001603e8c1d1c32304400e809f0112040c5a980310de23cdc78c8bf30c2a199c002804903be0fa426a83f71845058670c8c11003a027c0818b5300a601440398c1b18260f04335407d80163864608801d013e040c5a980c3182a055c3358c1f060e0ef4007805300a238e2007ce19182200740618c1502ae031c613809f0112040c5a980310de2185402483fb1dcd002e70c8c11003a027c0818b531842058c0078edb003a027c0818b531c3230446108163001e040c5a9800b00eb009c73a400b9c323044610816302062d4c018801d013e3c646108e19182200040058075182e01f430a8f130696387460c407d803a027c081804316a501d602a8c251c323044610801d00ea305470d8c190616098478986151c8e389203ac10316a6014460980011c3230440b1801d013e001c01a83ab1ed63ddc0968615024a1a8419f8386808f06a4010401d803a308c0238075089e01f46144075803a3b9a023c01d18460fd400e8c230892309402a83f909aa011a030c1571829011e03080471c36306413d810316a63bbc0188ec680c33884616801d1846388c842401d803a01ec70c8160803b001c01a8061060e39240cf81570039018670d8c1900ea309c0b5810316a6011c13d81e10cda1aa40cf8eef00c230b47858c171c66305407c8c1102ca30a47dc856f0aa1067e70d8c1900ea309c0b5804704f6040c5a98eef000e00d40b080f7060e38c20b5c4d702d5058603a8c2702c205ae0308c2c82c3058426a810316a6011c70d8c19182201d4613827b1dde00d41e4843d0682006465a8477183630a42228ea920ba1a5a0b0c0471c36306413d810316a63bbc0188161185a135c21e87731d8d058603a8061184d01d61ef80471c36306413d810316a63bbc01a8e2900ea0fec2178c2d02c2306c02d8299013a00ec608819f0e9605aa0cfc16303e230820b0ce1b1832040c5a980471c5230b41ef8075033e308414f81ed03e230447f580591826058473e41f182ca39f20f6ce1b1832014c217810316a60fec023827b1dde05ae018816a833f386c60c8053085e040c5a983fb008e09ec7778031033e05ae378816a833f058c70c8c1082d71854024411184f20aba023c047183903c613f8f3680eb308c60c80f1182e01d46168e291da503c613d803702d610ac00380351c4e30b42268453184a30a402a83db04b2) (ReplayFast.packedGroup 6 0x126c258847f01c51cc60de8b628e5f0a8c393c37300d614ec13a406f80de011201dc811114e006401e803b0e4e0c7c1bb8ba502fa4094417472780321f7c4538811007600e466380190e4e1dc476f8b550ff11c9e2de85cf0e6a1a2c01e803905a60bd444688708e4716f41e9403f807e00f4390c4c30ac2205a38cc23b06b91c5e29a823510960d6c2d985d90bc6225a081c6f30dfa3d2433f869302050ce60ef833d007200f487880190ee2229c3ef883716c62e2c0de8d290f21077e19e83690672077c0a68ee905c606f46708d2f10621d5439085cb0e321c5a390c5bb0b7a1f8238cc7350dea134a38bc49b0ed51c560f98db48a5b149c29682991ae51c3e14b854a8e070b6c16a89b08a83150422c85728dff0e740fd46eb966a088454246e380b21e62048c43301211b5e64d81391bb51b5633f82508d9b0d941ab432f85ba0cbc191443988723732361c5b918dd1af60d1828104511ae61e28cf900851aa61b282351ea51a8e1b790b68d43189c78183208b3f016c2cf468580a23cb2337c0ab006209fc21e8f188cdb021404c846a8cd70e3c1b083568ccb04842474043804a02a402142df838a0b7a195c053009e31fa158d09b07260cac15840b98b4210a405c86468ca717e46a346479e3a10a231ac5d50bae0b047d544c79b1612ba1a0c233098e33f2181c233037506961b98bcf06e60dac484836511ee0c0c38786fd127e17540d2837706f2239c2e390e10be614f42568341128e219c20284951ff237d45b085568683158431a41a586e60d940d2836b121223dc1b788d306820f0608385ac86830dcc42d8341128d0c0e1b9893f034a0dac484893706de234c1b288f705aa24842ea86b5060625243328943122e16fc25c83e9094224b41d78943127e23dc1bb837911ce171c87081fb0be614f44a384ad0782155c38084950e1236da250c46d09421b8a2a1c3e90b7e17542eb86f30df61bfc36583c108e32df474043038d6a0dcc0d2836b121224dc1b288f712420c0c2a183ae8607250c31a89170df6116c329426b85d23ea20d2c3731242191c4a185bf04d61abc38186ad0d161ad41b788d306ca23dc16a877f0f06245c49f83e909720c0c26d846f08e23d847ad81a5005a3f02323c26b0d620dcc49b836f11a60d9447b893f0cca252433581c70cd909ae1b989370c8e19941b9836f11a60dac484836511ee24fc4a4866b037a071c24b892d0a860eb4336869f04d5150e3c0878506ee0de447381eb17f2150c6d5466d86e60dac48489210c1e1b240c281810efe1e0c2598579122e0a941fe840307ca3c62135c2a3075634ac7e68107043e1254210826a8cd70b5417a868f179a12cc37c860f217613342b98947096e14f4126466586e61e142eb86048ca71b2c740464d898e06ea323c37312860dcc49b8921122e12cc49f84b91d0232fc26546359286444c49f462f893627ea30dc92f09322c620cfc19f0b391816283840e8b5b34c41d744a386f20b6c746906d19ae1cd439f815b019a1c8c34d86b51e4a3a1c1a283ad0cb2014c13c812f1ee602bc1ee84a30311169e02b826a8b23037c0eb4575951a126c47b455986f20d122abcdf51da204922a8c2d5217515364fc88cb03062732143c1f90eca09aa141c2870506380a2a5c5b11de9036e06d8ec488fb158482d444f8b7611b4250847c811f00fc5ff83f5011e026c04c844f0b6230fc5fc8845074e17da2a1c0f31b0d10b618e842c8a1f0d9428745218b72335228fc5310aad103e2078696877b10d43ec40c7818e0ef20fdc5f903f5002e063800a8a370cec6e0450386623672280c0231af90f1609783c489f314c46a244f58a623602278c04f188504ae0b8812a89df0d9c67844ed8a7233ba215c5bb1739103e5ad8cdc87bf12b45cf43d185ce2f5a1d8ceb51d4210a204ac09504350a6e871889f0e5d05ae246816a832306441e741418c5a0a6c34b40c9942627a42dd85cb0e6a1bd41e88a11140a132c25c842b142627a420789cf0b76172c39f86b507a228442fc837713be14dc39d870501921f3c3e8906d076226d415185c7074a0e8c70084690b3a281429e855b16ae282a064ca05081e273c4fe8183119e0f445088a130f9e1f444f485bb0bf2277c2e587350e761bd43648cd1092e12cc4f98141023200841fe84d31d02100c1ef81bd1416010428380c90a01110e15285430ae90f464f489fd0886284c2dd85cb0e6a2d9c467873b0c1e1bd420789cf07a23a242bc895505460dcc03582751a2e2812275c5391d39051624a8145085110b6041853b21b5103e5098b9713d216ec4fe85fb081e284424d88cf0b960db439a873b0e7a176434d860f0dde14ec4aa8443085912a61988336885b0db42fd89fd081e28442b9853d0952127c25a817d067a10b2254c479136a17ec2fa8377071e124469a89c087ab17ec1b083d4894f1cd434d8344866f17ec19b44a58ab611e2230c1ab1af511262558ff0828312544fe849b119e1fc44fe849713e6126c46787cf0fa2050450885370892124424a816f089617e420d81931a2a2e0c2ce444993fa126c46781431fb905064fe849b119e125c4f987cf0fa21124230849f091e124466081430282107c50285d90bf6273c25285bd0b7226d46c38a0a894b172c83c873b037a183c74485790f162552230c44902fa27a44fe85bb1a86))))) (q (q (q (ReplayFast.packedGroup 6 0x228a006c1cf00191e4e1c98dd1119d073e1b685fb0bb20db42138ba682a70db4254400d839e0034041886f139e341c6458152839f00340e78aa10e26125c54f41cf801a1c4c4e781cf1a0e174439f86b505261ca639485b6839f0d9c035814f022e42a400281cf00411e065ba8729837a0bba38dc73f037a052e35a82ee821b088429f8c570e3631da006c00d108620ec8548de70f7e0dcc3c9400d941600340a5810d14ea2aa457f8af30e52277c4c084d30552125c37e86f50daa2ba433f871d15fa095c7448533082a017c5e5472986e640e40358fb9029e05ac024410d821a171c2e887350dea11fe26584b710be16d2086c5d10e6a1bd4863806309a6132c25b847f092e043454f8aa5154e192e20a8780821b06f42e8873f0d6a1cd434d82ef0c961ca45f0810d12fd1ca64d5802f1295192e50b8965171626e223fc73f0d6a1cd434d8a6d15e22a843ec8a26834327645f089788297282c006849f14de20d441c8af915ee2a8c4ed87cf0b8e2b7474787350e661cfc34d8ed50d6a052c1be869b0b760b54096885f1a7e1f4c2da802d096e1ca423f846d08de038c31b864b0bfe043c0d090128f5f29bc3d78af482a7174439a8293062e054a006ca0b001a171c3f8885f0b6a12dc4f49039142205f407c832306ee132c37e86f90d6a1cec1d785d115511fc65378af915ee2a8c4ed82d50ba21f4c39a873b0e7e06f434d860f0d6a052c1bb85f70a7a31dc4bd82efa0722e14393429393ae276212cc5b7176a03220c9c2d52205003650587f1142617143e7825913d23eec4ee800d0326063407f829304de17540a780dd05de06cc10942598b8a0dcc81c806b032606340a7810704b21c9c3bf9065108215a42fb4259837a06b426980210de61be46608f490e7609642e8849715d1284e2e28101142200344eec421091e109c60789dc8f5f2bdc5518a290f5e25ea4eec7cf138a29d44f189df05f127162e887350dea431c577849715cd1fc650587cf0a121fc44e281bd13ba3a143bf49dd843240e23f8c9c513be018c5388afb154a28ac4be89dd06f20aa43f849df93be278a508c101207127164e282f90b6e29d23bfc3730efd0a4e1678291052617da3e7ca6f15f22bdc5518a290f9e276a006cce304de00342f94a0b90fa3222502caf9154641b451449e194de29d45da8a72938b278c5cd89dc8e47271439189e08f272f843c949fd8aa22bf24f9c9810b6e252a4f4c5b5096e132c37e86f90d261cec2e88a7513c63d6c4efc1c51301052e69583af02960eb24e7caeb092e2b9215bc2c7056d270648b88c311ae2e2c456436386c63f5a20cc405083126d62fc90308b3f126c48b40198032167a2c8c0190b2125de00c8b5c866f006419b495580322e0a0ebc01903ad099600c8264851f006414741e18032078200bc019002d251e00c8e00921300646dd48f7803230f2473c0191899225600c8894856f006415b439180320e42469c01918b5233e00c8d0c914f00646af489b80323452277c01909dd21b600c886c91270064635488d8032333a43ec0191805219e00c8b8890bf00645fc4845803230fa0ecc01903b1210600c8f22907f0064843483d803241ca35fc0190d7d20de00c8d3890630064801482f80323f6215dc0190575027600c809c80430064010420384061672412c18301a1205e2798896902308d41d9410d92f225f42b0824d0219203619a8406901705cc2ab44179dca2dda1c3c8330c0a2bb2125c0190a6e17e42aa8d8d082a092c20b8801071208bc35f8ed9070d200629b8555082a092c12682410b5e1fe614b81fa8a0b3ad428244178032026c0448099082d1fc61d683170d591f8618b871c89273fd424947df8a763afa254c5c709511f661bc8e87075a087c15182a9217e25e23e8c2db0ab20de466b815f075e0354099849d821e192c24e47cf86f216f4309860d20da052e08382a902fa052c4bd47b18b6216cc17081fb1d9a13e2252caed094a289a3d5c5f91d3d1e661228d7b052e17c23c8c4c31a11163e1bc858e8f173ad468447818a66303a36ac6d520e912a600c839309511dfe29d806b04e51b5636a86fc8eef006429885550bf2165c3298d8d1d26149c7ec85af03f50ac600c85c7056114be26185610a5d1dc62e285611812303a38bc3650e2d1dae11a8bc500f51d963aa835510b51d5629984150bda14aa3a9c36711351d3646181c5122101d600c885b024601d23a5c535046a0ecc80d4745873a2eea3a1c5b509e7006427947418ac234f239cc01919c1105e20b83868e47034464f8c768ca714c432946e38be216bc12644ed8986158429485d321910b1600c853900d609cc39382b5058a40e40a786e308ce0124209844b08221c8c276800502411c8e00f823119ed0fb625f87b0867306f439340198672006210bd031010500fe29b8892807b14fc63b403b86ce2f6201cc42f07d900be1bc8ce91d0d006601d83350032210401d803900321f7c017856f0b7a006441b8be10f220b0439185bd1022173439a869b16c606f400c850b01261fe41bc8e870c1a37fc836402f807600bc01cc33b0ee100be00c87df0b7a20fc41b803d007216dc0de802f0546085c284803f0e472eac41e402f80321f7c2de82d310223bcc2db802d0b9a1cfc35a87331daa1d2c01787230c1a349c1da8381016238f431d882f1062) (q (ReplayFast.packedGroup 6 0x61c1588197093629b44bc84a513b22bbc25c81c5020613320cbc00d0bf2011c2e385030726061c34b82ad122a22b4489874d0b72336201fc2610342011c0068265025a096401f8197093625e45718703144e276414981c5020e329c14184950e16086c20280c715dd09960068047034200fc6a08d6104c900fe023803f00190ac60068479072617e41b685851ebd098624c826085270b6c4bc89d9038a0a0c85a8f4a84c3079c130428392f22bb416f89d884c3125c487421b8a6215542e284c30f1613d20d0c04715d6068410d42599a8200320f3c0470343358400640478342011c00685f919a202620d0c04715f200340d08af303ce277c4f18a7505aa125c574880121762bf20f3c5f909d602620d0c047001a2bcc2fc8eed0b3d011e023825904c200343af81e7093606820f3c00d0bf21d7c0f3826584ca230a130cee3008d0966023800d0bf22bac12c81e7043509663af800c808f00340238aa31026018c1588aa4828318b410584c6808f0964023800d04c20a0c1498063064a156c3168fd10a0e13fc0f58140864b25f456f81c521423a3a158c50704d10a4e149880113aa0a766b680c8850726e45f0896484d314dc207426184b200342fc853904d2126c2ec806304c22bb2134c5f909d614e42ec8063122609862ad863484b3011c4ed825912f629bc41d800d15d62b7474784971a7e1cd439f8ae50d161a6c35a88011eb62bd40178da9044228a40838fcd0b8e217c19a849506fa1a84210829b18f5096600685f909d609f2023c04704b2003424d853700c60e1a12cc269008f09640068047121e242c24b85bb121a092c1304047808e003212cc00d0bf23bb448842178aaa165a0f3c367042d02ce1108cba808f17e4776400d864a011c00680b303ce096424d8af30fbe068212cc917118616f45f088ad1d7e14d413041e783be011a059c325008e003412c87df0166079c12c89171186140c132cbe1115909661b482590936079c41982b084b30da43b082b111ad086e24d8910808f086c1928047093612645798adb04b23b8c0d042599d1e1cd437a8ae3203a20448638aee84370c94023800d122e242c48785bb092e24343b0807504c1011e006821b001a09f41328283001a09f412c826507e2011c14e85c7001a09940cb84990936214456d85bb065e2764858813f0276314c6ed887110be109428484e3054610e46ec43f1832e35bc2e587350e7e126c24c81e70d361ad43e84265832e245c3b0890b0ba216ec39a86f504ca171c23f43e1903e16d2197ccc505ba16d40de90b884cb099446b4325801a09f212cc33504b10a7624d8af08507126c579427d922209a624d8aea84b3003412c80991ade065c0f3821b04cb174439a869b06f2156481081070266243c24b890d10b609865d5891484b329bc551891115d628a41bc81831409086e47c849b1541079e46b849b144d065e474849b14d905b6154826081bb1014063c221201102de06f8020814705ec60383a68133167c579409585660afc04e4047801a040414a80950b8e011c30580991d4a03fc05180b681870fd427d40a383d6028a05bc00d0202182c07f80991d4a025414a85c7008e142410d821d03ca074a051cfbb0425011e07c8cc505ba3ba419783250bae09a40b6819b018a10a402380df03d604a420a8556812b003430580991d4a03fc080829d0186028c04a85f70be23ee40b785d30336022405b84af085210543d789c10167126c0d08af2812b00343058ea502fa02cc04a821b043a079c0e940b38a7a1424273856104261ebc0de89f304b227844fe872281470034080860b01fe026475280c3053a03e414a80a30165030e2e28ea3012902ce2f885d501660bfa051c00d053a182c7528295014602542e280b305fe0c042eb85d504d217cc7dc842902d6037c39c40b38b660992051c5091d4613741324099801a03e414a81010f7e02642e3885f06450266080800d0f7e14ec07f80f90c1602642e280a30bee17c47dc816f0baa066c0448069018612bc2148271082a3bd2051c00d020203e407f82950132171426a87bf0c1605f42b480a301660a8c061883f018e1d3c248859109ee03743ec8d6f10e223f2059c0a3001a040407c80ff013215a429d82470c1602cc7dc816f106e10a40b581968167028c006810101f203fc04c85610ad21efc29d860b053e1754230866d02d202ca06ec3f11ac502ce72d8bf51a26390c7368e691b4600c4012827d016610c434283e08147003408080f901fe0a543e780990ac215a42e284d50f7e182c0be807109ce139426e80dd04260a8c061883f0e9e124469985b50a96028c14183f1094627143ecca7515520de451744a395f22a8c6b7887087e32fac72c8e571a16394c01283f081bb158429e81bd09c625dc06e84a3092a10143ec902f04b22bf23eccaf913b62d8c51444a3801a0a4c4f082f9122212645724099848e14245fa8d131ad637ec64d8069033602640b783f71cda128c73047cf86de229a3dfc53b01f20a540b6829d0336171c03480c50852217c19281b3111a037c094816b0f9a07ac405460b810e3a9a2c8cc010b661642141cd631ad235945ca8d670506182a230c19b106e030c13a846104e1128e23b8a6b15c22a742518a248d0f17142b085f6832f326c5fa8d131b4604d4343418f832e063c75680190236) (ReplayFast.packedGroup 6 0x166c00685410f9e0fb43d1899512a2259c22d82d316c62d54187840901d62eca16cc091106e0b644fc8461092e27bc81c871302fa2d544df42d9812200d441b8835001a16f42e687350d163b845b1802d05a61cfc35a87330d2a1cec30786c90d36128c075827d125e126409d8b190fa240843a682a786ee199a13ec49b127a1db422d840907fa15cc088c66f080503ae1c080eb062100d601a8091022220dc251827d0d7214dc3a485bd0b9a1ccc76a86950e761c1439a868b05a62d8c770872b005a0c4c434892f132a126416c813b09fe06fc58c902110e21d341c0837f054e1994302849f166611bc77543138a6e1d242de85cd0e761b2424d8497116624942fc860509fe198c3a684bf08563a0433283df0a7a1154255829b92aa1672088c035012220dc35c856f0b7a173439f86b50e6a1a6c3458b631dc200b43af874d06f215645aa8deb075a04dc06780af0222038c7848682806b02442de87ab0b9a1cd434d8083001a1bd43c98837053614dc01a87490c0900d6151831309fe00d44a843138a6e16f42e6873b0d9217e4189403596c616f42e687350d163b8401687330d2a0b4c395873b0e0a1a6c30084ff06f215645aa8deb061e267466b815f034612fc215882907d6035c01a4313951e12fc238842a853716f42e6873f0d6a1cec38286c910e20eb40ac837706fe0de434b89bf150a259c4028a8f16c6061425983e907d6070c7978400812302443d0832484a73f3c31b40918b7a172c39a86f50122431c5604091801a20dc40e85bd0b961cd433c8497156e02441b8887d05fe219c0808a1116e606f487c89710aae31ca048c5bd0b961cd434589cd16ea3b8401682d310362abc39986950e76183c38286c901222b3c1c8845b0806221c2b985791b1e19bc30a80eb1e2643a41894091939a0b4c40c881b103a1cec36487350d3619e42de87ab0a6e334c4b8855714ca0d0c3028da9070a2b2c14d84bf1d022e740488252906f16f45d548358b7a173439f86b50e6a1a2c3c044e589ca2342419ceb3024111be23783eb1e2120c628287bf17c22042417c49b1331207e479881389362a22076c45b01d9204645e849b13611e4e863859b930a2de453c45458b36267a1f5c4bf0a8a0fac26c476b827603421c8cacf07da2aba199c33307210e6e29b8c58807f14dc01f4077873601da387c38f0f250b161b982c4800702a4001435386ca1daa18cc3530e1d036e18c80da81af035c5f1480b810222521c8c5fd072105162eb81448fe302bc732477da13e239a3a4d09f1b9d1c0e2dc84da8ccf371c48446439896234a1f6c5bf07d9166e0178a9089c30dcc177806b037a072c0a78643022e008225ec4bd09950d8e10e84e1042505560aa832f86de074419d8304848b14ec034874882ef09d413982b3048905560bb81eb02aa09a6283855b065e18b2124c55b0c5a0e54418859a82ef05542fc83630d2e141c6e8826882ab077c0bb81550e8a431414182950ef905de0ef81551dc6199c2c285cb0e6a1cfc37a869b0d6a05dc3818d1704910cb624d8ac482ab05541968ee90bae3174141415583be3b8c0aa47e7892e0aae24d892482ab055419d82ab213e18d4282878b1ada28cc24d88d885570cec5bf86d5055623f236ac33b04490aae3c587bf11da1d7415486d5037a21f41804155801a171426a85bd0b961cd437a833b02aa427c1558635213e21f42da84b709960c92155d09f067618d42de85cb0556140c83c81bd060a17543ec87479332126c45b42ab8b7a172c39a869b17561d343e78b550ab204cc459415582aa089447e415582aa08966f3863482ab16f42e5873f0d6a1ccc34a873b0c1e1cd434d88ed17b637ac5aa83790ab20c3c2a08053044608941d6815505561d1a3ecc73f0d6a1cec30782a91b2e31da147c28f11dd1f3e2de85cb0e76183c27f8e8908b62a123dfc8ab093625723d7ca85092e29fa3c5c8e314991d861d0839f10791d763ae849b0fcd128e2518b068e9b23bc24d8a848e470b6c6d3470391ca251445c890716f223d235cc8cb093627e2350c93509322c7a342c5bb0b7a28d2333c5bb0b7a28ea0bbc49b0932293c56387d11515037e2d985af01be05e40bb85f28c8f16f42dc8a528c873d6c5ba8a1a8913122435c460b8b72182a31ac371114d182e2dd85bd146d167e1b98c488b232dbc3934585968e295c4d08a9309fe2b3a2abc971159a0884532454b89362b02282c8df09362922281cb35093624ea27fc2211bd513ee04b8c0689ef11b432144f5857e012c10e40f5874a03d2275c86d02a1139e1d1855f1a3d139624d89fe89bb112c32344c788d2119c04e44a58a7a347a251c49b1239118624d88ca88730d841c689ae886314dc2d0440f961a261453c8da913cd0906120852a87e30e8c04e43998bae330a1c3c399073602721b4c82f0b2d0cbe7e884fe864b2b0424d890085bf426c2298478858f126459342b189322c8a149c331058e0f3a147c49914fd0a0e2e481eb066a0a3c132c2e91a0900ee1ce803a84c3046406f4259871a0cc45b8421b89362cda0f3c1bd0e5d06863338ca4832f04cc83641878a0a3ffa03bc2e502f205d403b832881471f9419440998c5a028c34b4047895e09ba01fc2cd1db1003600681e701310036023803f0dda003201fc1a1008e00342fc803f060e171c15683930a06))) (q (q (ReplayFast.packedGroup 6 0x4a406f826f095e111426e42dd859e311a14dc6a10936125c4954203931607be24b899483a3131c2d0411f9176126c4cd403d9dc61b5419d803d0bf214dc08f81d106de0bf467f82c10b6216cc1708799062609d20e6c5370bf215546c684c7053503d62e380f4823f00f429b85f9067603947eb800d083a200484f887d0602073439c8cb307d6047c234846708360e2424784c7113625542f581ef0541047e84f85f9040614f42ae85e70922123c08f840512aa2efc8178384807b0cec351803d083a0cec43f81cd0b8e0b7419c83ea807b0c140de841d01ca077c00688770aea2efc26986f30dea3d2438e803d0936252461c88ba807b00f45a0430586760c1201ecb3d1336294401e827d167d0c1618283010bae317443e44718bf210043fc815488df21b468142d987d20b620aac5f90aaa05540fd431186222d22230c53d205d10760728bce808f02140448046865f0cbc4a444019d323c0c2f84385969a2c542a1911286bb16bc2ed8526862715542fc859d083a149a181c51d06b906a63538ef902ea17d2094c12902e605d42f940e581ca1a8c07281df0352001429a836f18aa0744860887d09e60c4c0fa830307090c4e07281df0352001429a8c5503a20c4c119838586de4304010437b895a325a0aacfdf0bdd0396072837b02aa154c2988ddf0c090dee1c2837b067621fc0e684c905ba171c2da43e783c214a20f7c1ef03e616621d1c5d50b3a07e43f643918452016c010438581ca14c41bd85c709ce15542fc8d8d03f60e941c284c704050e1619d887f06f703940ef80050a6217e42aa833b1dbe1ec41808203039a20042fc855508ce0dec27c85af03f636842f7437ba1023b3404b84af0d490c862e383a303d20c82072c0e505ba0dec2e48155098616d21bdc33b1dbe03942e3833b208a0b741c2837b037a07341f5839107cd0fae84f83e78b6a3b3c01043398b8e0b7484f833906010e466f78b9b0eea126442e4385870a0dec0e680e50676411416e8ee90bae31742e3802101e63ea419183a502510e161bd80e50b8e0cec84f833886f733140724253896e094a19cc415039a094c39c80f31a021f346b8875484fb0ce42ac40e5867608940ef80051dc60b0c0ef80050a66039419d8c5d10fa0c040de860b0b9a1cfc35a873b0c1e41e413e88fd0c36126c24b8cdb115d03960ef80051dc60cec1788485213e14cc20a8c0f0c6a2ad41fc80cb0a12399c6898e61077a1b4431d80e5004a41fc7ab8bf486bb35c42f842e38b8a130c2da82e105c6223455a42c38a6617142b082c31d6a1e421a1c2db06f2335a19cc10710b50cbe24d8b40865b0d5c0b9835c862714d46dc4215923a0fa449c407980f20852188ca950442268a16cc4b909b240d426642c58afa15ea129c5331fd2094c29342038406165a153c005179d0a6624b8b2a851b116c25a42699792382c1fd8e0e84a70a6411e42298a5214ac02e84f280470094011800084472fd473483fb1cc1068647f8b3e830b075c47b415f8e4e1dfc1468ef48267088c1bd40918b8e024201ac1eb04d1001600280350f16001401a8a39006a00140998a5d149a288c2dd85cb0e6a1cec37a860f145a116c2bc8e8914aa0a8c4b0833909a504ce00280350fde28e42dd85cb0e6a1bd452a84d3037a0b144b081c514160322087c8dd093228fa06bc1590cd100d600280350daa14143ae84bb07ce21f40de833b060100d606b80050ba21cd44188083026604b408780348267121424b8b7f1bf22ed2087c69b0d162ef44d9895f14362d646d48d5d0442033c7e680e306fa094a06bc0050ba21cd437a80d7218e141206bc0d70ba21cfc35a87350d16043c2dd82ef135a28d4088c1bd0b6d043e1b990a9175613844d940d78ba21cd401ac6f5218e2882002c0d7030a044401a82290a0616f42e6873f0d6a1ccc34a87350d3600145ed8485103e0b6c1bc85591d0e0c3c1d7831102be04cc06a88b7021e00bc3278b9b034100162de85cd0e6a1bd468b800484531b5406bc0350222061406480d70106140c5f0874681af2d8c2de85cd0e7e1ad439a869b0a8a16f42e687350d361ccc34a82d31de62d8c016872b17c207043d6896906f21564743830f0c1a0c440af827904521c4433984b901ae34920c2c035158a061424d8904830b00d456681851046282a0c2c035022225cc5f080c882230cbc01a82d90626032408880c905a616f42e687350d363bcc0c283c9102506162de80c905a63bcc5ed813b054e41b2088c9150b7a1734399869505a6247c07587350e7e1ad434d8b631de600b44998111128a1d7c47983791d0e2d541d681851e5104463bc85bd0b9a1cec30786c908b610242b98111110d0c4e196890485b300d42de82d90b9a1cd439f868b0d6a1e0428d80c885b300d4562803505b22b5c2de85cb0e6a1a2c28d8aa70192116c69382a30b210b6601a851b058a1cc406442c789362342138c53900b6015c6f18270812317e42f94035812200d41638837065e0b64771874c85b313fc76e8994858f1b5401a427d858e24f201ac0350b7a02442e6873f0d6a0b6441b8313094609f450389510a9a034213ec00d0b7a173439f86b50e661a5439d860f0d921cd434582d316c63b84075802d04fa24bc59b876b13290c4e41b8091006a0b642de85cd0e661a5439d860f0e0a1cd434d80830b0a) (ReplayFast.packedGroup 6 0x6b484c864c85b3071416c447d838a32e2181c1eb0b8e138439085351d6a0c0a236c5c903d611b21f3c2e5073a34721a0c1cb0681089629b83e703c208e4112852684c303cc130446f83d62e3a149c199052511b62838b6c87e30e9426343eb880a40ba1d9c0f304d61d3c08243998bf2155427581fb0bde05ec263433780b6169a0ebc07d066e1eac0eb433783ae01f42fc8cd103ae0cdc12580050723106c04643378496001429981d7066e085e2fc8216866f01f4125800503ae14cc2fc84eb0aaa363466982b9041e08341208413084211ba117c22f217d0bfe0e981ab1f7d0b8e08c885a83af00f40eb4233882a14cc74e848f10b60ecc2f0811904660e42170d09f0499075e12580050a6601f4171837300d60b840a78c0f02d6075a171c07d049600142998c5d049a0b8c6d282ff05850936299886f082a216c3e6811909e609342f3852c85c7003412585d10e7e1ad439d860f066e2f8417189ed19be2722171c60b0496125c4e589ff136227ec4f28c71097211b4171433787d61cd437a87330a5e125c889898c85c31424170832d81fe40e2170c06b048e284413ecbf505c2326a129c5330609092e0e7807c832f12ac6884141895615a4864410986da0cf419b4081872e0e542fe88cf128e16bc28f407d807a094c002808100fa04240a085bd0b9a2f845b181bd01be146c39a86f50a66105460791130936265a0a0c5bd0b9a2f845b18735037a1bd406f851b0a661054607911311690426084807d010216f412980050b9a2fec39a869b032e05041e488ec832f16f42e687350d362fec2998415181e065c1e4849b00c62a1a0cbc49b00c62b0a084c07d010216f412980050a1617345b187350e661a6c34a8109028223b41bc830f1d0e018c6a6860c8283094c47e41098b7a173439a869b0a661054607810904fa018c478410980c6240a03ec0810b7a094c2e6800500fa2edc39a86f50a66105460791130c5d01f608480810b7a094c03e85cd0e7e1ad400288c1176e14cc20a874b181e018c23e410984a6020400281090b7a173439a869b028212644dd89c906f2065c2ac41418b7a173439a869b093626f413e89ca821302042de8253000a230445f85cd0e6a1a6c13e8bb681bf14cc1b28235040201a402b88450c860cb43b0816d082614aa040c10f04a602040028533082a303c24d8063149502060878253000a14cc20a8c0f00c6238203ec253000a02042fc807d06ca08d41f88fe507420e7c20981cc80fb094c002824b0102091c28581410c16037c1cc85cd0e6a1a2c287810905a63b8424d85cd0e661a5439a869b092e23ac48c8e870ab20c3c07586bd019e01f2084c253000a092c0a0860b07321734399849b11aa236446d88e108da0422287c253000a092c47e43998c16094c58488fd0b9a3bcc39a87330d36143c2a083c914fa29dc1cc8a868a83248c49883991235143e50c8a4b185e042625c8d2481bf094c002824b0282182c08485cd0e6a126c06f410993da26c446489cb137a16f408485cd1dae1562269c84509a50a1e25c842a8103094c002824b02820a1c040850f0b9902062a0873304a60014125852f093602022a0c8a90936253a143c253000a092c5f08bb684971554125824d0b5e0a1c0fd450f8a1e26b2129c03d0fbe15045f082530b7a1efa2a0c2530b7a2042129cbab04a5147620c90088a1f16ec2de851d12b1094e3ef854104a62f84417850e84a72f842fd8533219a146c20a8253181e1be430588988a83032429985fb219a26b42e687350dea094c5db40df917e22f446388cd118a0b6c06f4253882a2ad400f8253099514be4cb895d13060e644c4451d838a168a287c0c917c222da087c10f0936143a28dc51b092e1264458451b9312126c457450f892e236a27fc5f909d513b61d2895489d714c466444e18b8e15840f5818689bb171c37f44d39a3a2e4c04944b5898623da23ec8cd141a254c41289fa873312e45cc42498592156c283814d073209243d443a38bae0e8a229c4c308f90d762e9835c807f17f401f418f88a6063a124c2490d2d11c685484ea828314c40a042878eca1f320f9c1f3050d064619e8190883b06641e74303981e0c0c29743f1846a143c2ca43eb9962253a1ecc27f0c110e1684f88f686df2234247433b873a0d94333880c867311b46924337832a0f62189c3930b8e0cda182c5fb1d350c06422859f00410bfe11d889285fb05f402f8ce285c71ccc76a873b0e0a0fa4381830b09010b8631c8fe085030a04330417582ea0272051c0a321d50b761d283f085071754870426fa08e421429541878986061a112c413013908160d68ff283af13b43438561040905b62b38565013904a62fd83950ad503962de82db0c21037e2368cbc8133026451e85bf14b502662e085c3162502362aa85311fca149c2d78470810322c424b88ae808f1f9c30d403d9dc60204023803d213e0a0a040c33b044a011c0ef80e506761a8c84f803d010221f445383010bae06f4302808d09a61bcc37e8f490cfe21dc2ba811f03422de41108e8314c1023649f8b4b13460c4459c8ad1152a29640c1816c8103011c171803c808f039402390c5179d011e19d822506761a8c0ef803d01320394023805900ae02040468dd10f0a20b414a82dc808f21f419d86a3007a17140ef82ff0b6a175c2ea81d7008e)) (q (ReplayFast.packedGroup 6 0x44706805500563ee421284230b12010c63680a10c561e9c0b18d951c12050c1dd874e80532f246a780111c1a382c21a801d1b7e11dc708802904d20fa47dc8eaf1c2615bc242807100860ef470a81e30da500a600e8dbf02de33ac01280111c1a382c1ed84350062383c05680450c2a187c35d86b70dbe0fbc1de840b0052118a018ce0b003a36fc0088e0d1d5e121421283bd00ca31b2014c53f090a323c70a40238d821b1475c861f00de32aa00ec01d006600c46a780fb1791007600e80231c1e12c405880111c1a10dc0ad805519d600a409d86688053008c0148c6d003a383c25880b10022383421b815b013e353c053803917fe385413f82851c0a380c05d806d0ade04b4232865d031100e60118e0b007203ec1344039802238341ed86191e6a008c70780b119d600e40438c0b1791029e011801d1c1e12c4058815b093e00446758659031204b40978d95091e1f9204fc023003a383c25880b102b633ac04f8e05016a15bc05d8e15014e3c9432c8266814f33ac06680a7003902ee13b8023005231b4015828b050a3824701825d084e0f0c16740b599d60334011802918da007470784b101620044706843702b6119436c86dd0db63c94374865b02fe0624705812d07ea0fe4036845109aa385485e8548813f33ac066801d0046383c25880b10022383421b815b00aa0f6470a809f08ca1b6479280a782fe2ffc705409f99d6033400e80231c1e12c4058815b054a384c0c581470cb2382c792817e8113038c44f83c4810f021c00e40438b2615fc05a402380460044706801d086e056c02a8ceb01f62f2401280a9011236540b88043090a04ac7978059005609dc04e84471c2a0a2c14285511c11010e7508e0b01f62f2467580111c1a010c30a86b7077902265e48ceb00223834244801d9c220044706805519d63f447058037086a00340448e0f005209a40588c6d0182384c107820901f638146f68d4f019a007470482631c2a09fc2b883dd07d2303200ec0b10022383402a801d08b61b843f8868081133844222802b08d600447068fd11c160f6c21a8ceb084a31b409c86570c421adc20580890022384c2c9857f0b1202f485e825f035500a667581390051008e21280bb18d90046675842118da3ad4705841b1c1e00a40538139026a36fc6ca80ff179209a4011861501f2353c00884411c21022607d80ba805300a467580ff1b7e03ec044402999d600a45e4809f04d2023e70983f909d2137c04785b4817b2f246f680e91c0902ee6758089827200a46a780cd1e6633ac3128656803b33ac00e83ab18da062c21080890ca9021e23b8086816b385413f8e04813f140405083268113383402a87f080cb0194368402b80560032032c6190a0100ae015808907e900ae05d8e0f013e09a470580bf016a02f401b842f1c0a31b46df8e13009e0194311802b1c2a09fc7b780c182ae021a015c0bf1c0a00dc05d8e0f085e02f46df80b518da013c03286210fe238240158552810f03ec6a7402b817e381405a8c6d0176383c05e8dbf00ca18a436f842f013e12c40ad84650ade00aa032c72d041237b2015c0bb1c1e10bc01b80871c1a02d4636804f017a36fc05f8e05013e08246f6802b049e030431080648183027c3f886f11c1209e4701852301820f2a043c0b518da013c05e8dbf017e381405d8e0f085e00dc04f8089010e0f6c1048ded00561cb412786211e1e1adc3f8827908163824701850b0ada030618c84e2817702ec0608c6d179203147f045538bda3842062c0c51b7e02ec636861719d515461aa8e028a9f1a5c6e886048a8b07140c94541829e087c43a452f82361c5a0f3c5b703ce102222bc2d50ba21c6c3e94409881212cc22b425786f2095a296cb91004114760be884c878321bc04143158842125214cc13b1bc908ce0028ad914be0de454c413d8a5a2cf409e8a97092e18c459541538462224a09ec13d0a5a054c56a823314b60de401e8257141d08ce296813d067e08cc2e3889d02be217c102425780d60dcc81c814f02fa0f02119c52d027a2cf41198298827b00f4507815315aa26945a28a311eb61a3c345867d0c1e1ab418a8b4f0552034412b858f075a05f409e805f14b60ddc4a1851d0a7a31da28ecce321c10c5601e8a0f168a28c47ad86891e9226942fc851d0a5e2d34110831508ba3f32297c51d09ce171c2fc833f0aaa14c40fd82410bde0e9422581cc8a3b00f45078b4514623d6c3448f490d1e1be44d2815315aa296c7438b79043e2d3427c84b70999077e091802082a71f7c2968b3d113a125c595824d03be2cf424b8b2b02a6296c5a68083152e2d144d28221097628c45dc869d0e16147439141538a5a22740a94315934a08845078a31062914b64a1849b1679098601082e904c10fee7358bf707f6398a254c5091a2510fe1b082e519ca12a20b3c28b087e153c0b344fd800a2fbc3614309819a0c22011c02300890d7e422835e88db11b429685c908da14b427e84b70f0d13f628381eb0ab613f2296c24b000911b623681d6835706ac01e81d28a3f21bc3d5880080f7212c2d9807a8a1f07142a8443b8afe19b2008c63f0d7611dc21d801102fd061e2b081868853007c0e9436b898e10a2181c4e10ba60c0a1a0c36517e10c4e1b5831281bb03740a242df85be12bc84d42e785ce0d02275c2e703ca) (ReplayFast.packedGroup 6 0x13cc6e4877304de045c06c85b91c6a3d5c6ad860717be11d4001415b80121cfc35a868b00760134269803b06ca1b9c00481bd05ea0b4468e8377075a0a8c354842102b501be01e818e807700ec00c806f0f8e4042037c03b003201bc45080b310e61eb424d87ab0ef101be4398019007600f40648be10f5a01bc24d877880df006401d81e7001100ee01d877302f61cd4384869b007a006400483a9000a01540298883031e1b0c25f839d1112129428c403b82f61cd434d803d003200241d4800500760e740c7403b803200241d48005170200640bd87350d3600f400483a9000a0b940c740098032174401d87350d36062c037803d0d3635040db869b0032092c0598008836f1bb40c741b58fd22dd43e4418f8c3a1f22037c019111201bc404860102c5062e39a803b0032062c125818f036a17ec12385831d7906d6384805500a6145c62b85150b521dcc29e801904961a6c02880530bf617142f88377071e0d24402418f8032092c39a87090d360144029818f18ae14543b9853d0fd21e8c39185fb0b8a11ec40241b3809e014c12a418f8032092c44181b3007a063a0d9c019049606cc42b87350d36180400c824b009a01d440241b3892e21a20c7c01904961f220c5c0190076062c059803b066200ec39a869b03160024026831280130064037878d0c0200243c4418b8e6a1a6c01e87c90c0210fc402403b831e00ec3c7801917c2206a01dc1b50e6a1c2434d81b3007a00ec1f3818b104106d600c85cd0b7620520d9c81b03ae00620c5d011103505ee2e8801880771ee430087f6803300643c1849b10f1006643c818b02f61fd400c803b101d006600c882b007a1f6c0d987b300a2014c30087bd0d3606f435682ee836721e40c5805100a600f43ed81b5048e0f020bdc17b10f206cc3d981b7101e125c3898860836f006412b882a8367014402981b3036b203c3de81c5111d06ce12388790106125c4378860834339546eb83ab1c7d066e425823505da0d6c1d08072831f00f43dc401990f200640c5c49710c105ee01e87da803321e401e87db0032203c300869f0cfa013c029888f0b161f7c3d940198bf60d841c7849b0f06046c6508d3b100e0dec1ad85f10032063c29183d482b708d429a8f8b06a502ce5f0817b007a174439a873b0e7e1bd430786b502b602cc66d802b03ae171c273818b1b1a02e20c5c03d017d02ce0bd8497016600f412387bb1392093405f415b82f6174439f86b50e76183c059803d02b623045db8247007a336c015804303130dd47ee40b38ba2092c23c803d0a7a05ec5f080b301c61cec307857302ff116c00640b384962f8423c853d007a056c15680c90ba21cd43848cbb0166087c81d8d61117d05ee01e8be10169056e5f0849b02b505c624d875882bb057405a416f8a723f6a0b2cf7104e9058e01e80e282bb3d84050415b807a02d20a5c7610d99051e7ad80a0828734ac0978f60826b045c18e84f30a66190c2f1852882570c5c356871d19b5048624b80a081870a5c05c4007800e030a07cc043100103ae0ae8d7481d314c410b40e380562852003c563000d03166e988f6804f009c79740c18b8603aa05fd0c7019102f61f48de481770e9435f40b983f62e4c1cc40b5940202d44fd806313f102d64fc81d7016a07ac1818721073a3ad43b840b593f20a744f240ad8166364465b40a7857a096421c838d06620f3c28480ff0439028e19a8e60814329b45428a8d03ae29dc2dd85cb0e6a1bd41838803218e2a2404f84b5150d027e2dd85cb0e761c1436487350dea12e41f4842b1d02133c2908b8d07fd026639a873f0dea1ad417781bd09a21f4a047c14b0e7d021e4d3853f135101ce0b6881680e3010c419406f887e092a032c2e50145011621e84d72149010e2fc80318062010c84f885b00e6077a021c75f0a6e010c041804503da0f7c032909f098d019629b80b8808b1bb40188065000a0112032c2e5073a171c6e58bad024600840d98f98808b141c29b8043008a00341ef8f970ebe43d409e8665194217640cb849512aa2114091834d0b3a008429e85e703663e6404c88a5023e06845df8caf05b20b4c51e4045808600c43af84690b2615fc1e083df0336427c01484c7092a0e7c82482a103fe07f40824043806214dc87a805d08220484246835f0bda05ec4aa859d073e131a01cc8450b6900c6018841500723f5c1a78507008616d484c84c8808700c420a84110a6e010c02285e708361672022c05b095a255201cc5370ebe00c420a8039046e06e40db805b008614dc25684c7061a165a021d0f5024100e611f8c310ecd00c629b85d906a21252015c9ff00621f5c272802b1d3e09346284031940e1e84064402b93fe0b1c4ff80310b8e00ac018c1d7140d00ae2fd89d100560ddc2f2902102fa338c2108497091e27d2015c7d710be125c4fa85b504c206d47cc402989ce17e429b859d07e24382012c92107d2245a011c37300d615043bf401d97da2fda00ac1bd22050046047801d1b7e03e4008801d01fe36fa008cd4f1c1600447068ceb1792009401480150046352a00ac02919d62f240128d4f019a00447068e0b07b610d401b801d1b7e01541348e1300e238540158e1102ca05fc00a86410c92067436786c508160fcc28590bd0a8e18ac05580a11c0a31b412e8c30805733ac066801d1b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c2858b6317f606f40278b0f123a21241e48a7901be01d44c2849900a1013e183803900fa041449e8307000a00e45fd8b63005a06f42de807d0b9a1ccc34a82d30e561cfc35a873b0c1e1cd434d850b001a013c01788b301be23ba082cbfb09aa00341fc83e91cc2040414c40f78286408a01cc30700fa00142de85cd0e6a1a6c07b8bfb0072220449c83c9151e01d41584039860e00142de807d0b9a1cd434d84530c96087c743828f0b8a14cc7ea84c30071030e22985c50a663f54061869681ef0c1c01e807d0d71023e04785d081b70ad4117407b8bf215540fd81550bde0a5c7f2841509f501e6175871880e7013402ec36700f21aa415f807300f601740cd407380f21aa415f805900e501e61b3805700ce066c039c117022601ca017cdeb005e0a04187405385a6014a026c009000900ee2d785b10075012e25c84bf169100ee68e85e9112d006654a81c513850026004819500120db40a884270609002600480190076426c1c985c70012217c16f817903e100ee004808b05bd00661258046801301342568009213e00ec2f6889b067a006201dc00908f2092c342803b160e172c39d82490a6e003436481a719da2cca01dc04d08f2092c34281cf0012427c01d84ab0bf6172c39d86c90946126c29b804b0b3a171422a89391d020032025c5fb0be200fc4674009a13e17ec338804d02e2002407b84ab095a0adc19e804b0332036c1e78079020903de1c982928013013425680090956233c15b833d079e3f4c006846b0a1203fc11140db867a12ac25682b70bf6105429980db0332233c0b686e281b717ec81983cf072a17b412040798bd600f407b80db003e10a42da8363099101363e687df009a065c0a68491022a17ec15b8108809b17ec026849100f214f42fa803f032e1c3a03cc04d0c5a426c0b8824b020e191c2e587350e121a6c24785050a061d342028124809b05c484d824b0922041c247840500f214f402681290c16172c39a85050a061d3434d8709024b1c8c656851080f3426c12581710bf617d434283770b961414253874c809b05c401e84910bf601341cb8493082215b403c8429024901e60b88397092612446fa817307720edc271807882e717ec20f85d8809b0a7c026856c82e317ec3a8909f09560cf40b88b69187505c619e82b7063505a62e2818682cf2dac1b7415b8bf216642f883690bdd051e0a380b48283164c2bf8028827312b404840bb8bf2438405d859c826b025c04d83950abe3232098c96d07ce298a058c159086602c41c580d787ae035a093c79d016621aa022c68d20f500060008044804f0004013411d800219a207ec0011e2101fe000807e81e3000430140d9800217fa06bc0010c6502de0e290ad16e9027e105862c80df14dc0e8406d93ea017e4c88be1164d0156011869905dd014e0788e8280a300042de82a917c2214c19f8b630c1a2fec2e683d31a4e06fc14583810e6a1cfc21986790d6a03440be80b10c6619dc115901f00be04e470f8924809f00041548c391d12034422181310162116406b404d895636cc2fa403b895612b415d4019859a1072004c5fb0252050404e4003888a05d2000c0010e6a05ea000c03d001206f4001800101be00ea000c0010d3600642e685bb0f8218043fe40098012013c345804c809f000c1f3803a8013000400c80510b99000e01e8003000219e400c8055001217342dd8794801300240278053203e1f540e2888880ab19e40d980010d160064745878880a31a6c345805100a616941a382f50f6d000e02a8019000602cc08e405580021a6c01d805500de0d9c4da405580323bdc2368772809b00640eb81b480071e6c24d8756800300f400180010f12006405987c88007000c000803b007a02d40b8852f0981000e01e80010d361edc037805100a61a6c1a385a9219d000600082f10d36063c000803b0d36180400c804d03ae0c1c3fe87fb096a027c3b9400182b60bc401d804f00a614cc00082ff03561084643820718f500060268009108a056c34d86010dca19e437a803b0a16014402a804f00a6000c2d485ab05a602dc03a806d00020bcc2678c6318821e8c42b852306aa407c2458c6902ce3182036c0b700a201540368421199a0bcc6c940b7816e108402a80531be20bcc67d40b7809e014c62f82f30001000e026884502b600ec001823b004203f42108135016e01b6026803b047600842108135001201541a890d506aa045c06c86e700da049c0b485af065207f47278e73075637a20b4c03b06ba16d209ac00900a201546cf90d506aa045c03681a081fb013401d823b0042006403a884500a2015402780fd192a3114292841307ea0d4408b80d90b6a324c3738c370bba326423b840703ae211a07ec04d007608ec4228135016f03f405b4135809a00ec11d8021108a01540278355022e036409385c70b6a0ca429281fd1951049e00c81d7023b1db424d8868800701340ad87330076062c278800306ce04d2001c03b009e01540298c8108260024026884507ea01d420d84f118f6000c2798021024e06ec0b9816903ea31f462783ab18f1000e029804f09e21f9461a832b190631ec08e80030202313a001c053009e31ec0018477095e3212001c04f00a6000c5af8211190d062e01d853300320134028805500a610842128d991fd238ec86a84b70986) (ReplayFast.packedGroup 6 0x52202fc50500e6115c50d403380120014285800d000216f4096805f00da0de42e78deb06862d5439a87330e7e00cc0ab869b0d2a1ad41a2830f075a035413d81a30d7a02bc339867506963c9478b80eb01de01fc1f284f680db017c004803d0b7a173c39f86b50e6a1a2c000806d12ce1e044df406d80e618c4101405f8b7a00240008005048e173c39a869b00be17e46c68cd1011a108403680a1011f125c126801080db0de45aa8c750689017e004803d000a0034000812d0b7a173c39d860f0e661a5439f86b5048e017c24b82e10021017e58380b510ca2cdc1698c331d120344060837f08b2117c08e405d8aaa0f1a027c4990021011624b8011809e0174022801100da29042e8873f0d6a1cd4384869b0b8e139c0498ab70f56262c42c803d13de017c2fc853721b602e453f8b25044212fc7e6845d0a2501b60278011008a1eac01e809300da25bc5f089c880db013c00880450f5600f406f805f009e16e42e6873f0d6a017400880450f562f843cb895b00da022627385c70171017e0088045009e1eac01e805f08da26345f089f080bf01740088045009e1eac01e809313de2adc520898b1646174434b87350e7e0ddc1ce868b0d361ad41d68ce714fd0176027830703ae0044022804f01260c1c00289b506ce16f43d5803d025a27bc55b898b14fe0b545b1837901ca3bcc0e1861320460334044405180d60dcc81880db19e611c2022c051009e01142e887350dea00f406490c713dd01460278093008a014455b8abb1ada2aaa028c04f0022014402285d10e7e1ad402e804f00be01140288011001a024c00285d10e761c140478b0307da2c8c22b874514fd023e0278051002202642e8405f809e01145968b271ada2c1202ec7291649008e7ad81bd00450146022805100ba017c036c98f009e174439a86f5218e262a02fc04f0126174439f86b50e76183c5f08ab719b62c6202ec04f007a037a028c051007a27d2028c05f009d0116027803d008a01b401e804513ea024c55e804f002201442e883e70e6a2a0434582d505ea06f402a4051808a2c9c0eb804e808b0114027803d001a014406f803d0022013c05a872f17410146027805101262f8402e896f0a6a075c03184e115710176027805117c20044022808f0f2e01741b381d705ca02a62e38bf1022e1d0a02ec04f00c6263418181d680a30114027803d0126004455b89ef001a014453f805513160aa45d08b1880a300f44f78093156e142c0278011067e01744c5805101ae2902022c1bd009e024c05480450b6e2ada022c04f00222d8c2db8a410ba2011439a867b0d5e1a2c7ad82f514fe0b441b383e713163a0c81e8c32815306f4027803d13de1f145cd89f1098623dc02781d714822d8c4f740938012013a03bc36705ca0e1c1ab83590472044c04e404f90c60044006807706ce334c0278b310ba62c8422d8093132601ac054871d0af20a8c0b288928153004403b809313262ca437a805d218e2cba049c00d002201dc6698b31009e2c8422d85fb157e00f44fb82a916521f842bc4077807a27dc0088a8305aa01dc59885f90f5614dc5948993060a071455f8f5b0d1e1a2434586f90e1a3d243569037027a171406180ad165d01de01e89f715060b540088b2900ee264c29d87df157e095c5238055037a440c85d813d09c22cba03bcb29164200f44fb8a8305aa00440958caf157e094c5974065821a04f2027c42d0021004e09e85090179004603b88fd00262c840088b1d03622eac58c401180262c840d88923007a02d403b80110aaa02a401785d11a3e028439a83770d161a6c07b4015827a1be481b4013979e126c05480110ec6249405988af0582246400680350052249c29e828680230054008849b125a249403e80631232249c2dd8303175624a2008c015007a02d449180a105aa2c640278b210ba206c42db80630e6a3bcc0e38b1b0dea1a6c0708137066a07ac25e834700260042027cb1900fa2c8200ac01500ee0194153401580ee04240328015148a0004598401580ee005455f8001143d0056087800d00ee013c169800116522c840c1845b0e4a0a8c15489930e82024c00a813c8213019403b88db000224b2082c2e5081901965e7810506ca0f9c14d810900ee04141f3829b073a171c0328365163a13f40f58b1a821301dc1ce82e51746126c27e8b81124d041619f810481af00342e8873f0d6a1cec307830701ad041600685d10e7e1ad439d860f060e01dc47e829b0a36035e7448c7701a230cc61c843308be0a2c0ac838b109e035a06fc94d016627ba054c07d05562c6203bc009179d013e01e8bb6805f00bc2e384dd073a024403b8d1f0aba00e602184ae805f0004002807d0086290429887eb0c0a28d4529800d07d2113c5244001860e01f4192830700fa00f435c8307000a013c000801d8eee106c0744001860e001401c84d5009e2fec1fc800d16c600b42de807d0b9a1ccc34a82d30e563f7439f86b50e6a1a6c2858001005e1d346c6801d0b5e1cdc05c401d8aaa14cc20d8526800336342aa856f007a142c27f83a30546083c10682b905820b2c00883ad076a00741fd80b906ea076c1bb8381061602a400085af044a19440bc8d64809f00e426a8509060e00e401e804f00fa279c26a800d07f20fa473081010a9a3792027c5bd060e01f400285cd0e6a)) (q (ReplayFast.packedGroup 6 0x74c00d8088801f00f40e9801b0002217c449800e801700f40e9801b0002217c299800908361094234846700ee002c007c6271d9a3e62005c52b03c2002c21d800e803714cc2e8873b0c1e002401b805b0036015c40e87a51f2e08a422a800b1d12003c2bf888a818313ac01040658ba21cd4345803d00c902f6132802081630c1c2e8873b0e7e183c35a8c771d120344619828b0161029e0418966813b0b7409c809c80c734ac1d7810702fa0302027c5d10e663b5439d8705060e0fa477584d909b6120414481dd0c8a0c2201bc1d7017a018c01b804f0ba21cd437a85b7037a1e8405387270996444c25b80c51282126c59d40a78f42013c0eb85b7037a018c05e8dd3006e174439f86b50e6a1a2c37a82a30186132c88984b70b520bdc0628941014e04ec1da8ad28187054c3bf40bd83ae174439a86f5019e013c2e887350d1602f434d80630046004401b8733092e126406180af0ba21cd4027869b0d16018c011891a818712ec5ed40bd809e018c2e88735006e23b429d837300d62e1c00f8177037a36c201bc04f0222002402780bd03ae018c06185d10e6a0cd417383070a76317401080cb01e609ac25a850907f236c427a8e611ad6071c0e0874f1bb612a401b87f30c7a326c320842101e20f6c73340bd80c6030c004804f0ba21cfc35a87350d361a2c0358023040202f41778a66817f105421080be8187075c03182c1066e030a05fc53b04ea17540cf404f8ba21cd437a803d009e02fa066c03d00bd030e27385c70731013e061803d019a01643ad885b009d033e2e38090819b075c03182e70042075c17485d10e6a1bd42e383e08187075c03183e700c602f40288162817b018c03581d7048e15bc1818509142202ce196827c80c702cc03140af8b760ce2031c1d70b8e174439a86f500c60044048d09f08fd01f684f85c7049a14cc20a87cd10b60dd41c48ff91bea176419a85e50645018e24b81d70ba21cd434586f5007a01f405a814700c6265c181809080cb01940ae40898ba21cfc35a808880fb02f4057807d05ca02cc06185c7073a0cd419180f30e85030e84f851a817b02bc05e80b30a3502f6057807d05ca427c6bc8043030a0cd40cb839d0a1a0c842b68282815f075c054c08305ca0d9c85480a880cb02d4026808301420b54096848500ca00242e887350dea1a2c34d8f5b0122265459a8ac11b5232dc1be80cf093902460e290c71331019e39f86b50e6a19e4041899515822cdc37580d10fb20bf480f40658106028405a8b3f1336143c025404d816a013459f887b133624dc02584bb038a41d437e81030cfe02840328b41027e162c1138845043e0aa43358ac880cb266c49b804b167e02d40e290750206010c050404d801201342e881270b8e1cd439f86f50d6a217c2da84b700ca00be017818880cb132c4ca892f15821dac59b404b97a62efc0618067152a073c5688b39007a2824242804b015e0de452c80910b8e2d2c2fb853d00ca268c06b80bd05522d2424880d1020e03346d440658096019c54a81cf15a202bc1bc8a590b8e330401e8a09112201540d680208097012c24f8067152a073c5688b39007a28244488e9f0f5601542ee8b4b037a3d6c34886ef035a0034146851d0a59012e0618067152a073c56888911346035c5a4831100963f7403240d791220932025c067152a268c06181cf15a222445a48311009601965a582a90d562964032885f1701012e0e78ad100ce2a5418885d7095a12ac58888910c0a255409e83f7001a0fa4025837914b200a474c83351c5d012e2ea80c3039e394c080804b0181030e01e8a0900ce2a5416a81cf15a222441bb80af0bca3a7c12689a3169232dc34d86ad075e0eb40be82a901822d2c0258fdc815f019c54a81cf15a200f45048491091e041c21085ad02fa030a033c80700ce02bc2f28e9e80cf22441b380af02360d6c116880706f612ac04e80670ea502be057808281ab12dc2da40c382362a54083848511220584671815115a20dc41b98a091346030c5a582a9167202f406883ad06ee0de452c90e10a7a03346d4824d1691033634f860f096615da061c15102c2338c025c37114120dcc568811b022a041c59c804b01f2268c54a889116920c446d48dd50d36296435685c709ce0ed40cb8401098e12cc4aa8e2a8097046c54a837114120b541b989a30bae041c44882a30c0a04f407c8b49009636a46c4869d0a7a1b1c2ce800d19da2c42060c315029102f659c80110d62183c05e84b31d1102f605e803d141102f635986ef0d5a1a6c59c8a95048e0b54006828d093e12443e6810706220d1a057cbd1013321bc008409386ca171c1a08be90462024c0238dd30601024e6e982e5024616d40c284c880ff125c583407399820dba036c06d11f6126c556406d80da1cd434d868b0dea00f44e38ab300022abc18b896d004604c48638ab080db1744559405f892e02d2019c5d90bbe16d2002c66b025208fa000c1d7001200cc5578009006628842de800d1582173c39d86c90002001424b80110c962b2c1df851f159d00ce01e8033136600240068a4900be257c5f38a570bf201b450d8cd1005d01b60198505001a0024002803d006626cc02f833f1492257c5f38a57011a14c43f585d10e7e1ad430284210c8e01b4151841b09fd01b62aa83ad10e20ddc0be865102d6) (ReplayFast.packedGroup 6 0x400c40878002021a065c001065d009600080248193000409e40c580023012061c001114903060008574817f000408f40b3800221da058c001034902be00087b4814f00045e740a380021f72049c00110f50226000882680ff000458b407d800229ea03bc001161501ce00089ea80cf0004534406580022b22031c001126d016e000894880af000445d40518002274a027c0011385011e00089b6808b00044d440418002266a01bc00112e900be0008b40805b0004528402b800225aa014c0011535008e0008a1c804300044b140158002261a005c00112ad00260008b3f000223fc000802900122b6401e80c90042002c0118a5f0096269c0e28b770a6e1a3c2a78014805300040048ad9004200f40648b510046269c0058a5f04662f9402540238002002456c8021153200f4064800b04ae297a004c0010bf600840048a98804300043188ba88017000454c803d0192171c0258b3f001617e45a8812b134e057c00dc1bd05f1002e0008009809600f40648e9f134e071417c400180160024000801b007a00ba000c001001200dc010833f0036002c01189010ed222cc058893c8047002401b80290a9600dc011821a8053006c01b849b1329008e000800d00420cfc01b8be710ca02c2010c001001600dc023800d0042006c004803d00fa0192010c01b0016002401b849b120222cc5f3893c803700a4000802305ca008419a801b037a174439a868b001a00f401b80b5160e0bec17a85bb0b5216ac16b804f12ee2ccc079846e8053126c0118021003600040058037125e125c0088d7912ed008e005801b037a174439a868b007a00dc01188cb1eb623ba011c03d0ba21cd4345849b028d00860008335003606f42e887350d16002c004803d006e016402b876f0f960bec14a8d768037174439d86c9001a14ec01b8023003621247cb8ced1101006e01183f9048e00ac00d81f703f200a200dc001005600dc19a800b00460fe4006801b0a1212a410e8e6101fe085409d8dda8037000442f81e9066a008400d80f500dd006e0008021203a07fc00d846900d20e6c05f81f28057000419a885f0056084c07d8d228057000419a853b0016008c1fc8021001a00dc16085091cc208641e682150dae12a2011c0011b8607ac2e4853b066a099462e8184804300046f0885f004217240f581d9066a0992010c00107f2378442f82470042142401180298002003419a8223084a09f2011c5090002174439d86c90016003401b804101fe0ffc19a80fb042a12a46ed86d7025e171c19d80f50842368c19185e51fe900862ea8fdc80370cd40058009042607941d980208017016c0058001001a002401b801b0046091c041802b092e004484f885f0b6a12dc0168a6517ce2a4c29b8037213e000400684ad0956181453c8955151e00a4215402d80b6014401180370002174401584970022427c42f85b5096e003400d849f0e663b5439a87090d3600f41108517080a1254296810707a2404c1a38a030b563bac4f3402b80a2174439a8009006e008c00582470106016c34d803d10d602d40508da905aa019c03285370c0a00440228b328047002401b800b000200f40118ac1016a265422b80930141008e2e887350d361a2c004803d006e01cc01589cd004625c2015c073001a014401b805b001600042e8873b0e0a1cd434d868b060e00f401587a512a21e7c42f8f5b05aa42c4099802d00c614dc302899d0b7212fc41480d30b6a13240ce81c90cbe3c4c06c8ccb07c6136a031c03700e6003401e802b12a2006c24f85d10e7e1ad439e86ef0e6a1a6c4d08497051a102400883ab00c500ae0068051003600dc00085d10e76183c01e837308ae42a43d5885f1d3e00ac2f280ed1702280a039c00b006e029c00d849f0016174439e86ef001a00dc03987ab15260a340be903880e7000401b809280a3002401b800b007a2b34064888500a2267c22b8a911126072c0614051801a00dc0058b35110a00f40648009159a006c24f85d10e7e1ad439a869b048e2f9c0418b47152214dc3028b430b7201cc0088063161a0ddc0284073801600dc24b8b34808b121c414401b80360114008401b8036016c00585d10e6a1a6c01e8037100e12440398107035a057c20740298a7a00a2022c01b006e01fa00dc009006e016c00580010ba21cd434d868b003600d402283850022033424b80770046019a022c01b096e1314039804500ef00dc00580010f5e024c0414045802200dc2e88733007a02bc5e1401b806e006c5998045000200dc440885f00162d0c01e8a0300b6174439a869b100e12441028a8f020e057c6d4899c80370fe4006805b0002174439d86c91d020fa422a801b0a1214dc7cb885f0bf217bc29e80d50855016e2e3800080a300042e887331daa1cec382800d07d20abc24181d501ce0cd418f401b81460002005c0010b8e002a007c533083640aa005c0010016091c1b9806b215212d40288509066a02ca005c00109d600f40e9801b0182217c25a82e30b6a004425b800b0196174439f86b50e76183c39a868b0e660034004803d006e224c0078497028e2b0405a8865166e02840ae8b33005a06fc2218e8918660b542dc845908be0df4303847301f9003e01b81ee8017000401e84eb03a6006c0048037001e016c4b8800b1fca13fc0fd841309d9016e000803d09d6))) (q (q (ReplayFast.packedGroup 6 0x18400b80030106003c01e83050022369400180830132017c0018001043e020c04c8027038a125c017806500a600b2013c003010601ec04c40118006020c04c807b0022005c00080c90006020c04c849717ba00b2008c03d016a436c00885e5092e012a008c3670006020c01e90a9016a004403c84ee8023125c00840178152000e001801700b2045c1aa8026802f0d9c035814e8007000c1188dc70601000e85f836706ae16c41ad81131b8e0acc04a82bf000617dc22680170091000e001844b0091009e4bb877e801b0ff4006402588060032011c3e5001900861f4800c8023046c008400380b2000a00fc0ab004d004e0098247016a028c00ec08f0009004e071804f0012007429e853f0192171400985fb08f217c4023837705b632dc34e86f7218e0002009c05101c6002400e853f0192091c062804f016a0034009801f1871007612380c500120074071401f8e3a1dec023401d816a000400687c31975004e1e885c9014607ac19a80bc800b000400280c9001e032c01e80c3014e065c0068509003a0fe400f80c1032606f400980630162009422d824508d639e2009c3f90a120324006849b00ee0fa473081011a4204ec009401f8a76065c80d83650046007c17582310cce052c01981af101500760078005019200f4061800d014e427c05f81c5062e40dc38e86fd0d263d6c17d80c100ea002402680ed0041001601e80c3014e192c004801d017e00040028caf05aa0302002c01d017e029c3258009007a030c00784bb038a329c357871f195e133416886fd1b7a1a4c00282fb0166013424d8cdb00b5008624d805a803b029c3258009007a030c84f87df0a7602cc01880c1004200042ec84bb0162126c26586f30dfa3d243498f61026e156400e802c806314ec2e2901b06ca008c1758bd48047059c2f2877c80430b543258009000200840de90ba804317542e2864b067e14ec010809707123bd421082728043427c0cb80950002175432580090a7609d4136821f0842431c24a86f3020e405a00ec33503d617241328184801f00f400e8031006a032401c800f007600040108fdd09ce171c01180b5009e028c005814122261bcc37e84970e0e1ad400880b901ba0022011c03b0072003c0008057038a00ac16a800d008200d406484b90b8e00fc0488023002100fe01c800f007600f402b80af001a00040e28041006a03247ee8497002200fc165808880af00f400e8035019200e40078031000200847ee853709ce171c2fc90370dfa1ad43498f5b028e1ffc24b814101720044004803f028a0b2c20284610b3900ee3d580208073334c01040318042334c01085f91d3e00c4033803d00a200d406480370a8a0002018cd6100430084068800e8047128400a402180420074011803b0b020b1401883610b8e17e401c83328063007401d82c5004200f41ba83350b8e008c2fc839d0062041201dc0210bf200f48708479073a0622011c021007a137415683751369008629c80211b1a008c00e85f90bb2050401d805d1b1a155429c84ff0176096c2258fe48077171c01d800e804300842e3802280430084011c75f001d008605380090892000484f84e70a7200740a0803f01760214034853d07d60daa00ec0570022008409085f90042003c2e3801d00120004037807100ae0044011807b892e0102038c057019a0042037c0570f56029a02bc021001e171c224909f007e02144aa85f90042003c84f803f010a139c037403f8b8e1124273809c807300f40048001215e1ffc01180a2804300e42fc80210a722d9201cc0210bf210c4165802101d2020c78e803d00e23712010c75f004200e4329808307be029a01cc0210742022c2c6858702b619442d884ad10aa029a010c0210136157c1cf80390ca100862638021007a0d9413840219b96363401a803d0192002400090af014602dc3f1400f8042002400780f9004200246c685550a62015c16481a7026a00fc23381cd0102064202bc00f004200242aa8d8d0a6217e401e808d0826015c2ce82b912aa05542d784f90bb208f41ba801f035210840c6814880af003c01083910011003e01080091a820b0432984ff00f616bc0074021807a024c02b804f008e0b6c28580c5016a008401a80c9097e01cc00684a107d200441fc85371ac2027c74c8243034e007c20d8ab4813f0cf47174057801a024c02b8021006a032425f85f90a6e1764000803501920b2426580898a86005202bc001013e32ba011c1c51eb61a3c344870d1e920b5405640218126008c00080d500ae143c0104057804603540008093006a032425f85f90ade022402090af0936015c24b8011002a14dc2ec819706f600344aa80d28113000406b8089000212fc06c8011175e035c0e2822105aa19ec34e870b0b1609443918cb71976031c052810b07063d3206cc1c517721a7438587230832031a06bc41716f1035601e80010046024c01a80c90a16011c06280511d0e1a7437b91128047024c01e80350192013c0158001004602de25f80b6812700340b780b10126000401a80c9058212fc069c5430995027e16a82d30045024e24d807680871c0437a9112806b1a5c04f80d305220b240498043006a0e9a049c5370c0a004424b809281a714dc2ad85f91f55034602180a6819f0464008404b900e0042000c0010095004e00080128033) (ReplayFast.packedGroup 3 0x5c01e807300da006c02a40078b8a003c002800d0a7601ac1d880110012001c261856102d21c540fc8726802300f400180010a16004c24b80b500220282009c00f0a7631741b9806b0006057c4bb80cf029d004628582d5217606f40af400d802e000c00780010586002c0048011006e00ac022804100260b5485d90c70de61bec37e86f51e921b2c35a871d0266003401285790046007c1be8181075d004601e800f002241d4013c6fd0dea1ad4349871d002e3d6c0a3806719b600a2005c00f007a002c0274017839e0012005c03d0015004e022817f0081004600781c50025000e00180048017002c19f80128007)) (q (ReplayFast.packedGroup 2 0x12004c001000e0324007803d0006002c004802b0032009c69640098006002c00380c90002003c00485bf004212e42a28011010e010c26c40118002000c00380c900161514857801d0081002603e85450029001e001800f007a000400b800700da01cc03e807f00220b0c00a847d0011004603e800d800a) (ReplayFast.packedGroup 1 0x400380c90012000c002802100190016003800f0a1200241fc80048007003c003800907f21424064800300fa0084002ce611422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27239 : (runProg 6 (evenMask 217) (s27239,get4 s27239 0) p27239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h98 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27239 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4394 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1007 84),(R (R Z5401 u112 112) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6866,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3318,(R Z7559 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z318 71),(R Z4676 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5563,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2213 u44 44),Z6976,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3545⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4985 u114 114),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5789 u107 107) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2663,(R Z7121 u74 74),Z2663,Z2663⟩,Z3786⟩,⟨⟨Z768,(R (R Z5256 u100 100) u124 124),Z768,Z768⟩,⟨Z1559,(R Z6743 u74 74),Z1559,Z1559⟩,⟨Z2911,(R Z7285 u52 52),Z2911,Z2911⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4455,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1032,(R Z5437 u114 114),Z1032,Z1032⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6892 u74 74),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨Z3372,Z7618,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z335 7),Z4711,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R (R Z5591 u100 100) u112 112),Z1177,Z1177⟩,⟨Z2402,(R Z7007 u52 52),Z2402,Z2402⟩,Z3606⟩,⟨⟨Z641,(R (R Z5027 u107 107) u124 124),Z641,Z641⟩,⟨Z1389,(R (R Z5821 u112 112) u124 124),Z1389,Z1389⟩,⟨Z2758,(R (R Z7156 u52 52) u74 74),Z2758,Z2758⟩,Z3829⟩,⟨⟨(R u1 Z817 1),(R Z5300 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1595 127),Z6766,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2930,(R Z7357 u28 28),Z2930,Z2930⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z4506 u100 100) u124 124),Z141,Z141⟩,⟨Z1073,(R Z5482 u114 114),Z1073,Z1073⟩,⟨(R u71 Z2007 71),Z6918,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z367 71),Z4939,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),(R (R Z5632 u112 112) u114 114),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2524 57),(R Z7052 u74 74),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3647⟩,⟨⟨Z680,Z5047,Z680,Z680⟩,⟨Z1461,(R (R Z5850 u112 112) u124 124),Z1461,Z1461⟩,⟨Z2828,Z7195,Z2828,Z2828⟩,Z3866⟩,⟨⟨Z873,Z5336,Z873,Z873⟩,⟨Z1640,Z6795,Z1640,Z1640⟩,⟨(R u57 Z3033 57),Z7416,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨Z268,(R Z4643 u124 124),Z268,Z268⟩,⟨Z1108,(R Z5506 u124 124),Z1108,Z1108⟩,⟨(R Z2052 u38 38),Z6950,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3491,(R (R Z7752 u28 28) u52 52),Z3491,Z3491⟩⟩,⟨⟨Z446,Z4961,Z446,Z446⟩,⟨(R u121 Z1270 121),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2643,(R Z7081 u74 74),Z2643,Z2643⟩,Z3716⟩,⟨⟨(R u7 Z720 7),Z5218,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1530 126),Z6720,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2862 127),Z7243,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4076 u100 100)⟩,⟨⟨(R Z942 u20 20),(R Z5360 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1767,(R Z6829 u28 28),Z1767,Z1767⟩,⟨(R u127 Z3245 127),(R Z7459 u52 52),(R u127 Z3245 127),(R u127 Z3245 127)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4411,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1012 84),(R (R Z5406 u114 114) u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1893 u38 38),Z6875,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),(R Z4683 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5568 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,(R Z6982 u28 28),Z2310,Z2310⟩,Z3563⟩,⟨⟨Z609,(R Z4989 u124 124),Z609,Z609⟩,⟨Z1355,(R (R Z5798 u107 107) u112 112),Z1355,Z1355⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z7127 u74 74),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,Z3803⟩,⟨⟨(R Z780 u12 12),(R Z5285 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1578 u63 63),Z6748,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2916,Z7295,Z2916,Z2916⟩,Z4191⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4462 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5448 u100 100) u114 114),Z1046,Z1046⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6898 u74 74),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z3380,Z7636,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z339 7),Z4921,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,(R (R Z5596 u100 100) u124 124),Z1197,Z1197⟩,⟨(R Z2427 u63 63),(R Z7025 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3613⟩,⟨⟨Z649,Z5032,Z649,Z649⟩,⟨Z1393,(R (R Z5826 u114 114) u124 124),Z1393,Z1393⟩,⟨(R Z2767 u125 125),(R Z7162 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3835⟩,⟨⟨(R u65 Z840 65),(R Z5310 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,Z6780,Z1606,Z1606⟩,⟨(R u57 Z2946 57),Z7378,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4235⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4600 u107 107) u114 114),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1077,(R (R Z5488 u112 112) u114 114),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6925,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3430,Z7715,Z3430,Z3430⟩⟩,⟨⟨Z386,(R Z4945 u112 112),Z386,Z386⟩,⟨(R u84 Z1226 84),(R (R Z5636 u112 112) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2556 u97 97) u114 114),(R Z7059 u74 74),(R (R Z2556 u97 97) u114 114),(R (R Z2556 u97 97) u114 114)⟩,Z3656⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z5054 u124 124),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R Z1473 u61 61),(R (R Z5858 u114 114) u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2846 u63 63),Z7204,(R Z2846 u63 63),(R Z2846 u63 63)⟩,Z3915⟩,⟨⟨(R Z887 u20 20),Z5344,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1646,(R Z6808 u28 28),Z1646,Z1646⟩,⟨(R u121 Z3059 121),Z7428,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4651 u112 112) u114 114),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1119,(R Z5519 u124 124),Z1119,Z1119⟩,⟨(R u102 Z2072 102),Z6958,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3503,(R (R Z7761 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨Z509,(R Z4967 u100 100),Z509,Z509⟩,⟨(R u121 Z1277 121),(R (R Z5685 u100 100) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2647,(R Z7096 u74 74),Z2647,Z2647⟩,Z3756⟩,⟨⟨(R u71 Z733 71),Z5231,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1539 126),Z6726,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 Z2868 127),(R Z7252 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4097 u114 114)⟩,⟨⟨(R u84 Z948 84),(R Z5386 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,Z6838,Z1773,Z1773⟩,⟨(R u127 Z3255 127),(R Z7477 u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4347 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4422 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1016 84),Z5412,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1899 102),(R Z6884 u74 74),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4688 u114 114) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5573 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z6990 u52 52),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3569⟩,⟨⟨Z625,(R (R Z4996 u100 100) u114 114),Z625,Z625⟩,⟨(R Z1364 u28 28),(R (R (R Z5805 u107 107) u114 114) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7132 u28 28) u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3818⟩,⟨⟨(R u76 Z790 76),Z5289,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1585,Z6752,Z1585,Z1585⟩,⟨Z2922,(R Z7305 u52 52),Z2922,Z2922⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4486 u100 100) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5473 u107 107),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6903,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3386,(R Z7647 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z343 7),(R Z4930 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R Z5621 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2463,(R Z7034 u52 52),Z2463,Z2463⟩,Z3617⟩,⟨⟨Z654,(R Z5037 u112 112),Z654,Z654⟩,⟨(R u84 Z1425 84),(R Z5835 u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2800 126),(R (R Z7172 u52 52) u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3854⟩,⟨⟨(R u65 Z849 65),(R Z5320 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6784,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2957 121),Z7399,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4624 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5492 u112 112) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6935,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3446,(R Z7725 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z395 1),Z4949,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1235,(R (R Z5641 u114 114) u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7070 u74 74),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z5202 u114 114),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1481,(R Z5869 u124 124),Z1481,Z1481⟩,⟨(R Z2850 u63 63),Z7220,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3955⟩,⟨⟨(R u84 Z901 84),Z5349,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1654,Z6813,Z1654,Z1654⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7439,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4300⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4658 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R Z5527 u100 100),Z1126,Z1126⟩,⟨(R u57 Z2099 57),Z6965,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3519,Z7777,Z3519,Z3519⟩⟩,⟨⟨Z519,Z4974,Z519,Z519⟩,⟨Z1288,(R (R Z5690 u100 100) u112 112),Z1288,Z1288⟩,⟨Z2655,(R Z7102 u74 74),Z2655,Z2655⟩,Z3763⟩,⟨⟨(R u71 Z742 71),(R Z5241 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),(R Z6733 u74 74),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2888,Z7260,Z2888,Z2888⟩,Z4102⟩,⟨⟨(R u84 Z998 84),Z5392,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,(R Z6843 u28 28),Z1790,Z1790⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7506,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4445 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1020 84),(R Z5424 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1923 u97 97),(R Z6888 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3353,Z7612,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z331 71),(R Z4702 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5582 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6998 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3589⟩,⟨⟨Z632,(R Z5021 u107 107),Z632,Z632⟩,⟨Z1379,(R (R Z5817 u112 112) u114 114),Z1379,Z1379⟩,⟨(R Z2745 u61 61),(R Z7140 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3825⟩,⟨⟨(R u76 Z801 76),(R Z5294 u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1590,Z6758,Z1590,Z1590⟩,⟨Z2926,Z7337,Z2926,Z2926⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4491 u100 100) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R Z5477 u107 107),Z1064,Z1064⟩,⟨(R u7 Z1993 7),Z6910,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3413,(R Z7671 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z363 71),Z4934,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),Z5627,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2509 57),(R Z7046 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3627⟩,⟨⟨Z663,(R Z5042 u114 114),Z663,Z663⟩,⟨(R u76 Z1432 76),(R (R (R Z5841 u112 112) u114 114) u124 124),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2813 126),Z7185,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3861⟩,⟨⟨(R u65 Z856 65),(R Z5328 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1634,Z6790,Z1634,Z1634⟩,⟨(R u57 Z3020 57),Z7406,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4628 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5497 u114 114) u124 124),Z1103,Z1103⟩,⟨Z2036,Z6940,Z2036,Z2036⟩,⟨Z3471,(R Z7738 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),(R Z4957 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z5648 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2634 u52 52),(R Z7075 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3691⟩,⟨⟨(R u7 Z713 7),(R Z5213 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1496 u125 125),Z6716,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2855,Z7231,Z2855,Z2855⟩,Z4059⟩,⟨⟨Z932,(R (R Z5356 u100 100) u112 112),Z932,Z932⟩,⟨Z1658,Z6818,Z1658,Z1658⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7448 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4667 u112 112) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z5553 u107 107) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2208,Z6971,Z2208,Z2208⟩,⟨Z3528,(R Z7825 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4979 u100 100),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2659,(R (R Z7108 u28 28) u74 74),Z2659,Z2659⟩,Z3780⟩,⟨⟨(R u71 Z749 71),(R (R Z5251 u100 100) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,(R (R Z6738 u28 28) u74 74),Z1554,Z1554⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7275,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4107⟩,⟨⟨(R u84 Z1003 84),(R (R Z5397 u112 112) u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),Z6849,(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7526 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩,(R Z4374 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4396 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1009 84),(R Z5403 u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z6867 u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z319 71),(R Z4679 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5564 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2214 u44 44),Z6977,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3546⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4986,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5790 u107 107) u114 114),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2664,(R Z7122 u74 74),Z2664,Z2664⟩,Z3787⟩,⟨⟨Z774,(R (R Z5278 u107 107) u112 112),Z774,Z774⟩,⟨Z1564,(R Z6745 u74 74),Z1564,Z1564⟩,⟨Z2912,(R Z7292 u52 52),Z2912,Z2912⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z5439,Z1038,Z1038⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z6894 u74 74),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨Z3373,(R Z7621 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z336 7),Z4712,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z5592 u100 100) u114 114),Z1182,Z1182⟩,⟨Z2403,Z7017,Z2403,Z2403⟩,Z3609⟩,⟨⟨Z644,(R Z5029 u112 112),Z644,Z644⟩,⟨Z1390,(R Z5823 u114 114),Z1390,Z1390⟩,⟨Z2761,(R Z7157 u74 74),Z2761,Z2761⟩,Z3830⟩,⟨⟨(R u1 Z823 1),(R (R Z5301 u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),(R Z6769 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2939 57),(R (R Z7360 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4508 u100 100) u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1074,Z5484,Z1074,Z1074⟩,⟨(R u71 Z2010 71),Z6920,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3425,(R (R Z7695 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z368 71),(R Z4940 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5633 u112 112),Z1222,Z1222⟩,⟨(R u121 Z2544 121),(R Z7055 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3649⟩,⟨⟨Z681,(R Z5049 u124 124),Z681,Z681⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5853 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2832,Z7197,Z2832,Z2832⟩,Z3868⟩,⟨⟨Z881,(R Z5338 u124 124),Z881,Z881⟩,⟨Z1641,(R Z6796 u28 28),Z1641,Z1641⟩,⟨(R u57 Z3034 57),Z7418,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4283⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4644 u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1110,(R Z5512 u107 107),Z1110,Z1110⟩,⟨(R Z2053 u38 38),Z6953,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3498,(R Z7753 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4962,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u121 Z1271 121),(R (R Z5680 u100 100) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2644,(R Z7088 u74 74),Z2644,Z2644⟩,Z3722⟩,⟨⟨(R u7 Z722 7),(R Z5220 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),(R Z6721 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2863,(R Z7248 u28 28),Z2863,Z2863⟩,Z4092⟩,⟨⟨Z943,(R (R Z5361 u100 100) u124 124),Z943,Z943⟩,⟨Z1768,Z6832,Z1768,Z1768⟩,⟨(R u127 Z3246 127),Z7471,(R u127 Z3246 127),(R u127 Z3246 127)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4412,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1013 84),Z5408,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1894 u38 38),(R Z6876 u52 52),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3328,(R Z7590 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z324 71),(R Z4684 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5569 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2321 u61 61),Z6983,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3564⟩,⟨⟨Z615,(R (R Z4993 u100 100) u107 107),Z615,Z615⟩,⟨Z1358,(R (R (R Z5800 u107 107) u112 112) u124 124),Z1358,Z1358⟩,⟨Z2719,(R (R Z7128 u28 28) u74 74),Z2719,Z2719⟩,Z3805⟩,⟨⟨(R Z783 u12 12),(R Z5286 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1579 u63 63),Z6749,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2917,(R Z7297 u28 28),Z2917,Z2917⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4463 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R Z5449 u100 100),Z1049,Z1049⟩,⟨Z1977,(R (R Z6899 u52 52) u74 74),Z1977,Z1977⟩,⟨Z3382,Z7638,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),Z4922,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,(R Z5617 u107 107),Z1202,Z1202⟩,⟨(R u127 Z2441 127),Z7028,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3614⟩,⟨⟨Z651,Z5033,Z651,Z651⟩,⟨Z1421,(R Z5830 u124 124),Z1421,Z1421⟩,⟨(R Z2769 u125 125),(R Z7164 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3839⟩,⟨⟨(R u65 Z843 65),(R Z5315 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,Z6781,Z1614,Z1614⟩,⟨(R u57 Z2947 57),Z7380,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4238⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4603 u107 107),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1079,(R Z5489 u112 112),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6932,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3441,(R Z7716 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z387,(R Z4946 u114 114),Z387,Z387⟩,⟨(R u84 Z1227 84),(R Z5638 u114 114),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7061 u74 74),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3658⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z5196 u100 100),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨Z1475,(R (R Z5860 u114 114) u124 124),Z1475,Z1475⟩,⟨(R Z2847 u63 63),Z7208,(R Z2847 u63 63),(R Z2847 u63 63)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u84 Z891 84),(R Z5345 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1650,Z6809,Z1650,Z1650⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7432 u52 52),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4652 u112 112) u114 114),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1123,(R (R Z5523 u100 100) u107 107),Z1123,Z1123⟩,⟨(R (R Z2081 u100 100) u112 112),Z6960,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3505,(R Z7762 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z512,Z4971,Z512,Z512⟩,⟨(R u121 Z1279 121),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2649,(R (R Z7097 u28 28) u74 74),Z2649,Z2649⟩,Z3757⟩,⟨⟨(R u71 Z736 71),(R Z5233 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1541 126),Z6728,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2869 127),(R (R Z7255 u28 28) u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4098 u114 114)⟩,⟨⟨(R u84 Z952 84),(R (R Z5388 u107 107) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1782,(R Z6839 u28 28),Z1782,Z1782⟩,⟨(R u127 Z3256 127),(R Z7481 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4348 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4424 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),(R Z5413 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1900 102),(R Z6885 u74 74),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3341,(R (R Z7595 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z328 71),Z4695,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5574 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6994 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z628,(R Z4997 u100 100),Z628,Z628⟩,⟨(R Z1365 u28 28),(R (R Z5809 u107 107) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z7135 u28 28) u52 52) u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3820⟩,⟨⟨(R u76 Z795 76),(R Z5290 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1586 127),Z6753,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2923,Z7314,Z2923,Z2923⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4488 u100 100) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R (R Z5474 u107 107) u112 112),Z1056,Z1056⟩,⟨(R u7 Z1987 7),Z6904,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3388,(R (R Z7650 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z344 7),(R Z4931 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),(R (R Z5623 u107 107) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2469 46),(R Z7040 u74 74),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3618⟩,⟨⟨(R u46 Z656 46),(R Z5038 u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u76 Z1426 76),(R (R Z5838 u112 112) u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7179,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5321 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6786,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2962 121),Z7400,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4625 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5494 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z6936 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3449,(R Z7734 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z396 1),(R Z4950 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),Z5643,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z7071 u74 74),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3668⟩,⟨⟨Z705,Z5203,Z705,Z705⟩,⟨Z1484,(R Z6713 u74 74),Z1484,Z1484⟩,⟨Z2852,Z7222,Z2852,Z2852⟩,Z3963⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z5350 u124 124),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z1655,Z6815,Z1655,Z1655⟩,⟨(R u126 Z3201 126),(R Z7442 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4302⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4659 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1127,(R Z5528 u100 100),Z1127,Z1127⟩,⟨(R u57 Z2100 57),Z6966,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3521,(R Z7785 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z522 76),Z4975,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1296,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1296,Z1296⟩,⟨Z2656,(R (R Z7105 u52 52) u74 74),Z2656,Z2656⟩,Z3775⟩,⟨⟨(R u71 Z745 71),Z5243,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R Z6734 u74 74),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7262,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4103⟩,⟨⟨(R u84 Z1000 84),Z5393,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1791,(R Z6845 u28 28),Z1791,Z1791⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7510 u52 52),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩,(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4447 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1021 84),(R Z5425 u114 114),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z6889 u74 74),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨Z3355,Z7613,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z332 71),(R Z4703 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5584 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3591⟩,⟨⟨Z635,(R (R Z5022 u107 107) u112 112),Z635,Z635⟩,⟨Z1384,(R Z5818 u112 112),Z1384,Z1384⟩,⟨Z2748,(R Z7152 u74 74),Z2748,Z2748⟩,Z3826⟩,⟨⟨(R Z808 u112 112),(R (R Z5296 u112 112) u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1591,Z6759,Z1591,Z1591⟩,⟨Z2927,Z7346,Z2927,Z2927⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4492 u100 100) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,(R Z5478 u107 107),Z1067,Z1067⟩,⟨(R u7 Z1995 7),Z6912,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3415,Z7673,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z364 71),(R Z4935 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1217,Z5628,Z1217,Z1217⟩,⟨(R u57 Z2512 57),(R Z7047 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨(R u46 Z665 46),(R Z5043 u114 114),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5843 u112 112),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7188,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3862⟩,⟨⟨Z859,Z5332,Z859,Z859⟩,⟨Z1635,(R Z6791 u52 52),Z1635,Z1635⟩,⟨(R u57 Z3021 57),(R Z7409 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4264⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4631,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z5501 u124 124),Z1104,Z1104⟩,⟨Z2047,Z6941,Z2047,Z2047⟩,⟨Z3472,(R (R Z7739 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),Z4958,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2637 u52 52),(R Z7076 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3692⟩,⟨⟨(R u7 Z714 7),Z5214,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1497 u125 125),Z6717,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2856 127),Z7232,(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4060⟩,⟨⟨Z935,(R (R Z5357 u100 100) u114 114),Z935,Z935⟩,⟨(R u1 Z1672 1),(R Z6819 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z3242 127),(R (R Z7451 u28 28) u52 52),(R u127 Z3242 127),(R u127 Z3242 127)⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4668 u112 112) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5557 u107 107) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,(R Z6972 u28 28),Z2209,Z2209⟩,⟨Z3530,(R Z7830 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4982 u107 107),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5699 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2660,(R Z7112 u74 74),Z2660,Z2660⟩,Z3782⟩,⟨⟨(R u71 Z751 71),(R (R Z5252 u100 100) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1555,(R Z6739 u74 74),Z1555,Z1555⟩,⟨Z2905,(R Z7276 u52 52),Z2905,Z2905⟩,Z4110⟩,⟨⟨(R u84 Z1004 84),(R Z5398 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,(R Z6854 u52 52),Z1825,Z1825⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7547,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩,(R Z4375 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4399 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1010 84),(R Z5404 u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,Z6868,Z1871,Z1871⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z320 71),(R Z4680 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5566 u112 112) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,Z6979,Z2295,Z2295⟩,Z3547⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4987,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5793 u107 107),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2665,(R Z7123 u74 74),Z2665,Z2665⟩,Z3789⟩,⟨⟨Z778,(R (R Z5279 u107 107) u114 114),Z778,Z778⟩,⟨Z1565,(R (R Z6746 u52 52) u74 74),Z1565,Z1565⟩,⟨Z2913,Z7293,Z2913,Z2913⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R (R Z5445 u100 100) u107 107),Z1041,Z1041⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6895 u74 74),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z3375,Z7622,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z337 7),(R Z4714 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R Z5593 u100 100),Z1191,Z1191⟩,⟨Z2412,Z7019,Z2412,Z2412⟩,Z3611⟩,⟨⟨Z646,(R Z5030 u114 114),Z646,Z646⟩,⟨Z1391,(R Z5824 u114 114),Z1391,Z1391⟩,⟨Z2764,(R Z7158 u74 74),Z2764,Z2764⟩,Z3832⟩,⟨⟨(R u1 Z825 1),(R Z5305 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u127 Z1598 127),Z6772,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2941 57),Z7367,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4594 u107 107) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1075,Z5485,Z1075,Z1075⟩,⟨(R u71 Z2012 71),(R Z6922 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3427,Z7698,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z369 71),(R Z4943 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,(R Z5634 u112 112),Z1224,Z1224⟩,⟨(R u121 Z2548 121),(R Z7056 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨Z686,Z5051,Z686,Z686⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5855 u114 114) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2837,(R Z7200 u52 52),Z2837,Z2837⟩,Z3875⟩,⟨⟨Z882,(R Z5340 u100 100),Z882,Z882⟩,⟨Z1642,Z6806,Z1642,Z1642⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7421 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4284⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4649 u112 112) u114 114),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1114,(R Z5515 u114 114),Z1114,Z1114⟩,⟨(R Z2054 u38 38),Z6954,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3500,(R Z7754 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4963,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u121 Z1274 121),(R (R Z5681 u100 100) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2645,(R Z7090 u74 74),Z2645,Z2645⟩,Z3735⟩,⟨⟨(R u7 Z723 7),(R Z5223 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),Z6724,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2865 127),(R Z7250 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4094 u112 112)⟩,⟨⟨(R u84 Z945 84),(R (R Z5383 u107 107) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z6834,Z1770,Z1770⟩,⟨(R u127 Z3247 127),(R Z7472 u52 52),(R u127 Z3247 127),(R u127 Z3247 127)⟩,(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4414 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1014 84),Z5409,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1895 u38 38),(R Z6881 u52 52),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3333,(R Z7591 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4686 u114 114) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5570 u112 112) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,Z6985,Z2336,Z2336⟩,Z3566⟩,⟨⟨Z620,(R Z4994 u100 100),Z620,Z620⟩,⟨Z1361,(R (R Z5803 u107 107) u114 114),Z1361,Z1361⟩,⟨Z2731,(R (R Z7130 u28 28) u74 74),Z2731,Z2731⟩,Z3806⟩,⟨⟨(R u76 Z785 76),Z5287,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1580,Z6750,Z1580,Z1580⟩,⟨Z2920,Z7298,Z2920,Z2920⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4464 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,(R Z5450 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R Z6900 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3384,(R Z7641 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z341 7),(R Z4925 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R (R Z5618 u107 107) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u127 Z2443 127),(R Z7029 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3615⟩,⟨⟨Z652,(R Z5034 u124 124),Z652,Z652⟩,⟨(R u84 Z1422 84),Z5832,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2770 u125 125),(R (R Z7165 u52 52) u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3840⟩,⟨⟨(R u65 Z845 65),(R Z5318 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6782,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7381 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4239⟩⟩,⟨⟨⟨Z194,(R Z4610 u107 107),Z194,Z194⟩,⟨Z1082,(R Z5490 u112 112),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6933,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3443,Z7718,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),Z4947,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,(R Z5639 u114 114),Z1228,Z1228⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7062 u74 74),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R Z702 u110 110),Z5200,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1476,(R Z5864 u124 124),Z1476,Z1476⟩,⟨Z2848,Z7210,Z2848,Z2848⟩,(R Z3939 u107 107)⟩,⟨⟨(R u84 Z892 84),(R Z5346 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1652,Z6811,Z1652,Z1652⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7434 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4295⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4654 u112 112),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1124,(R (R Z5525 u100 100) u112 112),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z6961 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3506,(R (R Z7766 u28 28) u52 52),Z3506,Z3506⟩⟩,⟨⟨(R Z514 u12 12),(R Z4972 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5688 u100 100) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2651,(R Z7100 u74 74),Z2651,Z2651⟩,Z3760⟩,⟨⟨(R u71 Z739 71),(R Z5238 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1542 126),(R Z6729 u52 52),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2874,(R Z7256 u28 28),Z2874,Z2874⟩,(R Z4099 u114 114)⟩,⟨⟨Z969,(R Z5390 u112 112),Z969,Z969⟩,⟨Z1787,(R Z6841 u28 28),Z1787,Z1787⟩,⟨(R u127 Z3257 127),(R Z7491 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4435 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1018 84),(R Z5415 u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1905 102),(R Z6886 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z329 71),Z4698,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5575 u114 114) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z6995 u28 28),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z629,(R Z4998 u100 100),Z629,Z629⟩,⟨Z1372,(R (R Z5812 u107 107) u124 124),Z1372,Z1372⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7136 u28 28) u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3823⟩,⟨⟨(R u76 Z796 76),(R (R Z5292 u112 112) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1588 127),(R Z6754 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2924,(R Z7322 u28 28),Z2924,Z2924⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4489 u100 100) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R (R Z5475 u107 107) u114 114),Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z6905,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3390,Z7667,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),Z4932,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R Z5625 u112 112),Z1212,Z1212⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7041 u74 74),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3619⟩,⟨⟨Z657,(R Z5039 u112 112),Z657,Z657⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5839 u112 112) u114 114),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2807 126),Z7181,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),Z5323,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6787,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7402,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4626 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5495 u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,Z6937,Z2030,Z2030⟩,⟨Z3469,(R Z7735 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z398 1),Z4952,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5645 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2613,(R (R Z7072 u28 28) u74 74),Z2613,Z2613⟩,Z3670⟩,⟨⟨(R u7 Z707 7),Z5204,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,Z6714,Z1487,Z1487⟩,⟨(R u127 Z2853 127),(R Z7225 u52 52),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z3967 u124 124)⟩,⟨⟨Z917,(R (R Z5354 u100 100) u107 107),Z917,Z917⟩,⟨Z1656,(R Z6816 u52 52),Z1656,Z1656⟩,⟨(R u126 Z3203 126),(R Z7446 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4303⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4662 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,(R (R Z5530 u100 100) u124 124),Z1128,Z1128⟩,⟨Z2204,(R Z6969 u52 52),Z2204,Z2204⟩,⟨Z3522,(R Z7821 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z525 76),Z4976,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5694 u100 100) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2657,(R Z7106 u74 74),Z2657,Z2657⟩,Z3776⟩,⟨⟨(R u71 Z746 71),(R Z5245 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1547,(R Z6735 u74 74),Z1547,Z1547⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7272,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4104⟩,⟨⟨(R u84 Z1001 84),Z5394,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R Z6846 u28 28) u52 52),(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7517,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩,(R Z4363 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4448 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1022 84),(R Z5429 u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1954 102),(R Z6890 u74 74),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3357,Z7615,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z333 71),(R Z4704 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R (R Z5589 u100 100) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z7002,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3593⟩,⟨⟨Z637,(R (R Z5023 u107 107) u114 114),Z637,Z637⟩,⟨Z1387,(R Z5819 u112 112),Z1387,Z1387⟩,⟨Z2749,(R Z7153 u74 74),Z2749,Z2749⟩,Z3827⟩,⟨⟨Z811,(R Z5298 u114 114),Z811,Z811⟩,⟨(R u127 Z1592 127),(R Z6762 u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2928,(R Z7355 u28 28),Z2928,Z2928⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4498 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z5479 u107 107) u124 124),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R Z6915 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3417,(R Z7690 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z365 71),Z4937,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),Z5629,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2515 57),(R Z7048 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3644⟩,⟨⟨(R u46 Z667 46),(R Z5044 u114 114),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5845 u112 112) u124 124),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2825,Z7189,Z2825,Z2825⟩,Z3863⟩,⟨⟨Z864,(R Z5333 u112 112),Z864,Z864⟩,⟨Z1637,Z6792,Z1637,Z1637⟩,⟨(R u57 Z3022 57),Z7412,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4632,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5503,Z1105,Z1105⟩,⟨Z2048,(R Z6944 u52 52),Z2048,Z2048⟩,⟨Z3475,(R Z7749 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z430 65),(R Z4959 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2640,(R Z7077 u74 74),Z2640,Z2640⟩,Z3694⟩,⟨⟨(R u7 Z716 7),(R Z5215 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1498 u125 125),Z6718,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2859 127),(R Z7238 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z4064⟩,⟨⟨(R Z938 u20 20),(R Z5358 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1680 u34 34),Z6822,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u127 Z3243 127),(R Z7452 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4674 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5559 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2210 u44 44),Z6973,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3531,(R Z7832 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4983,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1336 u122 122),(R (R Z5703 u100 100) u124 124),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2661,(R (R Z7116 u52 52) u74 74),Z2661,Z2661⟩,Z3783⟩,⟨⟨Z758,(R Z5253 u100 100),Z758,Z758⟩,⟨Z1556,(R Z6741 u74 74),Z1556,Z1556⟩,⟨Z2909,Z7278,Z2909,Z2909⟩,Z4112⟩,⟨⟨(R u84 Z1005 84),(R Z5399 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),Z6863,(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨(R u126 Z3305 126),Z7549,(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4403,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1011 84),(R Z5405 u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1883,Z6869,Z1883,Z1883⟩,⟨Z3323,Z7581,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z321 71),(R Z4682 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5567 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2302 46),(R Z6980 u52 52),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3550⟩,⟨⟨Z599,Z4988,Z599,Z599⟩,⟨Z1341,(R (R (R Z5796 u107 107) u112 112) u114 114),Z1341,Z1341⟩,⟨(R u84 Z2699 84),(R (R Z7126 u52 52) u74 74),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3801⟩,⟨⟨(R Z779 u12 12),(R (R Z5283 u107 107) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1577 u63 63),(R Z6747 u74 74),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2914,Z7294,Z2914,Z2914⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4461 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R Z5447 u100 100) u112 112),Z1044,Z1044⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z6896 u74 74),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z3376,Z7624,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z338 7),(R Z4722 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,(R Z5594 u100 100),Z1196,Z1196⟩,⟨(R Z2425 u63 63),(R Z7020 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3612⟩,⟨⟨Z647,Z5031,Z647,Z647⟩,⟨Z1392,(R Z5825 u114 114),Z1392,Z1392⟩,⟨(R Z2766 u125 125),(R (R Z7161 u52 52) u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3833⟩,⟨⟨(R u1 Z827 1),(R Z5308 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1600,Z6779,Z1600,Z1600⟩,⟨(R u57 Z2945 57),Z7377,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4234⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4599 u107 107) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R Z5486 u124 124),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z6923,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3428,Z7713,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z370 71),Z4944,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R Z5635 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2551 121),(R Z7057 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3654⟩,⟨⟨Z692,(R Z5052 u124 124),Z692,Z692⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5857 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2838,Z7202,Z2838,Z2838⟩,Z3881⟩,⟨⟨Z884,(R Z5343 u107 107),Z884,Z884⟩,⟨Z1643,Z6807,Z1643,Z1643⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7427,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨Z287,(R (R Z4650 u112 112) u114 114),Z287,Z287⟩,⟨Z1116,Z5518,Z1116,Z1116⟩,⟨(R u102 Z2059 102),(R Z6957 u52 52),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3501,(R (R Z7757 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z493,(R Z4964 u124 124),Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5683 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2646,(R Z7095 u74 74),Z2646,Z2646⟩,Z3742⟩,⟨⟨(R u7 Z725 7),(R Z5229 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1536 126),Z6725,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2866 127),(R Z7251 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4096 u112 112)⟩,⟨⟨(R u84 Z947 84),(R (R Z5384 u107 107) u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1771,(R Z6837 u52 52),Z1771,Z1771⟩,⟨(R u127 Z3254 127),Z7474,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4415 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1015 84),(R Z5410 u124 124),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1897,(R Z6883 u52 52),Z1897,Z1897⟩,⟨Z3335,(R Z7592 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4687 u114 114) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5572 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z6989,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3568⟩,⟨⟨Z621,(R (R Z4995 u100 100) u112 112),Z621,Z621⟩,⟨(R Z1363 u28 28),(R (R Z5804 u107 107) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2735,(R (R Z7131 u28 28) u74 74),Z2735,Z2735⟩,Z3809⟩,⟨⟨Z787,Z5288,Z787,Z787⟩,⟨(R u127 Z1583 127),Z6751,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2921,Z7300,Z2921,Z2921⟩,Z4203⟩⟩,⟨⟨⟨Z88,(R (R Z4478 u100 100) u107 107),Z88,Z88⟩,⟨Z1053,(R (R Z5452 u100 100) u124 124),Z1053,Z1053⟩,⟨(R u7 Z1984 7),Z6902,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3385,(R Z7645 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z342 7),Z4929,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R (R Z5619 u107 107) u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7030,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3616⟩,⟨⟨Z653,(R (R Z5036 u112 112) u114 114),Z653,Z653⟩,⟨(R u76 Z1423 76),(R Z5833 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2771 u125 125),(R Z7166 u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3841⟩,⟨⟨(R u65 Z847 65),Z5319,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6783 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2955 121),Z7398,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4621 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5491 u112 112),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z6934,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3445,(R Z7721 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),Z4948,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,(R Z5640 u114 114),Z1232,Z1232⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R Z7069 u74 74),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,Z3663⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R Z5201 u112 112),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1478,(R Z5866 u124 124),Z1478,Z1478⟩,⟨(R Z2849 u63 63),(R Z7217 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z3947 u112 112)⟩,⟨⟨Z895,Z5348,Z895,Z895⟩,⟨Z1653,Z6812,Z1653,Z1653⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7437,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4298⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4655 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R (R Z5526 u100 100) u114 114),Z1125,Z1125⟩,⟨(R u57 Z2097 57),Z6964,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3517,Z7776,Z3517,Z3517⟩⟩,⟨⟨(R Z515 u12 12),(R Z4973 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1282,(R (R Z5689 u100 100) u112 112),Z1282,Z1282⟩,⟨Z2652,(R Z7101 u74 74),Z2652,Z2652⟩,Z3762⟩,⟨⟨(R u71 Z740 71),Z5239,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1544 126),(R Z6731 u74 74),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2878,Z7258,Z2878,Z2878⟩,(R Z4100 u114 114)⟩,⟨⟨(R u84 Z997 84),(R Z5391 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,(R Z6842 u28 28),Z1788,Z1788⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7494,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4442 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),(R Z5419 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1911,(R Z6887 u74 74),Z1911,Z1911⟩,⟨Z3352,Z7598,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z330 71),Z4699,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5579 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6996 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3579⟩,⟨⟨Z631,(R (R Z5000 u100 100) u124 124),Z631,Z631⟩,⟨Z1378,(R (R Z5814 u107 107) u124 124),Z1378,Z1378⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7138 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩,⟨⟨Z798,(R Z5293 u112 112),Z798,Z798⟩,⟨(R u127 Z1589 127),Z6757,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2925,Z7325,Z2925,Z2925⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4490 u100 100) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R Z5476 u107 107),Z1060,Z1060⟩,⟨(R u7 Z1992 7),(R Z6907 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3412,Z7668,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z362 71),Z4933,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),(R Z5626 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2507,(R (R Z7043 u28 28) u74 74),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u46 Z659 46),(R (R Z5040 u112 112) u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u84 Z1431 84),(R (R Z5840 u112 112) u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7183,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3860⟩,⟨⟨(R u65 Z854 65),(R Z5325 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1633,Z6788,Z1633,Z1633⟩,⟨Z3018,Z7404,Z3018,Z3018⟩,Z4259⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4627 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5496 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2035,Z6939,Z2035,Z2035⟩,⟨Z3470,(R Z7736 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z402 1),(R Z4954 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),Z5647,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2632,(R Z7073 u74 74),Z2632,Z2632⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R Z5206 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1495 u125 125),Z6715,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2854,(R Z7228 u28 28),Z2854,Z2854⟩,Z4055⟩,⟨⟨Z928,(R Z5355 u100 100),Z928,Z928⟩,⟨Z1657,Z6817,Z1657,Z1657⟩,⟨(R u126 Z3208 126),(R Z7447 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4304⟩⟩,⟨⟨⟨(R u7 Z312 7),(R (R Z4666 u112 112) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,(R (R Z5552 u107 107) u112 112),Z1129,Z1129⟩,⟨Z2207,Z6970,Z2207,Z2207⟩,⟨Z3524,Z7822,Z3524,Z3524⟩⟩,⟨⟨(R Z545 u107 107),(R Z4977 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5695 u100 100) u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2658,(R Z7107 u74 74),Z2658,Z2658⟩,Z3778⟩,⟨⟨(R u71 Z748 71),(R Z5250 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z6737 u74 74),Z1553,Z1553⟩,⟨(R (R Z2902 u54 54) u64 64),Z7273,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4106⟩,⟨⟨(R u84 Z1002 84),(R Z5395 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6847 u28 28),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7520 u52 52),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5435,Z1023,Z1023⟩,⟨(R u102 (R u98 Z1956 98) 102),(R (R Z6891 u28 28) u74 74),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨Z3359,(R Z7616 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z334,Z4710,Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5590 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2401,Z7004,Z2401,Z2401⟩,Z3594⟩,⟨⟨Z638,(R Z5025 u107 107),Z638,Z638⟩,⟨Z1388,(R Z5820 u112 112),Z1388,Z1388⟩,⟨Z2757,(R Z7155 u74 74),Z2757,Z2757⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R Z5299 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),Z6764,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2929,(R Z7356 u28 28),Z2929,Z2929⟩,(R Z4229 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4502 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R Z5481 u112 112),Z1072,Z1072⟩,⟨(R u7 Z1997 7),Z6916,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3422,(R Z7691 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z366 71),Z4938,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5630 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2518 57),(R (R Z7051 u52 52) u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨(R u46 Z670 46),(R (R Z5045 u114 114) u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1447,(R (R Z5848 u112 112) u124 124),Z1447,Z1447⟩,⟨Z2826,Z7191,Z2826,Z2826⟩,Z3864⟩,⟨⟨Z869,(R Z5334 u114 114),Z869,Z869⟩,⟨Z1638,Z6794,Z1638,Z1638⟩,⟨(R u57 Z3032 57),(R Z7413 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4642 u124 124),Z247,Z247⟩,⟨Z1107,(R Z5504 u124 124),Z1107,Z1107⟩,⟨Z2049,Z6947,Z2049,Z2049⟩,⟨Z3488,(R Z7751 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R (R Z436 u74 74) u105 105),(R Z4960 u114 114),(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,⟨(R u121 Z1268 121),(R (R Z5675 u100 100) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2642,(R (R Z7080 u52 52) u74 74),Z2642,Z2642⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R Z5216 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z6719,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2860 127),Z7241,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4074 u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z5359 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨(R u127 Z3244 127),Z7454,(R u127 Z3244 127),(R u127 Z3244 127)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4675 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5560 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2212 u44 44),Z6975,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3534,(R Z7835 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4984 u112 112),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5705 u100 100) u124 124),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2662,(R (R Z7118 u28 28) u74 74),Z2662,Z2662⟩,Z3784⟩,⟨⟨Z761,(R Z5254 u100 100),Z761,Z761⟩,⟨Z1558,(R Z6742 u74 74),Z1558,Z1558⟩,⟨Z2910,Z7284,Z2910,Z2910⟩,(R Z4113 u124 124)⟩,⟨⟨(R u84 Z1006 84),(R Z5400 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z6864,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨Z3317,(R Z7550 u52 52),Z3317,Z3317⟩,Z4392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27239 ok27239)
