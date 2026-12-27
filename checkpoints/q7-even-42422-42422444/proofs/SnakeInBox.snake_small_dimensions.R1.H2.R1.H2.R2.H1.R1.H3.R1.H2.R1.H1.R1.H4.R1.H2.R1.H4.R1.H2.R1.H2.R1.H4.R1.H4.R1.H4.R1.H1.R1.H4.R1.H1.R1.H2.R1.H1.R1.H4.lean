import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26446 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (node (lf 12483657899) (lf 1130496975293464602) (lf 12483657899) (lf 12483657899)) (node (lf 8707800064226900869260) (lf 7010438369321756573716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3522841)) (node (node (lf 647215) (lf 126456320278586) (lf 647215) (lf 647215)) (node (lf 103916265447589) (lf 1130512369530224682) (lf 103916265447589) (lf 103916265447589)) (node (lf 999917328870719638) (lf 828744801788035094) (lf 999917328870719638) (lf 999917328870719638)) (lf 3539285)) (node (node (lf 3825475593) (lf 16107880534) (lf 3825475593) (lf 3825475593)) (node (lf 516145) (lf 134704133767248) (lf 516145) (lf 516145)) (node (lf 1099008066820260036) (lf 8781650069469870669862) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 963872580610506763)) (node (node (lf 1335331) (lf 1130534357481406472) (lf 1335331) (lf 1335331)) (node (lf 126458200121538) (lf 882780299661443080) (lf 126458200121538) (lf 126458200121538)) (lf 2056419) (lf 131956428996636))) (node (node (node (lf 1089541) (lf 8486340043499488362550) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 1130496975696117792) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 738671708655091732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326247)) (node (node (lf 10134659219) (lf 1117018065336041544) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 138000521297968) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 828747000811290650) (lf 122610245001371) (lf 122610245001371)) (lf 3441003)) (node (node (lf 14698127515) (lf 1966304) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 6493884492663606050824) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 855785090176237624) (lf 135805189808295) (lf 135805189808295)) (lf 14630469643)) (node (node (lf 12148056227) (lf 1130525561656688652) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 6272559594774731063308) (lf 48933166948361) (lf 48933166948361)) (lf 16712130743) (lf 1116992774689177644))) (node (node (node (lf 13221666949) (lf 15033876534) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 1130500274499485732) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 7305793440084505690132) (lf 14430150867) (lf 14430150867)) (lf 3522869)) (node (node (lf 117108525670533) (lf 125358016593996) (lf 117108525670533) (lf 117108525670533)) (node (lf 136901614297269) (lf 1130512370872401982) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738461) (lf 7010591498306157215776) (lf 14832738461) (lf 14832738461)) (lf 810733698323546123)) (node (node (lf 1279039888305586188) (lf 2031856) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840344261) (lf 675614716802023432) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 7674737351848366751806) (lf 15906676909) (lf 15906676909)) (lf 7822230220953321111580)) (node (node (lf 10847144907794593103878) (lf 1130511268542185492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 6125012663782550487052) (lf 50033081294923) (lf 50033081294923)) (lf 2007261) (lf 981879283881033772))) (node (node (node (lf 80999653353768227677749252) (lf 8043735281518988918842) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 1130511269750145062) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785941) (lf 999880488116797460) (lf 121510330785941) (lf 121510330785941)) (lf 3293511)) (node (node (lf 2214780949) (lf 136353669791828) (lf 2214780949) (lf 2214780949)) (node (lf 9224227823600260169882) (lf 1130534361507938372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709823778976) (lf 8191237164420267802660) (lf 123709823778976) (lf 123709823778976)) (lf 918833285130780683)) (node (node (lf 1319067) (lf 1103483072902791176) (lf 1319067) (lf 1319067)) (node (lf 56629748359235) (lf 6494019600652427411464) (lf 56629748359235) (lf 56629748359235)) (node (lf 1085498367919390896) (lf 891820485338775620) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 7822320292945868685340)) (node (node (lf 12416491657) (lf 1130504671606538262) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 8191093036038052151308) (lf 44535388921925) (lf 44535388921925)) (lf 3211529) (lf 1116992775226048564)))) (node (node (node (node (lf 548875) (lf 1026943872423198772) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 1103489671180615706) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 6789095454835348815892) (lf 5436465227) (lf 5436465227)) (lf 3293467)) (node (node (lf 3288473613) (lf 1117004871196311624) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 1130525563669954602) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 855766399552307222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473755)) (node (node (lf 10330573028833030750228) (lf 125358956118106) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1597507) (lf 1130534362313244752) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 7231979454286396899370) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 12482723851)) (node (node (lf 11208532131) (lf 1130491476795719692) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 891787499989942280) (lf 57729259987013) (lf 57729259987013)) (lf 1859763) (lf 125354795368476))) (node (node (node (lf 2483134469) (lf 102266795671606) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 1103489671583268896) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178579145) (lf 7453250299084138692628) (lf 132505178579145) (lf 132505178579145)) (lf 3375405)) (node (node (lf 12013723795) (lf 136355549610056) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1103489673193881656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 84669375381530) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3285391)) (node (node (lf 14698373275) (lf 15301689444) (lf 14698373275) (lf 14698373275)) (node (lf 55530505183301) (lf 6789068426640514777096) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 891813887195267128) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 125351439925259)) (node (node (lf 12148121765) (lf 1130488178797658132) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874249) (lf 7231790286609372577804) (lf 57729796874249) (lf 57729796874249)) (lf 1117028512710705334) (lf 8043618180232095678508))) (node (node (node (lf 319495) (lf 1035927976967716918) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1130511269615927332) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 8191237155624174780436) (lf 14698602707) (lf 14698602707)) (lf 3440955)) (node (node (lf 954848892909928580) (lf 16644669516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 1130525565012131902) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 855771896036704288) (lf 123710025195735) (lf 123710025195735)) (lf 131951864545291)) (node (node (lf 86322065875085) (lf 1103464381204840456) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 6789122469836043321352) (lf 125907571875973) (lf 125907571875973)) (node (lf 16108085478) (lf 8781541996272953114686) (lf 16108085478) (lf 16108085478)) (lf 6863008536317934354460)) (node (node (lf 12282290339) (lf 134700107235348) (lf 12282290339) (lf 12282290339)) (node (lf 58829979607107) (lf 693631315408535564) (lf 58829979607107) (lf 58829979607107)) (lf 1810621) (lf 15033794604))) (node (node (node (lf 112711552835717) (lf 8043744288718243676218) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 1130517866820010022) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 720658409657204758) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3375437)) (node (node (lf 2214780937) (lf 16644735060) (lf 2214780937) (lf 2214780937)) (node (lf 12685058221) (lf 134703462678598) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 8191246171619522560036) (lf 7181492323) (lf 7181492323)) (lf 1026919677798285323)) (node (node (lf 1269911) (lf 1103490769484300296) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 7453313342881852227592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 909835983359918150) (lf 811059) (lf 811059)) (lf 112160655638556)) (node (node (lf 101166882275464) (lf 1130512368188047382) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920104516) (lf 7453250294686092181516) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3244301) (lf 7527172400960118521908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125356405981236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510458404) (lf 1130517866014703642) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 7010483405318030360596) (lf 5302214727) (lf 5302214727)) (lf 3490077)) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 1130504673351368752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385289) (lf 82470352125974) (lf 5973385289) (lf 5973385289)) (lf 3318163)) (node (node (lf 50029725442067) (lf 14630600794) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 138004682096728) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 93465468403754) (lf 57731273252903) (lf 57731273252903)) (lf 963886874261880843)) (node (node (lf 11476983971) (lf 1130500272888872972) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 936823496263729160) (lf 44535120453641) (lf 44535120453641)) (lf 2007269) (lf 10469851164))) (node (node (node (lf 9463472261) (lf 1117009268034928694) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 1130517866417356832) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329734856) (lf 7305739396888977145876) (lf 123159329734856) (lf 123159329734856)) (lf 3178801)) (node (node (lf 3557007381) (lf 116561923440716) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 1103496270263746616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 7305658338692754096160) (lf 14832853205) (lf 14832853205)) (lf 3506547)) (node (node (lf 18143888236565) (lf 131956831240294) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 7674512142180183867400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 936849884542795832) (lf 61030076604459) (lf 61030076604459)) (lf 1966091)) (node (node (lf 15369412773) (lf 1103473178103300116) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 666609716570521612) (lf 114912455614601) (lf 114912455614601)) (lf 136905708437688) (lf 109962706092076))) (node (node (node (lf 13490004101) (lf 16107618358) (lf 13490004101) (lf 13490004101)) (node (lf 16174686381) (lf 1130525563267301412) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 7674755343157132083220) (lf 14698569875) (lf 14698569875)) (lf 3277119)) (node (node (lf 954862087519248516) (lf 117661971955796) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414162721943142426) (lf 1130512371275055172) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373654) (lf 7674737335355692335136) (lf 123160269373654) (lf 123160269373654)) (lf 837764092583575559)) (node (node (lf 103914654638221) (lf 1103472077786349576) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182341) (lf 720650714149552136) (lf 125908377182341) (lf 125908377182341)) (node (lf 16108085478) (lf 936853183077679166) (lf 16108085478) (lf 16108085478)) (lf 819740901202378780)) (node (node (lf 11879637157) (lf 1103512760522489876) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 7453205258689818394636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3219847) (lf 131952938926124))) (node (node (node (lf 112161729912964) (lf 981886980462428218) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 137999850209318) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7305658333195195957270) (lf 1761367) (lf 1761367)) (lf 3539277)) (node (node (lf 5972877321) (lf 136354475982934) (lf 5972877321) (lf 5972877321)) (node (lf 1564735) (lf 138001997692998) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 828753596807315494) (lf 15504007363) (lf 15504007363)) (lf 954863182198259723)) (node (node (lf 1826967) (lf 1103496267042521096) (lf 1826967) (lf 1826967)) (node (lf 118210990497987) (lf 828737105206640648) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056437) (lf 1071965570348023878) (lf 2056437) (lf 2056437)) (lf 116558702215196)) (node (node (lf 58827831894059) (lf 137998776336406) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 7453340366678639755276) (lf 114912724082885) (lf 114912724082885)) (lf 3211535) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 16107601972) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 137999044902938) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 8191075026037589147668) (lf 7449731143) (lf 7449731143)) (lf 3211559)) (node (node (lf 1204243) (lf 1117012567777820744) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1130514568956166192) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224209946) (lf 720660609754202138) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457381)) (node (node (lf 10404369013426366930954) (lf 15302656100) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 13624729795) (lf 138004682096744) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 891809490222497840) (lf 127008828350631) (lf 127008828350631)) (lf 123159664312331)) (node (node (lf 1351717) (lf 1103490769752735756) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 5682263784414951669772) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 117659958689846) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 137999447556128) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 828743702276407316) (lf 1728595) (lf 1728595)) (lf 3391797)) (node (node (lf 99516339626131) (lf 119860458373196) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 134702523285560) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 7453250305681208459296) (lf 15101305037) (lf 15101305037)) (lf 3219847)) (node (node (lf 10477894764999764770828) (lf 16644882534) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 117111747289283) (lf 5903633718300100444168) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 7305793463174249873470) (lf 16175177957) (lf 16175177957)) (lf 8043555121041219354652)) (node (node (lf 125906229436549) (lf 1130500273425743892) (lf 125906229436549) (lf 125906229436549)) (node (lf 110514207752328) (lf 6051207673089068548108) (lf 110514207752328) (lf 110514207752328)) (lf 2056429) (lf 116559775957036))) (node (node (node (lf 352267) (lf 109963645616186) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1130500274633703462) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 8191291198819703324692) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195205)) (node (node (lf 14429642899) (lf 15034122324) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 134703328460868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958095056) (lf 936836690403262496) (lf 123709958095056) (lf 123709958095056)) (lf 131952938418187)) (node (node (lf 8117414157133615939732) (lf 1103475376321282056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670170696942895236) (lf 7674584199774221926408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507191877809) (lf 999903577860980798) (lf 132507191877809) (lf 132507191877809)) (lf 7527109337371195686940)) (node (node (lf 11879637129) (lf 1130493676490096662) (lf 11879637129) (lf 11879637129)) (node (lf 14631403723) (lf 7231862344203410636812) (lf 14631403723) (lf 14631403723)) (lf 3293443) (lf 16107536428))) (node (node (node (lf 139271) (lf 1117018064396517434) (lf 139271) (lf 139271)) (node (lf 1387139475112755220) (lf 1130504672948715562) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232641372183) (lf 7305703369191469744150) (lf 52232641372183) (lf 52232641372183)) (lf 3375445)) (node (node (lf 5972959253) (lf 1035945569153761366) (lf 5972959253) (lf 5972959253)) (node (lf 12819316918) (lf 138002265997386) (lf 12819316918) (lf 12819316918)) (node (lf 57731139018789) (lf 891803991590617126) (lf 57731139018789) (lf 57731139018789)) (lf 12214255627)) (node (node (lf 270365) (lf 1130525561388253192) (lf 270365) (lf 270365)) (node (lf 117661167575234) (lf 855758701897170952) (lf 117661167575234) (lf 117661167575234)) (node (lf 2056439) (lf 114356189331536) (lf 2056439) (lf 2056439)) (lf 1117012564825030684)) (node (node (lf 90068884532267569981440010) (lf 1130534358420930582) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 909804097522712588) (lf 121509793849485) (lf 121509793849485)) (lf 3326223) (lf 112162266251316))))) (node (node (node (node (node (lf 286725) (lf 1117010367412355124) (lf 286725) (lf 286725)) (node (lf 102266125508770) (lf 1130500273828397082) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707854109071898132620) (lf 7674521155976508391444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162395)) (node (node (lf 9961593105863934033926) (lf 12483117114) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 103916265447573) (lf 1130514568553513002) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 7305766419586253045782) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408215)) (node (node (lf 5972959241) (lf 16644751446) (lf 5972959241) (lf 5972959241)) (node (lf 516129) (lf 138002668650576) (lf 516129) (lf 516129)) (node (lf 1099008066820260004) (lf 7453277332776530870314) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 981886979388424199)) (node (node (lf 2617548835) (lf 1130484879725854732) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 882780300735184904) (lf 1646665) (lf 1646665)) (lf 2056403) (lf 136354475507740))) (node (node (node (lf 872488965) (lf 837769593363054646) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 1130500274231050272) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513254010252525584) (lf 8191093040436098662420) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3195179)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1130534360165761072) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 855768598575562778) (lf 120410684874907) (lf 120410684874907)) (lf 3457387)) (node (node (lf 102814874558611) (lf 2031840) (lf 102814874558611) (lf 102814874558611)) (node (lf 8338874188302428700867) (lf 5534689829625983565832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 855785091249979448) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 15033253899)) (node (node (lf 15369281699) (lf 134699570495500) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 6493920523659648335884) (lf 57729259970569) (lf 57729259970569)) (lf 16577781975) (lf 100067101294636))) (node (node (node (lf 13221798021) (lf 8486529194683838267446) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 1130504672546062372) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 7453367392674450538516) (lf 14698586323) (lf 14698586323)) (lf 3408183)) (node (node (lf 117110136348821) (lf 1080990368097157196) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 1130514569895690302) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 7674674284960909033504) (lf 1826911) (lf 1826911)) (lf 819740897712504843)) (node (node (lf 88521223397525) (lf 1103458883646619656) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713432342661) (lf 675614717875765256) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906480301) (lf 891817185730150462) (lf 15906480301) (lf 15906480301)) (lf 8412526031313100505116)) (node (node (lf 10847144912192639614982) (lf 1103490770289606676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50032947060803) (lf 6272586616372495335436) (lf 50032947060803) (lf 50032947060803)) (lf 2007229) (lf 1117012565898772524))) (node (node (node (lf 81000833945388945089052676) (lf 8412670162993851039802) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 1103490771497566246) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 6789122477532624715798) (lf 117112149942421) (lf 117112149942421)) (lf 3342663)) (node (node (lf 1543675913) (lf 14227947604) (lf 1543675913) (lf 1543675913)) (node (lf 12685107381) (lf 1130514570432561222) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 7453376408669798318116) (lf 1859683) (lf 1859683)) (lf 954862082686615563)) (node (node (lf 1319063) (lf 1130504670667014152) (lf 1319063) (lf 1319063)) (node (lf 56630687899719) (lf 7453250292487068925960) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507124760752) (lf 936856480538820676) (lf 132507124760752) (lf 132507124760752)) (lf 7896107269240841109532)) (node (node (lf 12416589961) (lf 1130507970141470742) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (lf 3227913) (lf 100067638165556)))) (node (node (node (node (lf 286739) (lf 123157382774836) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 1130511268944838682) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7010456383720266088468) (lf 5436465223) (lf 5436465223)) (lf 3375389)) (node (node (lf 5435957261) (lf 112163608428616) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 134701583761450) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 891795195497594902) (lf 48934106603593) (lf 48934106603593)) (lf 3490139)) (node (node (lf 10330573028832359645192) (lf 1035947768177016922) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4765294659) (lf 138003608223832) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 855777393594843178) (lf 1892455) (lf 1892455)) (lf 1026932871938015243)) (node (node (lf 11476967587) (lf 1130493675819008012) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8781541966586139164680) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 1080990364875931676))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 1130511269347491872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353741) (lf 6789194534027151147028) (lf 132506252353741) (lf 132506252353741)) (lf 3457325)) (node (node (lf 14161207443) (lf 16107765832) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1103490772705525816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 7305649331493499338784) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3482023)) (node (node (lf 120409073868947) (lf 136355549839460) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 7010429355525432049672) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 891813888269008952) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 131956696973323)) (node (node (lf 11611185285) (lf 1130491477332590612) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 7305577262904345001996) (lf 57730333745161) (lf 57730333745161)) (lf 16712122612) (lf 837764095804915756))) (node (node (node (lf 581639) (lf 1080990366620762166) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1130512369127571492) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 882786897804951572) (lf 14430134467) (lf 14430134467)) (lf 3473723)) (node (node (lf 954862087519248530) (lf 1008923978502946900) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 138001460822078) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 855771897110446112) (lf 15101321435) (lf 15101321435)) (lf 10469212171)) (node (node (lf 103914386186381) (lf 1130485978969063432) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377247941) (lf 7010483398720960593928) (lf 125908377247941) (lf 125908377247941)) (node (lf 16108085478) (lf 909831584239665214) (lf 16108085478) (lf 16108085478)) (lf 7527091322972686172188)) (node (node (lf 15503515811) (lf 1130525562193559572) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 8781343810401557757964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1126034063100707004) (lf 1117018063456993324))) (node (node (node (lf 112711552966797) (lf 117660227125306) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 134701315194918) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 720658410730946582) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3440973)) (node (node (lf 3825475607) (lf 981902373625217110) (lf 3825475607) (lf 3825475607)) (node (lf 12685058205) (lf 138001997561926) (lf 12685058205) (lf 12685058205)) (node (lf 15504023779) (lf 891802893152731172) (lf 15504023779) (lf 15504023779)) (lf 98963160465419)) (node (node (lf 1564827) (lf 1130512367248523272) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 7674674271766769500168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 679987) (lf 936857580050448454) (lf 679987) (lf 679987)) (lf 7896161312436369653788)) (node (node (lf 101166882259080) (lf 1130514567211335702) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495239061920104460) (lf 765688909446594572) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3260685) (lf 7822320306140008218676)))) (node (node (node (node (lf 1204357) (lf 1117019163505508404) (lf 1204357) (lf 1204357)) (node (lf 1351104630041640972) (lf 137999044771866) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 7453205263087864905748) (lf 6375989323) (lf 6375989323)) (lf 3522845)) (node (node (lf 3288604689) (lf 1008923977697640520) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1130507971886301232) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1071939182068957206) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 50031738724379) (lf 16107913306) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 138003608305758) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 828759094365454384) (lf 61029808136231) (lf 61029808136231)) (lf 116555346771979)) (node (node (lf 12013887651) (lf 1130504670935449612) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 74773770731528) (lf 57730333745223) (lf 57730333745223)) (lf 2007253) (lf 16107405340))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 137999447425056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131955422757064) (lf 7453313349478921994260) (lf 131955422757064) (lf 131955422757064)) (lf 3211569)) (node (node (lf 5704491029) (lf 1117010369022967884) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 1130517868027969592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 7674593220167616217120) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 18143888236557) (lf 136354877751398) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 666607517547266056) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630363545429098570) (lf 101162049798200) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 2031623)) (node (node (lf 15369281669) (lf 1130494775867523092) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 8191020978444014092300) (lf 114912455598217) (lf 114912455598217)) (lf 16712106168) (lf 112161729380396))) (node (node (node (lf 13422895236) (lf 16644489270) (lf 13422895236) (lf 13422895236)) (node (lf 16107577516) (lf 137999715991588) (lf 16107577516) (lf 16107577516)) (node (lf 1744981) (lf 909808494495481876) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 1237015) (lf 1117012568583127124) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 1103492972534120516) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212113) (lf 891800693055733792) (lf 123710025212113) (lf 123710025212113)) (lf 918828887084204043)) (node (node (lf 103914386137229) (lf 1130493675550572552) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670172896167502018) (lf 6272631650169745866760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1958118) (lf 999903577189843006) (lf 1958118) (lf 1958118)) (lf 1116992773615435804)) (node (node (lf 12416508069) (lf 1130534358286712852) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 7674566187574735667212) (lf 120410282221763) (lf 120410282221763)) (lf 3227907) (lf 136350985437228))) (node (node (node (lf 112161730035853) (lf 1117012566838296634) (lf 112161730035853) (lf 112161730035853)) (node (lf 1387139475112869924) (lf 1103512761730449446) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775721031) (lf 747680007421476886) (lf 52232775721031) (lf 52232775721031)) (lf 3178833)) (node (node (lf 5973155863) (lf 15034138710) (lf 5973155863) (lf 5973155863)) (node (lf 4228341815) (lf 1103512763877933126) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 7305766428382346068006) (lf 15504007331) (lf 15504007331)) (lf 123157516566539)) (node (node (lf 1827007) (lf 1130517864806744072) (lf 1827007) (lf 1827007)) (node (lf 127007083520195) (lf 7231979435594699227144) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007267) (lf 999907975907491910) (lf 2007267) (lf 2007267)) (lf 1008923974744850460)) (node (node (lf 90067113590792198824411146) (lf 1130525562327777302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 7305793435686459179020) (lf 121510062301387) (lf 121510062301387)) (lf 3244303) (lf 7822338320538517733428)))) (node (node (node (node (lf 1597587) (lf 16644472884) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1130534358689366042) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 6789140490831622602772) (lf 7449862223) (lf 7449862223)) (lf 3227943)) (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1130517867491098672) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 7305649328194964455450) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506533)) (node (node (lf 10404369013426299748362) (lf 15436873830) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14161600707) (lf 5460866824533992112136) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 7231979461982978293816) (lf 135805726941383) (lf 135805726941383)) (lf 14362001419)) (node (node (lf 55528894341157) (lf 1130512367516958732) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 5903624713299868942348) (lf 57729796874309) (lf 57729796874309)) (lf 7986667575) (lf 7896026213243641315372))) (node (node (node (lf 11074117765) (lf 8486484158687564480566) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 1130534359092019232) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 7231979442191768993812) (lf 5839167571) (lf 5839167571)) (lf 3424565)) (node (node (lf 117108525670547) (lf 136354475901004) (lf 117108525670547) (lf 117108525670547)) (node (lf 466999) (lf 138001058168888) (lf 466999) (lf 466999)) (node (lf 15101304989) (lf 7305703374689027883040) (lf 15101304989) (lf 15101304989)) (lf 3416479)) (node (node (lf 1279039888305635348) (lf 16644964458) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 6789077433839769534472) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 7674728344649111994430) (lf 16175177933) (lf 16175177933)) (lf 1008900885000323100)) (node (node (lf 8412526040113556504708) (lf 1103483073708097556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362699792520) (lf 6272568601973985820684) (lf 114362699792520) (lf 114362699792520)) (lf 2056413) (lf 8043744281021662281772))) (node (node (node (lf 614411) (lf 8043699252721969889338) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 1130504672680280102) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 936830093333495828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162439)) (node (node (lf 118209782145171) (lf 1117018066141347924) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150620029082) (lf 1130525565414785092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958095008) (lf 87967910264864) (lf 123709958095008) (lf 123709958095008)) (lf 819754091852234763)) (node (node (lf 8117414157133615939724) (lf 1130496974085505032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670172895966150788) (lf 738665111585325064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057660081) (lf 1071961172301643838) (lf 132507057660081) (lf 132507057660081)) (lf 8043618171436002656284)) (node (node (lf 12416508041) (lf 1130494776001740822) (lf 12416508041) (lf 12416508041)) (node (lf 119860459299010) (lf 7305649320498383061004) (lf 119860459299010) (lf 119860459299010)) (lf 3318163) (lf 16644407340))) (node (node (node (lf 385041) (lf 125356808634426) (lf 385041) (lf 385041)) (node (lf 103915996995749) (lf 1130507971483648042) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511405016791359471638) (lf 8191147084731138834454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3424597)) (node (node (lf 3825377289) (lf 126458199326806) (lf 3825377289) (lf 3825377289)) (node (lf 4228325425) (lf 1130525565817438282) (lf 4228325425) (lf 4228325425)) (node (lf 1603338648727339076) (lf 8191246172719034187814) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 900822184887795723)) (node (node (lf 270353) (lf 134699302060040) (lf 270353) (lf 270353)) (node (lf 126457260597442) (lf 855758702970912776) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023651) (lf 122052770775128) (lf 2023651) (lf 2023651)) (lf 119857237147676)) (node (node (lf 102815948431523) (lf 1130491477735243802) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 8781559983183671934988) (lf 114912724033677) (lf 114912724033677)) (lf 3227927) (lf 7896161325630509187124))))) (node (node (node (node (node (lf 548869) (lf 117659824472116) (lf 548869) (lf 548869)) (node (lf 12483649698) (lf 1130504671874973722) (lf 12483649698) (lf 12483649698)) (node (lf 8707854107422429315212) (lf 675621313871790100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195163)) (node (node (lf 1140957193) (lf 16107651130) (lf 1140957193) (lf 1140957193)) (node (lf 101716973625493) (lf 1130517867088445482) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 855766398478565398) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3359067)) (node (node (lf 5973155873) (lf 15034171482) (lf 5973155873) (lf 5973155873)) (node (lf 3825606689) (lf 1130525566220091472) (lf 3825606689) (lf 3825606689)) (node (lf 1099004218327990436) (lf 828755795830571050) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 102261695397895)) (node (node (lf 2885984291) (lf 1130485979237498892) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 7674737322161552801800) (lf 44535120453701) (lf 44535120453701)) (lf 2056371) (lf 15033663516))) (node (node (node (lf 2483101701) (lf 1080966177364590646) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1130504672277626912) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 6789149498030877360148) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3244331)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1103486374658949176) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 891797394520850458) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506539)) (node (node (lf 120407060603027) (lf 1080990369707769956) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 5682263782215928414216) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 882806687940509752) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 16107962379)) (node (node (lf 125905692565667) (lf 1130534357749841932) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 6789068428839538032652) (lf 57730333810761) (lf 57730333810761)) (lf 16577781943) (lf 7379535393577343860780))) (node (node (node (lf 73735) (lf 1117018064128081974) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1130507971080994852) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 7674728321559367811092) (lf 14295916739) (lf 14295916739)) (lf 3424567)) (node (node (lf 117110136283269) (lf 136353132920908) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 1130517868430622782) (lf 16711622837) (lf 16711622837)) (node (lf 192420910940238) (lf 828750298272432160) (lf 192420910940238) (lf 192420910940238)) (lf 123155771523083)) (node (node (lf 88521223397517) (lf 1130480481410842632) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 6789095448238279049224) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080994217999302828) (lf 8191246185913173721150) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1116991674103791644)) (node (node (lf 10847144912193109417990) (lf 1130512368053829652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 7010456379322219577356) (lf 58829979623499) (lf 58829979623499)) (lf 1941725) (lf 119858310889516))) (node (node (node (lf 81000834017446539126980612) (lf 1117009268303364154) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 1130512369261789222) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 7010483406417541988374) (lf 121510330671253) (lf 121510330671253)) (lf 3195211)) (node (node (lf 3825393685) (lf 136355549708372) (lf 3825393685) (lf 3825393685)) (node (lf 12685107373) (lf 1103496271203270726) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 7674737337554715590692) (lf 6913040483) (lf 6913040483)) (lf 963869282075574283)) (node (node (lf 1564833) (lf 1130507969201946632) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 7010591485112017682440) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506990543024) (lf 936856481612562500) (lf 132506990543024) (lf 132506990543024)) (lf 1117002669220233244)) (node (node (lf 96768164659336) (lf 1103489670912180246) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 7010528436916257636364) (lf 42336231399437) (lf 42336231399437)) (lf 3178765) (lf 1008908583192444980)))) (node (node (node (node (lf 548883) (lf 136354475704372) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 1130512368456482842) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 693635713455046676) (lf 6376005711) (lf 6376005711)) (lf 3440925)) (node (node (lf 2214731785) (lf 1008922878185996360) (lf 2214731785) (lf 2214731785)) (node (lf 9002839869819446395028) (lf 138000118644778) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 891795196571336726) (lf 5973401685) (lf 5973401685)) (lf 3539291)) (node (node (lf 1269787) (lf 1080990369036681306) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 16442523736) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7453367404769078444074) (lf 61029942616135) (lf 61029942616135)) (lf 112157300195339)) (node (node (lf 12013838499) (lf 1130494775330652172) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 909801898499457032) (lf 48933703852103) (lf 48933703852103)) (lf 9224480056518695862450) (lf 126454307012636))) (node (node (node (lf 4630683653) (lf 1117004869988352054) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 1130512368859136032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353737) (lf 7674638249566820237332) (lf 132506252353737) (lf 132506252353737)) (lf 3506477)) (node (node (lf 7748434236364146507923) (lf 16644636744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1130512370469748792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 7674584212968361459744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359091)) (node (node (lf 981886983818403986) (lf 16107995236) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042086981) (lf 7305577260705321746440) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 909828285704781880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 15435874315)) (node (node (lf 15369347237) (lf 1103472078591655956) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 7453151215494289850380) (lf 114912455614661) (lf 114912455614661)) (lf 136905708437688) (lf 102266124582956))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 1130514568150859812) (lf 3288702993) (lf 3288702993)) (node (lf 14430134419) (lf 7674737328758622568468) (lf 14430134419) (lf 14430134419)) (lf 3506491)) (node (node (lf 954862087049461892) (lf 8412679184486756958292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 1130534361105285182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321431) (lf 882793494874718240) (lf 15101321431) (lf 15101321431)) (lf 810742494416699403)) (node (node (lf 88521223348365) (lf 1130488177992351752) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 7674566185375712411656) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108085478) (lf 909831585313407038) (lf 16108085478) (lf 16108085478)) (lf 8043600157037493141532)) (node (node (lf 15503646887) (lf 134700107366420) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 7010483400919983849484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3187075) (lf 125355869110316))) (node (node (node (lf 94568470126724) (lf 1008926175781404730) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550824083) (lf 1130525563401519142) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 6272631657866327261206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457357)) (node (node (lf 5972959255) (lf 1117012568717344854) (lf 5972959255) (lf 5972959255)) (node (lf 12684992669) (lf 1130525565549002822) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 936838888352776228) (lf 15369789635) (lf 15369789635)) (lf 131953475354635)) (node (node (lf 1826971) (lf 1103492968507588616) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848774) (lf 828737104132898824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1666396739890462770) (lf 936857581124190278) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 8412670146501176623132)) (node (node (lf 1400875) (lf 1130517865746268182) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 7453277316283856453644) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3293453) (lf 8412616116499787612212)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (node (lf 1351106279510409228) (lf 1130525562596212762) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 7674566191972782178324) (lf 7449731147) (lf 7449731147)) (lf 3195173)) (node (node (lf 5436088337) (lf 1117010368754532424) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 1130511270421233712) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 999881587628425238) (lf 52232909840411) (lf 52232909840411)) (lf 3375461)) (node (node (lf 10404224881745549475850) (lf 16644784218) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161584323) (lf 1130534363252768862) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 891809489148756016) (lf 131407143526599) (lf 131407143526599)) (lf 131955623100427)) (node (node (lf 15235113123) (lf 1130507969470382092) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 999873891047030792) (lf 48933166964745) (lf 48933166964745)) (lf 2007221) (lf 16644276252))) (node (node (node (lf 11074084997) (lf 8043744286519220420662) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 1130525562998865952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131956429430988) (lf 828743701202665492) (lf 131956429430988) (lf 131956429430988)) (lf 3326257)) (node (node (lf 5704687637) (lf 117661435084876) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 134702523154488) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 747685506053357600) (lf 14832853149) (lf 14832853149)) (lf 3449251)) (node (node (lf 15944730714125) (lf 136355549855846) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 8191020976244990836744) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630363545429098538) (lf 999900279326097464) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 2031627)) (node (node (lf 125906229502117) (lf 1130496974890811412) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699792580) (lf 666609717644263436) (lf 114362699792580) (lf 114362699792580)) (lf 2056411) (lf 8412670155297269645356))) (node (node (node (lf 106507) (lf 7896107285733515526202) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1130534359360454692) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 909808495569223700) (lf 48933972254741) (lf 48933972254741)) (lf 3547567)) (node (node (lf 5838921751) (lf 119860995244116) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 1130514570298343492) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025113761) (lf 891800694129475616) (lf 123710025113761) (lf 123710025113761)) (lf 981879282806915079)) (node (node (lf 6936696433977169445004) (lf 1103473177297993736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7822338331541218279556) (lf 6493992579054663139336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507192107217) (lf 104460584681534) (lf 132507192107217) (lf 132507192107217)) (lf 100066027552796)) (node (node (lf 11208532105) (lf 1130488178931875862) (lf 11208532105) (lf 11208532105)) (node (lf 119860459299010) (lf 720652913172807692) (lf 119860459299010) (lf 119860459299010)) (lf 3252619) (lf 11543593004))) (node (node (node (lf 918828892453707908) (lf 119859250413626) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1387139475112869908) (lf 1130534359494672422) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 8191102048734865047574) (lf 52232775720983) (lf 52232775720983)) (lf 3244369)) (node (node (lf 2214764553) (lf 1117018066275565654) (lf 2214764553) (lf 2214764553)) (node (lf 1432179320012849198) (lf 1130534361642156102) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1035953273856082082) (lf 855775195645329446) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1026920777309929483)) (node (node (lf 999903581619568790) (lf 134699301928968) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 127008023060679) (lf 7305766411889671651336) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007251) (lf 8781650087062056714310) (lf 2007251) (lf 2007251)) (lf 117658213859356)) (node (node (lf 90068884478223274941366282) (lf 134700241584150) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 891789697939456012) (lf 114912724082829) (lf 114912724082829)) (lf 3260687) (lf 8412634130898297126964)))) (node (node (node (node (lf 1597603) (lf 7527109351664846848054) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 1130493677161185312) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 7305649324896429572116) (lf 1712209) (lf 1712209)) (lf 3260711)) (node (node (lf 1812111379) (lf 136354475868232) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 138000521166896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 7453250302382673575962) (lf 121510733373595) (lf 121510733373595)) (lf 3539301)) (node (node (lf 10537361555) (lf 1835114) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 6051162634893771505672) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 7305766438277950718008) (lf 135805726941351) (lf 135805726941351)) (lf 119853881704459)) (node (node (lf 10773348923200854310916) (lf 1130514566540247052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 6051198665889813790732) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791) (lf 8043600165833586163756))) (node (node (node (lf 13221601413) (lf 1117012566569861174) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 1130494776941264932) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 7674701299961603538964) (lf 6107603027) (lf 6107603027)) (lf 3473717)) (node (node (lf 117110136283283) (lf 15034056780) (lf 117110136283283) (lf 117110136283283)) (node (lf 466997) (lf 1130534360702631992) (lf 466997) (lf 466997)) (node (lf 14832804045) (lf 7674638256163890004000) (lf 14832804045) (lf 14832804045)) (lf 3383707)) (node (node (lf 1279039888305635340) (lf 1966186) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182403) (lf 7010438362724686807048) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 882809986475393086) (lf 16175177901) (lf 16175177901)) (lf 1080958479038251036)) (node (node (lf 1368103) (lf 1130507970007253012) (lf 1368103) (lf 1368103)) (node (lf 114362699776136) (lf 6493929530858903093260) (lf 114362699776136) (lf 114362699776136)) (lf 2056381) (lf 117659287601196))) (node (node (node (lf 1155085) (lf 918836585679126586) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 1130507971215212582) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 8781587009179482718228) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211591)) (node (node (lf 14429905047) (lf 125358553464916) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 134703328591940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714698912) (lf 855774095059959844) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 837768490630152203)) (node (node (lf 8117414155484147122316) (lf 1103478674856214536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172896167501956) (lf 7305658325498614562824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507124990160) (lf 7674737355146901635140) (lf 132507124990160) (lf 132507124990160)) (lf 837755299711893532)) (node (node (lf 12416589989) (lf 1130496975025029142) (lf 12416589989) (lf 12416589989)) (node (lf 14631395522) (lf 7453223273088327909388) (lf 14631395522) (lf 14631395522)) (lf 3350935) (lf 1008906384169156660))) (node (node (node (lf 385035) (lf 1035930175990972474) (lf 385035) (lf 385035)) (node (lf 103915996995733) (lf 1103489672254357546) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976533143) (lf 7010591492808599076886) (lf 122609976533143) (lf 122609976533143)) (lf 3473749)) (node (node (lf 5972860937) (lf 136353804009558) (lf 5972860937) (lf 5972860937)) (node (lf 4228325409) (lf 138002266128458) (lf 4228325409) (lf 4228325409)) (node (lf 1603338648727339044) (lf 999890383050309670) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 918836583665713159)) (node (node (lf 15100813469) (lf 137997836943368) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575462789314) (lf 7305793433487435923464) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2023635) (lf 1071978764487688286) (lf 2023635) (lf 2023635)) (lf 1026943870812586012)) (node (node (lf 102266125508770) (lf 1130493676758532122) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707854109071898132676) (lf 5903633724897170210836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3293463) (lf 8412670159695316156468))))) (node (node (node (node (node (lf 286731) (lf 119858847760436) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 1130507970409906202) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 5903651739295679725588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3277083)) (node (node (lf 2214731789) (lf 16644522042) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 138000118513706) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553853078) (lf 8191210135125922136086) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3440987)) (node (node (lf 5973155849) (lf 1117018066544001114) (lf 5973155849) (lf 5973155849)) (node (lf 401441) (lf 138002668781648) (lf 401441) (lf 401441)) (node (lf 9003074083391570215076) (lf 828755796904312874) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 131953878056971)) (node (node (lf 2886000675) (lf 1130488178260787212) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 891787498916200456) (lf 48933166964805) (lf 48933166964805)) (lf 1859795) (lf 1117018062383251484))) (node (node (node (lf 4630585349) (lf 1116994974383554614) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 1130507970812559392) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 7674593213570546450452) (lf 123709085556937) (lf 123709085556937)) (lf 3309867)) (node (node (lf 14161191059) (lf 136352864485448) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1130507972423172152) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 891797395594592282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3539307)) (node (node (lf 120409073885339) (lf 136354743533668) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 5903624711100845686792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 7674737348549831868472) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1835019)) (node (node (lf 125906229436579) (lf 1130485979774369812) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 7010429357724455305228) (lf 48933703852041) (lf 48933703852041)) (lf 16577650871) (lf 7527109346167288709164))) (node (node (node (lf 188423) (lf 125356540198966) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1103489671851704356) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 882786896731209748) (lf 14295916691) (lf 14295916691)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 13691076684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 138001460691006) (lf 136351858475188) (lf 136351858475188)) (node (lf 1576312102422495310) (lf 828750299346173984) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 1026906483658555403)) (node (node (lf 103914654638235) (lf 1103463281693196296) (lf 103914654638235) (lf 103914654638235)) (node (lf 117111478853765) (lf 693629116385280008) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 891817186803892286) (lf 1957999) (lf 1957999)) (lf 98966515908636)) (node (node (lf 88859811120685952352403462) (lf 1130514567077117972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 7453178237092054122508) (lf 58829979639883) (lf 58829979639883)) (lf 1941693) (lf 136354475638828))) (node (node (node (lf 95118293049477) (lf 116560715481146) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 1130514568285077542) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364932) (lf 7674566193072293806102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260747)) (node (node (lf 5972877333) (lf 16107864148) (lf 5972877333) (lf 5972877333)) (node (lf 12685107357) (lf 1130517868967493702) (lf 12685107357) (lf 12685107357)) (node (lf 7181475939) (lf 891802892078989348) (lf 7181475939) (lf 7181475939)) (lf 981883680853491723)) (node (node (lf 1826977) (lf 1103489669972656136) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 7305739390291907379208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 107759119564868) (lf 811091) (lf 811091)) (lf 1117004868243521564)) (node (node (lf 101166211170440) (lf 1130511268676403222) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 7231889365801174908940) (lf 44535388872717) (lf 44535388872717)) (lf 3195149) (lf 102266661453876)))) (node (node (node (node (lf 548899) (lf 15033860148) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1130514567479771162) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 6789122476433113088020) (lf 7449747535) (lf 7449747535)) (lf 3473693)) (node (node (lf 3288473609) (lf 1117009269242888264) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 1130534359763107882) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 8781541974282720559126) (lf 5973401673) (lf 5973401673)) (lf 3277151)) (node (node (lf 32437539397651) (lf 126458467762266) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033746499) (lf 134706147213400) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 882798991359115306) (lf 61029942616103) (lf 61029942616103)) (lf 131955086163979)) (node (node (lf 15235063971) (lf 1130496974353940492) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 936823495189987336) (lf 57729796874311) (lf 57729796874311)) (lf 2040053) (lf 136349911695388))) (node (node (node (lf 4630814725) (lf 112162400469046) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1130514567882424352) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069898653896) (lf 7010591491709087449108) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3522861)) (node (node (lf 1220629) (lf 1117009269511323724) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1130514569493037112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 738678306798600224) (lf 15101305051) (lf 15101305051)) (lf 3424627)) (node (node (lf 1286173) (lf 16644866148) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 7453151213295266594824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 909828286778523704) (lf 57731273498697) (lf 57731273498697)) (lf 16106995723)) (node (node (lf 12148056197) (lf 1130493676355878932) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 7674512144379207122956) (lf 110514274869385) (lf 110514274869385)) (lf 136905708437688) (lf 1117002670293975084))) (node (node (node (lf 9740205138888510980100) (lf 12214681654) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369121227842879504) (lf 134701180977188) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 891794097059708948) (lf 14698569923) (lf 14698569923)) (lf 3522875)) (node (node (lf 7822230220957683957892) (lf 1117010369559838804) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 1103490773510832196) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070935) (lf 7453376406470775062560) (lf 14967070935) (lf 14967070935)) (lf 819749693805658123)) (node (node (lf 103914654638229) (lf 1130491476527284232) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907840311429) (lf 720650713075810312) (lf 125907840311429) (lf 125907840311429)) (node (lf 1966319) (lf 936853182003937342) (lf 1966319) (lf 1966319)) (lf 8486322014807327686684)) (node (node (lf 126456052375714) (lf 137998642249748) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385855918090) (lf 7305631306099873546252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3195139) (lf 126455380754476))) (node (node (node (lf 112160656171140) (lf 8412697184591615311930) (lf 112160656171140) (lf 112160656171140)) (node (lf 6863008549520194945170) (lf 134701315325990) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653250196) (lf 6493992586751244533782) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490125)) (node (node (lf 3825393673) (lf 119861129461846) (lf 3825393673) (lf 3825393673)) (node (lf 851282596235411612) (lf 134703462809670) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15369789603) (lf 7010591501604692099110) (lf 15369789603) (lf 15369789603)) (lf 12080021515)) (node (node (lf 1564823) (lf 1130514566271811592) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 8191183105831576469512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 108858631192646) (lf 2023669) (lf 2023669)) (lf 1117009266290098204)) (node (node (lf 58827831877675) (lf 134700241453078) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 828739303156154380) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3162383) (lf 1117002670830846004)))) (node (node (node (node (lf 1597573) (lf 12080463924) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 134700510019610) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 720657310145576980) (lf 6375989319) (lf 6375989319)) (lf 3162407)) (node (node (lf 5436219409) (lf 117661166649416) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 1130512369932877872) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275530) (lf 7010483408616565243930) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424613)) (node (node (lf 10404368996933625331722) (lf 136354744500324) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15235326147) (lf 134706147213416) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 8191246178216592326704) (lf 131407143526567) (lf 131407143526567)) (lf 14227767307)) (node (node (lf 8338730055520019054755) (lf 1130511268005314572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 5534689831825006821388) (lf 57729259986953) (lf 57729259986953)) (lf 7986798679) (lf 1116991675177533484))) (node (node (node (lf 13221568645) (lf 8412679167994082541622) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 134700912672800) (lf 3288719403) (lf 3288719403)) (node (lf 131956429430984) (lf 8191183112428646236180) (lf 131956429430984) (lf 131956429430984)) (lf 3375413)) (node (node (lf 46732801187861) (lf 1117012568046256204) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 1130525564609478712) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 7305676353091263610912) (lf 15101305045) (lf 15101305045)) (lf 3187075)) (node (node (lf 18143888187405) (lf 16108011622) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 666607518621007880) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630361895557480490) (lf 1071957873766760504) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 7379472334386467536924)) (node (node (lf 125905692565637) (lf 1103478675661520916) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 8781316788803793485836) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056379) (lf 1117009267363840044))) (node (node (node (lf 221195) (lf 1117002671233499194) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1130496976098770982) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 936830092259754004) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178821)) (node (node (lf 10256777044238822162438) (lf 136354475966548) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015911211163) (lf 1103496271069052996) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 8781541979780278698016) (lf 123709890896033) (lf 123709890896033)) (lf 94565113888779)) (node (node (lf 8117288054694580748428) (lf 1130494775062216712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412634141899923931268) (lf 7305649318299359805448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192107185) (lf 1071961172301512766) (lf 132507192107185) (lf 132507192107185)) (lf 7379535384781250838556)) (node (node (lf 12416589991) (lf 1130491477466808342) (lf 12416589991) (lf 12416589991)) (node (lf 13691871426) (lf 6272631652368769122316) (lf 13691871426) (lf 13691871426)) (lf 3285391) (lf 136355549380652))) (node (node (node (lf 139275) (lf 15033909306) (lf 139275) (lf 139275)) (node (lf 1387137825643986964) (lf 1130500274902138922) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 6494019608349008805910) (lf 48934106488855) (lf 48934106488855)) (lf 3342673)) (node (node (lf 3825475605) (lf 125358687682646) (lf 3825475605) (lf 3825475605)) (node (lf 12819325111) (lf 1130517869235929162) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 8781505954281794551846) (lf 1876069) (lf 1876069)) (lf 131953609588747)) (node (node (lf 1318945) (lf 137997836812296) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 7674701293364533772296) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007219) (lf 111057654448202) (lf 2007219) (lf 2007219)) (lf 8486484144393913319452)) (node (node (lf 90068884532267570048622602) (lf 137998776467478) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 891789699013197836) (lf 112713566560397) (lf 112713566560397)) (lf 3293455) (lf 1117004869854134324)))) (node (node (node (node (lf 106663500726404) (lf 8043618185729653817398) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 1130494776672829472) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 7674584206371291693076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3309863)) (node (node (lf 1812127763) (lf 15034024008) (lf 1812127763) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 1130525564072607792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245066955) (lf 828746999737548826) (lf 122610245066955) (lf 122610245066955)) (lf 3359083)) (node (node (lf 12550643867) (lf 16644964576) (lf 12550643867) (lf 12550643867)) (node (lf 14161633475) (lf 6272523563778688778248) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 7453340390867895566392) (lf 131407143297191) (lf 131407143297191)) (lf 131956025802763)) (node (node (lf 11611185315) (lf 1130517865075179532) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 6124985642184786214924) (lf 57730333745221) (lf 57730333745221)) (lf 16712130775) (lf 8486322023603420708908))) (node (node (node (lf 11074183301) (lf 119858981978166) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1130496975964553252) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 855765298966937620) (lf 6107619411) (lf 6107619411)) (lf 3506485)) (node (node (lf 99516339626117) (lf 1117018065604477004) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 1130511271360757822) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 792721502327144480) (lf 14832803997) (lf 14832803997)) (lf 774704900767711243)) (node (node (lf 1279038238836817932) (lf 2031722) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 7674521149379438624776) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676941) (lf 882809987549134910) (lf 15906676941) (lf 15906676941)) (lf 94568469331996)) (node (node (lf 10846928735012479320070) (lf 1103489670777962516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 7453160222693544607756) (lf 1663051) (lf 1663051)) (lf 2007277) (lf 8412697176895033917484))) (node (node (node (lf 42334217805837) (lf 112162668904506) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 1103489671985922086) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 81370840498196) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227975)) (node (node (lf 117659959222418) (lf 126458065109076) (lf 117659959222418) (lf 117659959222418)) (node (lf 9224218816401005428890) (lf 1103512763743715396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709957996704) (lf 7305793448880598712356) (lf 123709957996704) (lf 123709957996704)) (lf 900818886352863243)) (node (node (lf 8117414157133615890572) (lf 1130500272620437512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 8781397851398063046664) (lf 1630279) (lf 1630279)) (node (lf 132507124990128) (lf 891820484265033796) (lf 132507124990128) (lf 132507124990128)) (lf 102265050841116)) (node (node (lf 11879620745) (lf 1130500273559961622) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 738667310608580620) (lf 1679437) (lf 1679437)) (lf 3178761) (lf 8486322028001467220020))) (node (node (node (lf 647179) (lf 1080990366889197626) (lf 647179) (lf 647179)) (node (lf 99517816152213) (lf 1130511270018580522) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 828744800714293270) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3490133)) (node (node (lf 5973155861) (lf 136355549724758) (lf 5973155861) (lf 5973155861)) (node (lf 4228259873) (lf 1130534361910591562) (lf 4228259873) (lf 4228259873)) (node (lf 1603336999258325028) (lf 999890383721447462) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 954865381221548043)) (node (node (lf 15033704604) (lf 1103512759717183496) (lf 15033704604) (lf 15033704604)) (node (lf 126458200129735) (lf 7674728314962298044424) (lf 126458200129735) (lf 126458200129735)) (lf 2023603) (lf 1035951070067343388)) (node (node (lf 11544125602) (lf 1130494776270176282) (lf 11544125602) (lf 11544125602)) (node (lf 8117504253868195217548) (lf 6789077440436839301140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3408153) (lf 1117009267900710964))))))
set_option maxRecDepth 524288 in
private def p26446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c2f785f30b9a17542ef865f000b00140274e2f81060da42f98e2d8d66197a715c61f0d221982714c04900962992713c1810409388e0c381c09c2b05bc70a4df58b6a37d270cc1ef10fd38564ef8e1900ee38540f88e1100f2296412385810af205cc0b58165153e280c511809f012a023454d895f1c4a07842928aa10a1e388a712c5b70b0a15e415782f89c4700c402485bd0b7216dc52081830382186430f85d10bb6173c3308e23003a0c241028011045a00bc03883fb1529388e2da83dd1b262a6454b8e1b861e11e41b74e1983e2384403c8a59048e01242db816b1406015c04185f30baa186c550850f038206040c3820514ed38560f88e1100f2296412380491c0226446fb8a771c2a061c12380490be6175430d81c10a1e2a8270ac05502ca020c0438a229c2316d420a8419153236f454b49938a620c3c24a83d080f307c4708807902ca16dc15182f9054e05cc70c824300b2264c10580891c2a386c20d80471c43020c2f785cd0c62093a70fcdbd15d9384603c8e011bee384270eca0d1b7a283a4c9c993131203ac4c245e78bce1ae43194e19952216dc51182f9054e03ac4ef407980f2074c03c816f02ca075470e89d71c32277a70ece1d01d603bc4a74e1d944a03a44b14e1b93ae386618289e09c2f28b41828aac9c2b28d41828ab68bf717ec709c6b30be500160028368948714c44f549af80ae016450047c1829a37ba03cc16f02ca01e44ec8a1d01d603a452181db12a5087e097813100da00e44d7407982ca05bc03c8a2313be03a44af80eb03b62a4203cc1f11c1e38440c2816502d605bc0b985bd0b7208b42db8209043e01e42db82f90526384a03cc5b500f2024c04b87c1146237d45174e13848601642da8e1313f6275c51a809f008e106c3e08083145e17cc6de85d5145a17ec23c80d69c27090c02c8e130c6217342f7830513c22adc023841b0105384e121824e9c2305940b789dd14420a8c0758a788c0f1aa430347c1848601642da84150a621f040fa86230ba217c4041809313f6125451a4a499492254c1c58a4a9c1f16dc3dd4e0d845a1eee0c8820483e316dc17c81f105462af40b28a3b054e1eea705c3ad06ad2b860c2805907f60fd45708aff005e0c340084e038a160dba151c5b7043f0a8c17c41f194ea087c5518e0b03e2380c10d8a8f047e016402485b702e62c546f68e09810617cc2ea861b1c11382e10f8aa302ca28ec2db808d130205bc17c85850af2078c157421f843e295453a818302d6286c02b8e0b1bd2024c0b28a3a9c1737b40b98b149bd308e402485b7010617cc2ea82f90c360a4c0df421f9c0607c42db821f044a2a3c5518059046e05cc0b78165162a27e451d8ded008e024c04185f30baa186c6f48a751c13175c14982f89bd3059451d8e0303e2089455185b7060a37a417c4e078d6e185a701c1f11c02059451d85bd0b72380c119816f13f203a40ef89809c0b1ae43024e03934a07c470081651476021c02a82070b6e16d410b820514aa0074014816b143604cc03085e50b9a180c0b9816f07ba2c544fc8aff013e125408b4e018b7a16e42db82311bff08d46fec18b040907c60b281f09bf71adc32d4df98d7217c20f8c1f1157a28ec0b787bb81d627e2333c6070d52199a0f8c5b702ca28ec0f88aa305f20a944fc81e301d226020f8cdf7151e07c41048a55147607844c0816f0dab03a44fc41f19bf216d436a8df7151e160c2bc817302de05ac0b28b1513f2286c04f81f115fe36f457a848908f21eea6fcc5b50b0615e40b9816f02d62c544fc8a1b092a2bfc6de8af5091211e43de4df78b6e08026fac3f507b137ce2ed861e8e73187c04185db0bed175e0c381be83e3286c51d8df11bda015c2de85bb0b6e16d424a87c10f5207c439c811702b605643028607007201c42e885d707be17c433383cb01060c3404a8ae107f62c226f8c12f026204cc4e989a51bdf00e40364ded8b6a105c2098deb95ea36f457f4de985462af26f3c5530abd37962c9833f097a119a6efcddf0c8d378e2c985ae8d77044c09d46398d7618e26f0c59504ba0a2a6efc6bd0c6d377621e8458853b035414e46af8d5e15b26edc60d0cf71ad433d46858d0a1af43054dd98b1e16b233cc6791baf1af43424dd58b1e16aa16ec5b705b60b7413581fe9ba7183431dc6b50c75374600c801b09e9373e2bd85730b5537362c885010b8a119a6e5c48b1b9310ec22b4dc78026006c1aa4dc59b6a370e0c581fe9b8309fc05280c69b7f0c641ea4dbd86320f726ddc0a1018d36e66dc8b8f071e2e1a6dccdb317220e4c5c24db7849e185c35b863085bf16dc17282de9b6b16dc16f4db3874a0e345c44db186f6168c1bc4daf85c6097c144418d831a063c2c644818b460dec2404dad8b5616742cf83809b5712e42014da98af6161c24145b18b3a16c2211c4090845369e0b38d9c9b4b02840644da38972101a2d9c58f0b6536862db88829b3f1adc3394487890e15f424044d789ae172a6cec96f092a25e26cdc595036214226ccc4830902168c6cb4d8f8626363a6cbc3ad1b2b0c441bd4d9387620dea6c8c3b300a5363e1f883d49b1b0ec41bc41a78372069c00f4d8b8a86160c2ba84c105da172a6c4c4c10b9507f60c881fc9b0f12e42e54d85878a126a6c1c445088e007a6c0c25b05e60b326bfc191039d) (q (ReplayFast.packedGroup 6 0x2a4a0d3c337034d27c62db8217040525de4f889769ccf16042bc8e669d0b0b2c08a4e83859607ca740c05903e539fe0b0815e8bdb189c34885ec9cfb08947254e7b8c4e004434885d89467004c018815f025927c64f889d70206252a4f8c0f101da253a4bbc9f1146603a44bb4e578ab2153a724c5b705f137a6503816913c5368612c827493530964167423d8b6a16dc4d48e73047a37a40b48da11526278c0238161144e024c0b68ac91c9229ec1028e0f003a29741ee82391586016c2098e209c93024c02c82371cae2b342a9850b1c42392420b8a5d0a3e2b0272bc41b1cad39e61ee8ac29caf08dc02c8e569ceb081453d4da182d216f42c285790b721f5442782b3055a383c73a484f909e36826f4c23d1ce626a46f48e0f1406281c2de85b90faa08b40e98e7785f62812735c0490b6e175c0df8e27140137a611e8e771bd239aa73bc9ff140e16142bc85b713aa0acc14d884f104537a67398a03047a0bfc503423d9ce626a42db823d02d6280c6f489ff009208e417c85530526059428589fb038a024c6db4e7583a608b2739c9a90faa094449e484f85e6213a733c54f0a4926a66d089a902d626a4733816f13aa28140b280eb13f5399e4d482071bee05940b7816b13f627545008e6701d2253272cc25904e526a672c82071bee26a453d4e7183a6075c5228209152539be0748a269cdb17545614e69958610545664e638316080a72cce6305e60bc42b885810b72213c72c8e6d13fa39bc15f8e689cdf16f42b885850b0216e41448e689cdb0bc42c285791cda0aac50281d105f6280a736c1dd14060bfc735c16313f539a640b819b0a0624a2731c2f302d20bc472cc5850af2213c15682c3127d26a61038e591cc605ac4a689a9130e083410589fd03be280a733c1e303c2280c10489fc935326a40b789d49ccb025404149a99c7639944d487c113f603b45094e658b7a16ec057816502b1398e1038a0712ca05a44f18e63132a38ec72e8145137a03845134e63841a082c52281df1525396672c8a071cc605845134e6382d2398607489e29cbb16d42db80a3029204b272cc16b02de05944ea80e913f5394e1fd80709c8f28042988a0e9b3b36744a64e258aca153a70cc16f055d38562c085791c1314a42a94de98496294e11e85b705f207342a941bd9bee092c2db81bd047a05940b7816b02e6154c4d78a53039a0be256ac0e912b5294e2da85810af2276c52b8a1f14da14a40238237012636f4710841314cd173620b84130b99260e5298ad5130604c44c34ad5826e04cc4d44a53935627ec09a89888ba3024c4c441bd8ba2294c0b281bd1bee16042bc8ad50112025c0498553131228c472385288ba3294c0b28df70ba22b5611c81bd009216042bc81730aa605ac29489af06be2b54710890d08262a2256ac2390092154c2858db71c45294e125823c8bf717ec72e898e947f16d46de892581d227a2486c5b5150636f454047d98b6a0f642ea83df0046018a2fdc20f041628fa2f1c6b30bc517365338dbd14c9093602380830bf6035a11ec07903e216d42c085791c2a05bc12685cd14ce276c7298dbd0a5a299430b8a5700b21064023823d0b72157c538850d1c3238822e6c16f00f23894126816f03e201e42dc85810af217340f0855f0a4a1f644f5896f01d2059451747d98b6a36f472889368c8f1af432345cd849a385403c81f10b7a16e42c085790abe14942e68a4d14a6185c287822d147e38643e745cd8b0215c42dc850303ca16f456a85cd0c2e08b43ec8209041e2a044c78a8d0a2600c4492807109f20fdc53f46178b6e16d446145cd8306012411e8e55121a070430b85cd0c6205941278093145d2b562da8dbd15fa243428787d9124a380427c803115aa24c61d78052921b081c1048df71505230e102801d07b91e2e14c88488bab16d46de83d913360fd457345d18126023c4a7424d8f1639642ea818703e214c4024805b1c2a08f42db82f90526175c30c85d10c4609340fa478b83e2175472c841500b63854024823d0b6e38222eace631cc2396402481f1082a016c70a823d0f1637dc46181651442020c2f985d50c3603a44ad81e1151a28fc28781830381230e6fb809302ca28823c5ce611cb201240f8841500b6385411e85bd0b72081c3c5822d03c2256c0478e208f17380472c81f1082a016c70a80790b7216dc2da85810af208140b2818102d637a404989fb0abe149451c850f121a1e2c49883c500d6230a731ce5903e2105402d816f1c2a01e42db8e6313ba08140b2818113ae024c6f44e638a6216e42c085790abe14944fb850f126139860b780791c49397e23a88ea9cbb08244c54e5b8066014a72cc1f100f238540b78e5914ae14c42dc855f127939664ed8047082a016c11e85b70402081c0b28a1f1caf024c7104e5594ce144c5714e53812e02245348df513193946289850f15e1393e2da89ff141e144c6de8a0c9c9b29942868a709c9700ec0364e4980b201240c38e2303ea186435c86229c8f00c4722c3b100a5384e709861a9c3316dc70c89309c8704cc720c08300c638fe2f786b70bc938f6044820f049d38ee018806c8f1716dc2da890d10fe044c3c54e3980a638de2de85bb1c6b00c4019815c8bbb105420c8ae28bb7198c04185dd0bf1001630b861f0b9a176c2ef8661000938ce2f980829c63) (ReplayFast.packedGroup 6 0x154c285854f008a16d42c085790b6e0234294835f1b7a3a940c08187040a243420984951d9b020c2fa86a90d1e1312752cedd081a104c57b855905fe2a624bbcb110c62154c2858e9302c605bc51f8977008a37a45138e751592015c0468edd1c9f16d42098417158636f45604b118c62153c749816f0b6e2c441228239047e29ec5308a92962318c42a78e9302de16dc52e82410476295c52c8a6184a20802318ce9302de18c43ecc7d9048e092452e47d994ea091456646319d26058c3188a3b02062c42318ced51d2605bc51f8a4d0b6a18c45368ac9142a1f6454482cb14c2105420c8e1f9c3e2bea530c7d91512061c5268a1500ae01142da80830be217cc35c86b30c46197c0fc853115f636f41ee8aed06120c4c2898ea515b51f665268a1500ae01142da85b7040a00740c0818b07ba294457d8025082a3b74041850b0a2617bc57686b71d9918c676a8e9302c605bc022841b1c9e1f647718057010617cc359865f14c218c450f8a5d1bfb0bfc52c46318c6205bc0b185b70302060c73a82051bfa3b9e17f8a208c63106c0228057010617cc359861b0bde1adc318816f02c606fc1498ee91dce28bc775c4951d853ba62db8a7b15260804103824e9dcf0bfc7618ee5892a2a62771ce9302de058c5268eba8fb33a4c0b781631c9e29343ec8ebb940e27ec17f8a029c9f106c76a8a4d008a16d475d823d13fe3b8c4d78a011c8e020c2988dbd07ba17cc7278a0d06120c4c3598a0b0cbe3a92771ca4d008a16dc1028e89003a06044c380550046020c76e85ef0a16144c35b8a0d1d9b177c7664ebb88363b547498163008a16dc02b80830be617d435986a90cbe186c34787d914c23aec50f8a2f1442125410284c70032389c238829301bd3aee20d8ed5008a015c04185f30d66197c3ec8a610bea1aa434785ef0d6e17942db84c5092a2a0c1008e89040e3aec4ce4ee1892a1312530c0450b6a16dc1df83dd003a0c24189820514fe295c772890c8fb3106c76a804500ae020c2f986b30c36197c2f786b70bca3a4c0b1816f0b6a3b846de83d907ba0f7c1848ee3062610746fa8ee714c23ba44cd81330fb1298602b8a61131a009c09980629dd301142898e229dcf011450f8a2d14563b962898ea49dc728fc74981630b7613742da816f0836011402b80831dc20f641ef8dbd0bde1adc33985b71dc60b2c43b4ee3958a2b041c8841e9dc316d474a83031db22b0a74ac5b50b6e3a545134edf8a6221c276ace9302c605bc51f8a4d0b6a16dc046808f010a02444fd8a27146a28ec511898914623a246fa8a211d2b28bc1658531092a21c2749ca3f12ee293402285b713aa276c4f980571da23a4c76a89dd040a007476f89f9048e3b8476e808f010a3a544ef4ee18af2160c285851313d2120c1c04edf92ee29344ea8a3f13e616dc76a89dd13b608047498ed100ae01142a9854f0a163b6c76e823904a2277a76ec73903813b564bb8a3f13e63a4c4ed8ed1149a275402b8045047e3b544fc85530a9e142c0e0861f0d2217dc0418edb811e02444ef855913d93b564bb89db047e28fc4f98e93149a27542da8ed513d63b6624a8ed78a62244276aced1008a16d46de83dd13d20c24189851313ce0e2c1b486610d22187c0e04a3f92ee05c44ed8ed1149a275402b817313c609140b389d7011a16142bc82b3008a16d42c082ff109e3b0c4ef8a3f13f2154c2a7850b0ab2070429489ed0c3e36f434889eb0bee3b4e2048082947f3b4452689d500ae091404680451da6187c34885f701060f1c20c8a3f13d53b4e12281c10a1e27da768c5b70302061c10289dc9d9f16d420a84191d313b2e1028a209d37059c0b98a2692ef3a6c4bb8eca9d9b0dec1c1804e9d9703c4563497782ca034c02689769d8b2b240b28a349d373b1406985850af20bc41598e9b1d962c2e0788b0a9d97034c026816712ed3b2610381f29d8f28540b389fa9d370a6c74d8a4d1d8e11d45094ec78986034c2bc85831d913a6e17880d3149a130c0ba8e9b1d8e044c3aa817d10813b2624188389d8f16dc4144ec581d2034c52685b50b0a15e42db858313fe287c0b28167056629745368ec3092a299c6de83dd14ca122400e8479040a295c165886a9d8716d42db8e9b05e621d273ac5b70302061c73a4ec187f601ba75fc31106f13aee0118eba9d7b142c2a94ebb8266018275cc55315451c662dd85b50af2160c02c805500b6263c541890d1b7a37d423c848909ba1c6275bc241046e2a4a75ac9891cba26aa759c51f06fd3ac6208841515da2c54757c51f0aa53ab658a853115f517362da85cc9d5709245474a4d809a2932754cac3052e2aba526c16102d225da524c045009a16d45268dbd07ba292c184831308f229241b34e038b6a2b0c6de83dd1582007418484791c06073a753c47910d53a961c583689c4f16dc2eb81bf1c4e2882751c0e914693a867138a889d3f038c4d54e9d883637b2709ce1303893a6e2da883e9d3328bc6de8a2c9d2f1aa43284e959d122612749c5b50826105c4f58dbd13d13a46549829b13bd37e600880831bf2173a724c5f703e6189e34886269bfb16dc5208dfd14ed0a961528e489d1f3a3c50d49f1831627c2747c2cb151d3a361ee8a989d1717e41b686638ca6198a744c5b70436080271fce3f0105367e04184251b3e17ba743ca770596))) (q (q (ReplayFast.packedGroup 6 0x59c4ee8a8908f21254263465784823aaa031c4190bb629342e68e0f135e01142da83d907ba0fc46fa83df00c62a3c53f824908a70cbc04140638612005c00d8419149a173470789af008a09040418063065e282c4cb82cb0046114c72181631455114e261835f0af216dc2c184891d4e279a197c5ef0d6e177c022832e80c729342e68e0f135e10640228241010617bc35b85df00c6059c56d832f804e0e2c0274063949a173470789af0832011412080830bde1adc32b85e50b7a16ec0ad867514562624013838b065e018c22980c9130519d61208419149a173470789af008a1b540b88a1515b619d44d046d58482106452685cd1c1e26bc02280e913ce26144ea8675804e390a20cc5db0832105c32dcb1502ce05c436a8a3a8bb701e42a785590bb6105c2058b0502ce05c451880e913d9176e03c854f0ab2154c28585cd149a383c4d780450b6a196c2ed8a8d160e09041c880830cea17cc21086b307be197c1ec8369061e2bf22edc0450b9a383c52689af0aa6142c32d83970cea01e42a78559084a2a1412085da8ceb16d433a86770d66194c32f85f906d2020c184830f04820f74541465b8cb62b2c0b2816f147203a44fb465b80f2153c2ac85530a1601141cb87570f4a380c5138ac502c6278c23c836d0cb61adc33984249c071734151816515a305bc441ca2501de275a3d2ce9b1d891d5e3ab84c302e61cda3abc39700f2153c2ac85530a1601143d2816f01d21d5a3d2c5b5158a109433a86b30cbe0da4184830f1cf11d5e0bb85cd149a05d439ec2a306df04044f0407980f20dbc549816502de288c07489de86df1734707807914ee293450185bd0b7616d42dc85b705960dbc7088aa30a9e3abc2b28aa1152e0e5c20b8411153e2a640b383d91bea288c214815b132204cc3ab436f8b9a383c03c8a77149a280c16585b50b6e0dbc54b8dbd15323abc55186318a62220a20dc24105960034007811b079207e21b7ca4d0b9a383c4d7807914ee090402280830be61acc32f85b515420e5c1b7836906120c3c746436f8a16143475c4079949a173470789af008a16d42dc863100f2154c2a7850b0a3e159420e841b0476380c0b181670e7a020c2f986b30cbe1e945688b1313ee386c23c8afd06de0c241ee4ad1872e176a3d2ca4d0b9a383c4d7823b008a020c2f886b90c0a28345768a8113d20b2c04f811b1c42125410585d515c51cf62dc8565083a17347078a4d0b7a16d42db873d141a2bb45408af108260b2c57183d90baa37d46c78429041608c456883a30f491cf62dc85650b9a383c52685bd0b6a16dc20b84111d8e2a245898afb05960e5c1ec8df508522684118873c9c07106c11d80790a9e16e42e685650aa6147c2858631149a383c4d785bd0b6a16dc4fd8a21147228b416583970bb6104451783d91bea10a411889890e7b082c3d245db808a38c220dc0790b9a154c28f850b0c62293470789af008a3a6c20d8a21144e28e45168a35046e05bc1cb841713ae020c23c8e8a883718c474d80790b9a154c28f850b149a383c4d7804502c605944f18a3f15962b04564839708f2105c2ed836c8603105420d4079808a29342e6863100f2383c51f83010e79106e2da8ecf083610640b38e1e95ab36f457d473d9c1e26bc2da8e9b144e281c5668a7b1592058c4f1809f1db2093672780830be61acc32f85b51586380c6de8293158211e412641f58b9a383c53d8a4d135e01142da8025030a00440fa83090a6239e2318c5cd0c62153c03c8ad50e7937f60b88b1181d2277256ace0f05fe0c1453d8e71154d1cf62e68e0f0c62153c03c8a3f0b7a05dc52685bb0b720bfc56a8a0700ba04cc0ad82310e792b5617f8acd15aa103c20a84191cd92b5652685cd1c1e26bc0228e208c6316e4318855e8bbb177457a841115fd294e564817113c518c63188a5315aa08242e68101162205c452881d3156d37b66fa8ac2962303a408089d903a6278256ac5cd0c62383c0268a8902e22b544ee4a538b7217342b285530a3e18c45268e0f135e01142de8b11046237d45298a8915022a0c0b98411147e3882529c5b90b9a15942de8e0f162208c46fa8631046e37b40b98a529bdb17342a9851f149a383c4d7804515da2bec2088e20962318c40de8a5385fe1cde56481711cc118c60bb85cd1c1e29342de85bb0b6a16e4318840d0836104c20b8e1d1bda24342a9851f0aca2b8c57883d91bea363c2ea842902b608c4568813304160e8c39b4631949a173470789af008a18c451f897705fe0c140e98aa6947f3adc11d8a7a92ef388417f8a7b04122912318ca530b9b3a4c0b7816312ee287c52e8dfd1d26058c4bb8a1f011a29344ff80571622011451f8a6d0b9a020c2f786b70ce618c42a7855914e229a474cc3a9084925de58886310aa6142c7498163147e293402289771d32285451a8057011a3a8477182ff153d3b8e2a785530b6a16042bc85590a522c146de840915f53a8604185f30d66186c2db8edd1c463a8274ccb110c62154c2858e9302c6293402285b50b6e3a644fd808d1c3a3a94102801d03020f7476e805b141d3a964d78a01030e3b7270ec5b50826105c70e4e99962218c42a9850b0a9e3a4c0b180450b6a015c7528ecb1daa3b7420984171d313b560478091144615645184ecb8b6e06040c38eca9d4b015c4bb8b110c62) (ReplayFast.packedGroup 6 0x275a441c24d00c610642ed8a4d0b9a383c4d78045065e020c32f875f82e619d653d82431599197e2e68e0f149a05d4263c1f10486114e5888a20865f018c19784c302e61cdc74d432f849a173452681750546220c074824d0b6a27cc24a89eb07ba0cbc18989e6849b018c20c85db149a173470789af008a034c0b78a5314f62b3412180830be21ae433281f513262b0a0faca4d0b9a383c4d78419008a018c2ed8acd14f6090c04185b507ba0cbc1898abe821f018c2ed835f149a173470789af008a16d42bc85830226043c0fa817702c605940b387a513c6122453d8acd08f2090c475853104990dbe121836793ba2a2423c88ee83eb07d40b785cd0546087e44180e906dd07d609780630832176c03c8a4d0b9a383c4d7804514f62b345138243026204cc04189bd132a17c473e8def0d72291410385cf0c4607d2031c4190bb601e452685cd1c1e26bc0228657010617c42f985f50d721acc35486050c46197c3478063083e087c0b18167098e114c1b381151382002c04e809f03e6269c10381d10f822764106898486cf059c0b185cd1c1e01142da82cb0cea2a144ee8a8915060e4423c83dd06120d9a263c5b50b6e21d416589dd151211e42634453825e29342e68e0f135e106402285db0cae020c20f821f02ce058c03185f30d66197c2f886b90c46181403c81131382114c4cb81d10ebe272c10381f3149206144ec49cb8b7616d42dc806d00e6005c01e83dd07f91d7e2c1857906be12242db875f1d4e26124cbc5830af20d7c24485b700ba04d43af8ea7134d114e2e68a4d1c1e26bc03c84190bb6195c0228083083e087c0b181671382114c03185f30d66197c2f886b90c4616ec2da85b903a2272c4fb8e7114fe29241038def132e2b6e4c58402949329342e68e0f135e07cc0fb818514aa29442988a489397008c03189cb072a0e4458149cb949a173470789af083201142ed8657010617bc35b85df009d27062c1857906be12242db89dd1d4e2a2220fc5db149a16d470183dd065e0c4c505421f949a173470789af083201142ed8657010617d4354868f043e288420f8757098b1314544421f843e29342e68e0f135e106402285db0cae020c2f886b90c46181403c82cb022a002c0f982071395107e0318a4d0b9a383c4d78419008a176c32b80830bde1adc33985b5150a28841c8875715121254541841f0cb70f7c1ec421f949a173470789af083201142ed8657010617c435c86230c0a04bc56d821f1306196c16584530236002c04e81f31382081c4dac03d00d9196e51081311369087e56d812f00c629342e68e0f135e106402285db0cae020c2f886b90c46181403c8e790596196c08d8e47001627dc0f9820700da087c1c8899e9cf304bc0318a4d0b9a383c4d78419008a176c32b80830bde1adc3398a8514420e44099898f00723a2a56dc0630b762b6c26e81711cf2018c2dd8adb09ba05c42e68e0f149a26bc2ed86570832011404185f10d72188c08980790cb6391c09785ef0d6e19cc4fb8e7101d228c44c483911d1701bc1ef841e9cf339e474f89d69cf304c407489a69ce327744c289d91bde39b60c28ec89c8f04cc5108a1d030a08340f94adb822616dc43b4a7f8b6a0f64037899d092a26824fbc5cd1c1e176c32b8419149a26bc020803908a6265a4c5c31307b9196e0e885cc80c729342e68e0f135e106402285db0cae020c2fa86a90d1e018c70189f70bb6018c7018a4d0b9a383c4d78419008a195c04185f10d72188c165865b03e6081c53f465b8cb6176c52685cd1c1e26bc20c80450cae020c2f786b70bbe01e4001898b072e013a53fc65b0bb6018c70182cb0b9a01e44e5c21f072e262e0eb8abb020228e210fca4d0b9a383c4d78419008a176c32b80830be21ae430285ef0d6e177c03c81d1009e00040118025022a287410f898a88a70114229465b8bb6018c70182cb149a173470789af0832011432b80830be21ae433286230c0a058c0b3865b1c622b6c4f98b1515f60c3404f8531022a07dc1e6812f040e0f7c02f80731341196e0b381630bb6018c70182cb149a173470789af0832011432b80830be21ae4302865b008200f4718875f93e6272c4d0809f026a045232dc16702c6176c0318e03059629342e68e0f135e10640228657010617c435c86230cb606040fc8ead059638c232dc16702c6176c0318e03059638c42ed80631c060b2c52685cd1c1e26bc20c80450cae020c2f886b90c0a1d7c00f8099022a04bc76086650c46196c57d89a1061e391a3afc5db00c6380c52685cd1c1e26bc20c80450cae020c2f886b90cca188c302835f0b0216dc2c1801706120c8c53f82cb0ebe196c73681671ce139b616585b71cda05c4738c63115f539b616585b71cda18c44f54e6d859629342e68e0f135e011404185f10d7219943118605013e04540978ec101d226245178e478a6207dc02f83cc8ebf0b2c3af81631c63160c261857906be12242da85b710ea21ac24a847913d5380e2e68e0f149a37f611e8e4714351d7e178875f025e3b046fe81331d2a28ea6fec99d134a12541e8c53107a11d7e16585bd0b7616dc08a800b03e6081c3af8e5302b529fe0318a4d0b9a383c4d78419008a176c32b80830bea1aa43478a0113ef2a0c33a8a210eae3b8454447578b9a383c6fe46d58b6a12543bd467582c6)) (q (ReplayFast.packedGroup 6 0x59c00680850122058c10f8495161501e6031816702ca058c0068091010a173470785b50b6e044403c807b079a043a08ccb1508f227e2087c5830af20d7c24485b51592278c5668ac5132a11e46fa810f11d501ee2c1857906be12242da836680f3160c03181670af2058c1af848902ca00340488085011e17347078119043e090c16582a300f6125403c8a9e85470a8c4d08df516090a8e2db8ea680f738c457d40798b9a383c00680850122018c0b3811902ca090c1658163043e027c088807b149a26bc1878495162a14c403c81d114a1090e5648ac5132a12546f6421f883226146fa89ec82332a244c78a85092a37d454141118b06018c0b3857902c60d7c2448165001a024404785cd1c1e16d42db854f1db6044408c82430ab23a1c10f8a9e848716d42db8ac5160a0b2c10fc47910d104662e68e0f001a023c048854f0222018c0b38165010a07dc56282cb023107de2ac8991153e37d4772411980c6058c006854f1db6160c0b3857906be12240488085009a16d42db8b05133e2c1c24a8479072e2bdc42a83d907ee0eda088ca770ab22a12031c00d011a173403182a315a1018e006808d010a26240488a311bea28bc2e68e0f1442018c51d85310b6a16dc513811105960c344388a2b07860fec42e4111801a02340428989012228c46fa8a2f0b9a383c5108063147614c40478a2300f629344d78a271d2a0b2c51a817113ae027c03c81d1143901e60228025030a39ec0fc4063801a023476a854e801b173452685b500c600345068dbd1d5e380a006c06300f229342e68e0f135e0114088800d02c605940b38243083e020c2f885f50d721aa430286230cca1a3c0fb8eaf0b6a07dc6de84c502320f4404f811b05963b5c561411993f2046456641f793d22a045608119813e0b2c08d400d8222018c52685cd1c1e26bc02285b50b6e00340b98171048607dc10f83011b7a0f0408c86050d7217c420780828233045c08c809f0596278a10fc1f7001a05cc08880630b6a16dc10f832f079e36f4207c3cd1cd10f3e57a8a2d0bba103c09985d4865f087c0fb85cd00c600340b9824302e2044403c8a4d1c1e26bc02285b5010617c435c86050c46199419783cf1b7a0f4404f811b059639ba1e8c9e313d6106c1e843cf95820b2c3af421f878200320fbc5cd001a3abc180400d80c6173470781f7001a090c0b784c6801b07dc2e6807900c6107c0888a4d1c1e26bc0228083001a0a8c0b7821e801b17d4354868f0be21ae433286230c0a26bc2da83cf0232045c00685db05962b045668dbd07a22b0a2edc5f50d521a3c26243cf8b6a04bc262832f08a62b045138dbd026204cc56189bd132a14c401c83cf07be01ba229c5b50b6e0f361658874865f28ec5668df10596081c08d800b03e507de2e6807900c6107c5268e0f135e0114197865f0cee05bc32982430bf2020a088c06300f229342e68e0f135e01142da811102c605940b3824d048607d420f80830bea1aa432881f7079a36f41b784190596108417a81d71d51108616585b70c6110664f9849513d50dbe58a849506dd0f3670781f5059627a417a829703ae2ab20fbca4d0b9a383c4d7806302220594121804500f2059c20f80830bde1adc33985b50a9e3abc2ac8af115da2b9c1d484950842196c571411180c617342da841902e605c41218111060236f475783cd01d207da1e6c9f9082a27aa180c1710bb5090e180824104862b047578acc8603383c53d8a811d5e195a088c111083205c40b98063149a173470789af008a16d404185f10d72181431183011b7a3abc1e083cd022a002c04f81f9148627e21e6c419078205cc26182cb0e6e289a1e0c5cd1c1e1d5c510430193d22a04560809f1d09044620c8171079a197c08881f7860228ea088c5cd1c1e018c2298079149a26bc02281330222103c20a85d50e79044609980810222044c2db836f1be2269420483c70782081c1128b0910ba07dc52a8ae10c4a174e35985d288a7243420a8a8e879b10640b881730b9a383c32f83cd0cae19d21e6c41902e2197c089812f00c601e452685cd1c1e26bc02285b5010617c435c86050c461994229875f1b7a220c51d8e9b145e106c29883cd03ee0f7c02f820700e62622441c113025e05c403c8a4d0b9a383c4d78131026603a44d389851cfa39c23afc12f145a04c409989c5133639f46f78e6d1495114e2e68e0f08a5106620c875f1d4627ca3afc4190b6a12542ed8dbd145e1cf607489ea8bb7018c2ed465f8b9a018c75785db924a28b220fc5b5083e3a745768eb115a9107e2a78eaf0ab22bb42068ae688331734707806303ea05bc12682cb0b7616dc26d887686df16d46f5432f80c601e42e6854f1d5e15645788e9915cd09362da8ac1159236f424a8ac283eb243424a8a8880c729342e68e0f135e01142ed841900c6286c500841f0486020a087c5311585018e2da81f5021e16dc43a824d00c60cbc0b98e611d350cbe0fa824d0832176c52685cd1c1e26bc022832f0cbe020a197c32f03eb093403185db06be173470785b50af2160c0bb816502ce1e9453d8acd03ea278c2448479158614c424a88ea821f043c12680630832176c52685cd1c1e26bc02288830e7a020c3af835f0b6a15e42c1848902ea0dbc0f8473d849a018c52685cd1c1e26bc2f886b90c0a045c04f89e30e7a) (ReplayFast.packedGroup 6 0x255c4a58d9d053620fa08cc119059623ac262411994ae277414d88828223043c03d835f0b6e058c0b8811102320ec471c8053002a00c410283d10596114c2db849506de28d44d0853102661d72262c5b50b6e208c40f853106dd0f464c78a2107a22a2208cc00d0b7a16ec6ce8979129e114c4ad8e8902b60f444a2411182e2058c087807b06be16f42dd85b9023217c42628e890806056c3af8110898b131443a8605892a21b22f8c5850af221c208cc5bb09ba00342da8d9d1209043e03d80570b0a15e472b854f021e299c57e8049048a046415989eb079e174e2db8a6115050f3e14d81f58b6e0b2c414411995ee0d7c0b1817110be0f3c04185ef0d6e19cc21283a515f1043e2a785b714c2043a088cec30222044c3aa410f8b0a15e408782b30aa6142c2a78e5700f6015c32881f502ce046420782cb0ba6276c5348a1f008e027c2048095010617c435c8605022a04bc2fac2511395174e0b3800d0ba60a6c14a894b03c627822e9c1870092154c2858e570b7616d42dc85b70222208c40f81c707fa0f1c30f803d0d2217dc041893110a9103e0b38057150a288452b89dd08120254024829b081d04662de85bb0b7216dc201815b0ba60b2c08885e9053629a450f8119131917a62db89d713da04644c245d3950a288452b898f13ba0f8c099829b0e9507d62c28579021e0acc72b807b06be00342dd85b90b063b0c6ce81f510fa0b2c08883fd075e0c442418378821f153c2db8a6102e2395c0b1807b06be015c328810f098a3bac5368187009205c40b185530a16395c7718a3510d22c12262c5bb09ba16d40fa8904823304cc1f18758822316d42db8823103e0f1440e410f82e216142bc82ab03c600346ce845312b501ee02b8e291c2a17743ec807b158629740478ac11cea0c3c289810f13c6027c088853114f60f044f88a45005200442e786b90be219740418e1b010e1e92088c10f13c616142bc82b314ba38540478ac10a2600344b285810a5a2122087ca5d1c2a023c56085130af2160429685bd0b7616d4069816314a6289c24a85f50a6229ec1e08e890266056c3bb407b8af238542c0852d0b0a043c5338aff1caa195c70a8aff1caa15e42c0852d0b7a16ec2da816300f6243c165811315061e34744815a821f38543ec85790b0214b42ee8e2900ae16f42dd85850b6e1314159811902ce17a408781ed13e23a24100820502b6081c0c081110cbe29944ed8a1f078628f4187809f026600a404380110ba6018232fc29b13d2275c4c28513010e3b72088c1111c9a3944088c5b50b6e208441d81130e9d043e2bc85810a5a16dc32f810f14ca295c53882cb0a6204422f4c5790b0214b42de85bb0b6a16dc53a89f915ea0a6c58c8511104220ec74781131d12056c3a741198b0a15e426282b31c2a0462262c5791c2a1604296858502e213140f182ab1d8612545368ab7052a17a232bc2b30cae27aa087c29b021e0b2c4ee465f8b6e197c151c2cb05450a9e006895b05960a9a41ac5b90aba214443e841a823323ac2bc85810a5a16d408c8a7514ca29b453884950a1a20ea08cc5830af212242da85e9107620d4728811915e917a624a8b151ca22132262c5790b0214b400685b512ae26044b58d9d0989174e2e985e891730f8c45c490d9c7e0192475cec310fb125420c829b14d9212643e8848821f16dc14d89e913f2199408742a7801a16dc4ab894b054e2602441c5b503ea20fa32fc5810af22a04296865f109921f614c81e3154d131e2c28579056600342da85b712ae252c4b28d9d098d21b62dd84dd10d921d62108b1490db16d42db82cb10d921c60f182aa90d3025476e485f95ee0254517485d958a02545134855801a253c04a89728ca31944120823f14b919463288a7a8ebf0a4c0068ec31b3a078c3ab849514da0a5455b475794ce0a54557473d9cce152a39bc4111d5e2b02332c66513f11b5654c8a770a622a8a354c42d0ac91a3e75b8a3f14ed19d62b2854a8cb715e42c0835f0a5a197c32d46658a62277232fca8f0a26295a32dca5713ba195e14d884c8ca3091452b45f99bf6177a2faca5d011e16d42c085790a5a2b04289890a8bb7381432e45d584161ea22e6ce111545131e165829b103d1316289890e883f16e4712441b8b6a244a207ce1301050f4609986d4879f16d420684091c3d0f3602280830bde1adc2ef804f00063b721e1ca571d1226321e0c9951d1229ea1b3c55909c10cbe2da83dc860316ec2dc805d07c6100c2db885e854f0a6c151c5311045090e54b816705fe28b210fc42b0ac907c611d824514b10446286887c821f144c43e408f83e22b3203dcaff0b0215e42db852d1caa220203cc2a70a51018e2c085791c1e3822006ca4d001a023c042809100c6280c4c38a111bea395c7014063801a0244042808f0b9a16d42db806302ca059c03c85d500f6043c088821f15922bec58a82cb1dbd087e03d85b50b6e21d408885cd001a023c0488079021e01ec04285d500c6059c0b281630b6a15e42c182cb13c62b3456185310906397c56341118b9a01ec031816702c6383c2da89dd151204444778475150d0446031816702c615e42c18482821f153c7578a970ab22b9a03dc00d010a024403c85d500c6059c0b281630b9a383c2bc85b70b0609340fa821f059601ec57d848315f211d4435407b80c6)))) (q (q (ReplayFast.packedGroup 6 0x297402b8ac9082612540318aa70b0a15e415584950ae216d42d782bb1079018e00689650ae216042dc85b703c20a8c1538abf0a0e0dbc031820507620f0e00a805286df291454985bd0b6a16e453d822d04121efc27c8aca854f00dc6c842a3952600344b281e1148a060c11c80490b722b1404b8edd0a1619d20fcc10f00f6289c1838a9283e707cc56441119d7a3b72087c11102ce043c03d81f915fe299c2c085790b720a8a0fcc111021e01ec15381f314da16042bc85b90abe14940fc8b1283e716e40f942a78b0a15e458a84951d86058c15942a38abe149457e81f98a1e24da0f9c55f092a106a0e0c2090f51044603d811900f6043c2c285790b6e04440b882b31d86070410081750606287c4eb829b109e0f144148ec302261d54035882e838316142bc82b30b6e070417f8a1f144228ec4eb829b0545070636a884e822301ec08781c114b2288c2e68a9f009204420e0c07b021e0bfc2da85b9146a12542af891282f701240e041758b7a16e42db8dff040104460f88057092a05ec766410f8b7201ec08785b7040a044400e85850b0215e42c1816302ce154c2a782b302ea159429484831b1905d60b3800d1b3a3b0a088c07b0b72043c2db8205002a16042bc85530a9e05d40fc811082eb005400685810af216e40fc895e821f01ec2c28579021e299c541811902c60acc1e789ea82332a6417f8a2e821f153c2a9807b0b0a16042bc85b903e6058c0b382b3021e046415384c68233059c7758a88821f01ec08c8175098e0dbc08741198b7a16e411885850af20acc00685b512b629dc52b8a8913ba125414d81190f3a07842fd41f38a9e154c03d85810af216e40f981f5054f00c40fcc5651c8a14a20f9c5bd00f616142bc85530a9e0a9c0b882b31d86142c0f880570b76056c04582cb078607cc17f8a1e83e7012471181870092187c30d86910d6617dc31281f903e60f1c10585d101050f0e2c28579056616dc52c8a231d2213144c842a780f616e4153856486e7025c206808282eb0b2c03d81f100ae16f42da85b90b6e08c41b98175041602243d486d10f5612541e38a6d0106061c7244373801a16d42db8d9d0baa25121b7c2cb0b6a059c00685bd0b7216dc2c1895f153e125408c81e1045a29043d4820d132200c403887c100a636446f289b9152a2a7422a88608223003408842a780f607d4126808b05960dcc1b780310ae216d42c085b90b6e046417f8d9103c2141c5158a1d054e28e21b9c0310ae216d42c085b90b6e2a7c24a81191b22078454a850714822a84153c4f910dd09362de85bb0b7208c40ad808b05960934153836f892a0c0617f8a34854f16d42db87a905fe082c4c4424d8b6a16dc5118991153e04cc24a875a83eb00344af811185fe253a087c5bd0b7616d42dc85b70462100c08782cb02ea044454d8b05041612543d441758b7a16e411885b50b6e26444d084950f5217ec0f081198b0a15e41558ec2822316d42db83e30f4e216c1058495153d043e2da898f15122a1424a88b881173b9c53b407b8b0a15e42db858300f6281c50789ff00b60124122808b1bfa286c4f88e89040210544fe8987040e00a4087890d010e3b1c4fd84c302c60acc4ea8a1309060a6c23a8838821f00344a683df07ca0f8c5058a1107660944219408b93fe09140248a0f00b616dc72b85531422142c204808b1d1208144c381810231022e5078e57142210242a9850b1c2a27fc006894d0b0a16042c1810f011602544c389fb00620a9c0b18300821f09140248ea480f700342c085790b6e015c03d810f12ca29740248e7502221f640478e6902ea29ec1e08205003a14945658d930a1e04645624175821e04440478a5d158600344b2807b0b0a16042bc853102ea0acc4f185251596078c287878b154d05d60478a5d06be16d42c0857902e209342928acb0a1e242a088c5b70a9e29840878ac31cae2b1420485530a16297473a804900ae1944088816710ba3b72088c651021e04442a9850b1cae2b1452e8ac3001a259403d85850b02160c0ba81f5132a00c41538301829a014c0ef80ad06e6065c00f42a78a9e395c2fa41f5881239d402480570233022c76e4111821e2b0c72b8ac50812153c2a9850b00ae16dc0b1885d14c2297473a80490ca23b72087c5850b0215e4087811114ce2bfc08c82b313d60a6c0fa852515fa143c2e9884a82330444006896f0b7a16ec0b185f1145e04641658a831d1226740ad81e302661d5c3aa4119801a25bc2db882903c61d5a088c10f0fb201ec2de85bb0b0a16042bc85b702220acc08c8167054e27c4744820502b6007418083d100ae00342da8957129626044a78953128a012414d8415005204cc04387511c860f143a64301854e16f42dd811902ce3a240ad81ed0b0a15e408882b3021e16e4201855d10a20dbc2f4829b14d20c041e1436f8b7a16ec0ad879302263b0a153c11902ce16142bc81110566043c3ec807b054e0dbc1d8840f0c6300c4029440f8b0a15e415985bd0b76056c20782cb0c62195e298884e8c6316dc53a8a3b134a27e414d84c582661d22207ca57131e2774510829b02661d521b7c5b706de0b2c31885b90aba16dc53a89f9053620921b7ca8f14ae103c2878a8c823316142bc81110566043c03d835f0b0216dc08c8205003a20d41b783d18a4a364a1b7c00d0b6a) (q (ReplayFast.packedGroup 6 0x16142bc82b300b6043411e81f11d860f1c1e483c503e605d45118a1f143a0a6c7658e270c3e1a442fb85d90106022475a809b005505d60f88169030205d472e82ff03e905d620f817505fe26445208a77041a00a448641f581c226e20f9c16913ae0bfc4ef4111801a25940b081f480f7018c086800d00f639cc0ec896502c201ec707800d12de256c08885311301070600d835a805700ac008411180b6383c7578e571d7a0a8a03dc06302c201ea087c5b7040901ee03181690302043411e800d021e37a44b28ac314ba289c02d81e303be2a9c5228acb0532060c08881ed1bee0f0412880870e7a1f640478e6900f5044602d8a5d0ca229ec2eb85310c3e023c3488e570bee2b1442e8ed2821f018c08681690b0a15e4159823d0b7a16ec2b885b50b6e044412181e303be0a240878e89040a0064096815f052a16ec2dc8403038207dc761410f8ae2018c0b485850af20acc08881e303e616f40ef8289021e090412180a3052b16ec2b88583054e119c06642418486043411e816900a60ec414a8665048214c44e980e515790a5655789eb01ca271a126c0a3003d090e01985bd0b7616d42db8a328483196c54041f380c605a42c285790566044472b81e303be1cf41288df7021f018c0b485850af20acc328810f038328bc17e8aae821f16042c281971d8605a40c0810d047a16ec2dc805b078e0f241e2810f038207cc417840307fa39740188241030e175c30f86910bee17640298333003e02640088243135600ac50e42439cca03ac55942419366039452d41f7878a070441781f3852e0a6c52d41c193ae0bf44f04181808e01244ed4111821a08f40b4800d0b6a255c4b7894f12960124122805b0536022c4c084150a62256c6fb89f11d12081c4a98945010e00a448683c5107d022e02d8049001a16dc72b897310aa102404185f30d66186c75e81c70302061c102895a80c70034031808b140e25340888a0303b639da088c08b00c600340ec894c8117018c707800d0b7a15c42da85790b72022c0888965158629ec0e08a9303b607542d68a45045a08243e1849502ce2b220e0c00d0529044604580630ae215e408881f30382076c2d6824102ce07da120ca9905f62aba0fbc2cb048207dc17d8ab684832a7c0fbc49503ed07060f982cb0222022c0318e0f001a257c12081c103a60bec4b141c1801a257c2de85b50b7216dc4a9822d038109060068da683e7018c7078111001a256c53b81db05f629e2088c063011604440ec82cb001a15c42bc81d70b5a07cc0fbc5b50b6e21ca0f9c1671b3904460318e0f001a07644ad408b80c6383c4d781f301162b0c53d8111011e14c47078a7b152600344b285bd0b7207542af8a45045a08243e841119526289c049800d12ca383c3478eaf0e6e2b0402581d512ed022e0f981190b7a07cc0318e0f0b7207d40fb8241011604441d881d50abe08b4219840f0b7616e418084050cae07346cb411180c607cc2de81f503ee090404582cb049a383c34785bb0ae216d42c285790b72160c2ee833f03b607540888289045a01c471d83fb02b20dbc2138467048603321b7c5bd00c607cc707868f03ea07dc04585dd067e16e40ea822d081d0cfe70789af03b6075420d83d086032a8c17f8a3a8117383c045424183ee018c0f985bd03ea383c34785b90482022c165824d03b607541168301079e0dbc19f43cf88121054584436f8b7616e4038893107f90cfe0318e0f03e6022c16585bb0b6a16e42db8403067e1c0c38283c50df90cfe0318e0f03e607d40ea808b0d1e26bc1e843018b0a16f42b882890b7208b412689af0bba106c1e885bd0b7616d42bc85b90b0601c471d83fd02b238e419f80cd09c2090e05083ce8483022c3028301153d07de03181f30b7a07d4707868f135e16e475782410a9e07dc04582cb049a076c0ea822d0836090c1b783d187a2107c51180891311107e049808713210dbe1b7807084871044121441b8096385c54b440f9c7238ea1e8c0830bde1adc2f283d1144629044c881330052083403043d18bf63882126c5bb0b6a16e42db8033006238dc01b8983080a1d6c3ae83c50eb107de2a785531c1e093402e81cd1d86125418081f686df38ec2148e388483107c0f9c063001a0a54031800d03e6090403181d906dd0f3e24284d086e70dd4242436f9c1e00344c0842112b50906031800d052a018c7578e571c1e26bc1b78a8315ee217c5718afd0482012c205838f1b3d0dbe03185530a163abc72b8e0f135e0764151c00d12b621544b9896b12fa0904204804b061e0e3c717429583b225920f9c1d912dd04460888a3505fa2ada088c49508a6043e51082fd14f1018e087816700c501ee2878edc80c7018c4ff8049141e016c03d8a0703e2280c50a811103e639dc006894d0ae216042dc81e1054e27f42af8a190a06282c27c892c83e7283c02d8a03047a16e42b08a110836025c1b983c50bde1adc33984228223280c50381f3022239da0fcc163090504464ff8a03142a3874006894d03e207844fe81110112261c018805307623852088c183022107ce50a8e1d140e27fc02481f1140600344a685b91422025c1b985f30d66186c0f981e113fa15940c18edd0a16152a0f9c9ff140e281414a8e6a821f018c03d8eba80c701ec0878ac303f2059c0f9816700c50446024811080c7) (ReplayFast.packedGroup 6 0x21a61c083b890c311141ab485f8b420b0c6ec485d8656216e27384fa90ab169c241484f89761372425c44309aa058418248498b8e171441ec15b02b200e4038483b89d60b6241ac52f09ca13ec1f4882988a61a6a412c5a708fd208e19b8349003d20860a08ddb08b9070600981c0903f00f403a44fd89ce13f434fc69f0d392076059877a8fb3154c2b147d1884e13823e1c3cf08aa115a3dfc455079d1eae29c85ca8eb71d6c31f47a989fa1e9e20d863c8f4b095c05882748f3b095c13a43738b460dca3c6c4b70ced1e2e27384fc853b166c14e477b8876123422c477789ce07bc3afc3c50a6d1d7613a846f0d0104de210864a826304dc0988c11026a2f3209bc137192d1d6e22a84588eb3112417e4137981604dc5e24131826204cc5d347578b3e37623aac03d00e11d460c981950b191d3e1228e32806b00d4029474d86e2007a312c4bb088218923a5c4e709fd0f8e1f183e117511d2633d86a08e7b2ec40788b968e733234647850f18e11cde1048e808bdb082c2f64719807e03322f6c0610bda3a0237ec0290df9026e04d809f17311c16021801e8e0713c42d2858c8dfb0f8c10780650bce093a30fc25d05d60a2a160c5a1058237621f7c05f07de187c09f46d589ca13f2368c4bb09b51af625b85ca8d7312dc14946b78b423762068c4490609032e068801301951ad622182928d670c641bd46b18c763682357c5791ba915a613b856909fd1ab629c8564834b13bc0d2833e86bb197c1f6435386a6005c1ae46ab9baa1a8e2bd833e8d3f11bc13946998962110c199469788860a420dac1b5051d1a4e2d382ac8d23110414a468f868a0a5a345c16709b119fe21684e0862b161c19f82d900860c541aa467788820cca33ac25d051919ce20c86288cdf377c6d0466d883a1362332c67b0c91198625a865c8cbf1064334465d824e0c1232dc3451b991966277801e8caf13bc276801e8cab110c170465385ca172a328c0c3051d193e05b813e8c8b11b410946418362090a305c6470c1518ce12c82d08c5f016c02c862b89ce14da312c0c30665188e21e849a8c3f107c3074007809219847168df31c66001c0bd461b8b8e17241fe461589660bf2309c03d00dd18461ec83dd0626368a2fcc3690bf20112302c03100dd180e2a184048c0316340c6801f09da06ea2fdc449095e1324170451b862211f41bc40d788ea035a28ac5150a3616322fbc4f50b1917d62e3855c8be712fc2e5431d863a0c6c2c645f185d6090a2f7c4b907f917a615883548bcb110414944978ab215421b6c43d092d070e1b681c28bbb097412145d98ab6172a2ebc4e509fd175606480d1014a090a2e9c4411bc90db6715836c8ba3096416645cf86220d522e6c01d06ad16c62c785ca8b5f08e42878db702f516b618883808b5712f42e54571831a06ea2b6c5950b1e0b1a117c3c90c6d08ae11785c70455152e0538de48a1310a42b24229807608a40a8c15100d902a600c80a9051606ea283c31106ad1416188835885630c5c18a858c85530aa42bf82b08a07012476e400580960012240c4810905140602c8e82898f130c38c44c58826386a256c58f1b59013e1d38db2808b0114027411580ae04520dfc049037d019602a80648237015c08d436b80960daa1b4c04b06d1018602a806086db012c1b641c38092070a0e2c0490389035e02380d68797016c1e540838b1e020a255c6b50d5d12a635a8644894f1ad434b44a58caa193a237c6550c8111b632a862e88d7195430944698caa1802233c6930d151156349867e88a71a4c33744238d261842210c6ab0d45107e355866c88371aac34c43c98d7a0f2220cc6bd0d3d103e329867680231ae400844098d7219621e8c6b90c290f3e358856c87931ab42b640118b9e00421e3c03d1d810f062cf8de286df163c2d8435b807e370219fc5910a050a362ca828c851f165414742db8b6e0b6a199c59308d10c162da84a6860316d425442fd8b6a12aa170c5b509490b662c88500854b164428442a38b22141214cc5910a0d0a5e2c9846e852b164c23542938b26119a148c59308d90a2e2ca828a8513165414842438b2a0a22120c5b705c108f62db82d883ef16d42564063877e018a0fac59d1ba907ce2ca8dae83e30c641bc400d801a25ba0e3c00d12c50606006895e82eb00344ad4157801a253a0aac00d128904660068964822f00344be41118426023e31e808b8d5618aa043c1570b920552041c59f0b5501ee041862280c700ac0b5802b0b6e0be401585850af238640f1829300c600ac0b9800d0b6a3674488406380c600ac0b9816500b601ec4f88e891bee081c0f1800d129a253c6ce8953128a027c0148133010e018408b85e50d6e180a03dc02b02ca078c006895712b608fc298808b1301018e015817302ca0a940c085b513b627544eb8ed113e61064209807b00c6244203dc02b054a05cc4ea841902ca275c2de85bb0b6a3a240ad898502661dea031c05b13ba199411f8e570aa627b428580950e72071a015c06302c200ac03d808f144e2a9c1828a92811f01ec015808f05fe0bec512408f94460bf4548402b80c60584031807b00560464561402b8222076c0f081610055020e35c8633049d00ae0b4818100b600ac52e8a2715262b2c52282390126060c0b68ac91c9e3b74285850f0aa6023a015c1690302))) (q (q (ReplayFast.packedGroup 6 0x131409487bb094a05ac0b4810d110a239c3c985450c6602dc1548649056a1ac22a2c88510a2239c3c982590c660adc2a2460f8b1e25022a2c0b70c9218ec13a450989561a82263c42b09b113162598819094b10ac0b084dc85a312cc2da812905a216442e58219043a24842b283f105490b460b587bb02d204340f683bf05a2247448c84e70a6e1a9c252863310ed128e128824e85a31f94404880b09ce14dc35384a505a2095412d87dd056616844064467816e117c6ed813a884b0054102423b8b22172a000c23b000102a605080a8881f0ca441a404980921d3a032c02900c90046024801087d7260c4c342f5896e212a16bc59310dd093e29d8508848f034c263404b80961312113c05700b6283c02c8617140101fe2da85b7025a006c1ee816b005501de398807700fe015402d853d00b22fa4127805500b2016c5f4853d0322269c02b8bc7044e2fec5fc850f048e08040b4816b0c3a0b245df8bf11d2e0a6c17a424f9b862f72113c53d00ae015402d8bc700b22fa42ab820105ae05843bd407f8dc6119c316864507be171402b805b0da601fc36c85450dae183c32586890c521c1c11386c9028a1c3c38f83db0c460c4c18f82930e29089e02b8055027e02dc057871507b20f5c2218313052101fe03b805900aa015c2e286e30c8a0f7c23386d300fe05145e1812107b105161ec83d7003a0c7c32e820280ff01fc371864507be1c4c03b86e308ce1b4c32283df0289088e0f18562828b015402c8057178614e42e283d907ae128c00e801b062606ec5f38bd717d6031c27c8ba105221d0a03fc6e308ce1b4c32283df00fb07fc00e83d680ef1b8c233871d0c5a01dc32283df00e200e4018807300ae016c02c870d193a2d8c614814501ea32e203bc64500ee01fc03e805b00aa016410385410a7a089c111872b1a0618bc352824f08a618d41f683eb081e0ca4212471d8dc6119c32283df0da601c4389c01707ad1c3e2e385c50dd7049c182858b1b691b4e316864500b601542a0853d0e5618bc352845307d6107424c87248c5b191402d805500b21cbc36985390e52066c109862d08a60fac20e84990e4518a602b80590c6512662e284d888cf1b8c32285c500ae016c02a80590986119c39786d30a721ca40cd82130c5218b46eb845309320fb438e8325065a1ad438944678dd6119c02b805b00b205b464e44678dc6191426184670dd61c3c4f1c05500b6015c0b68bc68ef7016c02a8bf117da0bfc5e8470f8c8a1c361ef80710e1700540ff46eb8dc61914261846707be015c02a805907ae0f6400e8017094207fc0388bc28daf016c02a80590116107c210821307da14dc0cc832509c60a8a233c5c500ae016c02a85410a7a1cac31786a508a6119c1f68499064a0cb438f86b50e291b4e397853d0dad19ce0cd82128c8b191429c853f0e1d1916322870b0a761caa322c05500b21bac339853b0e5e1b64317819b0c8a1a9a339c6eb00aa0164369819b0e1a084c339862e8dd714f42a1870e8dcf02d43bd46e38dda1bac29c86e90c5e1a94229805b00aa14ec37083ed0a7a1b3402c86a708da1b8c27c82128dc714e437486eb0c5e1a8425384e70a761b8427d86a508ce171402b805b064a0cb437186e7052527862be8dd48dcf10e4221849b0dcd277e2c48528800b097c17182da8007000c00249db9a5e34dc2988d0693b30cb43a549d7896e0cca4c0c0ff164525be4b78db8809f25bc5c8804f172525be4c0896e93ab169c23e82ae93a7110c18249cb8b1a0ac44e3c4f3003d25de25d82ed12ed06260c481ce938b30ac59481df1835270659980ef180926f602b809f1bf126e624688d6936712f414849af887a115a4d5c61902f5269e02a805b17c526962be858b056526860ee833e933f0e8c567499d8966100a008c059030e00424cdc5a70565265e25f867680cb083c0324995830606fa4c9c1ef1b012646340846f04f126361c9839f16f926260b2802a930f261c6af83ab1ac1261e1d083a31add26164c18ae907422b3a4c1c38b072e0e546b34981872a0e5c1c88d7892fb143c123497997120e1c5c149778a7a172a4b9cb8717020e245c9406392ea0e4c4b4400d80c60032141c2830b9525be4b783a7075235ba4b7cd6b075635b24b5c4eb067d14ae2c3857b0909149e295857b0a4d0f2e0748c04861f0c3c1e545f98a760f5a001c00f000617e24b2c53905b1258e27284fa92bf15042e5495b99fa11dc63a4957967203cc5a4495381d62c8a4a7c0e1167525364a6810101d203d45ff494d929a303c0778bfc929b038c07d8c6292972cfc0708b30928b251467f8cfb0a1a34024a2c9451ae6143c6ba49458a22144c6be49318c7209d2492c0e901ea300a488c2e30b95243625a85ca921702d46d0863f08aa1dea313c4eb0a510016002817a8c13161c2c581968c0f08140ff82650bdb0b9416d42478306091c0bd45eb819a031c280c4bf0525018600b801d1b060a52005c31307a90006165820b00c20454000800b0bd9018630486070c4e17ac280800300c123ae1738d888237125408d42f584920bd22f6c2370bd922e6190858c910701041dd835690fb086c0c8c19103fd21d619083d690e705f4427487188421a223b6c3bf0a651d0e3a180b1016a1db23a1c74301661ff2342c6850279208602f882090df1104436c5a70b19) (ReplayFast.packedGroup 6 0x14ec29e83bf0cb20fb43c8853b0b8a205c212843908ae231a21cc5391251109629e87d487db01f429e853b0cb20efc1f684250db210e40cd832d13b219b434d845307d2107424c8784887301f429e853b0cb214e421c87888e1f1d7422f443980fa17141f684250db20efc02f8439064e14e4451846712311b6603e853d0a7619643b483ed084a01f429d85391182066c336832b1116119c45e466d816e15ac3a5466b816a19a6389869a884b01f4212853d03ea1f6a212c4250cd214f43e7853d0b8a0efc3e484670f6219b420746698a7614f43d944258a7214f43e643ed80fa14f429d86590e8e0efc03e853d0a7214ec32c86d90cd62044387832d09ce017c1f68669083214cc2a3853b098a206c43a84248cd71c3c3948747065a017c1f6880f0cd6119c253877a8e5314e4408470f8a761fe236cc07d0a7a1e6232cc5c5028a1c3a233c5c508cd131e0ee85648793095c2cc83c8842f0a9419f834f0cb101f610b807d0966131c46c43418f4e09e210bc07d0966085c36c83410fba0b9c2598127060a161c2c58dc505b60a641fb816502b518062c48dc4868301f425984c70b6e085c03e84b30e1a1b641a08923101e020c44f80b711e6217c21d848b0eb61ca21a0c34108520b642c486008e9f112441246018b220d0420382d9054a161c2bd803b0c011b6603e84b30e9e1b643eec4c70f091b662db82e7024e1b623a7c07d09661d3c263891c8e9f085c03e874f09660efc3ee88099012202c0cd84c70e7f139c05b87290c7a106c210874b0a660cac2a3873f113d202e26387c89013217c32e47dd89661f723f2c75d0dcd1f76263891888d30354340846902111efe2c582408ef720543f8852f10b91dd6215855c8e9f12cc263880e8e7f10a42ae46eb84ae0adc139469f84ae0adc0cd82728cf70cb4338c19b09ca095c15b869f09fd14261f6882909fd115e196805f08710b4e1f6882910b501f603e867105a61dc43bd845680eb00ec03a445785a6085c03e88010ce222c447487b911ba017c0cd84c507ae007400b831f00ea06ec2848be117b623442398bde85a701f433882d30f221dec10b807d0ce20b4c3a3873f0ed213143ca878903360cb41eb89d9003a005c18f83130d3606ec2848cdf19c211543ba843b08e6115a338c4b505ce1baa169c77b042e0b4c40b83bf118e1f5402f8929065a10e4257891c8c0f12bc2d84303863e22e2169c77b05a60efc3a78303095e22f402f860712310c0e16983bf042e1d3c05b812f0e1a0c0c02f860708720c9c451891908cf10b426c4303898a2324460819b07ae007400b831f0a12033c0dd88b5183a308c2398c2085a7085c16984af0f910b4e3a7870d042e1ecc05b812f098a16dc3ed87cd0b620cb41eb8017063e0c4c06783050a123104624810d05a61ef42398c3b0606119a21cc0b707da19ac338867b08d611743278439021a0c12303c19b065a181a3a7c74f0ef718bc1eb474f8e9e12bc407474f842e16dc09784c5077e206c40785b11022139c3fc832d0f32017c1f6866b0cd2129c20c84fb0a66151c2fa8073085a0f5c1a9832117e6109428688148e87017c1f6472f885a157236cc3050cf315d42e543f984ae09da03ec07d042f0b9433c83f9042e0f5c00b806f0db11cae05b87948ad71a6c34e846f08aa15ac13b4723845a08c438fc03b00dd15ae2b5845c8e27115422f460793b220a41f642178cf2085c303858f0e262362303c3d7063e235c257871e842f19e41fc82e50b6e1c8c2c785b10e26127410b891d101e1e1405b83bf03da246431586a10c76181c394c4a51081181e0fd82f70c0d1c9619084f48e47248c25787130aea1c7e09483048e3b19b41f442178e3a379c10b8875067d1c7627582d90e2b0c4c1eb4713895e194a386c45102560c12353c2510ac9131618c83d687f312d409384c48243048417283f905ca1a9a1fcc3f90db119e617285b7096619e2383c2df02d608f236cc2510461194e2db86528ac309442b046d78176007a126c29306660c4c12646d386260a4a358c0a3018d12ae0b084da8243048425546a78b6e19e62e5858f0cbb131c49144ab918612ac17285b711b212e42d888e889570b942db84ab1282163c2e584b9124112ae17281ed0cba12ac274c4b9098d12ae48e8923077e020c48288f3087a07d448d84e90b2e14dc35084ab04ae217c420465d8b6e203c25c85b11035191600d8017019918d6225801e8c67115434d462f86420c4c16c46238b0e15ec23f4545835a0a92284c59f08fd10962ce8522809f25bc0274221887a188c33c8456831710ac308412183160484259822085a318cc6ef8e588443362c182418b89660b4418285750316239c2da84b30b96086410f88d883170b442a287bb09660c142c3857d0aea10e406883d3077e18d432282210a9e1094102818b05320c941a083790a5a240444288ab126e09646e584e90b2e1efa212c1ed110a240449682590a4a139c49b85370b2e1422110c4b30b6a0884102818b0b96086431742218b6a12cc3dd83d30b960864110842508520de4704855e8c8b206425985b50b96086410f880e8c6b0b442598305096616d448e85750b96086410f893c8c5f15941f882988c5b109c26c461d856a3762212c407049e10941ac45458966131618285750b6a194a252c2b70f390b4616884b303da)) (q (ReplayFast.packedGroup 6 0x28ae1b18902944f14e419f4a2582da05cc16d486d85e61f8a41dc44910d906f64f6883a82eb37dc0de820b02e9270612f828a91db270407d80e5168122ce47688b311f9288e0ad815f143a028c0b5804100562886189801e8797288460b83cb166528860708b4101ea31a2070c0e101c62d3a50ec01d02d60cbe197802a935f28743ed44b5910e0bcc4294125896a114409289ae940716dc1738a0293ff27fc61f4a1f8b4a283c2c64a1d927e07bc4434a1b871e0ea45b34a19867e162427684ef051e285605c801e94270984131801e941f099c5074a11807a394a507c269003d235e6888d55059632a242ec85d11ad0aae70c82aa941b030c1444a0b8b4e1134134858c940f12fc6c1801f01760cca502c44b06f5266e0b984d102e2266a501c5cb0976248a500c2bd103527fe64280e316f127f60208355019a097415849fb82e20aa24fcc4bb0b61029605280a70b19180e260860293ef12ec2e549eb90be250247fc9eb0922123444a48e591ca123447f49f3885605f427049f1892222b24f6c5a30a4927ae467848f111d27a6242817108fd279e1c5810a823f048c0be81230976047c26d49d98afa0a4a4e3c9e113ad069e0d38d84935f0f5c17e49a786220df23f0c2bd0fc1261e27385328fc30aec3f049358a5e24d24c1cd8313ad22ce1e288b292df1804121491d865a2472439c32d11911f7643989ae85870b0c3ab411f85ce047c3ee49298a7610ac3e8c6111b5518b625d862d02ce1f4248ec32b111121c625f83328d1321c46c242738d1209ca475c3770a45238e2c3889f888a2022449c5a30b1a204627889c68cc313cc0e585288c670ce41484601834206bc00f41238246248a117c53b080d069e0d3874a8443095c15c8600828b18cc4ec41238246246404182210cc2051448e885f045d1a263d3874a8443020c12f82e70d12247412f866105ce204447988d9091a0882439c6330e951a26061868890230b9c09388108cc30b9c2db84c10cc22482408c25f058a238a110c905117a088446c422f920a1f24273884111e6203c0cd8257087e166c11786ea901712fc2f247d5858a3762330c53b0b61084e2738534811f066c109808f04f10516330858b0289198609382e70fba19820a2c12705ce05123d9c46d0d391b5631c85fe8d130b1414546878a5e1b52212c3c507d108861e2832d135e088433e810d084210946da41a79bae1a52091c9230faa204417385b7123a248446c8539101612d4482843d117a0f1409181a7021a3614344841f10e60fa420e86ab098f131c2d941a78246248417381a70afe1ecc6ec4123923a16dc1738921101612d448287d5117a217c40888d90246224c086843d1b0a1a1c31d880f124214e435581990dd62102449c1a70afe37523d9c5390faa0b9c3d9833f03ba10c42b2482980720332135c491091a224a0a2cdb50fba12d40a28300834f14e444f40ab8156037a091c2e704be06e4414853904d6259419f8123034d238e6e28242837302fc0dc828e8fcb00f40ae43498afe3762151c3490545180605a87e484d714e444f860104d609b441148c18b462302463c53912d5230e29c82a491830dd429448b9802a00741aa48b1806e079244fc7b31b8a0cfa445c1b3054921ce45e8327113d20a627784ed105121be27781a305312176248889c90b7058c6cc47b38b1213bc3d9484b902e08f241ac83511ad20ee1bc8526906b227424588f090530b9c40b801f02461eca40bc26b04da007a40ac3dd08091eae2c887aa902312fc17385910b6e172c29c8920901714e42d8460185b21804152480986f214a23eec17305b91f562c8853f0e251e4619082d88da714f4329424d8b6e1e4203ec07d049a0f6425e83dd063e1b4a126c07d088612c412686d307ad093612681f50a7601f425885930b6e172c3ea86b589621ad23eac3f10beb154c2fa47cf86960a4a126c07d049a248c25b843909b11f362d284f30b191ece0ff8db48f23099416b4789874a0e7c1c98d5c8ef712c422182930d321d6e189804106ad197627781a3067d126629c883a88cf168c2c6434186821d2a126c07d049a12c432e424d80fa110c258830507ae007400b824c831712c42218121808600fc148407d8242119c3ad818b00fa16dc29d849911b10486233853b02411da629c855c8ebb14e431783da8eb7062c474473f84ca09021f9c25104690fb621e843b11d9062e03e818b0a760f620c5c07d0b6e0fb42c783f30872119c25c865303150fce1f6858f07e6119c3c287138b6e23aa1f6c07d07da248c21c83d909721c4c26e472990e61e52389c3dd0c22005c0be806c8cdb010c1ac43f387da0fcc03e85b7127e247424cc18b087310ac1ec418b83160f621f9c07d0932119c1f6843900fa16dc1df866d07e610ac40489188cdb0efc3368713031712e40c584dc8e2724643e4819b10be1cfa336c9230972136232cc05f0281126631783dc87db01f409083d8831712e42d883dd07da062a21cc07d0b6e119c090881b0872203a233c07d07b1115e2b785730a4510e61ee818b097210ac26e85b107db005c0a8407d87da238c03e853d0a7619641f68771087201f41f683bf08ae139c24c819b0cda017c284832908cd1b6615a85b288cf236423388908cdb14ec45844998a7a1ee222bc53911b910e61f68800884b07b431543ed80fa) (ReplayFast.packedGroup 6 0x2e5c5d9829b0136035c2fe8df3132a2e740f08ba503be0bec5d140d781ae2ec2382c2b10e092b1e288817a893b15341eb83d9003a127410286d303fd2b161f88714935319bc4d44ac382e6136254eca9d17020e446b14a9d870a0e2c5c7405180a20ef253fc2431bc200fc06447f7857a1fda539c53d04a22a72440c88105e6213243dc84705e621ea3d6c7a305e61eb24abc957169e33140778c6892af255c078810718c51c1e07880fd02062ff2106c2e50e0d082e105820d04122ef2105cbb9041631ba260c0dd10a90f9e26083fc87c70f8c62243e187c231441f28bae87c30f9c1f08bac94c700e4067494d8082033a435c86b0a1e1444579486b94e614345314867807a29fa3b5c31306b11d8e05a80b30e8d1d863b0876b09221d8a3b0c48f091a1d8241cc83305e6219a300c86b05e620e20bac601051903de4a6817501ee2c9c0728b3895830e6c6b544678882119a55ec05f016e050222cc43d0166116255bc1b1118d1a3e25b868e86df0b141b74ab38afe16242914aaf998203a463e43c9887e0f22556c511171514fe29f8aad163a08245904aad841608345aa49df8afe277a2edcb9d09f22ea2025c04b0bb6046a29fcb1f16a6083c5b042178a7e085a551c53f05b10f0e0e6825103ca18c411583c3040916c629e85b0954305ac6da4a9f80de08ca54ec2e9035208b23d9c2150f6613fa54dc4c909b12a662df8564952f05943494a95952a02d42c7859510352a562c7859311d12a4e05a80b30e892a460c18a8f847205ea546c5bf0abd2a1e2ca858f101a16443e3819b122d140e0fc8502950b16442c98ad712e22b94540c0370a0929fe2c885930a0907e62b7857502ce07e2281c5c10a0529ee2c7892294f31dbc05a874494ef170453ac42d0d1619fa24fc59305da17ca18fc31f093e0f72538c16d05c10b7e0fd82de94db2d641ca8ce48b9b00542e64a69835a150419f47cf897a1f3a425c01d002a0b9c4254a67897e2702532c03100e129863c684b714bb01041494a5b841e02246db4a59897e0a422eec2bf0bb917be21585ee94af34742888cee94ab165414585bd0b19294e2d1866113e6007a27dc32909f529465288a5301da03ac5b64a5394a22cec0828b4094a3040c08080e918fd293600c80c6949712dc26d45d98bb210ca4a9c3ad1d7d0b3e0098a4a847f096c16740f781ee05dc4a6895302e9004611f80109497006c1ab426f803a006c13782b08a07133426d436980660332007c0df0026014a004c3190701001e00383690012003c28149ab82f21e12008c011135529262e385649483028406f4931816a24c251fc171090928e602181ba8d470b140d883490486171c3514a0385c60a3a4f9c4f106ee14a243ac58710ea0bf24e9c58b0afe120a4e0cd83052525ce2e483328d471a8c6ec486f889a12123aec4b113a504ee6e9813a8eab0b9c16d46d788e631ca301c06f046917d6035860283730bac0dc45458a821512032c08900c9034625780d0834b15040d2440185c6270203dc23900f50ffe20085c507fd17a612881a903d5178625b84e08b9f01046e380c888270ba40d4824288230b6432e882286cf0ba42e5434f8aa61572187c8ed186a2db40718c7e800714e400182eb03620cfc2c481b91431000e00184c113e6248a11dc3eb12e5084606d837b0909065e2098495061d051e29c834f1115000e29c865d0b22000c17681ad04a20a9419f82350b0216242bd84ed007a281c2f440038a7219740018125010a281a08ac5a5039a2022042c4ed067a0b62001c003010a126420887e0810b021449181470a72379c29c8071147e04520a3c7e1000500060448000825f0a9419f84ed06a9021629c888b007a01042e78922800714e432e8003024a021424c833d140d021604285391bcd049629c83511115021600184bf0a72021424c896b09d60cf40e88125124604bc404857d0666053c2708559037904be25f878d13da053c1b341258a7202144b581df03ba071c00184bf047502165018201010a049427781a30392099c0cb41258a72021408a800306a20cf436b8539010a045449187550b9d045615282d903a2077451c40878b1215ec1564085800612fc29c808505b2161c1494085810a06cc00181a3067a1b5c0428923036601c42e74085800614e4152833f06a213bc0e782c70047014c0f340038a72290424c8de70a72290416c857b0b120a940e881dd055614e452082d909da1264445800300460334050837b0a5623fa011c0030a72290416c85810b220c54445849909da248c4fb80710af6084447f85f506f6135423f40038a72290416c85810b22280c437888b09320a94276892313ee01c40ee81d103be080c01180cd024a1d741bd800280470be40978087028e34945b68d331a0a2fbc6908c35193e021401183a3008a0b2c04e81151c0a1782043c08702d205d2522c51d0b19290e21e845c94831d544918a3f9b8e28d42e7c17d042312ec10844118a7225ac27581cd147606cc2e740039a6634a46828bef16da34b46788411072e1444042823f000528f60b682fc947716942944a038b2214e45014a398b1215ec1554a3580820332519c165010d28c62778a26929f0814119421189b605b4043418183de0842068c4c901a105d64a68b49129e2ca20aac18102ea0552517c3d9005528b62db82e713ed))))) (q (q (q (ReplayFast.packedGroup 6 0xcca59dc58b13ad1a5e25886969657124c1ea4b299672039c5934b239ab633dc2888d4896430bb41164af995f2321a58fc3250d692c762a18234963702d42524b198a7a0d9a58ac47919252c4e57c8c8496230b8c39e47fd896e19fa3f2c0410fc91fd625f82968fd71fac3fe83270fe9000609980009617170426c4b0980be001a583c03700a52b061c48ac0960b359c6b783851af1025604b809519752c0e29e86a895ff360c1484afd885a248a57dc47708ea345a57ccaf908f211d46a14af99a8a11dc6a94aed8a7a157a4f6c5b50b1a274e228844f003d1a2e34584e081cb274c5b280e51655274e07180ef185d26d66008c7d01f62cf2411cda913d916ae2c985aa8cab01f432a41b7897210ac36a41a58a8206dc0d288228c3f0afc30f48a988e611d4641472b8afe162429246d5880626d41fe4533887e044c299430b8b8e0c2a27dc52f09ca13ea296c8a90a591ab612886ac880f17242e384068d5b0bb42e381ad0d59034604180d11245179e2528ddf15a9019603285e71c79034617682e901060344057878d14f1096e39588e881a3274c57682f304b6020c06882ed05d2206c15b82750c6e191c36a823e95ef06b412886ad9186069435683c70d11274e4e9808310a5281626684c093a728142e484cd09b6169c0b1816513a607341594a0581ba2bc42d384cd140a121a57acb2b01e23002579c0ed164528162e484d9090610b450241b7836e0b62578c08312811d8e3b1877101622002576c08305ca221a573c2ed0f2914ae1bd852a8fc31f841638c08836f195c0db82a495c7067c0d5801e95c3371c4a64ad782ce2b5a56dc4410d7101161c1804495af11046cc86b894f329e405980b10ffd03462e480d110db020c49147e790da1f9a56ac2f3047d0a8615084848e8b0af43a24acd899213a2255c1db0565034606884c909552b2e47682fc848b166c42940d7848a035a233c59308cd14662a1851889e3168c2784633897a18ca0aace0102a917be29d85ee93e7168c4f9465589621952564c14d111529862208a60955f12dc14b49fd9b8e27f250cc2eb143126f629e894e808f011c4de46fd81121bf2511c5bd144502a600980a881c3039c070483b8b6a20ea3e6c2670f992a761d6843094e30ec472d4a5184722b1a522c4b909c128ce01f801f018e1c640dd833d14cd0fde01e831307ee0d5a501c4a107b917ce2f98a9d072a0e341c38b7e8be717cc50183a107322e12501cd5d074e2df22f9c5f31abd26e625b84d8932b030405d881093030c44705495f8a7a127a475c2bb05e6216a389c1230a861c4a465c3bd0b5a0eea446c2ed0b61216e12d829c8ca7150c32945838b061ae235ec5930d792086196843b016620822f9c5f31ad51e4e48981130f251b5648a81130f291aee5578b648d1308d411582e5040909ae135888d091e232a305c4bd0525082e475820b1775120622184c90bf60c4c562848102c6137a2c1c4d910b6136a14fc0d5053d061e06a86d48023061c0084461822605e417986bb0c1608fa1a4c34904850a0e2c7857d0b0611841418dd88a670f14344853292af110433b829300820d5c18889e8926b194427a8dd1002a031a3a6c855104a036c3a648ed94e204b2475c05d041631b41078c7691530c741bc47ed802a006406442178032007445c821706b11fae3f687e98fd20cb43f54635814e18d20bac58b088a111c0ba41378a6a04dc166475994e21d62445c03900dd1b5605882b902121b543ce47cf915224d4495473d8a76361a1f9c53d03560fca08ac441088a0452208c4110cba195c411888a8cc70d344d942a389d60a8a278c4f111d50b2e6918d0705963282155c1cd0555196e17481a90bb9101e56d84068ca3006c00b80c6861f26e44784209861e08243288bff01fa2cea328c0f101ce2ca2156c57d0b160ab2310c59112bd17ce54e839d170d176e52889568a4311043e741b585d2098c05c81b48a3316d425983678b2a0d9a206c54105310f362bd857d0cb50dae1758650861709442af42ff85ce16dc2c985f2841323b40798107130106fe0b58a3282f71564129410584be280a06bc29b037d026e1ee83d709660c12049c2050bda07fa048c5190a421632040c517148900862f681910481001e4ca8b1b00420e0c0038baf00a600dc5d4839b176900865d88007175e00842068bb302e22e5c0b380ed173500860108b9b05fe2e9c0b78b9701da2ec2010c007175e0204010873d173e026c0b0816516362e645d38057048a0f32040c091012a2b2a010c50b0e7a2e7c5da850f0aa62eda003c0071746265458d81e31762265458d80d7173604145d24007976a265458d80d717361cf45cf8239012600841c183b107662ec45d58ba90a220c2c0038081082e18845d9866302e20dac23b8b9680431cf45cf8239176a265458d82a700a600d42ed8015002e00845ce8183159a05ec30c83d1033a081c1048ac8959b142c2888d93175507162ac84368103020439e8b9f0a22105c0e28bb302e205cc5cb829b174d1cf65668b9b01ae058c39e8b1a95a317142b24acd932a2c6c0ed8ba5020a2ec2565cb9b01ae2c6a564c1ff17410bfe5d889951636035c5cd8105174a078c17f8ba2932b2ec439e810302c62e6a2fec4b70521035e0b18b970136076c5d280f31761026e5cf8165174e058c122816702c2) (q (ReplayFast.packedGroup 6 0x233c32083570ef60c44189896f02c6041c2d988b385f222b425a80ef091e03cc4598d1e81df32145bc80ef1a41041e0b1875715ae013c45640f381e6041c59e4bbb9a9e2de41c88d4292df04044b78be90bb519065dd8640976b162c5f5496f976e0402467c33912dd1dee3bd8b9a8d7715fc5fc41018b66248a075c6bb119e04040758b3c919f31940778b4a918b05a40b782da85770aec3a948218ede234c43288af0a66233a3e9c7d30f1e249c47e88e11042231222cc91510a611644744b918206041c6634b8d9206232449788e910421e5222cc79508b2221a5c1c03500a600cc1444b81863a12125a9cb530be12dfe00d8bb496fb2b6c1888b7c931b058c24245d98bb213824bcc49517190fae5c18b8107560e7c1d28b7e847708ec1f5898d12f12d7e2da8a2e873b2e445af838b073a35025c8cd3b16e60e4469c43e387c20f8c6214b8397022e0c1d0839917212e0e5c183a71ac9312624887b69727006c1ac4b8f8526171414c4b8197022e3c1cd839d17252e3e5c783a31af1310632b8a2696bf2dd41c28b7691e3059c4dc489d91e222725aec1cf03cd2ab65568b5d0a1a2d7a61fccdb172603a46484b819ace358c1d48b8096b72d6c676839119cd30ae0208358955b143c5564c0991c20c9c4624a358036005c06445d58baa0a224bcc3eb12f1286e222829290c7286c43148f1891e23c24b7ca3512dd2a3e0c18c09151d218e5b88d31072234aa3dac86303de1ed2614c1ef0f6d308e121828b007e3692602cc050511308632b8a0f05ad287e215868a90231c0c4088a1e96d714f412881cd16d50bee17d8180983b174c240c48115b5306e3698c1185f200aa486c5b512190ffe04e801080db01b41ff4c0f96062502605c97712812fc60bc87809633030405d865694e716d42578b18834b06945394bcd95b6248a1b8c57f179a0dc450949e793ce11ea5d7c09304812e9629c8d9a93cf279c22d4a1999222904007816318be2e4c07a8cda837306e450c41b58b2a2eba0d2caf7036a069230bc593096e1b4c17c86168efb05e43be431b86fa0c6c1494a358b162fc2511c4eb1749008617b8020923b16dc48e47a588c628d215cc2b90f49152e215854a8c6716ec511433b89da0cea119c4450c65043e2de85b9021e08ca604c23914b5255e2cf8956842f005410b475988921d62602c0410ba9300629e86bc902b005c034804110292ff61eb8b9a9307260c35c4bfb89721a2a449c59508821e3453080bd112528361758a0c97f30ddc5e64bf184c22d543318a1297db13841874beb888a25ba4c1c347066a2d544c14be981be290422389d68c1318246c142a383660a8a09ec10d027915161a2854497cf111435c46618afa19846c1460983f618225f1cc7d01e22d92342c5b70d092bb61288aec8d4f14f43534be192ee248a1f9cb031245027e5b28cc101ea30ba025c09f0095019e176806707e52f7e09482fc97bb38340f24603802a067c3014bdb885a0d3a5ebc5c50d1507a60f5818903d12f462d18375142b11044f445f18be206bc0d08a148c13072c3044bcd8b1627a22f8c2eb0be20a2405f8a12942b0bac50a8a130515121e0b9816f090d2f1e12f82e303e62f1c0b58dc4978f097c17181f31b8608f2147c261051d01b600b806c978b2d844914bbf896e1a2a539c2e90a7a29cc0d482511afe2dae5b5823495ef14f457b4b0980e62c225decb9b0d3116ae2a185aa8f271e4c4424bb389d62eca5ddc33d04c22d525dcc39316e9185e58c8a730c2e00aa430c59310c12dae31881e49437286c5b583971a4d2ede26685828e3f0b9429e85b7041a08b4118857712ee1c7a551c8110a490cee19d8aa2814b0294064462789d6189c1888808976b11341084bb386962a8a3a7c1b10bb913162fd84c50e9d2ec60d981a3003d28d60538a34975f0bac4fb4bad88822812006c00d00552eae1c083b68423169c108477f82f21dfa5d4c5a7088205525d3cb6d186a03d46624ba589da14aa3b6c7750a761db40db4ba384a214f46f349918b6e2642588c5b716212e862a987748edb151c3b64a7f84ba29fc505cdd114152e7e19a8a06973b12bc2e54489888212225cdc44309622e6656580a305f905562c9858d0b760cca006c00d02a92e5e29d81b689a71714269855c96ab03145aa4b8b897e161c4ca8332971302c40bc8c0e8eeb14ec3ba4a5d94ba0cca5c3c4e902ce29125c2c5c50abd2df6530835715b522c602188b093371334267899a960709445814b63897605f433f4b61885a26e40b387fc8317110c0c5412d814604b25acc009076d1d3e264874e96ab02f400f418b8b2616d40c5857096a7112c449421f8a76087a2c1c441096e160a522c42b1489199625c866490b32164179882a969f32145bc80e919912d263a88202804309940b8816d00420aca342c95f024514fe342849a8417082c078853e90c3110444940ad815a198c00f415d9cfe05723fac0c30c3d0dae25f80c306d61fd44eb804310c12cfe58381e6822b161c08a452d8b0e162c296428f8fda0a3a0c3c179030d2c462ca8b10932325dc08f47498e9211723e1c6e7057a2642332c54306cd165e21d859709ca1f0a22cc11308b2199411f4151807a054248ec2e71219223e447891d1141152e29d8da2829b2b240a680c70a96032a50ac0bf14290dae061836b0b16) (ReplayFast.packedGroup 6 0x16dc141828f02621af40f2855b177d04c66bf8100823f078472d8104810301c42db823d058a16540408be1023e020611e8071058a02041f98081047a097c1718071058a04046e18bc5014902fe2168bd6814b097c171828f0505020611e825f0b6e165405f81310352094429e818f0d120414318803903ca147404085170c120292098c2e304be08f405f81010b6e04c46e181ff002a0a3c13d86bd0aae014c0f240bf847a2bb411e825f05c616dc2ca81310a4e09ec588815d0d7a224c29c80bf04c712dc35c8a5d0a0d057612f82e30262149c13e815d04c50a0e0ff810084fb097c1718131118a2894411427b80e20b144914263820a28d41bc423d80e20b144a0418f83f6097c106415d9b8604020a8c151020603b459e4151969603c4632413183220402028c34300a10406550823c81ff1e543ed8179171903a60748c8881f70e5c6a140bf8afa14b205cc3330cee15f44714071880201c408085b30172100407d815d017e03fc03882e905d6171c491842b026238ec01b876b1b5504c620080bf124610ac03882e305d202e445684b501fe0be42e485c7148a05440988daa817316cc07f840101f6057405f834d046602e403885bd0b2a248c3c685a902ea284c2c6828d031e13d20aec1b1144e162414640bf880205742d980be82bb03fc05c8b0702ba0d4c45c81b116b905762d980ff00e2171c20080b902ba2c1c2e68b5d0b2a16f4167827b0e0a03ec491878d0b5105760d8812502b906de2ca8705051903fe2d9840101fe02fe05f807081ff10045d285b3036e03ec05c840100e20b8c17c88ad124612d407f842b0bde1acc13140ff915a12d417c80a91a3630ec07f8d3c836f03ec03885c9052d03ee038840101f604062d980be81f716cc03882eb01f6171c05c82870082057408080710b8e100405c828701f601040ae892304fa17242de81b7143e17320dbc0bd008216545db85a90562007a0aec65d00a62d72080ca35185503ee03884010b92040453a8e5b00e20a1c17580fb0fda02e45ae40fb80e20a1c20080b90b9203140808a7502ba2b6c456805316ba00741be823a8173100403885c9017229d435d40bf8b9229d449140b980e20dbc20082e305f20ba417585c90b8e12d405c8923017e06dc58380fa836f06c40d7835306b20c4c0db40fb86de25ac4568353026206da05fc07105c60bac174840106de02e449184b505f22e944568283017e38ec2a584b505f202a461d8d1b11d202cc15d40bf974a0ba41b782eb0b9203ec039842b017e186a07dc54b01522dcc68d80fb18750a0e5d282e905c60dbc17587ed040637bc2a580a9135e342205cc07106de0b8c25a82f90d7602e41418b070f1a2fa407740b98d7601c41b782e3096a0be42e480b915b60314520805301dd0a0e03882e306de0bac2de827d050e010405e8b3f00a6072c00f8a2110c20ce45cd8a41116509fe153868a84c30f5c5cc42438fb624fc443899310a507de06289c082bb171c14186b882632b1409881f111fe2eea098cac51536262a05fc39d1b7a2a6c0f840b982ea0a4203ac87903de1f2a038c59500ea040425d840100e21b4c5e34071820210045c38401020202e40808075017e06c40d480711cc616cc17c84b506d604c2038c101080201c405ccb6300e901c6080859508021d5c25a82f900e214ec39e842b0c8200ac08c86310c2101c60808757017e06c44568075096a18940d48e63035e066417c8353015234242f48071051602bc05c815d015224bc0fb869b08aa124422f415d957e16545a94071835e06a425d827f00e2057205fc075020212ec2ca8401048628342c585850afe25dc4fb873d0f5637645a480bf05f212d4098842d02fa12ec26e816d109104c61a988ad11fe04c205fc075020212ec20082430b0a1eac2bf85950e7a162c14480bf06320f641b882430b1609842c48a0d06a611fc19183770be1039607289b488ff2e0c5ae43198bf613242f8831908fd17a64708c2910c90d26287850d19e5098e1a482631a720e6c6a043499a8e0d246a842f390ee0bcc4204323864617c22eac017003a27b41ec43998b3e248a079c3990f1203cc6b2838d1ac10e665828ac11ac60e3c6af40f387320e1c6b640a9815203cc46d44018b662502098cd3d0262342a0fbc0a90d0e1d2c4994131981202a43da80f3864e0cac45f40a986520cac45740758bd201d412f841303e606bc098840080eb01d408085b3181e250408085e900ea03cc0d880750bd204044a080f3035e0be40548a75096a171407781df0d5103ce2168c0500a21752077c0ef01e62f8a04dc09b03ed1aee1b789228153308c054837101bd17a603a85e9034206bc08086a39b06260a2f4c24304c2162c03a8983048615fc3ea892280eb2e0c03a4349870a34fa131c38f071234ea0f4c531127504c606480a31b8901d603a810784be104c5e3409f896e137203ac075035217a41a44075820e0a2c2bf8dd9020e0a2414581af14261614080859503d21cf4104828900ea0be40b48163096a027c09882ba83d3082413180df04a61aec0f44107820e233c35181b1180a230c4a048cf820e28d461585b3119d25be6a58d0b0a62355a467c2f9020e22b425a88cf092223a2467cd3d16f20e8c6aa46418b6a2e721a4c3491281041e080810716760a2a083c101096e02f40628bb50526))) (q (q (ReplayFast.packedGroup 6 0x1ec40cd87f08583115422d42bb83e23afc20242b18ea22a7a07fc0ff127107ee0fd884a855f2e7c53342ab96b20f9a146cd470a2633d2144c24b043d09fe2e68a3884f7222c4a74261865a117212fcbc51281094e0cd805f17b1090e1998a5d05260b3c063423f816a1f0a11ec3cd1ba902b611980ac8423008c2b8414d80720532101c1d7056507de3a3805f0ff107ce21684af153507065118a268373161c58c8a58836b0d4419e8c2083632ef434c86b506262ff20d7c78d14c211043288211018d06a62e48234834b22bc02f87b683430ac40ae418f8cae27b20bac5390d5105ae45f8907078a249a0aec18d0bed04c602f8081878a1422011c1310046020412e85a50555047e01e894e8047020442f89410046041e5d0892281ff28ac45640c987da1172062cb0703c901c6341847a804704c4038825f082607cc01181a105d60a0a038c13100e21adc09880710cb6008c17585dd1cc606840cc861f015e1d3c3fa825d0b2a031407f8923033212ec2628941019210b419284d9076a0ef40ea89d481ff248c2ca813100e2196c12e802305d61d3c3fa861f015e17740cc81a11cc6031425d8941085a19fc0b188cb03aa2b0c15440c586460314064827b124503260fb892e818b0d4c47f83231a1e17a403a8669057502f642f8922804704c408381310046217c0384023804602f42578922817b0314011813100e209742ca80bd01fe06840d881af019102f606280230afa098451a80bd018a008c2be8261002e00741ce40ff817a04c403882430bb90316011813100e209742ca8de10cea17240d081af1282080c07f80c5055d03fe09880711bc219d40118941040617242be80ff03720aa207fc13100e219d401181af034237842e4823c8193274c0ae89ec817b04c4038885f004604c403880bd019203fc08f825d0b2a1fb40da823e823f1654038825d107611243a785c910ea05ac0b4869281ff1654038825d107611242da8de10cea17240d081b114161c9456540c9826201c42d380230b6a09742ca82e90262047c03840c582d221d44f640bd826201c432d80bd01fe02f401185b5026201c412e81b10e9e0a342e385cf053215ec16240bd804605d43bd80c5017a008c098807103621d3c5fe833d0605008e098807110be04c403880c90046063c0da825d0352248a0c7c36f031e04c403880c904ba06c43a785c7067e197420884ed0349063e06481310eae063c0118353064604c4038865b0402070409880c90eae04c4038865b0cea008c1b5818f826201c406485a7004606c412e828d0e9e16f41624023819204c41e08022823f09746f086750b7a17240d081b1035e063a064c13100e20b041b8813100e2196c011811f036206bc731892f0192070443988e883830c6451a83da81930704064411f804604c4038865b06e202bc2ee8253023e090e1218940823f24bc16988e9023e0fb43a44253826201c42ee85c90b8e196c1448d9b0486247c129827f03d50a2609880710bba171c011837112820a245d2402386e2031401181a106fa0e76351892286fb008c0d8892f026201c432d819905a607de15d86950832047e49f891511920f144d7862a804704c403885dd1282090c098807106e2047c2ee85c9004607240fb402386e20314098802285a724bc46483291159047e09880710cb60dc405e80c512823104192892f05a6047c49c42d38f2a24fc48a88c9078a0b4c02f87da86e304c403882c106df04c4038865b0cea06c46f0894102ea0dac121c24312450dae731835306460f6418c43238152223a18cc93f122a23241e289af1a1905d6098817500e10c0e2e38657053101d603a892685d32ff41818b9a858b1d3c2e3859513fa366a15fc44b17010aee27f874b09ca24ca15ac9251295069e19681a6851f173415884f48517007c31a80a109050a26020812e850f11942e541b58b2a16ec2e48a7e82eb05d40da427d975a248a13dc83b0e4a17ea121c5c717b5080e2e38553040506a626681a8847f20ec3928758847b274c0b5420383a2157a0dcc16902e20c120dbc42b124505ae0b58173060906d64b98de08353136c06e8a96834b004c05380db04221d340b98692831f05d457f8a551ba206da0aec725173104c615f8080823305e439d40818102046411e8ab70349020603882c5010208f408c81b1096a289c2c485390cba2adc46182f9040604c413d8ba1103e1f6c3ca89af1192017c5f24131836206e208cc0710102046416284b4823309ec04082f9047a01c416281310a7a29cc30b8b03023211644f888e8826308f413d808105f201c416282b5110e24bc42987db0262046429d89af048624fc46486490c9612a4210885b0c561ddc48183bf02b904c603882c510a6020444382b50f2a26bc121893f0c92192c254842110b618ac48183bf026205762fd8914826311840578461022602cc11f88e90c921e34254885b120504662ca82eb036a243401581190872078c2b2410595b623a2052c1790f05020603882c50102029411e85950b6e2f82052c08103520414171823d0a7a094411a803904f62c440374081847a020409185951321020604085530149047e29788ac814b08f408f8071058a2f1403882c5023e08f4052810503ba2bf42b140a580e20a14052411f80e2047c171825f04f604c40d08282826308f4040825f05c6) (ReplayFast.packedGroup 6 0x205c201812b0041000613084b30002164451381470b1215ec27781ff031e04ac010870c813714ec36a4001813612cc00080f702521efc5ef40f7896605cc09483008003026c2da84b30a76064c03e84a10002014603e857f004305cc1204001896614ec04d85b5032601f425081910b9624741e98261020e059c2658173099e0084120846d0b1209b4000819500a20d0c1a6894d006e20241bc81d71bb20cf408940518996133c0ca8171096608bc71d8def00a2162440481d701ed06562148379038a2aca000ca49049e0fd46ea833d113a0b1c00041918b8615dc6da41079baa041a04dc275096614ec0c8809a8327165448841918b6a0b5425085cb0b2a01f204dc53b04ea0f4c259809b0996098413a84b30a760f4c04d831f03fe064c2da8191069e28942e181950ea10646130812304ea12cc29d83d301360c7c0ff81930b6a10a41f88a250b861d440c881958b3a248a0c8c1ff032a064c00c80150322154c141855e813716d404d807d0aea2442141c5b5144a0c7c0b3817302e2133c2e182e30b1a0a0c14980ce85071a5c14185b303c6104a141c5a90552078c070427584c214ec25985b504ea172c16a86150886113c141899d080a10a43858358850712cc130853b04ea24742da85cb05aa0c0430a845108860b8c71d8a6302ce09de0b880e084eb12cc2ba8bde84c30984172853b096616d42e582e50aee2892130c261096616d4172853b0cf20b82130c51900f9096e36c833c837718c40ad401d803a005c0dd40e996f603a46654255927212d452b8d2284a712d4660424b89aa10c20e1c4931b1d06e601180c6819b028401980cc834b28f426840a78196031c0538292819b008c0664141939e27342e5412f8b0229a2079ca2f0b9502de0dc800280eb008c026c075009a13642e284c6809b01d40cc804d09b212bc25d89b909d203cc27b8323103604bc3b388b7115e10f405b845d0d0211bc3fb8278825f206c4dc84e9009a03cc27b832300ea066426c84bb04b604bc0a082610ace15ac27f414182821a74237827904ee0dac12b883082831d2c470412f8cfa1a0420d846f0ad103ce40d89b900ea066402684d9095e12ec27480f3034a04bc47480b70ece0c9c3b2412f80ea066426c84bb137213a426f8177028213a426c804d00ea066425d84df02ee04bc4448765057a09e431f8423157a06b43d7412f89d226e426c84af009a06940e180750976137c0978681092237720e1c8d3116e0c9c44c41a589b212bc48a89b900ea136425d84e909be096c0cc84bb02ee04bc3408a4302831dbc17482790c7e108c0a081ad034904be0cc817708d611bc13c827706d6095c0d6847e81e70c8c3c3890711b610f405b845d0d0211bc13c827706d6095c42240c988962c4a03ac04d09b212bc25d85c90b8a26e4274854700ea1aac461812f067e25ac5188af71b2a032203ac04d09b212ec2e489b909d2137c1a980f300ea217c6ea85b302c6032c2bf81e307d605840b282db089101d626c84bb09d203cc1288073009a26e41a984af064601d46df80cb14f2312c6238c4507c60e9444440f395a21362064c03709c61624311804f0506225444487651132229c299885680eb03cc46187ef114222243b287af0646094a026c4d9097613a425785c51372137c065804d0d522c0c1da83bd00e605840b18dbf03b2078c0b285b3055229e418c87e107c630cc61b8495116d013626c84bb1372032c27483830b8a137c3548b030496058c0b28075077601340ec81e30b660c6453c8c31138a309461a8c37187230bc5ff8477082e060c288829b038501d626f84d909761714354816502c6058458184e9095e002c19289b90196156c2e485bb02ee2c2c2a38311075e12b418c8a7904120b1c0eb89a510aa232c46385150f9a07fc16e87d300ea0954273882101921a0423782751035156e26c84bb1372137c2ad80cb03be07740b182088ab713642e286a88aaf0e0c1bf452d8a7a2c8228ec0231035145e00a8a4c8a0f124c26844dd897e255a262c47308f23242101cb5b14da0e9c1c68b568003344c6908d0517de33140008c9e8227218c08940878af61624101808688ff1d4c3d08659105907de0fb879888db205c12040f981f23452230ccf908ea31c222fc3d7158a1e4222dca0f0565056e0af815b01460da208fc043023d11665b7849516890f2e07680f116a108ee1bd823a85f7066c2eb42cd833609640f7874b04e61a5434e864708da0bec16640f995f631ec2398c7881c30f2c383845901c203e459c44598e0e2bcc593415182a22d3a225c8a915f1112642c80e68873123c30040e793fe2bd407e80e71679109e0098b92852b278414a441387961c1c3b08179165105ae60a8b4d01c6319a089c76517121fba03ac78710f2241c0b58075022632720dcc34503720b62030c65100c110462138bfa880f05cc4fd43198fee0c643a280cb14f22c22201c5390cba051c19d801e8803169424c81cd0c4d0fb60bc877287cf2884201414591d224fc0a288c887b710ac20343cd8cd6258a157c58b04ce09a452e8333055e031a119c65104650e761b882ae86fb12fc06087e514b10dc6060834714b10dbe19587f286d70cf42d0861c828b0514130410185ce040219ec02314010c6615e879686070af440142eb857a204a174c2bd0ffd0b4e128821e858b)) (q (ReplayFast.packedGroup 6 0x20920a3c5a708820a841e0412d866a1a42095c0dd0909046e06d82690882164c2d3886f052621542dd812b16fe024408d412b88820a4c2dd80db0b260dcc5054125875e21ba05ec0bd089a281208dc173056501f661f83cb00f903ee0fd8122814f0914481407d9686040c635404f80fa013a04cc35306b200f458e407d8ca20dea027ca150195013602789a707d5012e0118818807700ac4a040218076171c2de849f02fe00844eb8445088e2b8a010c04b007608a42e385bd093e05fc2e4836701a2058c01f80a702561354153895302ca01342e385bd093e17241b3803f018e029c32883dd05ca04b40d682cf07b617242de85c706ce127c01f80c7014e06b416783df0f4a0d6c32882e5043a03442c9894103ea217c0ae8189004101362e385bd093e17241b3803f014e03444a98325015e066403a842d1282096c17285c70b7a17241b380d110be206449e834102e9012e2e385bd093e05fc2e482f50d1500ee2e385bd093e05fc0b0803b09961d7201dc12b007604942e385bd093e05fc17285c906ce03440538aaf0526005400b803302c620542be858702ca0814115804b0866153c026852510d101362be82e503ae375415684b501dd012e172820504a208aa01dc1250b8e16f424f816102fe04ac26a8d8f02c605940c0804b1b1e06042e385bd093e17240688953054e0b941b3814703ce0864128843307be08cc1a5834d0042375422d8112804315f44eb80c70132250442f81f50a9e0134010843910b1008601d8020809b01f446b811b155a0134451887b01f5046e44080c912de23e203ec11b02ea21fc026c52f1155012e0688953054e0b943dd822b04b609440eb84330b660d2c2a7807d039a1f3c6978ca11a560b2c6408d3513b60134025407d915a12d403e4181885a171c2de849f0b920b941b38941138e217c0578793103221442f3888482eb21ec06488f6828f08ac3dd81e48257171c2de849f024f2efc0bf41258b8e16f424f817f024a171c2de849f02ce05fc0348127078e26e2093c5c70b7a127c2e48367014d04964458613155d046e6548d771af635bc08d8667032d041e11b81850e6d03d601f80a681e71aa421685b303ea078c46540a7814e0a5a070c85f05f1000600083d6816f14e405b408988820e72016c19b09ce09640f78e5905a209cc31e8637005a022c21086470ce6060429a85370ba2022409a83e504921054720409f92f62bbc1c58adc800300041ee40858972194a03ac345096e1a3c01f80a6809b229c1b188fc805700ac257804d0cfe00ac29c8107010a01d425784cb05c101d629c862f00e90216221831480eb041c1eb402b813e03cc041808500ea041c026802b138e371c6ea85a101be0382015c02b009a008c26d84bb096e032a079c09f0a72373c16c409f813e013401584de813f00ac02686d101e6041c07a8125004601d4015804d019629e4093809f02f2305a04fc09f0e0e040c0b48c19092a301a093c02314f2032c07a808500ea00ac0268b351666038404f8169092a2c9207ac539020e117c01180850056013407a8a4b019629e459740f58a72041c22f80230056013407a8a4b019629e460940f5820e00ac011853908be013407a81031496032c62941258f1e1de41e2876681e700ac0268a4a813f234c2488898810f24fc46483c51229021603a802b020e013429c8035067e230c2768037054e027c1aa4075805610b429c80748057013429c865d00561cbc0ba8b0303fe154c463849903ea0a8c0e881df03ba0cdc0b6817302e2101c23684b501d500ae29c802b010e000a015c10707b214e42668173005605b432e8023009a164457b81ff028e02142a980f30abe134c2ec89a105de162412040f38b6614e432e810715ee07fc011804d0b2205b40b985530056157c26985d905de09042c48a27024e0b62042c5390cba041c57b81ff0046164425b8125010a05b40b9812b01e5051e266810715ee14e432e81ff00460f6402688c7093207d420081b302da05cc0158113024e021435e812b88da0bba093cae104b600d447f8ba68227008c1634107948a01360b3853900ea13a422f810702ca0132083c5390b22262426b407580ea1572026c04d035a041c2e484d9085a044c01182ee8227024c0014107809a172426c842d006a041c29c8591145a1b4c6e1816102c609041ad8208820f172426c842d0126013429c8281058e1974356800303fe0bbc0b0873e81ef11d46b940938a72021e0fa8dcf0b6626846f3404d8a721aac026407d9a4234741ca8b6480a313b414c404d8a72164403e805100460b1c1288a270cba07fc2c0804d085a135c0b0800302260bba026c0230ed2059c026405180a20cf403e88c70a720cfc461858909de365c0b2816302c2024c0438241039e0952028c0510ed101f629c855f00a3231c2a9403b80760eac1ca8d4680772ee45bd40218192225a000c2610a76000401084b30b6a049c17385cb0aee3712010c07d01ee0c7c00082610b6a12cc29d8193004200745018dc303220144108803b00863754083411385ee1cfa083c54b124503de03e8261004200042da84b30a76064c00e8b97013603dc221818b0732069203ec00104c216d4259853b0326008400e807d0caa026c07bc53b085219b47258404804312cc010870d080500861308001034607fc19d80010366) (ReplayFast.packedGroup 6 0x1640bc825b0162023c09c860d0c760ae403f885f00561bd203fc85f0ded01e639a885f00461b8c39a86db0dda00ac04186e90dca03cc06a86df091e07d4396852f143101de06d80770d86217c39a407781b6008c360805b0d7e015402c807702221baa03bc6c903361b1c01586c480b701dc06d805700b6015439086cb00f21c5c21e81790a7d01e639a872701b61b2c03b872100fe015c02d8055096e01e438d843f093614fc346817708d604fc05780dc80ef1c9c03b86ef14e61cc203bc72701221c2417282710e6a036c03f80770c0d024606d86cb0592036c03f810f0e4e1a6405780910dde19940d8409180ae02442f3836b0df1043e02b80550e2e045c32684230c9e043a08bc629021f008c37740dd896e178455783c71b1e278c26d40db8e6a1c9c06e82ed021e008c06d410f844e28742db8161040a089c0b4805913ba091c0b68a8881bb016c02a805901ba089c6fb898f150605846fa816d109d03760118077021e037425d89f914ea05f426d816d0976136c17381f5022e054c5328276822f1cb402b805500b22f0c0fe854d17822f2c2878bc8821f18b406ec0dd0dc61b7c4fc82e70dba043c3708b870dd9043e02b810f0dd207d439684fb0d2a191c42f8ad50db5043e01586ec81bb036c173810f01060b9c12d80dd022e046c380848f0df5046e08b81f505ce1bec380805700aa1cb41bf836317ea052c6524117812202bc4e3410f8dde096c05a80910e11037638886ff0c52192425488eb10be1bc203fc07f044d036e03b89f8812319bc314401597d2155c645400b896e024406880150a422b6c01a8481001601bc3104091807230742a18adb006a02441fb83f10fa1024600a803901a216ac037c5b7182100e601c8035179a11943ad892312820054068859318363002034c0690f1a21b2034c06901a200d4048844106fa014c0418015067a044c17c84b51a422d94077810302c601ba034c4410a0202ec068809106fa01a418889e90afe121c3aa4091897e265c0a481430122202c31980788123265c0488143018205a401a80530bb5024600a811281130ad40b5407981a216ac01a862112ad00d6041803501a221b4600894080df0be41294069803e205c16f4035802a16dc2e985b50b7617940058c10802b11042d38069025e005401a806f008601e42c081550046067c044814680f300d4034812f002a01bc2d384410b2606340d0837301b61c12037c5e50d22202c2dd803f05ae0244220817506e500d60378015025e0b0c03485a706d611042c9803503ba043c0d085b901ba01e2087c2c3179903766f387ce806b037400a812f088212fc09085930b4e01a401a818d00de068453340dd80de005409782c300d2169c220859301ba05740d0802300c1037601181af02fe00d40f080a502ad00d61b58035038d01e655d81e1022d01be00a81ab00de03442d580790b2601bc16180d1030a172a03cc44100d2164c0378703025e0d5c25f8079023606e203cc44100d2164c0378703025e0d5c348406f86d6005422085bb024201bc03c801b01ba071c0e9806f13e601e206ec1d514a501e62c085a7065e05cc03c848880df0ddc1978173088200542dd81210b0201a42d38155033e0a2a00ac01501ba202c19a844106e201bc05d801f0392110426080691335037600a806f0882037452e818a81bb0054037812f00d216ec16b8bd10123008c49a406f8ba604bc03485a701a211042c98677025a1a445d488710b8a16ec1a380bd10c201ba00ac015058603445b5894080731e34491401581a200e42d58015088200e4331812f058603442db8159012100e600a878d0586110406e82910b7622b4218803881bb037429e8015025e0b0c03480d10b9a043c2db8091023e0562087c5a70b260a3c16b40dd802a1e34161891e812311042dd8117160e0a4201cc015025e01a42d380d10882164c16b828f14b20a4401c85c5063a01ba01cc06905ae005409785a701a211042c98a59052217cc2e28053002e01ba00ac0150586061200ac12f00d2169c06884410b2603740c08015002e00e44a7810f049a13d4095809105ee0aca0c0c19100d2060416b80dd01a2014c0c7812f032613d45b58adb058610dc1f588ac83270374034818105ae0644279852a832301a40c080dd0b4e164c15f418181ba063c2208180831f01a42d38441090a2154188837b031e05cc197418f8882164c05e88108317008c0a341818b760a4a0acc1590f9d05d606d81b8825f150409781ad02ea036c0da82a482eb01a409782d70a8a288a0a3c0bd018d01be27a815d002a0ac2034c2c3028e01bc060826700d2299a0acc53d04a2014c5ee414780de0974134826704ca0344063835b007226f44a0406f8d2201a62c280d10b26051c29e828700d2099c134801f06220604068844102ea01bc25f815880df01a413382690316007c19c806e828f01a41338269003e0c440a3894083171104502892104ce0994068853d04a20814118406984ce0994034418184ce09940c0806983160344220854300d2198c01f894e831703442208a5d0b8a12fc08f869106b609ea0c0c26904ce09742c280d10b2616ac00f81810f1a2b6c25b82af0ca206d44ab8c0a8303099c2c280d10b56060429e854102fe022426e8940830b14f44a041818b0a127c0bf412b8b4e1104095417582da)))) (q (q (q (ReplayFast.packedGroup 6 0x16442c98a8080832ad4020858f0b26140c47240a995560e4c55a409f873e2ad2020c5910b1e164c020842d0856036c1a980a9155102460088a8c802f027400b80f50c1d005e00b80cf0122036c04f8395074e183c08b842b15c9005e04880db013e0eac30780170081033e04885930b1e217204fc091013a027c0678948813f036c069809f02a6259a04fc09d0122183c2c8856f0b1e164c2ba8353085620d454a8485021e251a048c975012216442c9809f02222b64188851b185627bc07189c8822304ac06d409f81b616442c9809f0221045e06d85910b2604461a98984813f036c4c28ae901b60e44048860f0b8215bc2ba8b0108560fc451f81a48123183c2c88593013a027c08b80db012226141a9842b14f5024608b80db013e027430785910b2602442158353028d024608b80db013e051c08b80110b22170c2c98311185619b40488a87152a26b207ac42d14f5027e04e860f0ade15d407a89750906027a07ac09d12ea033e008895d0c1e170c2c785930b7e165454a8947014220a438c8943046a254410787c7189210b406d409f8b1e164c187842d11fd0276307804180222a6200bc5c10b8616fc06d8149002e010454a814080c7144449c4059938614444d840178b22164c1d685048023005c72b811700c6044475f81f106be00442e085910b1e164c2df83fd00b20c8c5424059822e04440318ebf00b2036c1d2839b15b1018e0318059002e004408b85910ae615bc2c785290f9e09442ac809d12d22b940ef812f023d027600b81170b22163c02c87cf0ab2004406d838f013a25c40f18ab080c7016400b8011022e036c0888eb303b2018a02cc059002207644bd40598022045c088805906fe25ec57781e31572027608b80db0222163c2ca812d06050166008811701b604442c885730ade163c2c985950a5220244bd831103c62b7402c8ab8802f0274008811701b6164c04f81d103b2075c00b897b12c204e41b5821716b9027e04e811702220dfc04e858f027e027c0f1809d0b1e16545778b1714de2ae428982ea813f027400881170222163c49c837f01e902762b9856f0a4a115c00bc5bf0222045c00885c10b22163c2c981d903a225fc4bd8951002e0aec1a9832312cd005e0088111022e07c44b685910b1e219c43e896712b213e429889268023045c08885730ade05541bf80170022075c2924011822e036c00883a102ad005e08b80db00220e8c0aa81110b7e07c42e0814b0576219c1bc801b0aea027c2fa85770436083447682250236164c00b8595019e0c241bf850b0b86147c5378141142e0ffc545401182aa045c08885bf03e217040a582bb10ce0de400d8575013e17d42bb821b041a23b4112811b0b26005c2ca80cf06120dfc285815914fa26fc504851f013a004452f409f82aa045c08885bf03e217040a582bb10ce0ff402e809e82b3055408b85c1022216fc0a582bb10ce07c456983fd00ba163c56f815910fa027c53e825103d105660aa811702220dfc2b9856f0a49052e2c88593022e0d4c0a541578b1e0cf455a4155822e036c0aa8aef072a2c320aac11701b60eac1cb8ae882a725ec1cf8974813f045c088809f12a6052e06d8147828e05261d583a115b9051e56c812b87462c3208dc027004a291a04fc11b022e036c0958a11013e04e609c899f12d104e61c4839712cd04ae4d18999072e250a08dc1d9027215bc2b98529022e16442c7812b02361f3a09fc86b127104ae08b80db13462bbc508812a8273076408b81110ae615bc1bf817b0a4904be08b81110b8216fc532812f03e2219c1fe412f83c6076408b80db0b2215cc2b7858f0b2a14a40978aef15560bac297892e825f045c06d838f071a2c32096c36305d5047e06d85c10b22164c2df8ae507360ea4567811f12d104ae56e83871619047e1a98427042e00dc1f3411b92721564435411794f629dc30741118b1e140c491410f8082141207ac95512d2144c4bf40dd896a0be40898aa5154e25da06dc8ad03ea229445680db012622aa06dc0230fe2228c28588ab01b62e8c16240db91461394456885f010620ac44b86eb044218f431b889108360f2427f8b1f002902666bb8d7b092a32a2048c66d0131023e2398b1480ab032447d8055164501fe3918603040901561a4828c805b0154016404980aa012203cc7e906520dba03bc19b0f521baa03ac19b047d00564828915002a226c03b823d1212008c403807500f220fc0fa890f1baa271c2be80af0d721e74192863d08360bec4898b030f8901de03b88d480f3217c48a4015922a020c47780150046201c46a80b50876096c03c885f107e095c2cd80d5163624c431f85ff0d0611544f34015920a020c0fa885f11de243c1b18079107e035400a4079891e245404188ee80ef245401188070106217c4778221107d01d61b582b7107d016e54a89ba80b324bc19582e880af248c14280cb00ea016c03b805900ad01de14280cb096e03d202bc285019600ac03a81e10696016c02b8285019601d4456405b850a032c0158075176610cc1428bbf0195016614280cb035e044a02bc4330099015602d805900aa008c366405580b2016c03b873500ae01540bc80b10272183431d82b910be1b3a02cc0590046203c03b817900b21cd402b8055016204e4306863b0572217c379405980f201dc39a805700aa) (ReplayFast.packedGroup 6 0x55c0d487df10861e7c07a819b05f2220466e41a98282211a0d3c8fb028220da0bdc17b11f6050447b41a3832e020c4e38dd50b42290472d8d97034623ec426817b82ae0354645817b1681068e0a08433069624b20d0c4d5033f0584095419782e600ac1a5843282e724e40a0892e825b096c1538197025a2db40bd8d2912a6067c2ed847d149504b612d82a7032e12dc0ac817316ce254c220819f0bb611f4562812d16d205a422c419f89aa160a0cbc25b032e0a9c5b88d33030a2e4469584d50b06254a0cbc25b1a622c1c5b8815b1a6506561c1833081b70d8406d4193870a036a0c8c38f01b5063e1c680da831b0e2c06d418b8722036a0c2c39501b506061d480da82f70e5c06d41778742036a0bac3a501b505ce1c980da82db0e2406d416b8922036a0aec38701b5056e1d380da82b30eac06d4157891e036a0aac36301b50056182801482a70bf400a4129825200520a5c3d3002905162658014823712c400a40f9895e005207bc5b5002902de04980b680230c8400840a381da248a019c03303c616ca019c2a708e2217c01180931baa16cc14a86b50afa15fc0f081db14e200cc52085eb0c160a4c35c850100e6006c05183d50b9203dc17882db05e503de23884d101ee051448d40f788e2134400a80f901ee1f2408d814b19c633a424a8c9a829705fc10784f90efa2f3a0a4cd5508ee32220a2c1450a22131464a84771af503de6a38d6f191a05cc07b414592b611e436b408f811e05240a2873882931434262408f811e1ce423a8d70828b118423a850f1add04d619480da825f002c497404d809a036a087c25904ae209a082c869025d022e40789a910ed01760cd8341023e0c9431e854b011601741448214810f24e4015892f01b6103c20e8560806b2b9c600400b9282043c491803501b613dc082893f0e961a6c2298145002a05244648087084a107409a88e915b6002c3c68b7d0fb6396c3a182030f2a189413f4135820a043c3a5869b08a6109420e84e70a12115434a8dd712460db4521814b098604d43944149927e051400a8105021e248c01a80db148a24a40a488e909221f720a4c00b0f821e320a2c923159a248c2fd83bf099212bc082810f127e1d2c34d84530e3a2322082c923006a036c192832b0209043e4a0893f0332248c01a80db029a1f6c29e80d1021e0054128822d046a07b402e8149043e232201ac923004625040f9801502a6206c0ab8b87028a00d456d81550fb60c9449c82fb0d3a11bc5008278828b23a421e814482af02bc3c680b511d105563fe844106ea168c4c6415392820fcc3ed814d833614720a5c43d034d006600c89228293139c1e2875f06520d7200cc2510a7a0b940878015005624bc2db8c01019a006438f81ed127e159420e842d06462e142a382130d4a114c21288c8828f08ac296860482770ae4058813a828314bc06d413f9946356424a8d4c8273110c00a412f8476036a096c2e1002904ae3ae8014824b122c06d40b381662074246846882430b0431f411f833609e208dccdf041e2fca08bc5c50351044629e86af093d004600885d4821f004432040f580222642076c01112ed038e008849c81a7004413740cf802228b2066c0110da5031600889ca815300442e54085810a27846f2409f85f20bcc02a409d8b360a7a048c0110e250216208892280c712cc00a405b8022048410840598d0a10ba029c1f511f501061948b6101b500c619580da803300440424017875e269a008c5750b7e164c2c785c30ade170400b801900a602741d884570082006400885bf0abe00c42c7859311c901062428a95019a27444e18041028100c600c80170b2215cc2b7858f00b2016c58687cf0a46149406781d50061016e00c809080b30064587858f161a016457484570081016600b8b0d075e0ec412d8ab503c20162020c50d1271006600b804103c22a5400c4059802216fc2b285910b1e00c602c8a4e8033014c0208017002216442c785bf0032076c5278b0d00620ec41d7856500b32b6427c892a806329ac58685730ade163c574852900c5006600b85c10b86163c2c98595003200c4065815b00b205f41874059802e17042e185950b26032c0fc815a806316fc00885c3003208d4029858f00b61f1c35487d68033163c0298041002e00442c885730b2616fc0ed80590152031400c89ad09f2236c48b848d0d5223d446085508033005c01880530b8215bc2c785930b2a19140a68369019a006404f828b09b60c3a062c01700a617042e185930b7e16540a0814d019a28dc07689f480b3005c02985c10ade170c2c785930b7e16541538059028205341b480cd024a2fb2054c01700a6164c2ca89bf029a033451480ed13c9016600b804103b6014c00885c10ae615bc2c785bf0b2a0a9c1d785650a52247c49c84e1029a016202dc011135a26dc107800680a7014c0208017002217042e1858f0b2616540f08631037629e402d81db018a02a2029c041002e17042e1858f0b2616540f08e5b00a618c401b80a914f2058471a40a98b7e00442e182350b8216442c78141135a26dc4df800709f2083c3e5409f8082005c2b7857702e612ac2b6405b8b261654065404184b6010404f8ab5002e00442b7858f0b2616542ba830f00b60da4050848507622a6448f409f9572036c05480db019e027c55440cf802e)) (q (ReplayFast.packedGroup 6 0x12dc0b98565022a0034149402182f2008466a40378fb624fc00c851d005624bc4648887026a0b32016c023103600fc015892f119204d401b8941005a24bc01588c9026a00fc12c800b067a006429e895f01ba24fc07b8051078a154c043403f8032221a016c0190046206c4438023140200ac49788c9026a00b401bc7db059a24fa016c941003200b4497802b119204d43ca800b0006240c12c893f09ce09cc0cc80370a8e0c2a01bc251026e14cc0f681390456222c30985fc805b094429e802b00fd0066011881b140200dc00c8067005600b4464403780321f6a016c00b125e2504020819b005624fc05381a1068100ae491894105a6008c49f833d005624bc40d87db006e010a015c51d12460cf4015803f0fb61ccc497893f005a010e02e89408057002c04280031206055c2a184bd00d60aec009894115d603b2009c9230a3a010c12c80130056019c19e800b125e000c4a080dd009e23240208b0300a203fa027c51d002600ac4a0833d0016019c06e80031206010c12c892f010a01ac2a58155064a014449c4043802600fe03388868057004c03388870016097c28e8259125e1f6c0cd833d127e09cc0b684fc802b097c0054013867a008c021881b128214f400c802b125e002c001804f04b2248c464804104a22c0c07f855f0aca01442a3841d096a0be449f803f09ce09cc09b8139002a05a40cc81ed028e004a028c3c30332028a027c0430032221a021c02b12821e543ed88c900be002c4978923029a12dc0208043027224fc273874b0a121ecc34d83bf060e108c09e8152808724bc00589230082029c49f402b808600ac497894112461f6c0a6893f09ce1e2c34a84190ed9010e015800b010a05b44a0892f12461dd45cb8547077e24fc4c384e70d421f6c253814d09fd00ae49182d31281002e4a080430046206c49188e9009e00ac5008681125e11bc00588870032019c3ed8a93023d002e005890b1205013e0058903091a3722021c92311d200ac49780430046206c3ed800b00ea240a021c8e9124600ac4978b03006100fe1e284250cbe261a00ac0f9028a005200cc0191281002e00580431245000e0418003025d00165988c5702b2316a001c083000a02b40028691000a1e3405880830152000c089804e800b02c404180a9088200fc0028af1000600ac1498057009f096c0bf80a5198e33140068175009d0016578800501620702027c33d022605fc0528cc2800b020c0278067009e02840b4816f000a145c0638351175e162414c840d0b8e0b72027c04f004603440588083176e247c00182ee809f013c1a5803f06a2058c0b480231b7601a441e404f8bca00fe05884410b8a12fc232803f171e01442bd84ef09d62d54027403f816e028423285c5007e195c16c40b78162288c05b8083096e247a05bc46512c902c6041825e815b1e3448f40a990be09f201dc03b1245028e139893e80cf019c4914081816a068a033c0f51281016e62a8c61092a3032021c02b125d00f609280310b2d00e65ca8979168d00de40d80b10f29006e00681f50255004e25a811301dd00364a0812b00ce00344a9801b0072004c01b804315fa016c0eb812c8073019c1a6803c801b008c0338351125e0d34006832514c200e4040844102362972033cafd036e019c5db843080cf019c015892f02562bf40db85cd059e288449f84e7004612dc4a986610026003420e832513ae02bc05488ed0146054a054c02b125e03343ed88c90f2a029c09d83ee814f139c3ed814d119204c43ca40a3814e206c0878903119210fc2128453079d019e0db803d95fa10c2009c12b15fa045400981b7039a169401e89530c4e149c4ef82cf1c2a031201ec1cd13e60d5c46380bd1761004e0e68115069a0d4400d826315390036095800d069a004c0e680a912a6298454e4013801a019c01e80c1097e004c173812302fa057a00dc5270ab222c2009cafd001a0d3400d80130159016e08981ea80372984218400d825600340e681cb00b615e42bf85a3140e006c05181ff020202b625a82f9015a0a9c06f811301d502b60be892280b704ac00681cb039a02dc57e8023015a01a450882a700b60d5c00f842b01b202ec09181bf022612d4072405b80b613c2056c12b001a072c0e6802312a6281c02d83170a45016e2aa8ac505fe01bc069400d95fa04ac006857d0b0e110444f400d816e12fc57e812b01520c444a98db1130201a41f8842b07f60a9c006805b03ca07140de872b154613cc4ca80d9023a02b2054c4bf15fa04ac29385551c2a02a409589df097e2e2c05c8a3b08ce02ec0a782a701be044c2ed4081927e139c40687950fb622ec02f819b010104ee0868152825704ac0bd8922825706bc0d681ab034e10a44f08083035205ec20e8325123622f42728023101e19c43e4811113561e1415c813b0c7a18dc086841f079204ac1f4811b077e06920d7c08302f623ca0d6c1a7012605ec48c41ab834e024c0bd89190282246a0d4c85f02f621020d3c17b1241068605781978272046c199417b82f60d140cb81a1085a012a0d0c42d1282020c49689c7120224dc27280af094a18dc25b83c90342051426d41a3823e1e9c17d419782f610b44f5842d10a105ee6cb8197138e396c0418dd50b4229042bc89e1004612dc0d1802b0856090c16785cd111a28cc015817b034e) (ReplayFast.packedGroup 6 0x54001837f001a336466a8193160e3332007c001002a00d4318800306fe003400f804f00de003c0158cd919aa32fc6578bd5193232d4635840b012e00a411c8183151e036c023402b806a18c4006802b195a32f46688bd3005b32cc11c818314b62b1a015c00d02ea0644669401f8002005401a863100060dfc009800b0b6e0fb43bf8155003233ac5fb8ca71a32083c0998119006e045c0358780803305045f880870ef90056000802b1242154c00a401380161a144904001803e000c011800100d2002c00c8a5d06660134283801300761ac2009c01f0032016c00f800100d2000c149804d00ba004c01c401f8006232c006801900d20ccc001806700c62904019829280270fc4009875a800301a408d8003003e054c0048001005a1c541dc402d800610c402640018016052c0008920803f04a4005400d80b201a4001801905260ccc00f89a70019002e027800a805700641d9802c8017002c179802b0bc200bc00180791cb62904033857d0d7200ce00d807c805f002c179802b0bc2000c03380790afa290435c801b076601f2015c00b05e612dc015801f005b01a4149402b80b2002c179805b00ce01e42be800d0d71002e17c800b005a00ac25b8163005e0a5c58380e6805f016402d800d006500b600582f9005a00ac03c802f0066396c00d8b7b1aaa06146a3402d8bc200ae001802b11e5002e001802b001600b42f088f2805b007c04f400b85f2006400180670afa0ccc1498a410016006c1d980e880570be4001802d01060064015801900ce15f414983ad00360222041c02d05f2000c00c80670afa014c149833300b6006c04140898292351a041cd4714820522019ce5b006500be001895317ce020a016c02d11e200b417c805902c600bc00f805b011d00be00c805900060a4c09c850701120322016c2f9000617840178019005a019c04f857d0666290406483af02a100b602c800300b600b4064402f92420be400185070272046c02c8197052602240578023011604340a983130bf200bc047cb07011d00be02c856500aa00ba04fc0670032276200fc00b003201a4199400b866a000c02c8381066a000c0b1834700b2002c1d9806f009e049c05d81671372007c0b280fb0aa6027a045c25b0115020612d8080813b096c059409984b60272049c25b0e1d024612d829c810b096c49840158446005203ac25b021101be0ed801480ab078c00a403583c2005200ec25b0215002e0058167033d002e0068335010a2cac00a800d010a0cd403a80030016075c0b0816300b2220c0b38067092e15fc031805502ca008c2f682410eaa145c0ff400b801a021419a8ac900ea000c0b180591106006c0b381610132019c0318035085a05fc34281650186002c2a9813f0f5a0074100820a806b021403380630afe059c0018435004601642a4816102c605f428b8165039e2ebc02a400d801a021c1a58e5b00060164219804c801b000c02c8e5b009a003472d846307e2006c0b38161007200d2006ce5b0046118c00c875b0486050c0a9800d0496006c01cc09900720614048400d8006396c00640118b0a00440374005800a024c0c881811659024e59b818b189d0046008832e812335a46b98495194d007600e81890702015617c8054811f0244047815b031e2dd2048cb771a8206146a7408f96f2062c6a1405580aa2204300808f1289022600c8003070216b450d400b8222002a043c0930015020e256800a80ff03840054079938e002a03ac23d001501ae2d8800a80d3278400540679baa002a031c5a1001501862cf800a80a71674005402f8016020c46540178016020c02940058016020c0058015000a076c62d8c2703ea315c00b8c4d0a2223ec23b8473180605c462c40178016001403181f5002a076c61381e1183e060c62d8009002e314462284f9061a00bc030861908120f440ca819d07be0f841038a6480c3002c00281f5002a076c61381e1183e316c030897d18ba1f642a84063802a076c61381e1183e060c0308c2d0472316c318800714b62a44528850b06fe3132002c00b000a07d44654061802a078c5988061002a075c61381dd183e018c2ef8e070306078c60180d7187a0594044406380c600540f18b31011a30540b18c0301e2315a031c01503ba307c0f18b31004a0114002406198ae058c08180fd1829017e02b874080bb000c00d800c80b7006400189a7063501660fa800a80af236447380231002013c419804308e201440ab818680a3002c05f80f2809f217c005404391a20106041800a807f01e43f5403b8122016201bc2e505ce046201ac06302a500ce019803516ea05dc6a1403582ba06345bc40339a7a2dcc0c28d38805b0064015ca4101560cca010c48d11b1006625b8921001616cc00185c50032159401081e30019008600585c5003215942d981e30041006625f84b702fe000c08d850700321194153801b038600aa00cc00b004600646ea859d097e12dc0018061020a00cc479402b80fa05a402d803901fa0262010c00b1baa167400188ca8033002c25b8dd50b3a2e8c49040158b66002a009c00b047a024c217400d801637542ce804c801700ec00a89230056004c497800b0006250400c802d05e212d428e836b006e2d7c01a8c01001a00fc12c88c9026a01441bf8020801b250401b8251001614f40168019096a))) (q (q (ReplayFast.packedGroup 4 0x13c2858005001600542518009064a02043d140098006093c02a84290a76128c02082ab076e2eac004806c802b013c002801501020cb441740158006002c008c04f0f462c0c420400d809e20ba005c005006205041e640078062024a002c80f0002004400580cb000a01cc3b181f7000d0016000800b019600440208003002a10ac25c821f013601540f887630009002e0018b87000603d40008003010e005400583530082003402787e705f234f2008c04f00060b4c29e8019174603b4067805300fe004200cc0010082013c02f87e3100a1d1c0bc809c802b203c02080510005004e0438002801f000402b87708007008c0008819000602d4473400d800205ac0ab87fa8007000c025400b800200fa001c003009e2142001c00111ce129431f84550dce0104480400180b20034000806700c6000c03c8a410bc201a435c801b054e01f2000c0150002003c02a800a801f01a472d82a7136610c2005c001002a00d4318800306fe004c005800f07da1dfc00c815519d62fdc68c820f0232045c0668bf0801f003c0008015006a18c4001837f001a007c0148cad197a33445e9806f005900a60008015006a18c4001837f001a002c1648191179e32ac65d8095041e01bc658807b0472060c08380650dfa16bc65b83df199e038c66b401f8002) (ReplayFast.packedGroup 3 0x2c002800904ae013c468800f001a024432186390d3e1ee458188d8801b000441c80f511b1002e0008009002600140058041001a23dc46e8011816a166412b843b01aa02142ff86430d06007403a8091013211ec04683650092178c0228025004e04841fc400d8002237424688f680170004009800b02d6055c02088cc8017000400988dd000a0024009800b008223da005c59904ae10ec06a8155010a01c2004c04f0026211c0278009000220ca004c50b00160c94018832d00120032005c00b0006005410386a7002210b40b540118002000c0338061002209aa00ac00b00ce01840028081009e12343cd400b8006)) (q (ReplayFast.packedGroup 2 0x2412b800b001a0504003803d00021394001850b00ee2e8c3dc4007800e00040214007801600340048005016a05ac12b8006801b0004005800900060014020800d11a223cc5818b870f7a19ec45a400d801a12340008003001a003c5b18020801b000c0048005001a0044020805111e5003600080030082) (ReplayFast.packedGroup 1 0xb2000c0008023000a013c00b82211099000e01180028003000446f4003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26446 : (runProg 6 (evenMask 217) (s26446,get4 s26446 0) p26446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h79 h84 h96 h108 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s26446 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5381 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6248,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1973,Z7044,Z1973,Z1973⟩,Z3439⟩,⟨⟨(R u7 Z316 7),(R (R Z5580 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1325,Z6468,Z1325,Z1325⟩,⟨(R Z2237 u108 108),(R Z7255 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3715⟩,⟨⟨(R u12 Z563 12),(R (R (R Z5815 u56 56) u63 63) u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z6674 u108 108),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R Z2607 u116 116),Z7631,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4387⟩,⟨⟨Z811,Z6028,Z811,Z811⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6859 u108 108),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z2958 121),(R (R Z5039 u48 48) u56 56)⟩⟩,⟨⟨⟨Z35,Z5426,Z35,Z35⟩,⟨Z1110,Z6304,Z1110,Z1110⟩,⟨(R Z2053 u56 56),(R Z7091 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3506⟩,⟨⟨(R u65 Z415 65),(R Z5696 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z6528 u116 116),Z1370,Z1370⟩,⟨Z2336,(R Z7360 u116 116),Z2336,Z2336⟩,Z3805⟩,⟨⟨(R u79 Z629 79),(R (R (R (R Z5851 u48 48) u56 56) u63 63) u127 127),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1704 65),Z6720,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z7737 u108 108),Z2659,Z2659⟩,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),Z6092,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,Z6889,Z1833,Z1833⟩,(R u121 Z3048 121),(R Z5220 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5493 u48 48) u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z6360,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z7145,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3570⟩,⟨⟨Z484,(R (R Z5742 u63 63) u127 127),Z484,Z484⟩,⟨Z1424,Z6576,Z1424,Z1424⟩,⟨(R u126 Z2394 126),Z7444,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4059⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z5872 u56 56) u60 60) u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1750,(R Z6760 u108 108),Z1750,Z1750⟩,⟨(R u126 Z2816 126),Z7777,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4942⟩,⟨⟨(R Z940 u20 20),Z6140,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1873,Z6919,Z1873,Z1873⟩,(R u126 Z3205 126),(R Z5288 u117 117)⟩⟩,⟨⟨⟨Z268,Z5543,Z268,Z268⟩,⟨(R u121 Z1270 121),Z6420,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2169,(R Z7170 u116 116),Z2169,Z2169⟩,Z3649⟩,⟨⟨(R u12 Z547 12),(R (R Z5784 u60 60) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1499,Z6628,Z1499,Z1499⟩,⟨(R (R Z2506 u108 108) u128 128),Z7543,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z4271⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5990,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1768,Z6818,Z1768,Z1768⟩,⟨(R Z2928 u128 128),(R Z7801 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4992⟩,⟨⟨(R u84 Z1010 84),Z6196,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z6956,Z1925,Z1925⟩,Z3352,(R Z5325 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5397 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,Z6262,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z7058,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3447⟩,⟨⟨(R u7 Z337 7),(R Z5661 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1336,Z6484,Z1336,Z1336⟩,⟨Z2241,(R Z7263 u116 116),Z2241,Z2241⟩,Z3738⟩,⟨⟨(R u12 Z569 12),(R (R Z5827 u63 63) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1659,Z6688,Z1659,Z1659⟩,⟨(R Z2612 u116 116),Z7652,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6044,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z6867 u116 116),Z1821,Z1821⟩,(R u121 Z2962 121),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5430 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,Z6318,Z1119,Z1119⟩,⟨Z2068,Z7112,Z2068,Z2068⟩,Z3527⟩,⟨⟨(R u65 Z427 65),(R (R Z5705 u56 56) u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z6538,Z1388,Z1388⟩,⟨Z2345,(R (R Z7393 u108 108) u116 116),Z2345,Z2345⟩,Z3823⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1724,Z6738,Z1724,Z1724⟩,⟨(R Z2663 u116 116),(R Z7750 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4679 u117 117)⟩,⟨⟨(R u84 Z901 84),Z6108,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1837,Z6893,Z1837,Z1837⟩,(R Z3069 u127 127),Z5227⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5499 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z6372,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z7149,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3593⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5752 u60 60) u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z6592,Z1447,Z1447⟩,⟨Z2428,(R Z7457 u108 108),Z2428,Z2428⟩,(R Z4111 u56 56)⟩,⟨⟨Z683,Z5962,Z683,Z683⟩,⟨Z1754,Z6783,Z1754,Z1754⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7781,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4952⟩,⟨⟨(R u84 Z945 84),(R Z6154 u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1888,(R Z6930 u116 116),Z1888,Z1888⟩,(R u126 Z3209 126),(R (R (R Z5297 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5551,Z292,Z292⟩,⟨(R u121 Z1277 121),Z6432,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u108 108),(R Z7198 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3671⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5788 u60 60) u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1544 126),(R Z6638 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z7549,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4291⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z6002,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1788,Z6842,Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7821 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6208,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6976,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3375,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5407 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6276,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z7073,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3456⟩,⟨⟨(R u7 Z341 7),(R (R Z5671 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1340,Z6496,Z1340,Z1340⟩,⟨(R u12 Z2257 12),(R (R Z7288 u108 108) u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3756⟩,⟨⟨Z606,(R (R (R Z5834 u63 63) u117 117) u127 127),Z606,Z606⟩,⟨(R u65 Z1689 65),(R Z6700 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R Z7683 u108 108) u116 116),Z2623,Z2623⟩,Z4555⟩,⟨⟨(R u65 Z849 65),Z6060,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z6876 u116 116),Z1825,Z1825⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5471 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,Z6332,Z1126,Z1126⟩,⟨(R (R Z2078 u72 72) u103 103),Z7130,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3545⟩,⟨⟨(R u12 Z452 12),(R (R Z5716 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1392,Z6550,Z1392,Z1392⟩,⟨(R u126 Z2380 126),Z7416,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3840⟩,⟨⟨Z653,(R (R Z5863 u56 56) u117 117),Z653,Z653⟩,⟨Z1735,Z6743,Z1735,Z1735⟩,⟨Z2735,(R Z7761 u116 116),Z2735,Z2735⟩,(R (R (R Z4727 u56 56) u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),Z6118,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1851,(R Z6897 u108 108),Z1851,Z1851⟩,(R (R Z3121 u108 108) u116 116),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z5507 u56 56) u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1221 84),Z6392,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),Z7158,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3610⟩,⟨⟨(R Z492 u76 76),(R (R Z5760 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6604,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),Z7469,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z4197⟩,⟨⟨Z692,Z5974,Z692,Z692⟩,⟨Z1758,(R Z6791 u116 116),Z1758,Z1758⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7789 u116 116),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4962 u117 117)⟩,⟨⟨(R u84 Z997 84),Z6166,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z6940,Z1897,Z1897⟩,Z3320,(R (R Z5307 u56 56) u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5562 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1288,(R Z6444 u116 116),Z1288,Z1288⟩,⟨Z2189,Z7220,Z2189,Z2189⟩,Z3679⟩,⟨⟨(R u12 Z555 12),(R (R Z5800 u48 48) u60 60),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1553,(R Z6648 u116 116),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z7593 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4331⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z6010,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1793,(R Z6846 u116 116),Z1793,Z1793⟩,⟨(R u121 Z2950 121),(R Z7829 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1038,(R Z6220 u108 108),Z1038,Z1038⟩,⟨Z1951,Z7003,Z1951,Z1951⟩,Z3384,(R (R Z5362 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5416 u56 56) u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R Z6288 u116 116),Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z7079,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3500⟩,⟨⟨Z387,(R Z5685 u60 60),Z387,Z387⟩,⟨Z1349,Z6512,Z1349,Z1349⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7305 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3780⟩,⟨⟨(R Z623 u15 15),(R (R (R Z5842 u48 48) u63 63) u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1698 65),(R Z6712 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R Z7716 u116 116),Z2655,Z2655⟩,(R Z4595 u48 48)⟩,⟨⟨Z864,Z6074,Z864,Z864⟩,⟨Z1829,Z6885,Z1829,Z1829⟩,(R u57 Z3033 57),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5480 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z6344 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z7135 u116 116),Z2083,Z2083⟩,Z3564⟩,⟨⟨Z472,(R (R Z5731 u63 63) u127 127),Z472,Z472⟩,⟨(R u12 Z1397 12),(R Z6562 u116 116),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 Z2388 126),Z7428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3868⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5868 u60 60) u63 63) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1743,Z6749,Z1743,Z1743⟩,⟨(R u126 Z2809 126),Z7769,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4929⟩,⟨⟨Z910,Z6128,Z910,Z910⟩,⟨(R (R Z1868 u108 108) u116 116),Z6903,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u126 Z3197 126),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5531 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z6408,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7164,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3633⟩,⟨⟨(R u79 Z532 79),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1495,(R Z6614 u108 108),Z1495,Z1495⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7481 u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,(R Z4243 u56 56)⟩,⟨⟨Z701,Z5982,Z701,Z701⟩,⟨Z1762,Z6801,Z1762,Z1762⟩,⟨Z2914,(R Z7794 u116 116),Z2914,Z2914⟩,Z4968⟩,⟨⟨(R u84 Z1002 84),Z6180,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6951,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3325,(R (R (R Z5311 u56 56) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5575 u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6456,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2207,Z7241,Z2207,Z2207⟩,Z3707⟩,⟨⟨(R u12 Z559 12),(R Z5807 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z6660 u108 108),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2576,(R Z7614 u108 108),Z2576,Z2576⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u32 (R u12 Z770 12) 32),Z6020,(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6852 u108 108),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z2954 121),(R (R Z7844 u108 108) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z5034 u60 60)⟩,⟨⟨Z1049,Z6232,Z1049,Z1049⟩,⟨Z1959,(R Z7025 u116 116),Z1959,Z1959⟩,Z3390,(R (R Z5372 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5388 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6252,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1974,Z7048,Z1974,Z1974⟩,Z3441⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1326,Z6472,Z1326,Z1326⟩,⟨(R Z2238 u108 108),Z7258,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3718⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5816 u60 60) u63 63) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6676 u108 108),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2608 u116 116),Z7637,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4389⟩,⟨⟨(R u1 Z814 1),Z6032,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z6861 u116 116),Z1818,Z1818⟩,(R u121 Z2959 121),(R (R Z5040 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5427 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,Z6308,Z1112,Z1112⟩,⟨(R (R Z2054 u48 48) u56 56),Z7092,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3519⟩,⟨⟨(R u65 Z418 65),(R (R Z5697 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z6532,Z1372,Z1372⟩,⟨Z2339,(R Z7368 u116 116),Z2339,Z2339⟩,Z3806⟩,⟨⟨Z631,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z631,Z631⟩,⟨Z1706,Z6731,Z1706,Z1706⟩,⟨(R Z2660 u116 116),(R Z7739 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4659 u48 48) u117 117)⟩,⟨⟨(R u84 Z894 84),(R Z6094 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,Z6890,Z1834,Z1834⟩,(R u121 Z3058 121),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5494,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z6364,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z7146,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3574⟩,⟨⟨Z485,(R Z5744 u56 56),Z485,Z485⟩,⟨(R u84 Z1429 84),Z6580,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z7448,Z2401,Z2401⟩,Z4063⟩,⟨⟨Z679,Z5954,Z679,Z679⟩,⟨Z1751,(R Z6762 u116 116),Z1751,Z1751⟩,⟨(R u126 Z2818 126),(R Z7778 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4946⟩,⟨⟨(R Z941 u20 20),Z6142,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1876,Z6920,Z1876,Z1876⟩,(R u126 Z3206 126),(R Z5290 u60 60)⟩⟩,⟨⟨⟨Z269,Z5545,Z269,Z269⟩,⟨(R u121 Z1271 121),Z6422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z7192,Z2171,Z2171⟩,Z3651⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1533 126),Z6632,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2507,Z7546,Z2507,Z2507⟩,Z4275⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5992,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1773,Z6823,Z1773,Z1773⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7808 u108 108),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4993⟩,⟨⟨(R u84 Z1013 84),Z6200,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,Z3353,(R (R Z5326 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5399 u48 48) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z6264,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z7059,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3451⟩,⟨⟨(R u7 Z338 7),(R (R Z5662 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1337,(R Z6486 u116 116),Z1337,Z1337⟩,⟨Z2244,(R Z7274 u108 108),Z2244,Z2244⟩,Z3739⟩,⟨⟨(R u12 Z570 12),(R Z5828 u117 117),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u1 Z1663 1),(R Z6692 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7656 u108 108),Z2613,Z2613⟩,Z4531⟩,⟨⟨(R u65 Z843 65),Z6048,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6868,Z1822,Z1822⟩,(R u121 Z2963 121),(R Z5048 u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5453 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1123,Z6320,Z1123,Z1123⟩,⟨Z2070,Z7118,Z2070,Z2070⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5706 u56 56) u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z6542,Z1389,Z1389⟩,⟨Z2346,Z7404,Z2346,Z2346⟩,Z3830⟩,⟨⟨Z644,(R (R Z5860 u56 56) u60 60),Z644,Z644⟩,⟨Z1726,Z6739,Z1726,Z1726⟩,⟨(R Z2664 u116 116),(R Z7752 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4683 u56 56)⟩,⟨⟨(R u84 Z902 84),Z6112,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1838,Z6894,Z1838,Z1838⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5500 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z6376,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z7150 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3594⟩,⟨⟨(R Z489 u76 76),(R Z5754 u48 48),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,(R Z6596 u116 116),Z1461,Z1461⟩,⟨(R u79 Z2431 79),(R Z7459 u116 116),(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z686,Z5964,Z686,Z686⟩,⟨Z1755,Z6784,Z1755,Z1755⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7783 u108 108),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4955⟩,⟨⟨(R u84 Z947 84),Z6160,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z6931,Z1893,Z1893⟩,(R (R u126 Z3210 126) u128 128),(R Z5301 u60 60)⟩⟩,⟨⟨⟨Z293,(R (R Z5558 u63 63) u127 127),Z293,Z293⟩,⟨(R u121 Z1279 121),(R Z6434 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u108 108),(R Z7200 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3674⟩,⟨⟨(R u12 Z552 12),(R Z5792 u117 117),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u126 Z1545 126),(R Z6640 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2535 121),(R Z7550 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6004,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1789,Z6843,Z1789,Z1789⟩,⟨(R u57 Z2947 57),(R Z7823 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z5012⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6212,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6980 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3376,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5410 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6280 u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z7076,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3458⟩,⟨⟨(R u7 Z342 7),(R Z5673 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z6500,Z1341,Z1341⟩,⟨Z2295,(R Z7289 u108 108),Z2295,Z2295⟩,Z3763⟩,⟨⟨Z609,(R (R (R Z5836 u56 56) u63 63) u127 127),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z6704 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z7693 u108 108),Z2632,Z2632⟩,(R Z4575 u117 117)⟩,⟨⟨(R u65 Z854 65),Z6064,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R (R Z6879 u108 108) u116 116),Z1826,Z1826⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z5055 u56 56) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5472 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z6336 u108 108),Z1127,Z1127⟩,⟨(R (R Z2079 u72 72) u103 103),Z7131,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3546⟩,⟨⟨(R u12 Z453 12),(R Z5723 u60 60),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1393,Z6552,Z1393,Z1393⟩,⟨(R u126 Z2382 126),Z7418,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3854⟩,⟨⟨Z654,(R (R Z5864 u60 60) u117 117),Z654,Z654⟩,⟨Z1739,(R Z6744 u108 108),Z1739,Z1739⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7764 u108 108) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z4729 u60 60) u63 63) u127 127)⟩,⟨⟨(R u84 Z906 84),Z6120,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1857,Z6898,Z1857,Z1857⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z5508 u60 60) u63 63) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z6396 u116 116),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2136,(R Z7159 u108 108),Z2136,Z2136⟩,Z3613⟩,⟨⟨Z493,(R Z5766 u60 60),Z493,Z493⟩,⟨Z1476,Z6606,Z1476,Z1476⟩,⟨Z2482,(R Z7470 u108 108),Z2482,Z2482⟩,Z4211⟩,⟨⟨Z695,Z5976,Z695,Z695⟩,⟨Z1759,Z6794,Z1759,Z1759⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z7791 u108 108),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4964 u60 60)⟩,⟨⟨(R u84 Z998 84),Z6168,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z6941,Z1902,Z1902⟩,Z3321,(R (R Z5308 u60 60) u117 117)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5564 u60 60),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6446,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2194,(R Z7223 u108 108),Z2194,Z2194⟩,Z3689⟩,⟨⟨(R u12 Z556 12),(R (R (R Z5801 u48 48) u63 63) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u32 Z1554 32),Z6650,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 Z2548 121),Z7598,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4343 u48 48)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z6012,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1794,Z6848,Z1794,Z1794⟩,⟨(R u121 Z2951 121),(R Z7830 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z5022 u48 48)⟩,⟨⟨Z1044,Z6224,Z1044,Z1044⟩,⟨Z1952,Z7009,Z1952,Z1952⟩,Z3385,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5417 u60 60) u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z6292,Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z7085,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3501⟩,⟨⟨(R u1 Z389 1),(R (R Z5686 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z6516,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z7313,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3782⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5846 u48 48) u63 63) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1700 65),Z6713,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z7733,Z2656,Z2656⟩,(R (R Z4619 u63 63) u127 127)⟩,⟨⟨Z882,Z6076,Z882,Z882⟩,⟨Z1830,Z6886,Z1830,Z1830⟩,(R u57 Z3034 57),Z5213⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5483,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z6348,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z7137,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3566⟩,⟨⟨Z473,(R (R Z5736 u48 48) u60 60),Z473,Z473⟩,⟨(R u32 (R u12 Z1400 12) 32),(R Z6564 u116 116),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R u126 Z2390 126),Z7437,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3875⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5869 u56 56) u60 60) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,Z6754,Z1744,Z1744⟩,⟨(R u126 Z2812 126),Z7771,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4930 u48 48)⟩,⟨⟨Z915,Z6130,Z915,Z915⟩,⟨(R (R Z1869 u108 108) u116 116),Z6905,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u126 Z3198 126),Z5277⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5534,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z6412,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),(R Z7165 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3642⟩,⟨⟨Z535,(R Z5777 u60 60),Z535,Z535⟩,⟨Z1496,Z6620,Z1496,Z1496⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7484 u108 108) u116 116),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z4255⟩,⟨⟨Z702,Z5984,Z702,Z702⟩,⟨Z1763,(R Z6802 u108 108),Z1763,Z1763⟩,⟨Z2920,(R Z7796 u116 116),Z2920,Z2920⟩,Z4971⟩,⟨⟨(R u84 Z1004 84),Z6184,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6952,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3326,(R (R (R Z5312 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5576 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1319,Z6460,Z1319,Z1319⟩,⟨Z2213,Z7245,Z2213,Z2213⟩,Z3710⟩,⟨⟨(R u12 Z560 12),(R (R Z5810 u63 63) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u32 Z1611 32),Z6664,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7615,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4375⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R Z6022 u116 116),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6854 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2955 121),(R (R Z7849 u108 108) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z1054,Z6236,Z1054,Z1054⟩,⟨Z1963,Z7026,Z1963,Z1963⟩,Z3425,Z5373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5389 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6256,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1975,(R Z7049 u108 108),Z1975,Z1975⟩,Z3443⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5585 u56 56) u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1328,Z6476,Z1328,Z1328⟩,⟨(R Z2239 u108 108),(R Z7261 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3733⟩,⟨⟨(R u12 Z565 12),(R (R (R Z5822 u48 48) u63 63) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u32 Z1623 32),Z6680,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2610 u116 116),(R Z7648 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u1 Z817 1),Z6036,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6864,Z1819,Z1819⟩,(R u121 Z2960 121),(R (R (R Z5041 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5428 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z6312,Z1114,Z1114⟩,⟨(R (R Z2055 u48 48) u56 56),Z7097,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3521⟩,⟨⟨(R u65 Z421 65),(R (R Z5701 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z6534,Z1373,Z1373⟩,⟨Z2342,(R Z7379 u108 108),Z2342,Z2342⟩,Z3808⟩,⟨⟨Z632,(R Z5854 u56 56),Z632,Z632⟩,⟨Z1712,Z6732,Z1712,Z1712⟩,⟨(R Z2661 u116 116),(R Z7744 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4663 u48 48) u56 56)⟩,⟨⟨Z897,Z6100,Z897,Z897⟩,⟨Z1835,Z6891,Z1835,Z1835⟩,(R u121 Z3059 121),Z5223⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5497 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z6368,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z7147,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3575⟩,⟨⟨Z486,(R (R Z5748 u60 60) u117 117),Z486,Z486⟩,⟨(R u84 Z1435 84),Z6584,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2425 u15 15) u48 48) u63 63),(R Z7449 u108 108),(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R (R Z2425 u15 15) u48 48) u63 63)⟩,(R Z4095 u48 48)⟩,⟨⟨Z680,Z5956,Z680,Z680⟩,⟨Z1752,Z6769,Z1752,Z1752⟩,⟨(R Z2821 u117 117),Z7779,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4950 u60 60)⟩,⟨⟨(R Z942 u20 20),Z6144,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,Z6923,Z1879,Z1879⟩,(R u126 Z3207 126),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5549 u60 60),Z270,Z270⟩,⟨(R u121 Z1274 121),Z6424,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,Z7193,Z2180,Z2180⟩,Z3663⟩,⟨⟨(R u12 Z549 12),(R (R Z5786 u56 56) u60 60),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u126 Z1535 126),Z6634,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z7547,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4279⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5996,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1782,Z6839,Z1782,Z1782⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7810 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z5000 u60 60)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6202,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,Z6973,Z1931,Z1931⟩,Z3372,(R Z5333 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5401 u48 48) u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,Z6268,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z7066 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3454⟩,⟨⟨(R u7 Z339 7),(R Z5665 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1338,(R Z6488 u116 116),Z1338,Z1338⟩,⟨(R u12 Z2246 12),(R Z7276 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3741⟩,⟨⟨Z599,(R Z5829 u56 56),Z599,Z599⟩,⟨(R u1 Z1666 1),(R (R Z6694 u108 108) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7661,Z2619,Z2619⟩,(R Z4539 u117 117)⟩,⟨⟨(R u65 Z845 65),Z6052,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z6872 u116 116),Z1823,Z1823⟩,(R u121 Z2964 121),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5462 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,Z6324,Z1124,Z1124⟩,⟨Z2073,Z7123,Z2073,Z2073⟩,Z3533⟩,⟨⟨Z436,(R (R (R Z5707 u60 60) u63 63) u127 127),Z436,Z436⟩,⟨Z1390,Z6544,Z1390,Z1390⟩,⟨Z2347,Z7406,Z2347,Z2347⟩,Z3833⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5861 u56 56) u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1729,Z6741,Z1729,Z1729⟩,⟨Z2665,(R Z7755 u108 108),Z2665,Z2665⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),Z6114,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1845,Z6895,Z1845,Z1845⟩,(R (R Z3119 u116 116) u128 128),(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5502 u63 63) u127 127),Z141,Z141⟩,⟨(R u32 Z1196 32),Z6380,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2125 121),Z7153,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3595⟩,⟨⟨(R Z490 u76 76),Z5755,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6600,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u79 Z2434 79),(R Z7466 u116 116),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z4191⟩,⟨⟨Z689,Z5968,Z689,Z689⟩,⟨Z1756,Z6788,Z1756,Z1756⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z7785 u116 116),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4958⟩,⟨⟨(R u84 Z952 84),(R Z6162 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1894,Z6937,Z1894,Z1894⟩,Z3318,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5559 u48 48),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),Z6440,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z7203,Z2187,Z2187⟩,Z3675⟩,⟨⟨(R u12 Z553 12),(R Z5794 u60 60),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 Z1546 126),Z6644,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R Z7557 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4303 u56 56)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6006,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1790,(R Z6844 u108 108),Z1790,Z1790⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7825 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z5015⟩,⟨⟨Z1023,Z6216,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z6986,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3378,Z5357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5411 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6284,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z7077,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3489⟩,⟨⟨(R u7 Z343 7),(R Z5678 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1346,Z6504,Z1346,Z1346⟩,⟨Z2310,(R Z7290 u116 116),Z2310,Z2310⟩,Z3775⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5837 u60 60) u63 63) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1694 65),Z6708,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,(R Z7714 u108 108),Z2651,Z2651⟩,(R Z4579 u56 56)⟩,⟨⟨(R u65 Z856 65),Z6068,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z6881 u116 116),Z1827,Z1827⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z5056 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5473,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z6340,Z1128,Z1128⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7133 u108 108),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3551⟩,⟨⟨(R u12 Z456 12),(R (R Z5724 u63 63) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1394,(R Z6554 u108 108),Z1394,Z1394⟩,⟨(R u126 Z2384 126),(R Z7421 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3861⟩,⟨⟨Z657,(R (R Z5866 u56 56) u60 60),Z657,Z657⟩,⟨Z1740,Z6745,Z1740,Z1740⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7766 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z4731 u60 60) u63 63) u127 127)⟩,⟨⟨Z908,Z6124,Z908,Z908⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6899 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u126 (R u121 Z3156 121) 126),Z5271⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5523,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z6400,Z1235,Z1235⟩,⟨Z2151,(R Z7161 u116 116),Z2151,Z2151⟩,Z3620⟩,⟨⟨(R u12 Z503 12),(R (R Z5767 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1481,Z6608,Z1481,Z1481⟩,⟨Z2489,(R Z7472 u116 116),Z2489,Z2489⟩,Z4221⟩,⟨⟨Z699,Z5978,Z699,Z699⟩,⟨Z1760,Z6795,Z1760,Z1760⟩,⟨Z2907,(R (R Z7792 u108 108) u116 116),Z2907,Z2907⟩,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u84 Z999 84),Z6172,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6944 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3322,(R (R (R Z5309 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5565 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6448,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2196,Z7224,Z2196,Z2196⟩,Z3691⟩,⟨⟨(R u12 Z557 12),(R Z5805 u60 60),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1579 u15 15) u63 63),Z6652,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R Z2556 u117 117),(R Z7603 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4347⟩,⟨⟨(R u79 Z754 79),(R Z6014 u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,Z6849,Z1799,Z1799⟩,⟨(R u121 Z2952 121),Z7831,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨Z1046,(R Z6226 u116 116),Z1046,Z1046⟩,⟨Z1954,(R Z7018 u108 108),Z1954,Z1954⟩,Z3386,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5420,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,Z6296,Z1107,Z1107⟩,⟨Z2030,Z7088,Z2030,Z2030⟩,Z3503⟩,⟨⟨(R u1 Z392 1),(R (R Z5691 u48 48) u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z6520 u108 108),Z1364,Z1364⟩,⟨Z2330,Z7337,Z2330,Z2330⟩,Z3783⟩,⟨⟨(R u79 Z626 79),(R (R (R (R Z5849 u48 48) u63 63) u117 117) u127 127),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1701 65),Z6717,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z7734,Z2657,Z2657⟩,(R Z4635 u117 117)⟩,⟨⟨(R Z887 u20 20),Z6080,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,Z6887,Z1831,Z1831⟩,(R u121 Z3046 121),Z5214⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5486 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z6352,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z7140,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3568⟩,⟨⟨Z476,(R (R (R Z5737 u48 48) u63 63) u127 127),Z476,Z476⟩,⟨(R u32 (R u12 Z1406 12) 32),Z6568,(R u32 (R u12 Z1406 12) 32),(R u32 (R u12 Z1406 12) 32)⟩,⟨(R u126 Z2391 126),Z7439,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3881⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5870 u56 56) u63 63) u117 117) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1746,Z6755,Z1746,Z1746⟩,⟨(R u126 Z2813 126),(R Z7772 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4934 u56 56)⟩,⟨⟨Z917,Z6136,Z917,Z917⟩,⟨(R (R Z1870 u108 108) u116 116),Z6906,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u126 Z3199 126),(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5538 u117 117),Z247,Z247⟩,⟨(R u121 Z1265 121),Z6416,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7166,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3644⟩,⟨⟨(R u79 Z538 79),(R (R Z5778 u63 63) u127 127),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1497,(R Z6622 u116 116),Z1497,Z1497⟩,⟨(R Z2504 u128 128),(R Z7535 u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z4259⟩,⟨⟨Z703,Z5986,Z703,Z703⟩,⟨Z1764,Z6811,Z1764,Z1764⟩,⟨(R (R Z2925 u116 116) u128 128),Z7798,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,(R Z4975 u117 117)⟩,⟨⟨(R u84 Z1007 84),Z6188,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6953,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3328,(R Z5320 u48 48)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5577 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1320,Z6462,Z1320,Z1320⟩,⟨Z2233,Z7248,Z2233,Z2233⟩,Z3712⟩,⟨⟨(R u12 Z561 12),(R (R Z5812 u60 60) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u32 Z1612 32),(R Z6668 u116 116),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7627 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4377⟩,⟨⟨(R u79 Z788 79),(R Z6024 u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1815 u67 67),Z6856,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2956 121),(R Z7852 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z5036 u48 48)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6240,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1971,Z7038,Z1971,Z1971⟩,Z3428,Z5376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5396 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z6260,Z1076,Z1076⟩,⟨Z1976,Z7053,Z1976,Z1976⟩,Z3446⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5586 u60 60) u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1331,(R Z6480 u108 108),Z1331,Z1331⟩,⟨(R Z2240 u108 108),Z7262,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3737⟩,⟨⟨(R u12 Z566 12),(R Z5826 u60 60),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6684 u116 116),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2611,(R Z7650 u116 116),Z2611,Z2611⟩,(R Z4411 u56 56)⟩,⟨⟨(R u1 Z823 1),Z6040,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z6865 u108 108),Z1820,Z1820⟩,(R u121 Z2961 121),(R Z5045 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5429 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,Z6316,Z1118,Z1118⟩,⟨Z2067,Z7102,Z2067,Z2067⟩,Z3524⟩,⟨⟨(R u65 Z422 65),(R (R Z5703 u60 60) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z6536,Z1384,Z1384⟩,⟨Z2344,(R Z7381 u116 116),Z2344,Z2344⟩,Z3809⟩,⟨⟨Z635,(R (R Z5858 u60 60) u117 117),Z635,Z635⟩,⟨Z1723,Z6733,Z1723,Z1723⟩,⟨(R Z2662 u116 116),Z7749,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R (R Z4671 u48 48) u63 63) u127 127)⟩,⟨⟨Z899,Z6104,Z899,Z899⟩,⟨Z1836,Z6892,Z1836,Z1836⟩,(R u121 Z3060 121),Z5224⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5498 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z6370,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z7148 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3589⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6588 u108 108),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2427 u15 15) u63 63),(R Z7451 u116 116),(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z4099⟩,⟨⟨Z681,Z5958,Z681,Z681⟩,⟨Z1753,(R Z6777 u116 116),Z1753,Z1753⟩,⟨Z2825,(R Z7780 u116 116),Z2825,Z2825⟩,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z943,Z6148,Z943,Z943⟩,⟨Z1885,Z6926,Z1885,Z1885⟩,(R u126 Z3208 126),(R (R Z5296 u48 48) u60 60)⟩⟩,⟨⟨⟨Z290,(R (R Z5550 u63 63) u127 127),Z290,Z290⟩,⟨(R u121 Z1276 121),Z6428,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u108 108),Z7197,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3666⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5787 u56 56) u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1536 126),Z6636,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2512 57),(R Z7548 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4283⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5998,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1787,Z6841,Z1787,Z1787⟩,⟨(R u57 Z2945 57),(R (R Z7813 u108 108) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z5010 u60 60)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6204,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1937,Z6974,Z1937,Z1937⟩,Z3373,(R (R Z5339 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5402 u48 48) u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,Z6272,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z7072,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3455⟩,⟨⟨(R u7 Z340 7),(R Z5670 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,Z6492,Z1339,Z1339⟩,⟨(R u12 Z2251 12),Z7277,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3754⟩,⟨⟨Z605,(R (R Z5831 u63 63) u127 127),Z605,Z605⟩,⟨(R u1 Z1672 1),(R Z6698 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z7663 u108 108),Z2620,Z2620⟩,(R Z4543 u56 56)⟩,⟨⟨(R u65 Z847 65),Z6056,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z6874 u108 108),Z1824,Z1824⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5052 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5463 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z6328,Z1125,Z1125⟩,⟨(R Z2077 u103 103),Z7128,(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z3534⟩,⟨⟨Z440,(R Z5715 u60 60),Z440,Z440⟩,⟨Z1391,Z6548,Z1391,Z1391⟩,⟨(R u126 Z2377 126),(R Z7409 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3837⟩,⟨⟨Z652,(R (R (R Z5862 u60 60) u63 63) u127 127),Z652,Z652⟩,⟨Z1734,Z6742,Z1734,Z1734⟩,⟨Z2669,(R Z7757 u116 116),Z2669,Z2669⟩,(R (R Z4711 u56 56) u117 117)⟩,⟨⟨(R u84 Z904 84),Z6116,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1848,Z6896,Z1848,Z1848⟩,(R (R Z3120 u108 108) u128 128),(R Z5256 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6386 u108 108),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),(R Z7156 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3596⟩,⟨⟨Z491,(R Z5759 u60 60),Z491,Z491⟩,⟨(R (R Z1470 u30 30) u61 61),Z6602,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u79 Z2440 79),Z7468,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z4195⟩,⟨⟨Z690,Z5972,Z690,Z690⟩,⟨Z1757,(R Z6789 u108 108),Z1757,Z1757⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z7787 u108 108),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4961⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6164 u116 116),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1895,Z6939,Z1895,Z1895⟩,Z3319,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5560,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1282,(R Z6442 u116 116),Z1282,Z1282⟩,⟨(R Z2188 u108 108),Z7204,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3677⟩,⟨⟨(R u12 Z554 12),(R (R Z5795 u63 63) u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1547 u96 96),(R Z6646 u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2542 121),Z7588,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6008,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1791,Z6845,Z1791,Z1791⟩,⟨(R u121 Z2949 121),(R (R Z7828 u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z5019 u60 60)⟩,⟨⟨Z1032,(R Z6218 u108 108),Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6997 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3382,(R Z5361 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z6286 u116 116),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z7078 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3498⟩,⟨⟨(R u7 Z344 7),(R (R Z5679 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1347,Z6508,Z1347,Z1347⟩,⟨(R (R Z2316 u46 46) u61 61),Z7298,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3778⟩,⟨⟨(R Z621 u15 15),(R (R Z5841 u48 48) u60 60),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1695 65),(R Z6710 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z7715,Z2652,Z2652⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z859,Z6072,Z859,Z859⟩,⟨Z1828,Z6884,Z1828,Z1828⟩,(R u57 Z3032 57),(R Z5206 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5475,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z6342 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2081 u72 72) u103 103),Z7134,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3563⟩,⟨⟨Z459,(R Z5730 u60 60),Z459,Z459⟩,⟨(R u32 Z1395 32),Z6560,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u126 Z2386 126),Z7427,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3866⟩,⟨⟨Z663,(R (R (R Z5867 u56 56) u63 63) u127 127),Z663,Z663⟩,⟨Z1741,(R Z6746 u116 116),Z1741,Z1741⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7768 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4925⟩,⟨⟨Z909,Z6126,Z909,Z909⟩,⟨(R Z1867 u116 116),Z6900,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5530 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z6404,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7163 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3632⟩,⟨⟨(R Z519 u15 15),(R (R Z5772 u48 48) u60 60),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1487,Z6610,Z1487,Z1487⟩,⟨Z2495,Z7473,Z2495,Z2495⟩,(R Z4239 u117 117)⟩,⟨⟨Z700,Z5980,Z700,Z700⟩,⟨Z1761,Z6799,Z1761,Z1761⟩,⟨Z2908,(R Z7793 u108 108),Z2908,Z2908⟩,Z4967⟩,⟨⟨(R u84 Z1001 84),Z6176,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6947,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3324,(R (R Z5310 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R Z5571 u48 48) u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6452,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2198,Z7227,Z2198,Z2198⟩,Z3696⟩,⟨⟨(R u12 Z558 12),(R (R Z5806 u63 63) u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u79 Z1591 79),Z6656,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2560,Z7604,Z2560,Z2560⟩,(R Z4359 u56 56)⟩,⟨⟨Z758,(R Z6016 u108 108),Z758,Z758⟩,⟨Z1805,Z6851,Z1805,Z1805⟩,⟨(R u121 Z2953 121),(R (R Z7838 u108 108) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z5031⟩,⟨⟨Z1047,(R Z6228 u116 116),Z1047,Z1047⟩,⟨Z1957,(R Z7020 u116 116),Z1957,Z1957⟩,Z3388,(R Z5371 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5423,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,Z6300,Z1108,Z1108⟩,⟨(R Z2052 u48 48),Z7090,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3505⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5692 u48 48) u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1365,Z6524,Z1365,Z1365⟩,⟨Z2332,(R Z7358 u108 108),Z2332,Z2332⟩,Z3801⟩,⟨⟨(R u79 Z628 79),(R (R (R Z5850 u48 48) u56 56) u60 60),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1703 65),Z6719,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z7735,Z2658,Z2658⟩,(R Z4639 u56 56)⟩,⟨⟨(R u84 Z891 84),Z6084,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,Z6888,Z1832,Z1832⟩,(R u121 Z3047 121),Z5217⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5487 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z6356,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z7141 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3569⟩,⟨⟨Z483,(R Z5741 u60 60),Z483,Z483⟩,⟨(R u84 Z1422 84),Z6572,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2393 126),(R Z7442 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4055⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5871 u60 60) u63 63) u117 117) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1749,Z6759,Z1749,Z1749⟩,⟨(R u126 Z2815 126),(R Z7774 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z938 u20 20),Z6138,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z6911,Z1871,Z1871⟩,(R u126 Z3204 126),Z5286⟩⟩,⟨⟨⟨Z267,(R (R Z5541 u63 63) u127 127),Z267,Z267⟩,⟨(R u121 Z1268 121),Z6418,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7168 u108 108) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3645⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5782 u63 63) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1498,Z6626,Z1498,Z1498⟩,⟨(R (R Z2505 u108 108) u128 128),Z7539,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z4267⟩,⟨⟨Z704,Z5988,Z704,Z704⟩,⟨Z1765,Z6817,Z1765,Z1765⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7799 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z6192,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,(R Z6955 u108 108),Z1924,Z1924⟩,Z3351,Z5322⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5578 u56 56),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1322,Z6464,Z1322,Z1322⟩,⟨(R Z2236 u108 108),(R Z7253 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3713⟩,⟨⟨(R u12 Z562 12),(R (R Z5814 u56 56) u60 60),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u32 Z1614 32),Z6672,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7630 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4383⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z6026,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6858,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u121 Z2957 121),(R Z5037 u48 48)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6244,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1972,Z7043,Z1972,Z1972⟩,Z3433,(R Z5380 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26446 ok26446)
