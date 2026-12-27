import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s12335 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 14564335753) (lf 1040507) (lf 1117018066544001114)) (node (lf 1695903) (lf 1531272257522401300) (lf 3539285) (lf 6051225687487578062860)) (node (lf 14966579355) (lf 7181475939) (lf 128655075401834) (lf 14966579355)) (node (lf 12819226791) (lf 69826572574799) (lf 16644489244) (lf 12819226791))) (node (node (lf 4630618117) (lf 44535388921925) (lf 3318163) (lf 1144050660230021222)) (node (lf 10134659219) (lf 14564368537) (lf 3506533) (lf 8781343814799604269076)) (node (lf 15235063971) (lf 13134568226422340206660) (lf 125353654517846) (lf 15235063971)) (node (lf 1107989974220161174) (lf 9372026984762366017710) (lf 136354475016236) (lf 1107989974220161174))) (node (node (lf 1237127) (lf 14027448519) (lf 3408169) (lf 5682272789415183171592)) (node (lf 116558232961156) (lf 999919527894007962) (lf 3416479) (lf 6272640672762163413028)) (node (lf 100617059360931) (lf 1071983720075411622) (lf 136355146457194) (lf 100617059360931)) (node (lf 4765294659) (lf 16174940336) (lf 136353132675130) (lf 4765294659))) (node (node (lf 81000833945388945089052676) (lf 16174948557) (lf 3178821) (lf 8191102041038283653128)) (node (lf 50031738724379) (lf 1144037465621381278) (lf 16644243591) (lf 50031738724379)) (node (lf 1053937981793255562) (lf 129207784521898) (lf 128655075508330) (lf 1053937981793255562)) (node (lf 15369609413) (lf 135255098540210) (lf 1144050658485190732) (lf 15369609413)))) (node (node (node (lf 1335429) (lf 118760544960648) (lf 25502367852) (lf 1144050659424714842)) (node (lf 5435957261) (lf 118761551593620) (lf 3490135) (lf 6051252709085342334988)) (node (lf 1318945) (lf 6913024067) (lf 16644104250) (lf 1318945)) (node (lf 7583703085) (lf 132507192090831) (lf 136354475016220) (lf 7583703085))) (node (node (lf 11074084997) (lf 12249124497688531386380) (lf 3227913) (lf 630578722877046792)) (node (lf 14161207443) (lf 136904298930329) (lf 3539307) (lf 8781415872393642328084)) (node (lf 8338730055520019054755) (lf 15369781444) (lf 139647037456470) (lf 8338730055520019054755)) (node (lf 11585104751532957909034) (lf 9372022478413690945710) (lf 136355548889132) (lf 11585104751532957909034))) (node (node (lf 10268778629) (lf 14966972619) (lf 3375413) (lf 8191029983444245594120)) (node (lf 100615582834835) (lf 69825498701911) (lf 3539325) (lf 8191291228506517274698)) (node (lf 1035923583015338118) (lf 7047274597) (lf 139654620758023) (lf 1035923583015338118)) (node (lf 15235326147) (lf 1007699) (lf 136354743484474) (lf 15235326147))) (node (node (lf 112159649513604) (lf 15101206673) (lf 3260743) (lf 7305766411889671651336)) (node (lf 18143888236557) (lf 53332287299617) (lf 16644104220) (lf 18143888236557)) (node (lf 11068532859376786292772) (lf 7315742797) (lf 16644243514) (lf 11068532859376786292772)) (node (lf 8412670172895966150788) (lf 7986798679) (lf 1117019165652992084) (lf 8412670172895966150788)))) (node (node (node (lf 1335435) (lf 58829979623499) (lf 14093884496544365527102) (lf 1117024664016519264)) (node (lf 11879456909) (lf 103367511432038939215151174) (lf 3408225) (lf 8191093036038052151308)) (node (lf 10805780625) (lf 15369789635) (lf 1080976070084001868) (lf 10805780625)) (node (lf 483379) (lf 132507192058031) (lf 136355548889116) (lf 483379))) (node (node (lf 11074183301) (lf 114362968260748) (lf 3260687) (lf 999876091345354764)) (node (lf 1946329093) (lf 52232909840411) (lf 3482023) (lf 6272631660065350516762)) (node (lf 827429) (lf 15369535652) (lf 136354475335776) (lf 827429)) (node (lf 12819292335) (lf 13577312605488510992464) (lf 136353670414420) (lf 12819292335))) (node (node (lf 106507) (lf 1712209) (lf 3506485) (lf 7305604282303086018568)) (node (lf 88520954929289) (lf 123710025195679) (lf 3441023) (lf 88520954929289)) (node (lf 860197) (lf 61030076604459) (lf 16644243484) (lf 860197)) (node (lf 1613893) (lf 679987) (lf 139654620758074) (lf 1613893))) (node (node (lf 1433745) (lf 5839167571) (lf 3391821) (lf 8781541966586139164680)) (node (lf 1279039888305586188) (lf 123710025179297) (lf 12214951994) (lf 1279039888305586188)) (node (lf 7449600047) (lf 7584194605) (lf 136354072821850) (lf 7449600047)) (node (lf 98531217821735768159698950) (lf 17114783975) (lf 136354072313942) (lf 98531217821735768159698950)))) (node (node (node (lf 1597603) (lf 129207314768067) (lf 140204243140798) (lf 1117024664284954724)) (node (lf 14027202705) (lf 53332287348821) (lf 3375461) (lf 8781415867995595816972)) (node (lf 2886000675) (lf 15772442819) (lf 136353670029396) (lf 2886000675)) (node (lf 169328146415636) (lf 140203773485263) (lf 136353132675116) (lf 169328146415636))) (node (node (lf 188423) (lf 5302214727) (lf 3522845) (lf 5460866824533992112136)) (node (lf 117108257235077) (lf 122060489244874) (lf 3187075) (lf 8191291202118238208026)) (node (lf 125355399856260) (lf 131407143526567) (lf 136354743771236) (lf 125355399856260)) (node (lf 140200551833759) (lf 16175186128) (lf 136354744156260) (lf 140200551833759))) (node (node (lf 1400971) (lf 14027448525) (lf 3473723) (lf 7010501413119470108680)) (node (lf 972861642219094152) (lf 1144037465621479630) (lf 12215058443) (lf 972861642219094152)) (node (lf 1400875) (lf 109412288167125515646877738) (lf 12215058518) (lf 1400875)) (node (lf 14295802051) (lf 2023603) (lf 1117018065604477004) (lf 14295802051))) (node (node (lf 1695883) (lf 46734814781461) (lf 3375445) (lf 6124985642184786214924)) (node (lf 4228112407) (lf 1013431976446263456) (lf 119858982379610) (lf 4228112407)) (node (lf 16040468655) (lf 1957999) (lf 136355146563690) (lf 16040468655)) (node (lf 14564335815) (lf 16712122584) (lf 136355146186838) (lf 14564335815))))) (node (node (node (node (lf 1106053) (lf 118761216065732) (lf 1007723) (lf 1117021365078933594)) (node (lf 1695919) (lf 118761551708356) (lf 3359063) (lf 6272586616372495335436)) (node (lf 12819095703) (lf 6778806339) (lf 16644489351) (lf 12819095703)) (node (lf 16040452263) (lf 69826438324327) (lf 16643473436) (lf 16040452263))) (node (node (lf 4630683653) (lf 42336231399437) (lf 3326211) (lf 1117024664687607914)) (node (lf 10403094675) (lf 136903762026649) (lf 3539301) (lf 6051252713483388846100)) (node (lf 11476983971) (lf 13134568226422340206628) (lf 131950724382806) (lf 11476983971)) (node (lf 1107986125593821334) (lf 8855513644349823500462) (lf 136354743484460) (lf 1107986125593821334))) (node (node (lf 1368199) (lf 14966989007) (lf 3440941) (lf 6272568599774962565128)) (node (lf 116558434312324) (lf 1826911) (lf 3441021) (lf 8191291207615796346916)) (node (lf 127005875298467) (lf 1108012517094375590) (lf 136355548889095) (lf 127005875298467)) (node (lf 5033746499) (lf 1007735) (lf 136353669611578) (lf 5033746499))) (node (node (lf 79174300680324) (lf 14027432081) (lf 3195205) (lf 7305676339897124077576)) (node (lf 86871821664394) (lf 1144036915530023070) (lf 16644243595) (lf 86871821664394)) (node (lf 128654538793098) (lf 1071985919098699946) (lf 131953610391664) (lf 128654538793098)) (node (lf 15369674949) (lf 2023543) (lf 136353669627988) (lf 15369674949)))) (node (node (node (lf 1597573) (lf 118761216065672) (lf 2089087) (lf 1117018066946654304)) (node (lf 5436088337) (lf 48934106488855) (lf 3359067) (lf 6272613637970259607564)) (node (lf 1297054836638056464) (lf 6913024035) (lf 16644137018) (lf 1297054836638056464)) (node (lf 16174686383) (lf 132507192090799) (lf 136354743484444) (lf 16174686383))) (node (node (lf 10000375941) (lf 12249124497688531337228) (lf 3244301) (lf 738667312957390860)) (node (lf 1220629) (lf 16711884953) (lf 3285391) (lf 8191048005539336503318)) (node (lf 1351717) (lf 15369781412) (lf 136354072682586) (lf 1351717)) (node (lf 11585104751532957909018) (lf 62129856946257) (lf 139654620758060) (lf 11585104751532957909018))) (node (node (lf 10268844169) (lf 14966972615) (lf 3391797) (lf 6051225685288554807304)) (node (lf 100615985504407) (lf 69825498701903) (lf 3359103) (lf 100615985504407)) (node (lf 8486322024707295297670) (lf 7584161895) (lf 139654620831870) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 1007667) (lf 1144039658134208570) (lf 13624729795))) (node (node (lf 81605370723245044590002182) (lf 16174948497) (lf 3293511) (lf 7305793433487435923464)) (node (lf 15944730714125) (lf 1585320401457315920) (lf 16644136988) (lf 15944730714125)) (node (lf 11068532857727317475340) (lf 7315742765) (lf 136353133297740) (lf 11068532857727317475340)) (node (lf 1630279) (lf 17114800375) (lf 1117021364676280404) (lf 1630279)))) (node (node (node (lf 1597579) (lf 99739700883462732043010058) (lf 140203773386943) (lf 1144050659827368032)) (node (lf 14026940557) (lf 103367511432038939215151126) (lf 3440993) (lf 738667311682322444)) (node (lf 123705863905425) (lf 15369789603) (lf 136353133158476) (lf 123705863905425)) (node (lf 12282388643) (lf 140203907735759) (lf 139654620758044) (lf 12282388643))) (node (node (lf 13221666949) (lf 112713499443340) (lf 3211543) (lf 76974069186572)) (node (lf 5704491029) (lf 12765696389844703002698) (lf 3359091) (lf 6493992588950267789338)) (node (lf 6778363941) (lf 1892455) (lf 136354475368544) (lf 6778363941)) (node (lf 12819292319) (lf 13577312605488510992432) (lf 16644489302) (lf 12819292319))) (node (node (lf 614411) (lf 53331750412365) (lf 3522869) (lf 8191047997842755108872)) (node (lf 119307817394327) (lf 140202833862815) (lf 3506559) (lf 119307817394327)) (node (lf 860209) (lf 109412288176133265261609034) (lf 12215058476) (lf 860209)) (node (lf 55531042086981) (lf 13651140118577370775602) (lf 136353132757068) (lf 55531042086981))) (node (node (lf 1695889) (lf 6107603027) (lf 3440973) (lf 8191264170624869285896)) (node (lf 2214846487) (lf 123709958062288) (lf 112162400985164) (lf 2214846487)) (node (lf 11879702699) (lf 7315693645) (lf 136354475475040) (lf 11879702699)) (node (lf 15503843527) (lf 17114783927) (lf 136354475016278) (lf 15503843527)))) (node (node (node (lf 7158066364012550996100) (lf 8043708269824413548682) (lf 140203706269886) (lf 1144050660095803492)) (node (lf 7674638256168252833928) (lf 15101272277) (lf 3391845) (lf 8191291194421656813580)) (node (lf 11208532131) (lf 15772442787) (lf 136353669611531) (lf 11208532131)) (node (lf 105015642742935) (lf 140203773452495) (lf 136353669611564) (lf 105015642742935))) (node (node (lf 319495) (lf 6375989323) (lf 3178785) (lf 5534653800828964536328)) (node (lf 83572884127876) (lf 122060489244826) (lf 3219847) (lf 8191327230915257237530)) (node (lf 125355399856260) (lf 131407143297191) (lf 136354743804004) (lf 125355399856260)) (node (lf 1144019320927797406) (lf 16175186096) (lf 136354878373990) (lf 1144019320927797406))) (node (node (lf 1663115) (lf 15101206735) (lf 3522875) (lf 8191093033839028895752)) (node (lf 972865490711134344) (lf 1008928926708908190) (lf 10201653334) (lf 972865490711134344)) (node (lf 58827831877675) (lf 130857656139978) (lf 123157517369440) (lf 58827831877675)) (node (lf 15369543875) (lf 1859795) (lf 1117019165116121164) (lf 15369543875))) (node (node (lf 1302663) (lf 48933972254741) (lf 3391829) (lf 6272559594774731063308)) (node (lf 6375596055) (lf 123709555343520) (lf 123157517230176) (lf 6375596055)) (node (lf 11745452199) (lf 62129856929895) (lf 136355549216880) (lf 11745452199)) (node (lf 14027382921) (lf 2040054) (lf 136355548889174) (lf 14027382921))))) (node (node (node (node (lf 1138821) (lf 972891882010476680) (lf 1007707) (lf 9371999951612480929882)) (node (lf 7600842271574581133446) (lf 118761551708308) (lf 3408215) (lf 6493947545257412608012)) (node (lf 14966579351) (lf 6778806307) (lf 16644489355) (lf 14966579351)) (node (lf 16040583343) (lf 132507192090855) (lf 136353132675100) (lf 16040583343))) (node (node (lf 9463472261) (lf 59928820162629) (lf 3482023) (lf 1144050660498456682)) (node (lf 10403111059) (lf 16711950553) (lf 3359083) (lf 6272613642368306118676)) (node (lf 12013887651) (lf 13134568224772871192612) (lf 16644104278) (lf 12013887651)) (node (lf 1107989974220062870) (lf 9372026984762365821102) (lf 136354877718572) (lf 1107989974220062870))) (node (node (lf 1630343) (lf 16040730831) (lf 3457325) (lf 7231799291609604079624)) (node (lf 1252017190627065862) (lf 53332690034775) (lf 3473789) (lf 999889284209819684)) (node (lf 127005875364007) (lf 1108016365720617126) (lf 136355548889099) (lf 127005875364007)) (node (lf 13624713411) (lf 974947) (lf 16643702842) (lf 13624713411))) (node (node (lf 918813498284261508) (lf 132506252353741) (lf 3162439) (lf 7453250292487068925960)) (node (lf 981871590588432522) (lf 53332690018385) (lf 139648178380926) (lf 981871590588432522)) (node (lf 26941055131685) (lf 7584194667) (lf 16644489368) (lf 26941055131685)) (node (lf 15369543813) (lf 8523800679) (lf 1117015867118059604) (lf 15369543813)))) (node (node (node (lf 1204359) (lf 118761216049288) (lf 14093884496544902529118) (lf 1117019166458298464)) (node (lf 9731940489) (lf 52232641372183) (lf 3490139) (lf 6272631652368769122316)) (node (lf 10805829785) (lf 15504023779) (lf 1026932874555457612) (lf 10805829785)) (node (lf 16174686353) (lf 140203907735783) (lf 136354877718556) (lf 16174686353))) (node (node (lf 11074117765) (lf 114362968260804) (lf 3162383) (lf 882782501033508876)) (node (lf 1946329107) (lf 1117015867454554264) (lf 3408241) (lf 6051252716781923729434)) (node (lf 368677) (lf 125909249589412) (lf 136354072715354) (lf 368677)) (node (lf 11585104749883086422042) (lf 62129856913489) (lf 16644489274) (lf 11585104749883086422042))) (node (node (lf 684626317392527492) (lf 16040714439) (lf 3424565) (lf 6125012661583527231496)) (node (lf 711652314142883974) (lf 69825364451415) (lf 3383707) (lf 711652314142883974)) (node (lf 319497) (lf 7584161893) (lf 139654620758027) (lf 319497)) (node (lf 15235342531) (lf 811091) (lf 136355146186810) (lf 15235342531))) (node (node (lf 1187979) (lf 8855446076609906966672) (lf 3342663) (lf 7453376393276635529224)) (node (lf 18143888187405) (lf 1585320401457315872) (lf 12214951980) (lf 18143888187405)) (node (lf 11068532859376786243596) (lf 7584194661) (lf 136353670168660) (lf 11068532859376786243596)) (node (lf 56630687883331) (lf 16712130791) (lf 1117024663211212884) (lf 56630687883331)))) (node (node (node (lf 1335443) (lf 120410416455883) (lf 140204243271902) (lf 1117019166726733924)) (node (lf 10805715081) (lf 103367511432038389123694614) (lf 3490145) (lf 7453250294686092181516)) (node (lf 15100813465) (lf 15772475619) (lf 136353133191244) (lf 15100813465)) (node (lf 12282388627) (lf 140203907735727) (lf 16644489260) (lf 12282388627))) (node (node (lf 13221798021) (lf 114362968211596) (lf 3277079) (lf 738671711003901972)) (node (lf 5704425477) (lf 12765696389844703002650) (lf 3252619) (lf 7453250302382673575962)) (node (lf 11074289796) (lf 61029942616103) (lf 1144037459715145824) (lf 11074289796)) (node (lf 17114325175) (lf 13577312605488510795824) (lf 136354073067610) (lf 17114325175))) (node (node (lf 1155211) (lf 62128917192781) (lf 3359035) (lf 8781343808202534502408)) (node (lf 88520954912905) (lf 140202699612367) (lf 16644136967) (lf 88520954912905)) (node (lf 860169) (lf 109412288176133265261609002) (lf 16644243500) (lf 860169)) (node (lf 11953868503918561476612) (lf 2023651) (lf 1117012568046256204) (lf 11953868503918561476612))) (node (node (lf 1302667) (lf 6107619411) (lf 3457357) (lf 8781650052977196253192)) (node (lf 4228128799) (lf 123709958062240) (lf 116560447496276) (lf 4228128799)) (node (lf 11879702695) (lf 7315693613) (lf 136354743910500) (lf 11879702695)) (node (lf 1035941177349128326) (lf 16577781943) (lf 136354743484502) (lf 1035941177349128326)))) (node (node (node (lf 872488965) (lf 8634004080183119200394) (lf 3162371) (lf 1117021365884239974)) (node (lf 1543675923) (lf 123709622493337) (lf 3424613) (lf 6051225691885624573972)) (node (lf 11476967587) (lf 1876069) (lf 136353670062164) (lf 11476967587)) (node (lf 855784546461073558) (lf 140203773452463) (lf 16643702828) (lf 855784546461073558))) (node (node (lf 581639) (lf 6375989319) (lf 3227943) (lf 7305541231908302716936)) (node (lf 954846693886673028) (lf 122060489179290) (lf 3375485) (lf 8191093047033168429088)) (node (lf 15302172804) (lf 1108016365720846534) (lf 136354878021734) (lf 15302172804)) (node (lf 1450145) (lf 132507124760752) (lf 136355146809450) (lf 1450145))) (node (node (lf 1155085) (lf 16174948559) (lf 3350935) (lf 7305658325498614562824)) (node (lf 972865490711117960) (lf 1144037465621479582) (lf 123155503964256) (lf 972865490711117960)) (node (lf 129204361715875) (lf 130857656139946) (lf 125356540624996) (lf 129204361715875)) (node (lf 125908377182403) (lf 1859763) (lf 1117021364139409484) (lf 125908377182403))) (node (node (lf 1695879) (lf 1531272257522516036) (lf 3424597) (lf 666609717644263436)) (node (lf 14966595743) (lf 1859683) (lf 123157517262944) (lf 14966595743)) (node (lf 12819226795) (lf 69826572574827) (lf 139654620971134) (lf 12819226795)) (node (lf 14564335813) (lf 16712122584) (lf 139654620758102) (lf 14564335813))))) (node (node (node (node (lf 1204357) (lf 114362498449544) (lf 1007675) (lf 1117024663613866074)) (node (lf 1187857) (lf 117112082825364) (lf 3424599) (lf 8191048000041778364428)) (node (lf 14966841503) (lf 7181492323) (lf 139650191679614) (lf 14966841503)) (node (lf 1450033) (lf 140203907735787) (lf 16643702812) (lf 1450033))) (node (node (lf 10000343173) (lf 44535388872717) (lf 3178761) (lf 1144050660901109872)) (node (lf 12013723795) (lf 15101272217) (lf 3457387) (lf 8781370836397368541204)) (node (lf 15235113123) (lf 13134568226422339960868) (lf 16644137046) (lf 15235113123)) (node (lf 34638576050203) (lf 9372026984762097385646) (lf 136355146186796) (lf 34638576050203))) (node (node (lf 1188959098322862084) (lf 13893198023) (lf 3522861) (lf 7453160220494521352200)) (node (lf 10256777031044682629126) (lf 69825498701915) (lf 3506557) (lf 8191246172719034187814)) (node (lf 819750800901554310) (lf 62129454243941) (lf 136355549110384) (lf 819750800901554310)) (node (lf 14161584323) (lf 1007715) (lf 136354475016250) (lf 14161584323))) (node (node (lf 112159850864778) (lf 16175079633) (lf 3227975) (lf 8191120055436793167880)) (node (lf 18143888236565) (lf 53332690018337) (lf 12214951964) (lf 18143888236565)) (node (lf 26941055131661) (lf 7315742821) (lf 139650191786110) (lf 26941055131661)) (node (lf 125908377247941) (lf 8523800663) (lf 1117018066141347924) (lf 125908377247941)))) (node (node (node (lf 1204363) (lf 1663051) (lf 14093884496544902398014) (lf 1117021365481586784)) (node (lf 10805715085) (lf 65426780905495) (lf 3375457) (lf 7969732107153134878732)) (node (lf 15100813471) (lf 15772459235) (lf 1053954472319729740) (lf 15100813471)) (node (lf 131953275027600) (lf 132507192058063) (lf 136355146186780) (lf 131953275027600))) (node (node (lf 13221601413) (lf 936861435992506508) (lf 3244303) (lf 936825696562053132)) (node (lf 5704425491) (lf 1794139) (lf 3457393) (lf 6272613645666841002010)) (node (lf 6778363941) (lf 125909249589412) (lf 1144034161180262490) (lf 6778363941)) (node (lf 1564735) (lf 62129856716849) (lf 136353133543500) (lf 1564735))) (node (node (lf 1138699) (lf 16040845519) (lf 3473717) (lf 6272586614173472079880)) (node (lf 819742003734659206) (lf 140202833862875) (lf 3408255) (lf 819742003734659206)) (node (lf 860199) (lf 1925227) (lf 139654620864638) (lf 860199)) (node (lf 14161633475) (lf 811059) (lf 136355548889146) (lf 14161633475))) (node (node (lf 1302673) (lf 1728595) (lf 3244363) (lf 8191246156226359771144)) (node (lf 1279038238836817932) (lf 1585320401457250336) (lf 16644137004) (lf 1279038238836817932)) (node (lf 3154468903) (lf 7584194637) (lf 16644243542) (lf 3154468903)) (node (lf 12027736546106338197510) (lf 16712130743) (lf 1144050659022061652) (lf 12027736546106338197510)))) (node (node (node (lf 1597587) (lf 129207314784459) (lf 140204243271870) (lf 1117021365750022244)) (node (lf 11879456905) (lf 1777753) (lf 3514795) (lf 7674611223571009454092)) (node (lf 15100813457) (lf 15504007331) (lf 136353669611527) (lf 15100813457)) (node (lf 417813) (lf 140203773485287) (lf 16643473452) (lf 417813))) (node (node (lf 73735) (lf 7449747535) (lf 3490077) (lf 90168208719908)) (node (lf 117108257235091) (lf 122610245066955) (lf 3449251) (lf 8781415875692177211418)) (node (lf 15302172834) (lf 61029808365639) (lf 1053967666459263076) (lf 15302172834)) (node (lf 17114325151) (lf 13577312604388730732592) (lf 136354475720800) (lf 17114325151))) (node (node (lf 1269899) (lf 53331750395921) (lf 3391803) (lf 6272631650169745866760)) (node (lf 972865490711134356) (lf 140202699612319) (lf 12215058567) (lf 972865490711134356)) (node (lf 10920940892388130586632) (lf 109412288176133265261412394) (lf 116560447602772) (lf 10920940892388130586632)) (node (lf 11953940561512599404548) (lf 2023635) (lf 1117015866581188684) (lf 11953940561512599404548))) (node (node (lf 1433739) (lf 14698586323) (lf 3490125) (lf 6051198665889813790732)) (node (lf 2080595991) (lf 123709957996704) (lf 12214952022) (lf 2080595991)) (node (lf 12819243183) (lf 7315497005) (lf 136354878128230) (lf 12819243183)) (node (lf 14027382981) (lf 1144050661371723958) (lf 136354877718614) (lf 14027382981)))) (node (node (node (lf 4630585349) (lf 1679437) (lf 3195139) (lf 1117024664419172454)) (node (lf 1812127763) (lf 16711885013) (lf 3457381) (lf 6272586620770541846548)) (node (lf 12013838499) (lf 59930430971973) (lf 119855827861590) (lf 12013838499)) (node (lf 1107989974220161190) (lf 9372026984762366017742) (lf 136354072313900) (lf 1107989974220161190))) (node (node (lf 1122439) (lf 14027448523) (lf 3309863) (lf 8190984947447971807240)) (node (lf 116558434312338) (lf 120410617757850) (lf 3391869) (lf 8781415878990712094752)) (node (lf 10847144907794593103878) (lf 1108016365720846502) (lf 1080992562758418538) (lf 10847144907794593103878)) (node (lf 12752126112) (lf 132507124760752) (lf 136355549462640) (lf 12752126112))) (node (node (lf 42334217805837) (lf 15101206733) (lf 3547567) (lf 7453232278088559411208)) (node (lf 1269787) (lf 9371954918371161129118) (lf 126454038880358) (lf 1269787)) (node (lf 95668988559498) (lf 130857655943338) (lf 126456052252774) (lf 95668988559498)) (node (lf 14295867589) (lf 1728691) (lf 1117024662674341964) (lf 14295867589))) (node (node (lf 1433759) (lf 1531272257522515988) (lf 3490133) (lf 8781316788803793485836)) (node (lf 10671579287) (lf 6913040483) (lf 125356540518500) (lf 10671579287)) (node (lf 16040452267) (lf 69826572574823) (lf 16643358748) (lf 16040452267)) (node (lf 14027366537) (lf 2040024) (lf 1117015867520712794) (lf 14027366537))))))
set_option maxRecDepth 524288 in
private def p12335 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4fe163813e83cb0dec18381ee83b7076c0f2801a89eb0a7426644f1805e01a21c4c05b00b20e22151c2a307f902f605e84f089db016c02c868489cf0984118447f87e21bda0b3c255034902f627680bd09fa059c27c869f09ea13dc20384ff098a11fc14c827104fe02cc273416782ce139a279c71505d9059e07084fd09da13fc20384f70dae12ca05ec50509da02f427384ed02ce0fac178c2a507f9059e28380e1055e01e403a805500ae13dc17182cd0d0e017c35284f2817b139c03c807500b6003c002805900ae13e434f82cf057a0afc1eb83db07fa0aa417880bd06c2059a391c11501791a9602d80550cf51a2e23f827c8d0b0f541b0467b84be08c2227c49f089d143e35180e90ced099602d805504ca08c2280c3010645059e0b3815b0a010b3e02d8057059e0af20b3c0590a1e059c07480eb0d49059e287805500b219ec073868a82cb015402c805701c2017c0b3868502ca1a0a359c34d06451abe108813e8d3f016c02b869e8903114c240416780aa016402b86810d62059c359469f84ee0afa287c05500b2015c34186af01da1a7a159c2b30425143602d805906ca0dbc1b6850f06ae1432390c05b00b20f6227fc05b00b20dac1ba850106ae13fa38fc42509851c76258827c8937126c23883c70645048e0bd812302911c6e0ba871982360522092c125024e0f82178c2f105c11c5e18083248e2b12542624713806a006a388c2a705e91c3e15583fe8e1b0bfc191470b84e20a6413f4709892a134a061c3ef07f502fe05180e2800f030c00380be8e0f0784194470583be0a22381c2770de91bfe13b82828df706641e783248dc3130c21283b6899b09dc14244c9822a0bea263c1df050d130613b8286897f0de420644bb83c60a2225cc29b050512de13f84b188fe131224ec30f08d3078c194444d86260c4400d442984ee0ae21cac39501090be6223816a8567129c26141f185360bca09ec30f065503fe18082b2818b001c09a406580720a340f88469018900de18a835a803f007c063813d006d00960128064814b03fc05280e281f30a9c17c406181f20182113c393082901462268198803b00741138037085201421ccc39908291196187832887b30e1c1af410782ee041c37d4185820e06121d3c3a7074a0e2618a836086b30e240424103820603320c2c1850dc10d5e1878360835306440d44355844e0142120c24103e9072613383c0838f09841e040d58dce0c9204ac1c9038e0f82013c09501aa009c02641a5898a125417540a1814203320cec19d07b2069211dc40108c907c611d81f081e703cc37f435388060d5a159c40306b1084e201835483df100c1a9413f880a0aca063c03d03dd00ee01d813e818b00e4063406180720312029c053042501460288060881b100420641a9880e06a215ac405056906b620381ac8357101c0d5441188021042243c4b7090d125e25b849c88e3130425f445f898211c220ec4b90839116e22f845a88a7117c229444788be111a21cc45f0871125624b8494891b125c2464489892e122223fc49708fd11de24b8476886f125c21b44a78962129a23ac4b108e9127e258849e894b1334252441f8976107a231c4bb08c510262648408898b131c20444bf897e102225ec4bd0811130e26284088847130c20440018846000220fc41f0001107620e800089671014259440f8802103a375c0590dd5086e02d821a80d30154034421d80b608720a5c04302950526021814882bf01640af416180b205820b1c05902c51b4e02c86d2819f0104067406580aa0192033c05500cd033602080cc81c7015c071444589621112031c05500c507d602281f488370e1c20d40978052025a380c26104591bfe04e80c48dfb0a9c17d46fb8132090c042442784ce0bea09ec13d084d1be602c817301091b5602181750109098e12182e2808f098c0424037806e011a236c041020a033222ec45d08d9132e0bc83b8896b046c09a4429885210aa259c275058a0ad20a3c043028d115e2608456886b01540488434828f05d40a3447b8912125c2694467898211ea207c3e70592103a122c245010910be046842e887b12d421e4429896a10a222ac4cd08a90f4e1e984090daa12ca232c40f087f102436a84ca88771b2c24c4435805a018a217c055004a018a035c06b03de10bc218c4b508cd07c60e1828d03e110b602d823f010910860358431086a0312026c03f009904f625c84648217042c035842d087504de210843e801304dc004813c885b12e421641478236051a257c0430302046c0a44425884a12ba072c05701c9092e12582e28def0e3420b46f583be0a0a1fcc29f07f1112e260844a8de3102417786f1097d1bce1f783fc8de3130424846e58802103a226c4090dca113223ec4b708f9122e1f683fa890713342454479852211e426684828ddf12dc22646ed831a062c04246eb82fa057a0f3c1e7045907560ea800108c212e420e44ab842e08b204bc03f012e0132234c469086b12ac21a46e986da0c9e19386e788121274372c4b70985048608f812107c11b8e1dc83c102f21b8612780848dbf03f416d46dd854a0ffa16ec179074d0b6616e808105b11b6e202821106d21b6615986d78812122c36ac4cd09791b4e091815e8937130424d46d182d21b3e204844509621312366c25b04d20212365c4cd0995) (ReplayFast.packedGroup 6 0xae602d8055059e14b4108867b0a290aae02c866300b619b41a8867100f201dc15c820b074d052e155814b00aa18f402d866d0a760d1c2a3820b05721c842a083350cd6081c11182610a290cd602d805509ce004c002851503d2084434f852c8417004c002826704ca082c25982068573153c03c80750a660b8433782c90a4d052e34383fb00f201dc00884ed07de0ea40a58671066a1972155c53d07fe0aac26f4247857e091c15c435780b2016c1ab451f8ae609542b5425986ce096228cc1330ae9144e13583c0835b06440ad81ac8a130c541ae4503825e1b5a274c277050a139615f83a105711376015806889b70e5c39444b3853607a21c9c0e5036a141c0df8111072511e6019828283830704138847888af09d43574421862a1dd21fbc385006d0f8e1eb8766873f0e7c1d1824f083104860148120875b0eb430c834b0c290eb61a4834d0c3d0e0633782b10cd9049609286ea8597017c2aa42478202038a0e5c247039607d2151c1c508c106ae10b82be82c70e04165840c82bf099c0f8414d8492086a093c315067d039608681b3037d036624884cf05d60eb4206407d82c6057c093835a80f70c3c1ae4045870e0eea006c38706b9000e00186850d0e140a001c00d0a4a000c15584da801b01f403d82e1008a1374021804109ae152c281819d034606bc1ef840f0a12133c37b8457057606ac27480e10a55000e020803f0006036426b84e0800714c400180450a960a8c2724003801a000c06084d70a4a0f8c28984d700fa01ec17084dd001a14ac27480e5029a108414583f70d75108602086ab07ef038428443e384ee01f403d82e107c50fae07084b2835706440d543e38dee0aea1a0c2710521011626b853909ba0fac26b854b0d8e149428c82710842011401f8341099e134c233849504fa1c24175434187c6011402180410dca10340d7837906820fda289c4dd0a520b24163851e87d7144c1f5853987e6140a289c3d709ba010c020877f09ae152c281819d035e14e428986f50542138229cc3e307aa08ec1b984690a711dfe34586c78a960b24292414d85920114021803f0cde0534363477385421dca298c00d0006030227dc4670381137629884fb09ba1df615586f28ee7078c37f470983a2094410344218a320a64298421386ce084a154c3ef055100e601c8420877b0bac38486e4872b0a74142439387260e52188c29d077908ce02a805b0465077618881dd065117ce3b982be86870fd41a1452f8be614bc2ff477b86260caa3bcc2c903491dde0ad81688eeb0e141ae477380b61dca1aac2e1057905ce0b9817906b9047e0b9815e804300841aa403587ba047c01a40c5802a03123b9c1c50035073e0e7821a8ee3046c081c1a30206067a3b7c3db057d0ff603783fc8edb0de41ae475f87d21d7a0c0c181029117c62f885aa8ed703340ce476988c20afa054c0a907c117c6312815b0ba114d60c181488a5f0b242f845298a6a14bc16285288ecf0f7c0cf4765832a067a082c10503391d7e1f285f68e030a9c21346fd8ebe12f223dc3e708f61032178c3ed05e10ff603982e285530aa41fe46e784be1bf2280c1df0e0111ee23d8292851302ac0e8828888770dd41b385a686430df41a6840d08761402109c3010425096620186e70641011e12c80468ec70f0404b8206806b0ca401a81348e83124426787408ec306241d9475f89060ad23a0c3e705921d023aec37f07651d6e0f0822c8eb311c4267840c8eaf1004201862488c3092410e441d883a11840eb432d861a0cb2302c4030c091d560c48168842b090c10a822c8ea705cc0b0474d8e9a0dac1b285a88bbb17741b4836b0b3117762d383770bb91d460f184f68243048409a460588021014302422984aa017c114474f885e081a3a6c62306e2169a315c05f0c551d2e09983268e930f1c261468b853e0ffa1e7c6ef079e066218bc3f5062e0f822f9c2cd058e17ca018c277006a00c414344a18d1612823a0c40d0e820baa1e9c38307ca10320cbc19707a51d1e09987388e8b0b2420644cb89960f021e8c3d103311d0e13083b88e830944353c37907711a860168068877b045417a4147868a0d041de808d028d0be613383b881ff0be407f467f8d421a9c074867e8e7f076c194473d847e0872258c4b105011cee05984b689e70b24279473988060c041b387378dce0c8a39ac0a3017503fe1b380fe8e67078427b43d187a209fa398c36509891cbe2c880b30bd91cb6059858e8e2f04240df417f82fe0eea1fbc19d07ed03ee25381e480cb03ec03246b386da1aca1aac08906a90076044801c8da70d9c38b41e586ca0792079c03901e505ee0bd86d28e57095417544a9880e130a0b5c13302d50be617c84a88d6704c43594729836a141a393c4ad0765046604980668077046401d4725806203021f4c3e907ce1882046c3f5061a0cf2012c08d00491c5613b82ba8743040405f439f873e020c1d0402f805e018a37bc07b001a038a36bc30106ce0c8a1a2c30d06550d061a283d506810706138827c803f070400f44d787fe0aac06184d68d0f0fac1fd4685808601040da819c86c70c541b1410b81ea042a283c3f3082d00ee0b7803a89ff037c10782bc84830e341f8841484130824120820c86430c0419044fd87e606d420c4279879a09e419244f9842e08ca27bc30d0651)) (q (ReplayFast.packedGroup 6 0x2a433e81510cee00a425a40a9829e19e2053c0a70151066e31c81550cf9025604a871282e7032c0d0414f829e19f204ec2e905ca1af201cc09d007100ce01980c0824f0e140934035806a00220b7c17307160eea0b2c115037d052e0f083308273078c198412f80be02cc07840e9816619fa05ec29b084d01b614d84ba80a706f40e4403d86d6054c3bb401382ca05bc029869f0a5a14cc0a5816f00a600f40b280bd00da145434f852d0a66004c2a3812f01d208442a781390a81004e0cd85410e42004c2a7419b8d3e14b41088369080a12f436d84a5079a1a9c0f7412f8d3e01e403a805b04aa0b6c36440e98a661a7c296840500f201d402a805708160b7c0098547025e095434d86b90de203a427540138d3e14b403c8013033614ec0f184f703e9066e1b9840500b6016423884bd099e120c0cd8541084214f41af83e5097d066e22b852680db145434f852d0a6601e4036801300b209b40fb81f903f60a0c104852704de108416286db0a8102f602980bd033600f205ec05b00aa077c117405382de059401e805b00ae014c09c80bd037607040b7851d038605bc01e8079002607d40d3824107dd070e0b781390a82100c0b2853304a209842a38527025e0a6416281a48377150403c801303ea1454299807900da016c02b82410a8e09b412a81bb03830af429641bb80b60844364814b858a149a05ec0bd0295069e02d805503c208ba05ec16f00a602f43948504817b014c1f88165007a01e403a833b08260b6c02d8057017a067c1ef82be827305bc1ab87210a76151c1a3853d072e04e2029c03d034e01e40098053062a07d20d3c16f007a05940d3807900ea016c02b8354834f1504299854f0a5a1474163827300b6015436d85150462066e0fb823282df00f403c8013091607d20b2c03d00f2004c0b282f103e9059601e814b02ca066c27782650a2a0164210854100aa015c275805f0a1602f40ad87290d06153c070816f0a59066e0b282650a2a13bc02c814b0842150401e805b00aa0e342a784eb00be05bc29682110d2a056c285416f84ca1454275805f03d6016c02a805900ae1a7c15e851d0a4e0b0c13383e70a16056c34b86950442070414b82fb022a138a0b2c4ef017a142c0a5816f02ca153c275854700f201dc02a800f000a016402b834f02b60df41d286b70d32038407580e90a5a1aa435f869f0e4505be27580590a16016c02b8729059e0e5c296854101c2056c15c86b482cb0e242a0414b807a01e400981f48273016c02c8362826f129c254412f86da0d9429d83570a8103de02f822a819f143c34e409f8d121ab407586a2807b055401e408984ea0ad2035c1e1046500f605e80c300d600f41ab8541002201dc0a4850b09de056c277800500b2004409a812d029e1b02035c03d00cb001400881350689013603b806d031d00f605e80c3007a019429d805906920d3429e854707ea10842a08367009a06bc28584ef025e056c0d4815308b211143bb404d8a82015c02c850b00da0014026853b00aa004409c84ef06ea04b40c8806b030e056c3bb86b10d1a110c377819901d613aa035c4ef00ae142c03c807500b6071c0df851509d6034408a816503420b840d340658d0e14ec0da8349069a14f423f8546807b02f401e8065018614f2032c0bd0692030c29d405380b601641b0403d80ee01d41c0806b007a0fd40dd403d813e033c02983330296016c01e8089067a0c5407b80650ce60a34291834d0a41019602b813706a219d40328654826f016402b83350c9d03de29b834d0a7d02261c08089007b027c067805300d606bc1c0814b026e0fec18a833300b60154027805900ae153c29685410a4e0a2c147828d0ce618fc32986670472070c1a8821101ee19d428a833904ca1984299816f007a0ef209bc33d06f201643ba83fb0702027c302806b035e14ec2a7852d0a820d9c1058533058e10fc208409f80b6015c15e8381013e01e403a82e0813f016c02b82bf07ae0f6c19e820b011301e403b805b00b20e9a029c3810666052c03c807500b6015400980050112027c31d8647019e0abc34f82e100a6191435281e880a7070c11c822300a5033e1c0807900ea0b8a04fc06b070201e403a805b001e015c06782e303361dbc1a1408980d60e0402d805900ae022432786650c86199c1588136811302241c0806b00ee01d404f81bb00b6066c0a7865e813f0e04035813700ea003c04f8211019e0fd40cd8343062a0fec2a0413780ee01d409b81ba834f0f7c160852c826f016c02b83f503360d0c1ed82c107f614b204fc14b038608e40358381066601dc03a8057013e031c23581370376066c01d864d0562198204fc1c30472014a044c3330296016c02b86410c92191c158823d03860224029c09f00a50226324805b0c8e015c32082b101120aac296409f813e11ba044c3ed00b6191c02a863b0026001410f82230c8a0fe40f4406b8916069a01ec03d011201aa04fc431018d019604f8064834f14ec00280590022015c285813b0262196432581a70cad0e061c0847f0d0e0fbe29d834d0a8d0e0634381b50a090cd604f80650ccd0aae02d80570579052e0a5848b00b2198c02d866d00ae0e242a083510ce20aac1c0852d066a104c15e433580ae194402c83350cc50e0602b865100b2198c02d838108260cd633481a70a15) (q (ReplayFast.packedGroup 6 0x360838045070e062c0c683b9050e06dc20d82d7001904660c481f681fb06f407e40fb83120c8a04dc6ff01f5012e134804b0135024604881190781076e286851081f30a6c1a9404d809a063c0ed80f8838b13a426686ff038a09220d3c32b02ea069a1c0c3810981098e14e831104d613a413142fb8eca11b40ce40cf819e0caa07ec3bf05f603f408b81f4870307bc1244367870a0be21b1c1af0a0d0d861a68590842315c4108856a8427084c36b435f8b8e170c14c85c486b718341a5861086b3179c1a685ec86ab173c1a685c886a701f417d42e1822a0b821a8c5f90c1e0a642f54319858a0a92104c2090b320dbc2d4417387e605ca10ec4e5043a118404080bf05750bd618c861680d317dc2f482990c1900661f981a108da1062006c10700d200641ea800c84b3101c20185cc845b169c12c85a284130ddc1b885de823f0bd41164019870e01141dc811f00320822034c38700d210521a1c15b0af108d6130823482f305e42d4836d0b450c662e4815b0b450c2e2bb837f0af9057e2f5815f0b8509e626184b10e3a127c13c421988021d6200bc0170432091a15ec2df0375097e28e85330532149a0fdc4070b9505e61b883750c31020e29781fb06160b142fe4073810601cc0c7415f82b6166a089c179074503ee133815f022603f412540b981f6130a05bc0b70172080a0f4c2a70e66078415e825f03d2072c217820485eb072c10242e1854e035a15ac2770ed21c520ecc69f03b10a36203828c8567100c15940e3832a038a0bac175056908a61bb82288493092410e8081017e0552166c275059a0a32169c2a709910a1608a86e6850709c439d423583be08d200dc2a1050a0a84141801a84ff098413f41b985421bfa012c119004905ce0dc817280870314021419f8306067a021c043033d0a0621f82e8835b056c0d684ff06a5060608a80dc80df01fc037818e808f011c0c0820684db01c4041826c845f006c1ca4123824614d41ae40a981520ee2065c1b30195068e1fa8391028a0cfa0c0c1cb045d033e1ee80ce8293052429a818b0775033e1ea81a30342033c0c04215842a0b82106c3f303720b4c20c402589e20094106427f8a02077c0e5874f0469076615084cd03b21bfa0bdc1150e0105560bd871482a305440aa865a84d70a74264424984ee13920bdc24904ee0e8415f4127884205ec093425d84ba09ac042424f89f6133a065c0cb0339036e06d823d88f20a12113c07d05020212110c4fd049e1ca20fbc3770479076e17d82f505a201f20bbc1b1028a05dc0df41d983b2006a07cc3fd01f105de1fa817702f208820ccc39d073602120bec2710166066413f4069870e01a40fb414d87e613f411382d702fa076a034c069029902660da8729013206fa184c39f082d084e24c84a5042508fe0918360812302440334003800608fa00dc0030035038e00180e2843f000c10f41f5800607d2143c0030859026600180988407000c22641db80060e4a023c003008d073e00181da8337000c37c4185800606120bec0030dd9049600186e2810b000c042407d80061b32034c17d00fa01a4092414d87b20534006410780060e1c1dc80450e42066c1ad810707aa07da034c3d7039e080c1cc402b80d213c40158286829b0c640a641c382b2070a152c4050db1029e05380cc81b702ec142400389ae000c270403f84e212da001c03f0005010615286f2807f0a9c020803f022a036a15cc30905710bce13b84c681db12642518455088e114c07540e7854212ea067c31302360caa04fc0cf013e03b4073868084070adc12481ce83af10cc23181d681fb0bec07e82f28227099c101409b8226026a19ec401080e174218dc6110bf60a642f6423f86320c6c00d4231848208fa017c3c104620244118802f04590cee19d85d906ee168a19dc37506e6166219ac43b0b460dac30b409383be024a199c2a10e090cbe1508702864709541db4321870a1d0a005c0170016030218bc56d0166154218ac1e100c506662408198861714bc304401b816e02e400d42e987ce1d12172c36b0eed03e613480f885bf102c3af42cf86ce0c82160c193062d051e12e838f03e6051a15ec25f0eb50ae617f830b08390ad60a4871b0ef50ac60c68512855f0e34394422785aa089a155c44502d9059e1b78166851f11c43a041f986de07e2141c1d905050a3607086fc85170dc421140f185d203c2140c11705f500b63838261029607841898135005a08d2137c3710ea90936059828081c70f7c0c980e30be50916191844f04450906120861f0706188a120c37d06fe187211fc6210c4e0dec312423d80be1b3c0b64233818a1c92111c191033108860d3833e83830a640e0421f87ba06540c9873e812709dc10b84e5050d018e1878093029e13e408e802d00c5023e04780668437101c238420b870e1ca2104c23f043507ee297861283f309541d841f7870e105a0fac38b06b103e608980f883df005c00580ba83d3097c11a416b8ae615b414c856e812b0f5c1ef81a08087010c04a40eb83220d9c09981ad02b605ac075819883870de403d41c184e2074c13e4093842e0d82031c06300e2024c2558160837714bc20641a787ba0f540cf40958236025201dc43d0075053e187832e813302640a7419b882a0f541ad414f82f20912014c029033502a612681f48053) (ReplayFast.packedGroup 6 0xb4a001c007003205ec00c8007022a030c18e802500060eb40bb82a706a5000e003802501860c740bc81310032002408a833d054e000c2048471035a1cdc19380ed088e02ac39782ff01ae0374052842f013e0072001c285022a09ac188825b00060b8a012c06f01c900660128019000e030c18e8729029a0eb41aa8397080e0524071803c805f07d41dc4025805e030c19e8019000e0c740048025007b0c7419a81310812108c223845308b611f4048857f0b0600f42c740918122170c2cd80eb0bd5024605983d104460d7a012c0c3067a00942bf85830b1e054c0ad815c804b030c012831d066a04c419e84c5091a024419781c481230c7419a833d05b2020c127815302a207dc2178235042900be00c800701860c74004802f069a0d2430880cd0c1900be098833d063a009406680fd05be040c048802f0676108c23e83490bee17a40e085da805f098401781c707720b64041818d06f207d42068219021a133c1ba831f013a119c126859a81230cf418e827f05420cec0488409084613142298497091a040437f84cd03a202ac37d4101849e0b6404181010429040e1a4858c804b04c419e831d075a0d540bc836108121314229848d044602ac05983590542038c199824f05b2020c10a80250203017c34840fd8692188204dc50302b61264109845506f20d8c0d440198032001c061814d0136184c2d0840101fa0dd42c485e50166076207ec5a106ea184c20081aa8137053404d8061867a04c403083750afe165c2ce859b03220402030c131035a1cdc03082ff019a17a4059858c8137053401bc131063a0024150809b0b560dd401b409b82621ce419e831d0012026c19a81fb0b9a163c2fc81ad03a20b3405584c10c05026e098831d01360cec063c261046a0c840ef842f023d026e0d680ab099a14bc08140618e6e1ce41e6858f06a21cec2f540018186130c24f8471099e04c435981ad0e1a0f141e68303060a02cc05880ad0bca145c28d85ef0002107c0b1845d0866178c26784850592103c03080c70529008626080830136130404184c5091a00ec07e802106460ccc10a40fd8b8e0a342ff403b8ba20a343044021830e06ec11d83af035e1c5c378401d895a11040c4826f076e05b4010801d085600ec0ab4019818604c400c831d02f203f43948379093612b407687610b9e1cbc09f40ed8b2e03b409fc407035903f606180fc824f10041e586130bfa17bc2c98101853205f207ec131063a05e419e81ad0e72130c39b844505fa03b4397826f01fa1cb40af40fd89861094222826f031205643b683b281db166c059857e8033030c00c80068137173c2c8828d0c0d00de31b81d9036e02ac0e884c105b2020c3624019803204c418e8179001218dc0d5401982620c740bc8597080e06b419380ab03a213040a4824e800f001c0618019006e04c41a481530aaa15dc15783670af215a417284430dde125c11186d303a2026c18b40cd87ea049a01bc0190186001c098855506ea03340768317006e15a2076c019000e099c14d80fd017903360668554806f091417f83670aed006600380c300320d240a985550aee0abc2be840102ba056421083430ad1006601b80c3000e155418b801901d900de0618007006e04c41a481530aaa15dc1ba82af0afa10042a8840903ee111c2b5816d00ba08d201bc007018604c42b98555006e03b62be820b019b03b42b4403786ea100400c84c50e8e06dc39b80ab091a15e40e883cd05fe13042bb8571027e0fda00cc37502e5001e061857b069a0db4098831d0012006400383170c6a06b200cc0c30aaa00dc2bd8101003206542be83f3041a088439481b5033e089a01bc0c30af6064c2b680370aaa0d341b681310312126c25683b306f21ca42be8401019a06da0c9c0c30af604040618555069a0db40ca81930af906561a6840106da06f2080c10101860a5c098856d0ade15a4083855082030a6c0618101055900de06185730af615b42aa8131069a0db40c48747045e126c2bc81d103a612b42b583b3076e0de41288729095615f41858571006e09cc163820f05490406061857b01860d341b6810103271ca41bc85550ad2042e0c4821b0e4d040618e80090ae60d3414b81310ade15f420082c907ce059c167856b0af20404081c2d90d89036e0b8810a819b09ec0d6407f820612bc38c81a100fe033200cc3df032a036a00ac01503260062076c57901da1542127c59f067a15fc2d58597059a1672099c2230ad103b609980ec849310043bc423d849e0ba20cbc271032e00fa117c279078e0f242508324845b10041bf8280838b0a840e242158ba6175c2e0858507d617520fdc31d03f608b204ec09d0d8507ee12c81b683570a840de4173880207620a6c14d029306d411084fd0dbe0b6c0d5822109fa05cc15782db032605240654173844213f40b982da83b304cc0d641bd826606dc14481ac836f0dd43a5413b8022001409d408180fe02041d441ad88460f3c39b41ab80de06fa0aec37502661b420a0c32104fd00be10b8261005d040610b827703be10a40d58101042903be21b80ee81370a6c04d40ed81da1b5a09fc20f027d04a620081fa81c709dc16081d8802f04cc3154003853a09dc34f84f50dfe07141688017045e08f4071800306a605040ae8128820f06440be401784ee005a022c36b0359)))) (q (q (ReplayFast.packedGroup 6 0x15c2a7851d048203a42754013800e030c271400b8a1a076c1b4853e8013147c2bd4007800e0024005820d0e5206d427e803d07e6005417d85350672029c19580350341002e00380090016004c08a82a7008605dc01283528027002c1fa8009068a13dc062821f0ee2073a005c019000e05ec0038019022a0024012801d004e0a9c0098029005e01cc16e818f0daa066c0d883e300f60b4c38882e30066002c10e4033854e0b840c080c90092080c0ff8328805f0a9c08a816503620d4a014c2a700e201340254027800e00240f48018803b0094135831104861dcc1714019803a001c0048027003200a40e4818d04ce0be40ba82f7030a04140924029803a001c013805300330c5c2be84010aaa02640968018804f001c01380bd004e001c0048029036206cc07c4029837e01bc0df81a702ea03143b54027800e045c0878009005206c404281e300da0a6c03e8027017e05540f8824b040900a608781e300da12e40508094803b01040034009800e000400482f10b4615d40968285007a162c2ec8129023205ec30c4009800e002400080410b4615d40968285054e162c00985d900be05ec1d68692803310242298132802710bc0478090800f001c0618013029a006415880370076010c00e85e50bae16842c480670166017c01482330662033c0648032803b053401d8043003a177401740438562051c1a284f7061a03140d181cf010a050c065402f806e053400e87570812108c238843908a611f4267802f06f2010c2fe85930bde0a64141404385be0ba4206859d0bc6174c2c3812d016604bc17383d0805f0eec1dc818b02ea032c12e401d856204f4187801d02de032c12e802e8077098439981e102961c1c0e383b9099611941ed83d5086a02040908046806f11a405b80e68033001c00980c3000200242d1860b025a17d400c85e7053200042c5817d0322172200cc0010c1617d40a6861b0592100415080190676031c19a4019809e0a8400085a3098a10dc23b8019065e09dc0dc84cd0bb20744055805f01ee00ac078868e803300043008275051a1722009c007018600042ba856f0ae6087c04d857d002605ac3a08467062e1c2c2b640138ea204e423480c507aa01fa003c0890186000400981490032001c30585a10b8e16243b9812d080e06442f280b300a100660bc8209062a1d32003c01301120fcc0da8729004a030c000800709b6066408881bf030e006427b8345043e010a00cc2590b4604b417a86d0800f004c3948379011205241f984fd036a030c0008019006e00ec1878007043e0f8201dc3f3044213f40da87290612044c0c1826d037e1d941f1819d01a2091c06981cb0546081201bc4fd05861ca41f98221036a078403182590612044c2388183037e12440ce810901a2034c1778251023d006e09681068033168c30c85c9075a042a009c0c30002004c30585a10c22184c096818906e21004030840906b6111c399816d0bae017c2c440138186004c0bc820903c205e4232874c8027030c000809d00261ccc3a880190c4e16ac2f0812d0312049c0fb85928033030c0448751004a100439984c5081212f42618489088e1b2c21280190a8615142f685fb0636177c138840f05d213cc124873b04a6095c06d40198e6600642ce85d3025a06240b4825502b20ed41bc837d00f617e200cc4010e660c341fa83e70592103c17481af06f20df4046833f03d607cc0a28085022206fc0c38019025a05a40ac807b02be0d441a040198b32166c14c8166802700040618089013a006c00986270a9a16ac2a485fd0c4217bc096818907d20d2c14c8271024e00da009c2df0802131425e84890d96004c30f85ed0bf60c6c0cb82c905d20cdc1a040138802130c21280190b3a17dc1a580128033100423882df059208b42d285e900d204b4138803f0166036400c401b83c606e4041801b0bfa164c30482750075006e16f81e30372020c022821904760c3c0a78379035e007403d83e3023a006a04ec5a3025a186c30c85f5031210041f382c9045a1b4410c861502b20de41be85090c2d022606180010aea026404d80890ae5026e1f98729036a13f400a82fb0a6a13dc1a280c5039d02662bd83710aa902262be80010aea02640b5856f0afa0b2420080890e6615ec0b3856a811302242be4099800215d43a880898af615bc1168576808b1d5c3a684bd08aa130c2538471099e08c404482df05d2103415e859d0bf201142e240898c4a17c4310830705650186309840103120dc430986d108e20564256876106f20df403d860e808b0b0c022404f8002162a01bc197007e1c7437080af016a095415c402186e21c7c3b0401d8236048a00cc47108121c74223801c802706243ae400787c60adc11f400383a20352000c0c3063a000c02b8005001e015409d813109c6142c000811509d6027c05580c104461a7c18884490a5a0b0c24180e10112149a000c0c30006142c27181310026000427780070e420062000c0c3000614cc285840702621354009804f0a8e0db427580010e52126c0d687370dd20de425680b3015a02c4181830503f20752000c0c30006151c1b6850b080e138c098801309d6000424d81ad0e6e1ba425684cf01560f141e681d10041006604d8540800f14cc009803700c1000e0038019007a000a048c4dd01b900f610681150132) (ReplayFast.packedGroup 5 0x5e1a78551004e005c26080ab03de04cc15a845101be03ba00bc34f0ae200a413a8318801f0a8414f800908d204e43a881e3093a077413f83130d42003c012873d070200ca00ac29f054215541ba836b0aea12742bc400985420a7c14d80150062007c16184290aea15ec2aa800500120bcc10b80ab0af204cc2018018801315542a88429041e09dc2bd836d0ae615ac004802b0452006c23a81d1098600bc00b401f806209dc150829f0af600542ba836d053615442b9856f09c60a5c2aa80350af2024c2b58009004e00ac3958167049218c4317849109260f0c1e4857d05ae0b54136820103fa117c2438291010a18cc314862d045208e40438347003d00d62aa857b0aea0db42b9840305160694377800905e602ac002813280630a8414f857b002a15d41b68551053615cc2b7857104ea0b141468568802b0a7c14d82a10ae615ec2b7829703c600c42b8840504ea0b140b3856b002a0d942328578802b10141528015034900c60f1829f054215ec26080ab0062124424a844b026604ac0a7857908061cc2018c1e3098209dc14f829b054215cc2bd8297006a00c401780bb0586028c39582bf0ad6083c399801100c615e42018365017100d60f184c104ee0a7c150857b065a053c008857906ca15a4272820f026e0792019c579004e00a40038694805f09dc15d84c100621cd200ec0530e020072014c2110af1009e2b582cb0aa100960b0875302fd008e3998010801700042b2868b0002136400e855b0aae159434385670ab2008c005855d06ea154a005c2c904e20a6400582eb0922123c23386cb04fa074427b84650abe0f4c2b0400b863a0a64012823d03a2089427b800b0abd0096128837907560ee42b1402387ce0b241388299080213cc01f8249098a086411d80f50116122411b817100720a4a00ec0010dba159200dc37700be08ac2398475092e1d2419240198dde0a2a00ac251041e079a007c3c1012e0ca43b181cd001d004e1b8812d0042070c3684011800216ea007c0a9040d002e13883e505920a64174823d08f6133c26884d308ce121c24a870b05220bb401180f303da075a003c55502b615a2002c5190aa90006003801300020194003801300020d5c02a800500b2004400580c3026a003c13285150a16150427584ef00be056c096868c801f00040038005002204d409c80c304be142c29384eb0a3a006c277400b800e004c000835700f201dc03a805b07461ca400582a9022a098c007400b800e004c000835700ee01e41d1872901860d5c00a806b0015005629e85270a8e153c11685328003001c000877d0a75003e0078005018201e403b83a900aa)) (q (ReplayFast.packedGroup 3 0xbf435985b8802b00842de801900460052004c0010b020074004856500360a142d7836f0b2a130c02f812d03120aaa001c0010006006e203800680070cbc3b98003037216bc2dc84cd03a204c41b980ab01aa0f3c211400b8e1e002a00cc37b0b79005e000819102fa16c200ac7390b71003e00085b2801b0dbc07d4009800216fa003c0010b59001600085b480070a8414f8009000615e40a08009053e0a840018579002a0a6c2b78573052e0014006857c800b1004147400385420a7c00780050aea005414d856f0ae6100c18080070006005a003c2a1053e003c00285750aaa005400482350a020174107800701fd) (q (ReplayFast.packedGroup 2 0xe00080090b6e000c00285ad0b02006c262848d07d6003a001c001001216dc0008565000616c40968581001e0a6400b8006801b000400485b703120dc4096801b098611140b6800d069a0d2c2dc80110e6616bc02f8580801b0dc40c4812d0da2056423884ad0846125c010800d06f216bc00a835d0026) (ReplayFast.packedGroup 0 0x2c0008595000200342df800306ee0dd42d7802d0b71)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12335 : (runProg 5 (evenMask 217) (s12335,get4 s12335 0) p12335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h46 h64 h94 h96 h100 h107 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u28 (R u26 (R u20 Z1396 20) 26) 28)
  have u32 := (R u28 (R u26 (R u20 Z1405 20) 26) 28)
  have u12 := (R u28 (R u26 (R u20 Z1408 20) 26) 28)
  have u60 := (R u28 (R u26 (R u20 Z1409 20) 26) 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s12335 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u100 Z1862 100),(R u62 (R u57 Z3125 57) 62),(R Z5826 u60 60)⟩,⟨(R u71 Z331 71),(R (R Z2162 u46 46) u58 58),Z3715,Z6918⟩,⟨(R u71 Z746 71),(R u57 Z2512 57),(R Z4356 u27 27),(R u71 Z746 71)⟩,⟨(R u71 Z1172 71),Z2833,(R (R (R Z4964 u27 27) u60 60) u78 78),(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z42 1),Z1925,Z3326,(R Z5868 u60 60)⟩,⟨(R u65 Z415 65),(R u100 Z2283 100),Z3782,Z7067⟩,⟨(R u65 Z847 65),(R Z2581 u58 58),(R Z4600 u107 107),(R u65 Z847 65)⟩,⟨(R Z1390 u92 92),Z2873,(R (R Z5296 u60 60) u86 86),(R Z1390 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z2010 71),Z3509,Z6748⟩,⟨(R (R Z491 u78 78) u90 90),(R Z2347 u125 125),Z3875,Z7489⟩,⟨Z954,(R Z2662 u116 116),(R Z4716 u60 60),Z954⟩,⟨(R u1 Z1663 1),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z5540 u60 60) u93 93),(R u1 Z1663 1)⟩⟩,⟨⟨Z269,(R u100 Z2068 100),Z3632,Z6815⟩,⟨Z609,(R Z2452 u107 107),(R (R Z4042 u12 12) u60 60),Z609⟩,⟨(R Z1072 u86 86),(R (R Z2770 u118 118) u125 125),(R (R Z4809 u12 12) u27 27),(R Z1072 u86 86)⟩,⟨(R u100 Z1750 100),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5752 u60 60),(R u100 Z1750 100)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u100 Z1868 100) u116 116),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z5837 u60 60)⟩,⟨(R u7 Z338 7),(R (R Z2188 u110 110) u122 122),Z3722,Z6932⟩,⟨Z758,(R u57 Z2521 57),(R (R Z4414 u60 60) u93 93),Z758⟩,⟨(R u20 Z1195 20),Z2854,(R (R Z5040 u60 60) u78 78),(R u20 Z1195 20)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1948 u46 46),Z3353,Z5955⟩,⟨(R u65 Z428 65),Z2287,Z3809,Z7117⟩,⟨Z859,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4618 u107 107),Z859⟩,⟨(R Z1469 u30 30),Z2877,(R (R Z5310 u60 60) u86 86),(R Z1469 u30 30)⟩⟩,⟨⟨(R u100 Z182 100),(R u71 Z2018 71),Z3563,Z6761⟩,⟨Z522,Z2407,Z3879,Z7834⟩,⟨(R Z966 u84 84),(R u20 Z2670 20),(R Z4729 u60 60),(R Z966 u84 84)⟩,⟨(R u65 Z1695 65),(R u57 Z2943 57),(R (R Z5575 u60 60) u93 93),(R u65 Z1695 65)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R u100 Z2074 100),Z3647,Z6849⟩,⟨Z654,Z2472,(R (R Z4114 u60 60) u78 78),Z654⟩,⟨(R Z1098 u30 30),(R u62 Z2780 62),(R (R (R Z4824 u12 12) u60 60) u93 93),(R Z1098 u30 30)⟩,⟨Z1763,(R u57 Z3032 57),(R Z5781 u60 60),Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1879,(R Z3235 u64 64),(R Z5850 u60 60)⟩,⟨(R u71 Z363 71),Z2210,Z3759,Z6956⟩,⟨(R u96 Z801 96),(R u121 Z2541 121),Z4544,(R u96 Z801 96)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2858,(R (R Z5054 u60 60) u78 78),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1974 u110 110) u118 118),Z3386,Z6091⟩,⟨(R u26 Z457 26),Z2310,Z3830,Z7308⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4666 u60 60),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u96 Z1584 96),(R Z2899 u64 64),(R (R Z5471 u27 27) u60 60),(R u96 Z1584 96)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2030,Z3569,Z6772⟩,⟨Z577,Z2431,Z3883,Z577⟩,⟨(R u28 (R u20 Z985 20) 28),Z2735,(R (R (R Z4749 u12 12) u60 60) u78 78),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1712,(R u57 Z2947 57),(R (R Z5586 u60 60) u93 93),Z1712⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2086 57),Z3672,Z6868⟩,⟨(R (R Z678 u30 30) u46 46),Z2487,(R (R Z4316 u27 27) u93 93),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1149 7),(R u62 Z2787 62),(R (R Z4881 u12 12) u60 60),(R u7 Z1149 7)⟩,⟨Z1791,(R u121 Z3055 121),(R (R Z5794 u60 60) u107 107),Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1914,(R (R Z3260 u125 125) u128 128),(R Z5860 u60 60)⟩,⟨(R u71 Z370 71),Z2243,Z3775,Z6981⟩,⟨(R u1 Z823 1),(R u121 Z2550 121),(R Z4582 u60 60),(R u1 Z823 1)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z2865,(R (R Z5266 u60 60) u86 86),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1990 7),Z3458,Z6713⟩,⟨Z481,(R (R Z2342 u110 110) u125 125),Z3866,Z7389⟩,⟨(R (R Z913 u84 84) u86 86),Z2652,(R Z4686 u60 60),(R (R Z913 u84 84) u86 86)⟩,⟨Z1598,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z5497 u27 27) u60 60),Z1598⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u100 Z2057 100),Z3594,Z6797⟩,⟨(R Z596 u92 92),(R Z2448 u107 107),(R (R Z3991 u12 12) u27 27),(R Z596 u92 92)⟩,⟨Z1023,Z2744,(R (R (R Z4804 u12 12) u27 27) u107 107),Z1023⟩,⟨(R u100 Z1740 100),(R u121 Z2957 121),(R Z5741 u60 60),(R u100 Z1740 100)⟩⟩,⟨⟨(R u71 Z326 71),Z2145,Z3707,Z6888⟩,⟨(R u7 Z722 7),(R Z2505 u128 128),(R Z4340 u27 27),(R u7 Z722 7)⟩,⟨(R u71 Z1165 71),Z2825,(R (R Z4899 u12 12) u60 60),(R u71 Z1165 71)⟩,⟨(R u100 Z1849 100),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5812 u60 60) u107 107),(R u100 Z1849 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u100 Z1865 100) u116 116),(R u62 (R u57 Z3129 57) 62),(R Z5833 u60 60)⟩,⟨(R u71 Z332 71),(R (R Z2183 u110 110) u122 122),Z3716,Z6920⟩,⟨(R u71 Z748 71),(R u57 Z2515 57),(R (R Z4362 u27 27) u60 60),(R u71 Z748 71)⟩,⟨(R u71 Z1174 71),Z2836,(R (R (R Z4977 u60 60) u78 78) u93 93),(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z44 1),Z1931,Z3327,(R Z5869 u60 60)⟩,⟨(R u65 Z418 65),Z2284,Z3783,Z7068⟩,⟨(R u65 Z849 65),(R Z2582 u58 58),(R Z4612 u107 107),(R u65 Z849 65)⟩,⟨(R Z1391 u92 92),Z2874,(R (R Z5301 u60 60) u86 86),(R Z1391 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z2012 71),Z3530,Z6752⟩,⟨(R (R Z492 u78 78) u90 90),Z2401,Z3876,Z7558⟩,⟨Z958,(R Z2663 u116 116),(R Z4721 u60 60),Z958⟩,⟨(R u1 Z1672 1),(R u57 Z2938 57),(R (R Z5549 u60 60) u93 93),(R u1 Z1672 1)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R u100 Z2069 100),Z3633,Z6822⟩,⟨(R (R Z646 u78 78) u93 93),(R Z2453 u107 107),(R (R Z4044 u12 12) u60 60),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z2771 u125 125),(R (R Z4810 u12 12) u27 27),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u100 Z1752 100),Z3018,(R (R Z5759 u60 60) u107 107),(R u100 Z1752 100)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u100 Z1869 100) u116 116),Z3211,(R Z5841 u60 60)⟩,⟨(R u7 Z343 7),Z2198,Z3733,Z6934⟩,⟨(R (R Z779 u12 12) u32 32),(R u57 Z2522 57),(R (R Z4416 u60 60) u93 93),(R (R Z779 u12 12) u32 32)⟩,⟨(R u96 Z1217 96),Z2855,(R (R Z5045 u60 60) u78 78),(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1950 u46 46),Z3375,Z6047⟩,⟨Z440,(R u100 Z2288 100),Z3823,Z7185⟩,⟨Z864,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4642 u60 60),Z864⟩,⟨(R Z1470 u30 30),Z2881,(R (R Z5312 u60 60) u86 86),(R Z1470 u30 30)⟩⟩,⟨⟨(R u100 Z185 100),(R u71 Z2021 71),Z3564,Z6765⟩,⟨Z525,Z2409,Z3880,Z525⟩,⟨Z969,(R u20 Z2673 20),(R Z4730 u60 60),Z969⟩,⟨(R u65 Z1698 65),(R u57 Z2944 57),(R Z5576 u93 93),(R u65 Z1698 65)⟩⟩,⟨⟨(R u7 Z317 7),(R u100 Z2075 100),Z3649,Z6856⟩,⟨Z657,(R (R Z2475 u46 46) u64 64),(R (R Z4116 u60 60) u78 78),Z657⟩,⟨(R Z1101 u30 30),(R u62 Z2781 62),(R (R Z4857 u12 12) u60 60),(R Z1101 u30 30)⟩,⟨Z1765,(R u121 Z3045 121),(R Z5784 u60 60),Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1893,Z3257,(R Z5852 u60 60)⟩,⟨(R u71 Z364 71),Z2212,Z3760,(R Z6957 u116 116)⟩,⟨Z802,(R u121 Z2542 121),(R Z4546 u60 60),Z802⟩,⟨(R u121 Z1276 121),Z2859,(R (R Z5056 u60 60) u78 78),(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1975 u110 110) u118 118),Z3424,(R Z6095 u116 116)⟩,⟨(R u26 Z459 26),(R Z2316 u46 46),Z3833,Z7309⟩,⟨(R u26 Z882 26),Z2613,(R Z4668 u60 60),(R u26 Z882 26)⟩,⟨(R u96 Z1585 96),(R Z2900 u64 64),(R (R (R Z5479 u27 27) u60 60) u107 107),(R u96 Z1585 96)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2032,Z3570,Z6776⟩,⟨Z579,Z2437,Z3885,Z579⟩,⟨(R u28 (R u20 Z988 20) 28),Z2740,(R (R (R Z4769 u12 12) u27 27) u86 86),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1729,(R (R u57 Z2948 57) u58 58),(R (R Z5723 u60 60) u107 107),Z1729⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z2089 57),Z3674,Z6871⟩,⟨(R u7 Z710 7),(R (R Z2501 u110 110) u128 128),(R Z4328 u27 27),(R u7 Z710 7)⟩,⟨(R u71 Z1158 71),(R u62 Z2789 62),(R (R Z4887 u12 12) u60 60),(R u71 Z1158 71)⟩,⟨(R u100 Z1797 100),(R u121 Z3057 121),(R (R Z5800 u60 60) u107 107),(R u100 Z1797 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1919,(R (R Z3261 u125 125) u128 128),(R Z5862 u60 60)⟩,⟨Z386,(R u100 Z2279 100),Z3776,Z7028⟩,⟨(R u65 Z840 65),(R u121 Z2551 121),(R Z4583 u60 60),(R u65 Z840 65)⟩,⟨Z1384,Z2868,(R (R Z5275 u60 60) u86 86),Z1384⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1992 7),Z3469,Z6714⟩,⟨(R (R Z487 u78 78) u90 90),(R (R Z2344 u110 110) u125 125),Z3868,Z7392⟩,⟨(R (R Z914 u84 84) u90 90),Z2658,(R Z4688 u60 60),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1605 u93 93),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z5501 u27 27) u60 60),(R Z1605 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u100 Z2061 100),Z3596,Z6803⟩,⟨(R Z597 u92 92),(R Z2449 u107 107),(R (R Z4014 u12 12) u107 107),(R Z597 u92 92)⟩,⟨Z1032,(R (R Z2766 u118 118) u125 125),(R (R Z4806 u12 12) u27 27),Z1032⟩,⟨(R u100 Z1741 100),(R u121 Z2961 121),(R Z5745 u60 60),(R u100 Z1741 100)⟩⟩,⟨⟨(R u71 Z327 71),Z2151,Z3708,Z6889⟩,⟨(R u7 Z723 7),(R (R Z2506 u110 110) u128 128),(R Z4342 u27 27),(R u7 Z723 7)⟩,⟨(R u71 Z1167 71),Z2826,(R (R Z4901 u12 12) u60 60),(R u71 Z1167 71)⟩,⟨(R u100 Z1851 100),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R Z5814 u60 60) u107 107),(R u100 Z1851 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u100 Z1866 100),(R u62 (R u57 Z3130 57) 62),Z5834⟩,⟨(R u71 Z333 71),(R (R Z2185 u110 110) u122 122),Z3718,Z6921⟩,⟨(R u71 Z749 71),(R u57 Z2516 57),(R (R Z4364 u27 27) u60 60),(R u71 Z749 71)⟩,⟨(R u71 Z1175 71),Z2852,(R (R Z5010 u60 60) u78 78),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z62 65),Z1936,Z3335,(R Z5871 u60 60)⟩,⟨(R u65 Z424 65),(R u100 Z2285 100),Z3801,Z7070⟩,⟨(R u65 Z854 65),(R Z2585 u58 58),(R (R Z4614 u60 60) u107 107),(R u65 Z854 65)⟩,⟨(R Z1392 u92 92),Z2875,(R (R Z5305 u60 60) u86 86),(R Z1392 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z2013 71),Z3531,Z6756⟩,⟨(R (R Z514 u12 12) u27 27),Z2402,Z3877,(R Z7564 u116 116)⟩,⟨Z961,(R Z2664 u116 116),(R Z4723 u60 60),Z961⟩,⟨(R u65 Z1692 65),(R u57 Z2939 57),(R (R (R Z5557 u60 60) u93 93) u107 107),(R u65 Z1692 65)⟩⟩,⟨⟨(R Z295 u78 78),Z2070,Z3642,Z6823⟩,⟨(R Z651 u93 93),Z2459,(R Z4046 u12 12),(R Z651 u93 93)⟩,⟨Z1077,(R u62 Z2774 62),(R (R (R Z4811 u12 12) u27 27) u60 60),Z1077⟩,⟨(R u100 Z1754 100),(R u57 Z3029 57),(R Z5772 u60 60),(R u100 Z1754 100)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u100 Z1870 100) u116 116),(R Z3232 u64 64),(R Z5845 u60 60)⟩,⟨(R u71 Z361 71),Z2207,Z3739,Z6947⟩,⟨(R u96 Z790 96),(R u121 Z2535 121),Z4532,(R u96 Z790 96)⟩,⟨(R u96 Z1228 96),Z2856,(R (R Z5049 u60 60) u78 78),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1971 u110 110) u118 118),Z3382,Z6071⟩,⟨(R u26 Z446 26),(R Z2291 u107 107),Z3827,Z7293⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z2610 u116 116) u122 122),(R Z4644 u60 60),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1472 u30 30),Z2884,(R (R (R Z5429 u27 27) u60 60) u93 93),(R Z1472 u30 30)⟩⟩,⟨⟨(R Z188 u84 84),(R u71 Z2022 71),Z3566,Z6766⟩,⟨(R Z541 u107 107),Z2413,Z3881,(R Z541 u107 107)⟩,⟨(R u28 (R u20 Z978 20) 28),(R u20 Z2679 20),(R Z4731 u60 60),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u65 Z1701 65),(R u57 Z2945 57),(R (R Z5582 u60 60) u93 93),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z318 71),Z2080,Z3651,Z6863⟩,⟨Z663,(R (R Z2477 u46 46) u64 64),(R (R Z4196 u27 27) u86 86),Z663⟩,⟨(R Z1102 u30 30),(R u62 Z2783 62),(R (R Z4866 u12 12) u60 60),(R Z1102 u30 30)⟩,⟨Z1779,(R u121 Z3046 121),(R Z5786 u60 60),Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1899,(R (R Z3258 u125 125) u128 128),(R Z5855 u60 60)⟩,⟨(R u71 Z365 71),Z2215,Z3762,Z6976⟩,⟨(R u96 Z803 96),(R u121 Z2544 121),(R Z4548 u60 60),(R u96 Z803 96)⟩,⟨(R u121 Z1277 121),Z2860,(R (R (R Z5220 u27 27) u60 60) u86 86),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1976 u110 110) u118 118),Z3427,Z6115⟩,⟨(R u26 Z460 26),(R Z2318 u46 46),Z3854,Z7337⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2620,Z4670,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u96 Z1586 96),(R Z2902 u64 64),(R (R Z5486 u27 27) u60 60),(R u96 Z1586 96)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2044,Z3589,Z6778⟩,⟨Z583,Z2441,(R Z3966 u60 60),Z583⟩,⟨(R u28 (R u20 Z990 20) 28),Z2741,(R (R (R Z4782 u12 12) u60 60) u86 86),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z1734 u36 36),(R u121 Z2955 121),(R Z5730 u60 60),(R Z1734 u36 36)⟩⟩,⟨⟨(R u71 Z324 71),(R u57 Z2095 57),Z3675,Z6882⟩,⟨(R u7 Z713 7),(R (R Z2503 u110 110) u128 128),(R Z4332 u27 27),(R u7 Z713 7)⟩,⟨(R u71 Z1161 71),(R u62 Z2790 62),(R (R Z4892 u12 12) u60 60),(R u71 Z1161 71)⟩,⟨(R Z1817 u107 107),(R u121 Z3059 121),(R (R Z5805 u60 60) u107 107),(R Z1817 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1920,Z3317,(R Z5864 u60 60)⟩,⟨(R u1 Z389 1),Z2281,Z3778,Z7054⟩,⟨(R u65 Z843 65),Z2560,(R Z4584 u60 60),(R u65 Z843 65)⟩,⟨(R Z1388 u92 92),Z2869,(R (R (R Z5283 u60 60) u86 86) u107 107),(R Z1388 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1995 7),Z3501,Z6724⟩,⟨(R Z488 u78 78),(R (R Z2345 u110 110) u125 125),Z3873,Z7408⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z2660 u116 116),(R Z4704 u60 60),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z2927 u116 116) u118 118),(R (R Z5504 u27 27) u60 60),(R u96 (R u94 Z1646 94) 96)⟩⟩,⟨⟨Z247,(R u100 Z2062 100),Z3613,Z6811⟩,⟨(R Z598 u92 92),(R Z2450 u107 107),(R Z4022 u12 12),(R Z598 u92 92)⟩,⟨Z1062,(R (R Z2767 u118 118) u125 125),(R (R Z4807 u12 12) u27 27),Z1062⟩,⟨Z1746,(R u121 Z2962 121),(R Z5748 u60 60),Z1746⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z2157 u46 46) u58 58),Z3710,(R Z6899 u116 116)⟩,⟨(R u71 Z740 71),Z2507,(R Z4344 u27 27),(R u71 Z740 71)⟩,⟨(R u71 Z1169 71),Z2827,(R (R Z4903 u12 12) u60 60),(R u71 Z1169 71)⟩,⟨(R u100 Z1855 100),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5816 u60 60) u107 107),(R u100 Z1855 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u100 Z1867 100) u116 116),(R u62 (R u57 Z3131 57) 62),(R Z5835 u60 60)⟩,⟨Z334,(R (R Z2187 u110 110) u122 122),Z3719,Z6929⟩,⟨(R u71 Z751 71),(R u57 Z2518 57),(R Z4368 u27 27),(R u71 Z751 71)⟩,⟨Z1182,Z2853,(R (R (R Z5027 u60 60) u78 78) u107 107),Z1182⟩⟩,⟨⟨(R u65 Z63 65),Z1937,Z3351,(R Z5872 u60 60)⟩,⟨(R u65 Z427 65),(R u100 Z2286 100),Z3806,Z7081⟩,⟨(R u65 Z856 65),(R Z2586 u58 58),(R (R Z4616 u60 60) u107 107),(R u65 Z856 65)⟩,⟨Z1461,Z2876,(R (R Z5308 u60 60) u86 86),Z1461⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u71 Z2016 71),Z3534,Z6758⟩,⟨(R Z515 u12 12),Z2404,Z3878,Z7615⟩,⟨(R Z964 u84 84),Z2667,(R Z4724 u60 60),(R Z964 u84 84)⟩,⟨(R u65 Z1694 65),(R u57 Z2942 57),(R (R Z5570 u60 60) u93 93),(R u65 Z1694 65)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R u100 Z2073 100),Z3645,Z6826⟩,⟨Z653,Z2461,(R (R Z4064 u27 27) u78 78),Z653⟩,⟨Z1079,(R u62 Z2777 62),(R (R Z4812 u12 12) u27 27),Z1079⟩,⟨Z1755,(R u57 Z3030 57),(R Z5777 u60 60),Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1871,(R Z3234 u64 64),(R Z5848 u60 60)⟩,⟨(R u71 Z362 71),Z2209,Z3758,Z6955⟩,⟨(R u96 Z794 96),(R u121 Z2538 121),Z4540,(R u96 Z794 96)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2857,(R (R Z5052 u60 60) u78 78),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1973 u118 118),Z3385,Z6083⟩,⟨(R u26 Z450 26),Z2295,Z3829,Z7295⟩,⟨(R u20 Z877 20),(R (R Z2611 u118 118) u122 122),Z4646,(R u20 Z877 20)⟩,⟨Z1553,Z2888,(R (R Z5462 u27 27) u60 60),Z1553⟩⟩,⟨⟨Z194,(R u71 Z2023 71),Z3568,Z6767⟩,⟨(R Z545 u107 107),Z2430,Z3882,(R Z545 u107 107)⟩,⟨(R u28 (R u20 Z979 20) 28),Z2719,(R Z4732 u60 60),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u65 Z1703 65),(R u57 Z2946 57),(R (R Z5584 u60 60) u93 93),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z320 71),Z2083,Z3665,Z6866⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z4248 u60 60) u86 86),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1141 7),(R u62 Z2786 62),(R (R (R Z4874 u12 12) u60 60) u107 107),(R u7 Z1141 7)⟩,⟨(R Z1788 u36 36),(R u121 Z3048 121),(R Z5788 u60 60),(R Z1788 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1905,(R (R Z3259 u125 125) u128 128),(R Z5858 u60 60)⟩,⟨(R u71 Z366 71),Z2242,Z3763,Z6977⟩,⟨(R u96 Z804 96),(R u121 Z2548 121),(R Z4581 u60 60),(R u96 Z804 96)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z2862,(R (R (R Z5233 u60 60) u86 86) u93 93),(R u28 (R u26 Z1291 26) 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1987 7),Z3456,(R Z6395 u116 116)⟩,⟨Z470,Z2332,Z3861,Z7342⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z2625,Z4680,(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u96 Z1589 96),(R Z2904 u64 64),(R (R Z5492 u27 27) u60 60),(R u96 Z1589 96)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2045,Z3591,Z6794⟩,⟨(R Z595 u92 92),Z2443,(R (R Z3990 u12 12) u27 27),(R Z595 u92 92)⟩,⟨(R u20 Z993 20),Z2743,(R (R Z4803 u12 12) u27 27),(R u20 Z993 20)⟩,⟨(R Z1735 u36 36),(R u121 Z2956 121),(R Z5736 u60 60),(R Z1735 u36 36)⟩⟩,⟨⟨(R u71 Z325 71),(R u121 Z2115 121),Z3677,Z6887⟩,⟨(R u7 Z716 7),(R (R Z2504 u110 110) u128 128),(R (R Z4336 u27 27) u107 107),(R u7 Z716 7)⟩,⟨(R u71 Z1163 71),(R u62 Z2792 62),(R (R Z4896 u12 12) u60 60),(R u71 Z1163 71)⟩,⟨(R u100 Z1845 100),(R Z3069 u107 107),(R (R Z5809 u60 60) u107 107),(R u100 Z1845 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1924,Z3319,(R Z5866 u60 60)⟩,⟨(R u1 Z398 1),(R u100 Z2282 100),Z3780,Z7056⟩,⟨(R u65 Z845 65),Z2572,(R Z4590 u107 107),(R u65 Z845 65)⟩,⟨(R Z1389 u92 92),Z2872,(R (R Z5290 u60 60) u86 86),(R Z1389 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z2007 71),Z3505,Z6728⟩,⟨(R (R Z489 u78 78) u90 90),(R (R Z2346 u110 110) u125 125),Z3874,Z7433⟩,⟨(R Z943 u27 27),(R Z2661 u116 116),Z4712,(R Z943 u27 27)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z2928 u118 118) u128 128),(R (R Z5506 u27 27) u60 60),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩⟩,⟨⟨Z267,(R u100 Z2067 100),Z3620,Z6812⟩,⟨Z599,Z2451,(R Z4032 u12 12),Z599⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z2769 u118 118) u125 125),(R (R Z4808 u12 12) u27 27),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u100 Z1749 100),(R u121 Z2963 121),(R Z5750 u60 60),(R u100 Z1749 100)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2159 u46 46) u58 58),Z3713,Z6900⟩,⟨(R u71 Z742 71),(R u57 Z2509 57),(R Z4348 u27 27),(R u71 Z742 71)⟩,⟨(R u71 Z1171 71),Z2830,(R (R (R Z4935 u60 60) u78 78) u86 86),(R u71 Z1171 71)⟩,⟨(R u100 Z1857 100),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z5821 u60 60),(R u100 Z1857 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12335 ok12335)
