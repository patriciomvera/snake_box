import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s34948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 9150485864056349065240) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 1053958868151566420) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 765688908372852748) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490069641) (lf 3359063) (lf 13490069641) (lf 13490069641)) (node (lf 6862972516324592599178) (lf 954848891365916700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453641) (lf 1103490769484300296) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175128777) (lf 792716003695263766) (lf 16175128777) (lf 16175128777))) (node (node (lf 1812111379) (lf 819740903148535836) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 7822338320538517733428) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 134703731114058) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 936839987864404006) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 31337759285257) (lf 117657073336406) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 1116994970223116346) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364932) (lf 7674674271766769500168) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 134156258083004))) (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 8855401009271242670104) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 1053959967663194198) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 6789077440436839301140) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017453136196747268) (lf 3539301) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 9150638988642703196188) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 1103472078591655956) (lf 14027399305) (lf 14027399305)) (node (lf 1630363545429098570) (lf 8191291199919214952470) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801187861) (lf 954862086377865268) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 1116991671688233012) (lf 12550856883) (lf 12550856883)) (node (lf 14966972619) (lf 630578720528236552) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 891809489148756016) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 1117024658312331376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 963880277863219272) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 8191246156226359771144) (lf 122609976533143) (lf 122609976533143)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1116976278928293912) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311429) (lf 125352782102624) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 7231889370199221420052) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 900814489917128748) (lf 3154468903) (lf 3154468903)) (node (lf 8634004080183119200394) (lf 1103490771363348516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726117) (lf 765702102512386084) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108525670533) (lf 1116994971498381370) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 8412634131997808754742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178595533) (lf 8781325793804024987656) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007269) (lf 999900278654959672) (lf 2007269) (lf 2007269))) (node (node (lf 12684861595) (lf 7822194189957278826520) (lf 12684861595) (lf 12684861595)) (node (lf 855787295844155546) (lf 8855491107652069310536) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426882121) (lf 6789068428839538032652) (lf 66526426882121) (lf 66526426882121)) (lf 3260687))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 8855256896282189807644) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127007083520195) (lf 9150666050922397696102) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911015) (lf 891794095985967124) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 117656804573195) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1026915281496997932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1103496269726875696) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 7305703377987562766374) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84023517546408279781031942) (lf 1117004867103031372) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 8855464076158700388406) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916739) (lf 6494019600652427411464) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 8781650087062056714310) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596055) (lf 7896026202248525037592) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 112158642536524) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14967087307) (lf 7674521151578461880332) (lf 14967087307) (lf 14967087307)) (lf 3195163)))) (node (node (node (node (lf 155659) (lf 3260715) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 9150503878454858579992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418591) (lf 8191147079233580695564) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 221195) (lf 3342681) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 9150548916650155622428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166948361) (lf 1103463281961631756) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081637) (lf 8781478923887937257494) (lf 16712081637) (lf 16712081637))) (node (node (lf 12013707411) (lf 1116978478555529244) (lf 12013707411) (lf 12013707411)) (node (lf 1974449) (lf 954862083492184116) (lf 1974449) (lf 1974449)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (node (lf 16175194349) (lf 7305703380186586021930) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330573028832560988180) (lf 128649974775819) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 918844281589432392) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653250196) (lf 7231979435594699227144) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1040505))) (node (node (node (lf 1335435) (lf 3227961) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1116976278525444120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 8855464093750886432854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369789635) (lf 6272631656766815633428) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552868493) (lf 3359083) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 1116978477951549468) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 1103486372243030036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245323) (lf 8781650060673777647638) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 83418980840616371454885892) (lf 1116991672695062580) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824083) (lf 9150639001836842729524) (lf 12550824083) (lf 12550824083)) (node (lf 16040845519) (lf 7305577260705321746440) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 7453367412465659838520) (lf 2023669) (lf 2023669))) (node (node (lf 12550643867) (lf 136347898544139) (lf 12550643867) (lf 12550643867)) (node (lf 1414164371814629418) (lf 963880279876485192) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999917328870719638) (lf 8781559980984648679432) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 1368229) (lf 774704904257503260) (lf 1368229) (lf 1368229)) (node (lf 8412670170696942895236) (lf 1080992560946430048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 7231952420594004721684) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187979) (lf 3539315) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 918828890439909420) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 1103503965503078436) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 7231952429390097743908) (lf 16175177933) (lf 16175177933))) (node (node (lf 7822122132367603810436) (lf 954873081494143048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638441930775) (lf 918834387998048310) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178579089) (lf 7674539163777948139528) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 891817185730150462) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312397) (lf 9150359763266782461976) (lf 10537312397) (lf 10537312397)) (node (lf 12685107373) (lf 1080973870188331080) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769429) (lf 7453151215494289850380) (lf 66526963769429) (lf 66526963769429)) (lf 3195157))) (node (node (node (lf 1122439) (lf 3490125) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 7822320292945868685340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044291) (lf 1080992561886003306) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 999880487445659668) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 810731505138958360) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660497452) (lf 1080958477025542188) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130306155323589) (lf 1103489673193881656) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332299202606) (lf 7453313359374526644262) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 819738705199775878) (lf 1026937272333533268) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 1035927978309894198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 7674611221371986198536) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 8781650092559614853200) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1286289) (lf 9150404799263056248856) (lf 1286289) (lf 1286289)) (node (lf 105015844192430) (lf 9150639015030982262860) (lf 105015844192430) (lf 105015844192430)) (node (lf 14967005387) (lf 7453178237092054122508) (lf 14967005387) (lf 14967005387)) (lf 3375389)))) (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 8486457120597125791768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 9150621005030519259220) (lf 15235342531) (lf 15235342531)) (node (lf 12913288357382309134366) (lf 828739303156154380) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1053928081825988636) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 1103486371706159116) (lf 13490512069) (lf 13490512069)) (node (lf 1876169) (lf 7674728322658879438870) (lf 1876169) (lf 1876169))) (node (node (lf 14161207443) (lf 963864887317676076) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 9150539922645040398388) (lf 3691421747) (lf 3691421747)) (node (lf 6375989319) (lf 6124949611188743929864) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 882798991359115306) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893321) (lf 136347495694347) (lf 10268893321) (lf 10268893321)) (node (lf 136901614297241) (lf 918844283602698312) (lf 136901614297241) (lf 136901614297241)) (node (lf 48934106488855) (lf 7453367386077380771848) (lf 48934106488855) (lf 48934106488855)) (lf 991329))) (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 9150611964845915668504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311491) (lf 9150621006130030886998) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 6494001592850987663380) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 3506539) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 8412526040109193527340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129206509478091) (lf 134700107235348) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 6789149501329412243482) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670547) (lf 900819990092513334) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112869924) (lf 1116991672091082804) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 44535388905489) (lf 6789077433839769534472) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023651) (lf 7674737348549831868472) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 7379400274593406222360) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 1117002666804510792) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 1071931485487562760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3260743) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 6715425576528734748700) (lf 12416589989) (lf 12416589989)) (node (lf 56630687899719) (lf 131949851967584) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 8781478922788425629716) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433739) (lf 3449251) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 954857687458938924) (lf 12819243183) (lf 12819243183)) (node (lf 1495237412451287052) (lf 1103490771497566246) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 882795692824231972) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957885309060) (lf 1035937874518523976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091751) (lf 9150539923744552026166) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855378520966094717072) (lf 6789140484234552836104) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800679) (lf 936856480538820676) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832345229) (lf 8412526029114077249560) (lf 14832345229) (lf 14832345229)) (node (lf 1548445) (lf 954875279644983372) (lf 1548445) (lf 1548445)) (node (lf 66526426865689) (lf 8781316788803793485836) (lf 66526426865689) (lf 66526426865689)) (lf 3162391))) (node (node (node (lf 40133852209157) (lf 3244369) (lf 40133852209157) (lf 40133852209157)) (node (lf 102816082665643) (lf 900805695837372444) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466154191170060422) (lf 1103463281693196296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941351) (lf 7305649325995941199894) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940557) (lf 954846693215076376) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660481040) (lf 8412535051706494795828) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 121509793800333) (lf 1103512762938409016) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 8781478932684030279718) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 116556688949259) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 1080963974583681078) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 7305703361494888349704) (lf 48933972254741) (lf 48933972254741)) (lf 1693419988264353848)) (node (node (lf 2617548835) (lf 8412553050711841521688) (lf 2617548835) (lf 2617548835)) (node (lf 1564849) (lf 1117004866230616140) (lf 1564849) (lf 1564849)) (node (lf 122060556353690) (lf 7674584201973245181964) (lf 122060556353690) (lf 122060556353690)) (lf 3522845)))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 954846692342661144) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1053958869493825620) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 7674737324360576057356) (lf 6510338137) (lf 6510338137))) (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 8855464061865049227292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490512009) (lf 134699570364428) (lf 13490512009) (lf 13490512009)) (node (lf 2040009) (lf 891795195497594902) (lf 2040009) (lf 2040009))) (node (node (lf 1220629) (lf 819754097288069172) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 963869284760207412) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 7231754255613330292744) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 7305793455477668479024) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393365) (lf 1117018061242564708) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 8634031099575349706824) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 8781532959386884407304) (lf 122609976631495) (lf 122609976631495)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 8855491081263790243864) (lf 12282290339) (lf 12282290339)) (node (lf 112713432342661) (lf 1117010363788755030) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7453232284685629177876) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 13893198019) (lf 134700509888538) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458493610) (lf 7305658340891777351716) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190661) (lf 1035927978913873974) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 900819987475267638) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901283135817486237712) (lf 7453160220494521352200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 7674755362948341383224) (lf 1859763) (lf 1859763))) (node (node (lf 1279038238836817932) (lf 9150287705672744402968) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 1026930674659786824) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106603545) (lf 6051198665889813790732) (lf 48934106603545) (lf 48934106603545)) (lf 3326221))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 1351817) (lf 8486313007608072929308) (lf 1351817) (lf 1351817)) (node (lf 98531217821735768226848774) (lf 1053967665586847844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007367) (lf 882786896731209748) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1080958476085887020) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323595) (lf 1103483075587145776) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574827) (lf 936838888352776228) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84022336846697872777953286) (lf 1117002668079775816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 963870384271835190) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 7231871349203642138632) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 936857580050448454) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595991) (lf 9150395792063801491480) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1026932871938179148) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 6789077436038792790028) (lf 66526426767385) (lf 66526426767385)) (lf 3293463))) (node (node (node (lf 9740205143286557491204) (lf 3424597) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 8412670146501176623132) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453701) (lf 1103478674856214536) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175128805) (lf 747680007421476886) (lf 16175128805) (lf 16175128805))) (node (node (lf 1712273) (lf 1116976279800709144) (lf 1712273) (lf 1712273)) (node (lf 16174686383) (lf 7822320306140008218676) (lf 16174686383) (lf 16174686383)) (node (lf 8707800064226900869260) (lf 134703328460868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 882796792335859750) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48929945346069) (lf 1080981567373705302) (lf 48929945346069) (lf 48929945346069)) (node (lf 66524279119897) (lf 7896161328929044070458) (lf 66524279119897) (lf 66524279119897)) (node (lf 1531272257522401300) (lf 7010591485112017682440) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007229)) (node (node (lf 11476967587) (lf 900803494800850968) (lf 11476967587) (lf 11476967587)) (node (lf 104466222612656) (lf 8855401042256591503444) (lf 104466222612656) (lf 104466222612656)) (node (lf 1810645) (lf 6789167508031340363788) (lf 1810645) (lf 1810645)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 900803496814116888) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 1080980466318442580) (lf 5570617411) (lf 5570617411)) (node (lf 14832738461) (lf 7305703363693911605260) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490135177) (lf 3178841) (lf 13490135177) (lf 13490135177)) (node (lf 8633859947400709554314) (lf 963856088607408156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 1103496267042521096) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974503) (lf 7305739397988488773654) (lf 1974503) (lf 1974503))) (node (node (lf 1812127763) (lf 954848891969896476) (lf 1812127763) (lf 1812127763)) (node (lf 16174686381) (lf 918833286473154612) (lf 16174686381) (lf 16174686381)) (node (lf 5436465227) (lf 134704133767248) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 8191291208715307974694) (lf 1974385) (lf 1974385))) (node (node (lf 48929945329673) (lf 125353386082400) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 102263037886522) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269653364884) (lf 828737104132898824) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8523735135))) (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 9150548914451132366872) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 1080981565830070358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 7231799298206673846292) (lf 7181492323) (lf 7181492323))) (node (node (lf 95117487743109) (lf 3359079) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059277) (lf 1053928083168247836) (lf 103915460059277) (lf 103915460059277)) (node (lf 936859236700815496) (lf 1103473178103300116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545429098538) (lf 8781587010278994346006) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83417800140907063963435012) (lf 963869285364187188) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 98964503003188) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 5534689829625983565832) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 936845485422542896) (lf 811059) (lf 811059))) (node (node (lf 10404098780955983101962) (lf 131950456062064) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622809) (lf 8634040106774604464200) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 8781541966586139164680) (lf 135804653068439) (lf 135804653068439)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 6641602571436743295004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 1080990361923141728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 195719848296484) (lf 765693306419363860) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 1103492970386636836) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 7305703376888051138596) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136348821) (lf 102263037575179) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 8633995060882726027318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178595529) (lf 6272586614173472079880) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007253) (lf 1071957873766629432) (lf 2007253) (lf 2007253))) (node (node (lf 14832345243) (lf 7895981166252251250712) (lf 14832345243) (lf 14832345243)) (node (lf 846779546229620890) (lf 9150639012831959007304) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 48934106505241) (lf 7010429357724455305228) (lf 48934106505241) (lf 48934106505241)) (lf 3293455))) (node (node (node (lf 188423) (lf 3375437) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 1080990362862747750) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 7674755343157132083220) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 9060483083) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9150638997438796218412) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 134701986283568) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291503) (lf 7010591501604692099110) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615582834835) (lf 963886877550231636) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 9150611981338590085174) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 6789167505832317108232) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 8781587038866296668234) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858207) (lf 819738701508034584) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 8486529206778466173004) (lf 12819325111) (lf 12819325111)) (node (lf 14967087259) (lf 675616915825278988) (lf 14967087259) (lf 14967087259)) (lf 3244315)))) (node (node (node (node (lf 286731) (lf 3309867) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 1026937271729553492) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357932668993614) (lf 7231952416195958210572) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 352267) (lf 3162463) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 963856090620674076) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 1103464381473275916) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175112393) (lf 855766398478565398) (lf 16175112393) (lf 16175112393))) (node (node (lf 14161191059) (lf 1116978478823964700) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 8412670159695316156468) (lf 16174686353) (lf 16174686353)) (node (lf 5302214727) (lf 5534653800828964536328) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107217) (lf 792726998811541546) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893333) (lf 131950455947360) (lf 10268893333) (lf 10268893333)) (node (lf 16711622839) (lf 8486421118188385828936) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 7305766411889671651336) (lf 1761367) (lf 1761367)) (lf 1040497))) (node (node (node (lf 1597579) (lf 3277113) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 83571340214296) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 9150611998930776129622) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789603) (lf 6493992585651732906004) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293049477) (lf 3391851) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 7527082324569524437036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328513094859710474) (lf 1103489670777962516) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 130307900334283) (lf 6272631660065350516762) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 99516071190675) (lf 1116991672963498036) (lf 99516071190675) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 1053941277307781172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7674728341350577111096) (lf 2007267) (lf 2007267))) (node (node (lf 12550627475) (lf 136348771008632) (lf 12550627475) (lf 12550627475)) (node (lf 1414162721943142426) (lf 1026930672914923592) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553951382) (lf 936823495189987336) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 8486276978811053899804) (lf 1450151) (lf 1450151)) (node (lf 8412670172895966150788) (lf 1117021358502264928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 7305739396888977145876) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 7896161321232462676012) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 1103512761596231716) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 828752497295687716) (lf 16175177901) (lf 16175177901))) (node (node (lf 7822230220957885309074) (lf 963880280480464968) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772698647) (lf 7896161326730020814902) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178546321) (lf 693629115311538184) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147495) (lf 7674737355146901635140) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684861589) (lf 6715425574329711493144) (lf 12684861589) (lf 12684861589)) (node (lf 12685107357) (lf 1117002667207360584) (lf 12685107357) (lf 12685107357)) (node (lf 53332287332377) (lf 7674512144379207122956) (lf 53332287332377) (lf 53332287332377)) (lf 3227925))) (node (node (node (lf 1237127) (lf 3539277) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 900805693824106524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127008023109831) (lf 1117021358905032810) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 1071938082557329428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 900803497418096664) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1116987274044571692) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 1103490772705525816) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361574202983892762670) (lf 7674674288259443916838) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 963853893275631750) (lf 1053958870097805396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076626847213796245654) (lf 8855491097756464660534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 765686709349597192) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 1071978764487606360) (lf 2039929) (lf 2039929))) (node (node (lf 1253521) (lf 819738703521300504) (lf 1253521) (lf 1253521)) (node (lf 1564861) (lf 1053954471447314508) (lf 1564861) (lf 1564861)) (node (lf 14966939803) (lf 6789140486433576091660) (lf 14966939803) (lf 14966939803)) (lf 3440925)))) (node (node (node (node (lf 548899) (lf 3211569) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 8634031073187070640152) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 1035944470984310868) (lf 14161633475) (lf 14161633475)) (node (lf 14967038159) (lf 7305766414088694906892) (lf 14967038159) (lf 14967038159))) (node (node (lf 1400971) (lf 3342687) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 1080949679992864796) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 1103490769752735756) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712081609) (lf 882787996242837526) (lf 16712081609) (lf 16712081609))) (node (node (lf 12013756563) (lf 1053936879865249836) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 954862085505450036) (lf 3959857203) (lf 3959857203)) (node (lf 7449731143) (lf 6272523563778688778248) (lf 7449731143) (lf 7449731143)) (node (lf 16175177937) (lf 891806190613872682) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393367) (lf 136348770959456) (lf 12416393367) (lf 12416393367)) (node (lf 1515701) (lf 7896161336625625464904) (lf 1515701) (lf 1515701)) (node (lf 52232641470487) (lf 7674728314962298044424) (lf 52232641470487) (lf 52232641470487)) (lf 925793))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1026904286380720152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377182403) (lf 8855491115348650704982) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 6789149498030877360148) (lf 15772442819) (lf 15772442819))) (node (node (lf 7526974222789667537028) (lf 3539307) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 8486313016404165951532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 1103503964429336596) (lf 13758980291) (lf 13758980291)) (node (lf 129207851638955) (lf 7305703371390492999706) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136283283) (lf 954863185621057590) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869908) (lf 7822257256844736544822) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192781) (lf 7010438362724686807048) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 891813887195267128) (lf 2023635) (lf 2023635))) (node (node (lf 1279038238836817932) (lf 8412417942723020161048) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 109959619280968) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348821) (lf 8781650052977196253192) (lf 53332287348821) (lf 53332287348821)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 1450149) (lf 7379508363183486566428) (lf 1450149) (lf 1450149)) (node (lf 98530627489893313900199942) (lf 136347898544224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 7231979442191768993812) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 3187075) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 1026915279752134700) (lf 16040468655) (lf 16040468655)) (node (lf 1495239061920055308) (lf 1103492970520854566) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8855504637150434525356) (lf 7674737337554715590692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 1053952273296474184) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 954863185017077814) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080978823360118928) (lf 7305649318299359805448) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800663) (lf 999906875724726340) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914386137229) (lf 8486313005409049673752) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 963882476886474828) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769417) (lf 6051207673089068548108) (lf 66526963769417) (lf 66526963769417)) (lf 3211543))) (node (node (node (lf 9739988966106397196292) (lf 3342673) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361732267) (lf 918820092333621276) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486466157489772093574) (lf 1103464381204840456) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 738672808166719510) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187977) (lf 963853892201398296) (lf 1187977) (lf 1187977)) (node (lf 11879702701) (lf 8855256909476329340980) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 134702925807678) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411994831) (lf 855775194571587622) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1253401) (lf 117656804655190) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 1116992771602710582) (lf 31339772813337) (lf 31339772813337)) (node (lf 1531272257522516036) (lf 7453277314084833198088) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 136905708437688)) (node (node (lf 2885984291) (lf 7527172385566955733016) (lf 2885984291) (lf 2885984291)) (node (lf 1548473) (lf 963886874932985940) (lf 1548473) (lf 1548473)) (node (lf 122060556288154) (lf 738667310608580620) (lf 122060556288154) (lf 122060556288154)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 963853889584152600) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 9150666041026793046100) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338129) (lf 891789697939456012) (lf 6510338129) (lf 6510338129))) (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 9150611967044938924060) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 1103503963892465676) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664420122824) (lf 8191246163922941165590) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 29139004497941) (lf 900818890580885556) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 1026919677798645812) (lf 12550840499) (lf 12550840499)) (node (lf 14966989007) (lf 7305541231908302716936) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367919390896) (lf 7674728336952530599984) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393353) (lf 125352782102539) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 8855392028460266979400) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 7453376393276635529224) (lf 122609976631447) (lf 122609976631447)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3309887) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 9150638986443679940632) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 1053967664244621408) (lf 117111478853765) (lf 117111478853765)) (node (lf 195719848542276) (lf 747678907909849108) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 8855256905078282829868) (lf 3288719399) (lf 3288719399)) (node (lf 129206509461699) (lf 1103473179177041956) (lf 129206509461699) (lf 129206509461699)) (node (lf 1062978719843958954) (lf 6789167521225479897124) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117108257235077) (lf 1080963975187660854) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 8855337975369133785142) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298487312) (lf 7674521149379438624776) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 909828285704781880) (lf 1728691) (lf 1728691))) (node (node (lf 156132597465100) (lf 702645113209454616) (lf 156132597465100) (lf 156132597465100)) (node (lf 102816351084699) (lf 8634112164368642523208) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348809) (lf 6124985642184786214924) (lf 53332287348809) (lf 53332287348809)) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 1515697) (lf 8633886960198017777692) (lf 1515697) (lf 1515697)) (node (lf 98531217821735768159698950) (lf 1080989263351119972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007335) (lf 8191237155624174780436) (lf 15504007335) (lf 15504007335))) (node (node (lf 927837190414745734) (lf 83571943604235) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819226791) (lf 1116987273641721900) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 1103489672657010736) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 6789167522324991524902) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84023517438318590189256710) (lf 109960223506504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 1053942375477149750) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167571) (lf 7305658325498614562824) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 8191291226307494019142) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112411) (lf 810731504266543128) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 1035940071327137868) (lf 69823216705591) (lf 69823216705591)) (node (lf 103971162662587912732344344) (lf 7231799293808627335180) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326231))) (node (node (node (lf 9740205143287027277830) (lf 3473749) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816082649251) (lf 8486457122796149047324) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964805) (lf 1103483072902791176) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999717) (lf 6494019608349008805910) (lf 16711999717) (lf 16711999717))) (node (node (lf 14027202705) (lf 83571339624459) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 900818887963639860) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 1103503967650562116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855513644349823500462) (lf 7674737338654227218470) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 31337759301641) (lf 1117010364392734806) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405154423445291032) (lf 8412670162993851039802) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 121510330785941) (lf 7231952413996934955016) (lf 121510330785941) (lf 121510330785941)) (lf 1941725)) (node (node (lf 12013838499) (lf 8412616101106624823320) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 7231889365801174908940) (lf 1810637) (lf 1810637)) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 7822338305145354944536) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1117009263874277460) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 7674638245168773726220) (lf 1826911) (lf 1826911))) (node (node (lf 7379382255801213173892) (lf 3227993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913991695816810634) (lf 8486466129995403804700) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852101) (lf 134699301928968) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 828744800714293270) (lf 2040039) (lf 2040039))) (node (node (lf 10134659219) (lf 954848892238331932) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 9150503893848021368884) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465223) (lf 134705073340504) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 999890383050309670) (lf 7584211025) (lf 7584211025))) (node (node (lf 48932092846101) (lf 125351037239307) (lf 48932092846101) (lf 48932092846101)) (node (lf 136901614297269) (lf 9150666026733141884986) (lf 136901614297269) (lf 136901614297269)) (node (lf 1098995421161226388) (lf 8191183105831576469512) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523604031))) (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 963853891597418520) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1117010363385905238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 7305586274501646270484) (lf 15504023779) (lf 15504023779))) (node (node (lf 112709673787525) (lf 3408231) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 9150666010240467468316) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1103478675661520916) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 999881586957287446) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 83418980732527781374738436) (lf 1026919680147488820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 9150611980239078457396) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 6789068426640514777096) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 855785090176237624) (lf 679987) (lf 679987))) (node (node (lf 10404224882845061103626) (lf 131949851967499) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 8855401035659521736776) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 7674755336560062316552) (lf 135804116066455) (lf 135804116066455)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 7822194192156302082076) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 1117019159478976608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 7231916391796985692180) (lf 15369789637) (lf 15369789637))) (node (node (lf 647215) (lf 3473779) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 918828888426643500) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921925) (lf 1103496268921569316) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 7674638258362913259556) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283269) (lf 918844284475113544) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 8855355989767643299894) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 6789095448238279049224) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007221) (lf 7305793463174249873470) (lf 2007221) (lf 2007221))) (node (node (lf 86322065875085) (lf 774702705234247704) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548475) (lf 1053952272424058952) (lf 1548475) (lf 1548475)) (node (lf 66526426882073) (lf 7231790286609372577804) (lf 66526426882073) (lf 66526426882073)) (lf 3326223))) (node (node (node (lf 319495) (lf 3440973) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 7896044218846057807900) (lf 58827831877675) (lf 58827831877675)) (node (lf 127008023060679) (lf 1117019159881777254) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 909808494495481876) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473609) (lf 9060728843) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 1053936879261270060) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871693) (lf 1103503966308384816) (lf 130305886871693) (lf 130305886871693)) (node (lf 110620845065368920025317422) (lf 7231952430489609371686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782161559) (lf 116557293027412) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 1026920779055136822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761491) (lf 7231889363602151653384) (lf 1761491) (lf 1761491)) (node (lf 16577781943) (lf 999910174259609674) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537345169) (lf 8412535036313332006936) (lf 10537345169) (lf 10537345169)) (node (lf 12819325103) (lf 9150611993433217990732) (lf 12819325103) (lf 12819325103)) (node (lf 14832787659) (lf 6051225687487578062860) (lf 14832787659) (lf 14832787659)) (lf 3277083)))) (node (node (node (node (lf 548875) (lf 3440941) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 954846690329395224) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 8634112170965712289876) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393488019486) (lf 7453313345080875483148) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 614411) (lf 3244383) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1026906483659112476) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101460473106039095364) (lf 1103473177566429196) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974501) (lf 7305793441184017317910) (lf 1974501) (lf 1974501))) (node (node (lf 10403111059) (lf 85770362912779) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 8486457135990288580660) (lf 16174686353) (lf 16174686353)) (node (lf 6375989323) (lf 5682227753418909384712) (lf 6375989323) (lf 6375989323)) (node (lf 16175194321) (lf 828755795830571050) (lf 16175194321) (lf 16175194321))) (node (node (lf 84122774184073) (lf 131950724382816) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 8855355999663247949896) (lf 12416639129) (lf 12416639129)) (node (lf 52232775721031) (lf 855758701897170952) (lf 52232775721031) (lf 52232775721031)) (lf 1040481))) (node (node (node (lf 1335443) (lf 3326265) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 8486529178191163850776) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853827) (lf 1026938371241181270) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 738671708655091732) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 3441003) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 7822230229749414133804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175328513094792527882) (lf 1103490770289606676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411962059) (lf 6493992588950267789338) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108257235091) (lf 98965107228724) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 9150666023434607001652) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 666607517547266056) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 882806687940509752) (lf 2007251) (lf 2007251))) (node (node (lf 837755303000948874) (lf 6346382606463792283672) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105016045559979) (lf 1053952271081799752) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108003719927611542) (lf 8781587002582412951560) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 1515687) (lf 9150359765465805717532) (lf 1515687) (lf 1515687)) (node (lf 8412670172896167501956) (lf 128651317035104) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 7674674278363839266836) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 954857685445673004) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104516) (lf 1103478676869480486) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676941) (lf 7305766427282834440228) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230218758660702340) (lf 109960223260744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 8486457137089800208438) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080978823360118984) (lf 6272631650169745866760) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8121147479) (lf 891820484265033796) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832345237) (lf 7379508360984463310872) (lf 14832345237) (lf 14832345237)) (node (lf 1548469) (lf 954875277631717452) (lf 1548469) (lf 1548469)) (node (lf 66526426865737) (lf 666609716570521612) (lf 66526426865737) (lf 66526426865737)) (lf 3293461))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8855337961075482624028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7896134315035445444742) (lf 1117024657439916144) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 127008828350631) (lf 6272631657866327261206) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187981) (lf 900803497686532120) (lf 1187981) (lf 1187981)) (node (lf 11216124826914795126800) (lf 7822239241346715402292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510062301325) (lf 1103496270263746616) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192090855) (lf 828753596807315494) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7896026202252887867526) (lf 1117009264881107028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 1053942376819408950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 6789194527430081380360) (lf 1728659) (lf 1728659)) (lf 8121147449)) (node (node (lf 10470228112) (lf 7822257240352062128152) (lf 10470228112) (lf 10470228112)) (node (lf 12819308721) (lf 9150666036628746534988) (lf 12819308721) (lf 12819308721)) (node (lf 14161633435) (lf 7231862344203410636812) (lf 14161633435) (lf 14161633435)) (lf 3473693)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 8855392002071987912728) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 8855491114249139077204) (lf 15235375299) (lf 15235375299)) (node (lf 14967029966) (lf 7674728317161321299980) (lf 14967029966) (lf 14967029966))) (node (node (lf 1663115) (lf 3514795) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458404) (lf 1116978477548699676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027399367) (lf 1103492968776024076) (lf 14027399367) (lf 14027399367)) (node (lf 2040049) (lf 8781532967083465801750) (lf 2040049) (lf 2040049))) (node (node (lf 14161240211) (lf 1116987274916986924) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 963869282746941492) (lf 3557187619) (lf 3557187619)) (node (lf 7449862223) (lf 6493884492663606050824) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 828759094365454384) (lf 16175177905) (lf 16175177905))) (node (node (lf 101715094462601) (lf 9060728928) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 954873078608461896) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 882780299661443080) (lf 52232641372183) (lf 52232641372183)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3162431) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 9150620972045170425880) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747322053) (lf 9150639020528540401750) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 7231871355800711905300) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 9150395803058917769260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206375243971) (lf 1103512760522489876) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690250) (lf 828746999737548826) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 99516339658901) (lf 963870384875814966) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 8855274924974350483510) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192777) (lf 7231799291609604079624) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 8191246182614638837816) (lf 2023603) (lf 2023603))) (node (node (lf 156132597514260) (lf 8486204919017992585240) (lf 156132597514260) (lf 156132597514260)) (node (lf 105015911276715) (lf 8855464086054305038408) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603593) (lf 5534689831825006821388) (lf 48934106603593) (lf 48934106603593)) (lf 3260685))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 810733701276532764) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 8855473108646722584676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 7305793440084505690132) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1035922479141093420) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082885) (lf 134701315194918) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 891802892078989348) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 1080973870792310856) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 963870382258569270) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080978823360086160) (lf 738665111585325064) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800631) (lf 1071964470836396100) (lf 8523800631) (lf 8523800631))) (node (node (lf 121506572181645) (lf 8633886957998994522136) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 8412679180088710447180) (lf 12685058205) (lf 12685058205)) (node (lf 53332287234073) (lf 6272568601973985820684) (lf 53332287234073) (lf 53332287234073)) (lf 3227927))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 918820094346887196) (lf 102815948431523) (lf 102815948431523)) (node (lf 8486466157489704943750) (lf 1103472077786349576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 6789149499130388987926) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940553) (lf 83571944194072) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 9150404814656219037748) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 1103490773510832196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411994799) (lf 7305793449980110340134) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13745439023113) (lf 117657073090646) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136309) (lf 7822338323837052616762) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531272257522515988) (lf 7674638242969750470664) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007277)) (node (node (lf 2886000675) (lf 7822320290746845429784) (lf 2886000675) (lf 2886000675)) (node (lf 1548465) (lf 8486466160781729382484) (lf 1548465) (lf 1548465)) (node (lf 120960373571738) (lf 6789149493632830849036) (lf 120960373571738) (lf 120960373571738)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 8486466127796380549144) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 1080980467258097748) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 936825694213242892) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 3457381) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1026906485403975708) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 1103512759985618956) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 7674755344256643710998) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 918833289358835764) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 1053941275965521972) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 7453115184498247565320) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 882802289893998640) (lf 974947) (lf 974947))) (node (node (lf 828746454143238280) (lf 1117019160754192486) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515673) (lf 9150539933640156676168) (lf 1515673) (lf 1515673)) (node (lf 118211661586583) (lf 7674737322161552801800) (lf 118211661586583) (lf 118211661586583)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 9150666008041444212760) (lf 15503581351) (lf 15503581351)) (node (lf 125908377247941) (lf 1080989262411497568) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542244) (lf 8781397857995132813332) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385041) (lf 3342703) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 819749698637578284) (lf 4228259887) (lf 4228259887)) (node (lf 15772278987) (lf 1103478676735262756) (lf 15772278987) (lf 15772278987)) (node (lf 1071985919098699946) (lf 7305676355290286866468) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117110136316053) (lf 102261024309259) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 900819989488533558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461298454544) (lf 675614716802023432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1108019663920054450) (lf 936849883469054008) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537361557) (lf 6641602569237720039448) (lf 10537361557) (lf 10537361557)) (node (lf 855787295844221098) (lf 8855473093253559795784) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769431) (lf 6272559594774731063308) (lf 66526963769431) (lf 66526963769431)) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 1450121) (lf 9150395794262824747036) (lf 1450121) (lf 1450121)) (node (lf 113812943986883) (lf 1117018060370149476) (lf 113812943986883) (lf 113812943986883)) (node (lf 16577847527) (lf 8781532965983954173972) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 100064618266635) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 94566456492076) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849541) (lf 1103490772168654896) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856897071) (lf 8781415882289246978086) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517546404981246148614) (lf 1026932874555457612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 1116992771199860790) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150867) (lf 7674593206973476683784) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 999907975236354118) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596059) (lf 7527091320773662916632) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 1053954470105055308) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 103972048106303450790821912) (lf 7305586270103599759372) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522841))) (node (node (node (lf 10268778629) (lf 3490133) (lf 10268778629) (lf 10268778629)) (node (lf 129205167055019) (lf 8634031075386093895708) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 1103486371437723656) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 765694405930991638) (lf 1892581) (lf 1892581))) (node (node (lf 1204243) (lf 810733703893778460) (lf 1204243) (lf 1204243)) (node (lf 1450157) (lf 9150485879449511854132) (lf 1450157) (lf 1450157)) (node (lf 8707854107422429315212) (lf 134703462678598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913600174) (lf 891803991590617126) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 48929945346057) (lf 1117010364661170262) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405189058262908952) (lf 9150539925943575281722) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 117112149942421) (lf 7305739390291907379208) (lf 117112149942421) (lf 117112149942421)) (lf 1941693)) (node (node (lf 15235063971) (lf 8633977029991542095896) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 963886876946251860) (lf 4765294659) (lf 4765294659)) (node (lf 1810589) (lf 7305676342096147333132) (lf 1810589) (lf 1810589)) (lf 3260711))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 918817893310365720) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 116556689047636) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701911) (lf 792710506137124876) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 106507) (lf 3277145) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 8855401011470265925660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 1103503963624030216) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 8191183113528157863958) (lf 1892553) (lf 1892553))) (node (node (lf 10403094675) (lf 963856091224653852) (lf 10403094675) (lf 10403094675)) (node (lf 1450129) (lf 918833288486420532) (lf 1450129) (lf 1450129)) (node (lf 6376005711) (lf 134706147213400) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 6789194546121779052586) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48932092846089) (lf 126452897726560) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515703) (lf 1116994970625966138) (lf 1515703) (lf 1515703)) (node (lf 9003002017000365523092) (lf 8781478916191355863048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826438225983))) (node (node (node (lf 1204363) (lf 3211577) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 1080947480969609240) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 117656200675414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772459235) (lf 675621313871790100) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 1080949680932519964) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175202411205714526218) (lf 1103483073708097556) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407546245347) (lf 1071939182068957206) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 83418980840614172431630340) (lf 1053941277911760948) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 1026919679543509044) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 7231790284410349322248) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 7305793459875714990136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537361555) (lf 136348502573176) (lf 10537361555) (lf 10537361555)) (node (lf 34638576050203) (lf 9150548940839411433544) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553951430) (lf 909801897425715208) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 7895981168451274506268) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 126452293746784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 792714904183635988) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723245044590002182) (lf 3506547) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150503889449974857772) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 134701180977188) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 792723700276658212) (lf 16175177957) (lf 16175177957))) (node (node (lf 6641530511650192507012) (lf 954873081225707592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638441930791) (lf 9150503894947532996662) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912724066449) (lf 7305604282303086018568) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 882809986475393086) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186389) (lf 8412490000317058220056) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107381) (lf 9150666034429723279432) (lf 12685107381) (lf 12685107381)) (node (lf 53332287332425) (lf 7305577262904345001996) (lf 53332287332425) (lf 53332287332425)) (lf 3178773))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 9150422815860589019164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118211393151171) (lf 9150666053121420951658) (lf 118211393151171) (lf 118211393151171)) (node (lf 15503777959) (lf 936830092259754004) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957257) (lf 702645114081869848) (lf 5435957257) (lf 5435957257)) (node (lf 1369121227842879504) (lf 9150666019036560490540) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510062301381) (lf 1103512762401538096) (lf 121510062301381) (lf 121510062301381)) (node (lf 110621361578709332567638062) (lf 7305739406784581795878) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 118209782145171) (lf 116554675683339) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 8855473083357955145782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134467) (lf 7305676339897124077576) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 1071967769371279434) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286297) (lf 8633895965198249279512) (lf 1286297) (lf 1286297)) (node (lf 12819292335) (lf 1026932873683042380) (lf 12819292335) (lf 12819292335)) (node (lf 14832722075) (lf 6272586616372495335436) (lf 14832722075) (lf 14832722075)) (lf 3293467)))) (node (node (node (node (lf 286739) (lf 3522861) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 8412670144302153367576) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 8855473099850629562452) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424395685918) (lf 7674674273965792755724) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1155211) (lf 3277151) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1035913683048071196) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 1103483073171226636) (lf 114912455614661) (lf 114912455614661)) (node (lf 2040037) (lf 7453367393773962166294) (lf 2040037) (lf 2040037))) (node (node (lf 12013723795) (lf 918828891312324652) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8634031088580233429044) (lf 1466419) (lf 1466419)) (node (lf 7449731147) (lf 6051162634893771505672) (lf 7449731147) (lf 7449731147)) (node (lf 16175194289) (lf 7305793452179133595690) (lf 16175194289) (lf 16175194289))) (node (node (lf 101715094462613) (lf 136348502524000) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 9150503904843137646664) (lf 16711622839) (lf 16711622839)) (node (lf 52232775720983) (lf 7305793433487435923464) (lf 52232775720983) (lf 52232775720983)) (lf 991345))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 8855464059666025971736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289283) (lf 8855473100950141190230) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 6272640663966070390804) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 3457387) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 810742497369554988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 1103496267847827476) (lf 13893214411) (lf 13893214411)) (node (lf 131407411962027) (lf 7305649328194964455450) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516339626131) (lf 98964502642699) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 1080962875072053300) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 6272568599774962565128) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 8781532985775163473976) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 1080973869248675912) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108007568553853078) (lf 999873890375893000) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 1368201) (lf 774704906270769180) (lf 1368201) (lf 1368201)) (node (lf 1630279) (lf 1117024657037197408) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 828743701202665492) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920104460) (lf 1103483074916057126) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 7305793448880598712356) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957683957892) (lf 1026930675532202056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 8855392018564662329398) (lf 101717107957911) (lf 101717107957911)) (node (lf 941365585509941392) (lf 6493992579054663139336) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 8781541999571487998020) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684861581) (lf 810731502253277208) (lf 12684861581) (lf 12684861581)) (node (lf 1548461) (lf 9150539935839179931724) (lf 1548461) (lf 1548461)) (node (lf 48933972287513) (lf 8191020978444014092300) (lf 48933972287513) (lf 48933972287513)) (lf 3326229))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 96218878664867) (lf 9150485866255372320796) (lf 96218878664867) (lf 96218878664867)) (node (lf 8486430125394151096454) (lf 1103458883646619656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 6493992586751244533782) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 954846692946640920) (lf 11879456909) (lf 11879456909)) (node (lf 1369155862660497424) (lf 819754094670823476) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 130306155323533) (lf 134702523154488) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090831) (lf 8191183122324250886182) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 963870386017198214) (lf 1117009265149542484) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 9150666024534118629430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 7231916385199915925512) (lf 1744981) (lf 1744981)) (lf 8120901689)) (node (node (lf 1335331) (lf 7896044216647034552344) (lf 1335331) (lf 1335331)) (node (lf 1564857) (lf 1080976069211586636) (lf 1564857) (lf 1564857)) (node (lf 122060556353738) (lf 7305649320498383061004) (lf 122060556353738) (lf 122060556353738)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 9150539907251877609496) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 9150639019429028773972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 882782498684698636) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 85770363469852) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614601) (lf 1103496267310956556) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974473) (lf 7674737329858134196246) (lf 1974473) (lf 1974473))) (node (node (lf 7748434236364146507923) (lf 94566456066059) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 9150548929844295155764) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 6789032397843495747592) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 7305766433879904206896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876937) (lf 9329164384) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 8412670170690432434248) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151174) (lf 8191237149027105013768) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3244351) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1035911485635477528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 1080981566769725526) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 7305658332095684329492) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980976582794) (lf 3260783) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 810742499382820908) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 134700241453078) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458690218) (lf 6789149506826970382372) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 117108525703317) (lf 100064618610742) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387139475112755220) (lf 9150422830154240180278) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553310987325458780586000) (lf 7305586267904576503816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 8781541992974418231352) (lf 1859795) (lf 1859795))) (node (node (lf 156132597514252) (lf 8633778871607937433624) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911276699) (lf 9150611991234194735176) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 5682263784414951669772) (lf 66526426882133) (lf 66526426882133)) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (node (lf 1515685) (lf 8412526031313100505116) (lf 1515685) (lf 1515685)) (node (lf 98531217821732469624815622) (lf 9150639028225121796196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911075) (lf 7453367392674450538516) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1053936877919010860) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301387) (lf 134701583630378) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856929895) (lf 8191246171619522560036) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47832447000599) (lf 1080973871060746312) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 8855401025763917086774) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080978823225868432) (lf 6789149491433807593480) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986798679) (lf 8781560015069509140550) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414155484147122316) (lf 8855247886883911794712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 963882478899740748) (lf 12684992669) (lf 12684992669)) (node (lf 66526963769369) (lf 6493929530858903093260) (lf 66526963769369) (lf 66526963769369)) (lf 3277079))) (node (node (node (lf 9740205138888510980100) (lf 3391829) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 954848889352650780) (lf 129204227498147) (lf 129204227498147)) (node (lf 1646665) (lf 1103473177297993736) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 7305658333195195957270) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1450129) (lf 1116976279532273688) (lf 1450129) (lf 1450129)) (node (lf 1450159) (lf 9150422829054728552500) (lf 1450159) (lf 1450159)) (node (lf 8117504253868195217548) (lf 1103496271069052996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317913796814) (lf 7674728331454972461094) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759301653) (lf 1035945571099918422) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136281) (lf 9150503897146556252218) (lf 66524279136281) (lf 66524279136281)) (node (lf 1531270608053633044) (lf 792708307113869320) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007261)) (node (node (lf 11208532131) (lf 7896107267041817853976) (lf 11208532131) (lf 11208532131)) (node (lf 1515697) (lf 8634040113371674230868) (lf 1515697) (lf 1515697)) (node (lf 122059885199514) (lf 7305658327697637818380) (lf 122059885199514) (lf 122059885199514)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 8634040080386325397528) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 1117009264277127252) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1071933684510818316) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 8855473069064303984668) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490495625) (lf 1103464382010146836) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 936831191771381782) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801155093) (lf 954862086109429812) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 1080962874132398132) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 7674476113383164837896) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7674737344151785357360) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 1117021359777448042) (lf 1269787) (lf 1269787)) (node (lf 2039993) (lf 954873080621727816) (lf 2039993) (lf 2039993)) (node (lf 135804653068487) (lf 891787498916200456) (lf 135804653068487) (lf 135804653068487)) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 1080947481909264408) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 1117018059967332448) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 6494019607249497178132) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 7822320301741961707564) (lf 7449485359) (lf 7449485359)) (node (lf 15772246211) (lf 1103483074781839396) (lf 15772246211) (lf 15772246211)) (node (lf 16175177963) (lf 7674611236765148987428) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516339626117) (lf 102263910301754) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 918834385984782390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858317001) (lf 8191029983444245594120) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 8191291218610912624696) (lf 2040053) (lf 2040053))) (node (node (lf 10537361549) (lf 6715389545532692463640) (lf 10537361549) (lf 10537361549)) (node (lf 855787295844221082) (lf 1035937873914544200) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287348761) (lf 6493920523659648335884) (lf 53332287348761) (lf 53332287348761)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (node (lf 1515657) (lf 810733703289798684) (lf 1515657) (lf 1515657)) (node (lf 118210990497987) (lf 9150639029324633423974) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911047) (lf 7674737328758622568468) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 109960223064075) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871749) (lf 1103492971191943216) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324327) (lf 6789194543922755797030) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84023517546408279848181766) (lf 1080976070084001868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505322663) (lf 100064014630966) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 747672310840082440) (lf 1745107) (lf 1745107)) (node (lf 16712130775) (lf 1071965570348023878) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228112407) (lf 7822239225953552613400) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070832476190) (lf 1117004865827766348) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 103972048137830297584074776) (lf 7453160222693544607756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162395))) (node (node (node (lf 10268844169) (lf 3539285) (lf 10268844169) (lf 10268844169)) (node (lf 129205167022243) (lf 9150539909450900865052) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852103) (lf 1103489669972656136) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712081639) (lf 7305703369191469744150) (lf 16712081639) (lf 16712081639))) (node (node (lf 1543675923) (lf 810733704162213916) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 900818889976905780) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 1103503967784779846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080995317645164718) (lf 8191246172719034187814) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 48932092846103) (lf 117656200593419) (lf 48932092846103) (lf 48932092846103)) (node (lf 1405189058262892568) (lf 1080966172667281466) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 121510330671253) (lf 7453313342881852227592) (lf 121510330671253) (lf 121510330671253)) (lf 1810621)) (node (node (lf 11476983971) (lf 8855337958876459368472) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1026937269984690260) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 7674611223571009454092) (lf 14832804045) (lf 14832804045)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p34948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc60368f70a1830b7c82550bf80d6064c0b4500780d6062c80350bd8c6600ca85dc6c30f01410e0729042a1731e043668393045142de1e782aca16b03b40f650b380d606440b450b187a6409636882ac900b4094402447580de11d2857c61520cf15942fa483b912220ea802c0e502f640123fdc2c700ca076c3fd9066a15b1dfc1fc50ab86964012430c83d10c142a63d787df91a61f7a853c0912139405e07f9016a14b041c01950a38062112a850c4650b594026804826c9f0b01447c24ff185b21c02063c0c70e0e3fc2118c065046140be0798069205d1f063e080c6a13f03ec28c80daa13b03ec84dc51b01b520de81e809e8ff71fec41b509980c23fba84bc481212b1c1c29c509390961e8a3fbc061011a1fdc83a4fb380c23eca848c40120d5407680e80c69fe70b047f9508f909a216e46a885aa11b024c16680da8f77018406387bb11a61e8c03b800514b5421618280daa03f03dc0f646118f0e1842427c0c7203e056a3dfc0c70f761efc46988cb0f46213c8428452a1170d741f4508980da0b3c06d5087890e14da842c00700ed420e14582e6a10303dc06d507f869a401283ec34d202141ee01b809ea0f31c1c17750778f4e201a7d9c2ef1f663fca83ac50300c210042408454a0e721b429c50718e060bba837c0ed01b51f163e280c6a0db031c3dd88d30f4601da835c69f095941a63d388709fef1eec0634ff19fe20bba52dcff704611ffe52d87fea05701848155067874e0f72832c7a7102901ee030807aa05700ec039500580c240ac44887ff045e003c0029004a05701843d587d92055407680e8234a0c71e1c1f04839917220e2405c89110152116465884490ab20f442a503da07a031a3dec7bd018d402e1d380c720160682830c06101be026c03a905f8f4e1eca133c3a704cd41763c88bb2a0b7022c1334b0f90e620f43dc4a7d9016296e44887b693ab1e2459547a18f4221ca4dbc9b713aa2c3c08e8a5a936f26dc08d811f14f926de5098121136d2c760cc83f891af1e3458e47c38f86031a43bc8d710ed41661898332a0af1a0c3805055870e0fe2829c25b06cd1fee46587fb1fe541463c78c68a09f09241b5504d86260cc2122c367048a0fe27f6c0ed1fd91f263e488d50f49412e28e80daa07303ac81c504980d60d4c0b45009818e4024402480391a6200a823c8cb0ff51e9e46587a6a0870194821501180c6031c80f8160905f2364417479584d2200c3ca9010a08b201481282ea9f5301347d45043807201ca3d8c8d50f613ff63938ffd112d40c6045806503ea40c413487f920832354402501da03a1fea81fc065206140f63dd88d30f5d40ee070829305d540e6047804b01614066025804d03ad1fde42a87a1818e1e843e2479d8fee1ffc3ca879d0f46214c80c50378f7e031a80cd01900ed40d6465884ea0671ffc4488852a06307d4118502f89420212816c4010b2a116a815c07300060562176c2ed018d40a604d82e7204f1ec4812c8d51025408e04a90218a2e036a80dd01b018d1f5646587d4a03f1f5480ec8cb0f7d406e3e08fa502b10bb63e182ed102f1e7440b5019800e1152559c6df15653fb604781c91fd9405e031832f02ee0dec0ac88250fa3234c3e84fef80e6031c7f787a28fcb22e43f250159f660b9a800d0010fed404e0ec8158a0232044173500f91a61fda3f0c8d50fc1212e469884aa01b031c805c7e1201323543de4ffb818e3fec3e15007820a05a23ebc7d711721ff2802c15900e6400e3e8900191a61e8a7ffc8d50f913ff646c88c09feb024c7fa4ffb845e3fe63ce87fe9157235c4554ff78ffe031c3ce87c29feb0b5c1424ff383ea08ba7f8c8111fdf234c3dd4fed80a602c27f5c0cd07d13fa61108fb69fcf1d0c21a85ff0b013f5e7eb882e9fcb1d0c3b942018402080c39e4fe382ca0daa7f0c333119e206e46b881a9fbf1d1418c833e9fbb1d8439f838b0ee53f6e7cd80329fb31d0c2ae8601026e160a7ebc8d910313f562fd878090eb1cfc43a48c391861c9a7e9c5490e3522063f5887991a221e243ac39f0ee5165e2cb887511b222027e8c7eb103b234440e42fb861a0bec06d4fcf8e121e027e6c02d005e18da7e5c3d10f013f2616b82809f8f0b5414145578d8617ec25b84f48a9b153406785569f8b16d47e1c55b0ae53f0600d802f08893efe1df83c31f7b024c0fc82d705050a7e0fc829f05013eee2d08599022d3ee619c8109028d3ede3a28393079a0cf27dac18b020a051a7d9c7f711a620427d8c3c9078520d646988349f5f0f3c3c04fad819e07b27d5c06f08de1d8c2364fa980d203cc0cb80849f4f21447d2c8b90fad3e8e2378fa18cb2198c39e4f9f878e0c6c19e4f9d81a6035c0194f9b83f607f439e45a98ec616a4037851f08dd3e66037851f08d93e5e29480da9f2b1cc439b85aa9f27140c29d4f9181e606440f6488b91a6222a7c7c18b1f1b04140a44f8b8a3615527c4c2d30dfd16be2d787330b513e1e28c806f091e10142374f838a323e0a7c2c06901ea12740424f83892e15527c0c5670ad21cec396833d0433089c10c80329eff1b443968f7d8c060f5c3c04f7b8e5a0f447bcc6030f013dde0ff82809133235c44c4f758ce63dc27b9c5610ac600ca7b8c1ff05aa090a7b7c5bb0a5a123259cc5bd0b822ce27b6c52f0a6a2f7a246c4510919) (ReplayFast.packedGroup 6 0xeaa8d0c1f90505467e046808b2335467617e83f8a337188435251998286160a8cbc2d707720fa28cac4cf10ce1fb28c9c06510a640d47fc9037001608c2837c08f20dd46462fd85f4a31f015c059518d8f622132702c0e701be0394702518b88aa46268498076a30f03e484d518580c616544648fa702c1460e3e887aea30318b435a517f81c21324021809ea2fb45f479084891e3145f623e84831e3945ee02580b2a2f3043485951778c2615942f75175821a06b28b9c34902b145c60ef834d02b141de07282c103ea41da8b7c649089617e42c1516d820e06f40d64f67880a16847b3516b81c6010c265809ea23f1b0488f50bd835a04542f75045851a07cc8224ffb8112019416381db1ff53e263888f888cdf18d485e46698cd219bc39e51698c6e1cf28b3c6010f011046208840f0e79459642a8452a017022c161900aa2c70f5419e500981160b0c1d39008a2c34004118515f89da074405943f587ea1e028aec1cf0f01456e28c846ea1cb15742c042a7854e43928acc1f120564004117515786320cf28aac52508e9454e248846ea2a31e4c4d0514f806e121c265914d80ea452e82f809ca2931eb4439853ca28f1b0c35d514580d6036a8a1c2fd20711fee1a387faa2831c5c3c0513f8c3e190289ec0df006e01ca89dc0d90a9d44e61eb86cb056544de168909ca26b05240a88109067944ce31686baa26315747f3512f87fa114a896c6ef01b544ae24f8444a25301ac8605127a16a1122892c34b2025448e29490fca2430d841ac873ca1eb149487a4f9785be3e5a88fc6270d75447635f86baa23712542394f678a4a11b2157c2af1fe53d967b385151ec944663ef81a2a1a70a44869511786260ea288ac4cb0139444e2ff8582a2231464236510da2164432887c5190a9d44360768554a2171c4c3c041d383a61e020eac0f103aa13b405951098062111a883c48b00f5441639f8780a20716540b05073912a41ca880c12f042a00ca87fc571024943f616f86fea1f7101423a5077851e00dc83b50f98b3a3e8a87bc49508dd43d62d08474a1e70d141d283e8a1e3162c3268474a1df17fc3c050ed9f3608a2875c7a700ed43a629390e7880a11ba848c0e509164242872c4ef0169438e06c83e8a1c304140b442af8ffa20ac1bd42ab855e1df415550458572411413450df880a124422450dd85be036a86dc7d1202543663d38072a1af1014224507784d241dc0394795851e0ae40458ff7000a1e5286ac6c50561434e02081f3013629f413450c981160a3486450d18f56433e40b82e6a19b03e40f650cba00601ca864c1f30f29431e0e781d10f0142d620584090e790aa602a82a909e602d284fc1dd1129425e03990032025424638385090a71421e15c82e6a107420c058507b857641ae070804105263fda830c0f90a9d40c61b6816aa05b0384807881105760a4c173501581c20aec0f88293202a08ba1f0c78b07c140a60e490b486db1d9c1b3436586ca1cd41b6501da06611523cac2b90f293fde0439028906f021c41b4a5b80ca296a7d9c06520393e8e0378fa291b303a484b47f78a161fda46ac2bb1f651e76033879c8b5316a42d542678116099a469c0e7210d2346046906a9197023484846118a2a1842464c50d2059231e04390609187180c0f648bf8c0207b245ec06f213d22ee043907a91730b04818407780c201da039c06100e501e6030807880eb018403a41a181120682117c065045d027e043809e8143021c0504269811609a20d1c0890345069604481a488af019c22b445580ce115204dc087013512a604684a888a7019c229445b80ce116a22cc06708b108ce0328232846f019411b423580ca08d20b0c06302c1056e031815a82bb018c0ae415f80c6057a0acc06302b1129e04684a689570234255409d810e0272136c08b04d912b604684ac84d7022c13548b591a2230a44dc8d111351e664658798910b232c4424829919620a23fac8cb0fe91f2e46587ca912b234c7fb485991a622d241fc8d310b1208e41f8822901f20fc40747f1907e1fc23eec83f0fb921f644a887c90d322544344857912a215a3f7c8950fdd22be45f88ae914f22fc4534867917e219a44ec8bf11391e7e46c879e9153236445448a391b2228a41ec83d1179224e41e8892911320f44444873907a21ca424c83d1091224644888ba911f22e444748879172221a415c8b910551e5e46a87969087235442147f391aa1fca393c8c90e4d2316463872691832314393479f91821c9a00ac79f00291e6e3cd80148f331e6400a47978f2e0052862c3a703b60b0c1ee4ff380ca3fca809c10300c6404a7f2c75f1fc93f1e0498fc69f93024c7e44fb980b23ee214fc093053d3e0e07a8f82a18703e47c540b9811e02e205ac08f01690d063a283409eeb01b47ba44c1812a1302121c06d04850a2604982888503024c140428381260a0a142c09305093dde0498f76850f024c14345838e86160a237c06f08dd05a6035816882df01ac0b7417180d605c2042c069010902ce04780b28163023c05840b7811e02da0b6c06b02d905ae035816a8c971d0432545898e8616222c2c7430b0916063a185808b0f1d0c2c3433f8e8a0cfa1a1c74506850cf63a2833c8ee71cfc3b941ad812206b2238c06f08e111ce037847288db01bc2364f9f8e8a3e7a7ccc40d1f31)) (q (ReplayFast.packedGroup 6 0x153a781c0cb03da0f4406b85550a9e230c8854eff8c9a035c06a80cb00de01b42aa86ff1e063d6c3278f689d4301b40358ea09d3701bc036806b1e6a3a6c1a58efea5cb139c3c052e38f0218043018444a5c30f1c3c051e18bfa1e0279fc6cf044a478419e4ea19e063cfc1a58ea0a513035c0659288a5bf1ea4428848108a6001c03a52dd8ece104296dc2bb14b542ae0bd90aa8f3b1e7411852d98e6e1cec10452d785120a0c19092d587920efa854c0e303ba06c488a90a910bd4b4e1fe847b08a54b460f892cf859208c2966c14d028e4b2e3008580a59314dc875d0eb10e14b1e02580eb01094b1628184c5108b129c211884510b94b0e7ce846ea583149c237508b85b6422a912c0cf019a1c0242fc1010362068a3f3c2bf01c240da3dac4a90dca224442f41a1874e0a3c3da81a10006003c91247b58fce1f9440587b504ce001404d52bf87963de2912c2b924494af60ec810302c14aee03181e10f854ae607681bf01614ade2b384150e794ad60c5816aa4030b0411b4b0b83be058245cc5fb095e45da172c64f011a1a7c0fa8a5b046222e440082e5107a1b92482c9050dc929e629186ad082a130252bc8a91031283e1e292009367295c50789b3023e29e2507c11b0242283a52bc9d114ae047458548fda56a23f408f8902a56b047408d891ea56701ac0b5802701b526fe4df8099135d4ac6310862317c54abe1e28780a55b1574955c7670e794aa620f92a78c4218ea756c7670b551c7e38f87211d590e0e1c19208a54b107431d52a3a2da477a950c4b709f94a7e434889ea53b1d9c2d3529ba3d21a8294cc31f02660d02440c1bb110215da94bc057017144ce04a809322654a566ab8ee508fa3b9a949cedb1dd21a7c77852918f26264a947c621251b18f48f1d1e311414a2e01b8836a50f023c04986cf044a0aca938c21b055545868b08076927f24fc4a04de1823a49da4c0c92b0242242a47fd28311fe49c24bac3cd067923fe47f9263250e25d43c689809bb74a2c6f084c51bb54a2e26384c91d214a263868554a50f23fc2c5877301a6025404887330c2a17da942c7330ee54a0e3c88789132d2316462857390fa15ca940c2651e1949fe3638780a4fb180c27d527b8d761af435f86fea4f318f493ac89d103d49be1e7808f01260c0c93752738622046c19950a186220cca490c763214123fe93a88fe920b22443e148ff873a03240f648f18c4218f2474c095012217e493948e791ce23fc474812111e123fe08e811b1241239e47388ff023e241293bc55b0b7215d293ac3d1012a023c013801901220e741c985fd03ae49cc0a64ead8aea0ccc755c82310fd3796047809301223794755828f1d5949ce2af85f4931b2634013816902e2064c931927193261e344d546578cae1cf2937c6cb056120ce4578832a2a345444c9526d8742498a935c89d0c75263693580d107d21dfc01390bf07f20c243c8878f131949ae013926702e1472e3a291caa4d3155427d5267812a02448335265806e01d482f88ba927f1e4449f52638ebe1dca930c0570169497e0b2855d0b0216ac2d6852522a5497610282070e79496e39e82070785496604582b90f85479e8f383d70165495e285840108b6423c2565153880a454a92ac50f0802193c22d52538c9e1162928c103109d493e26085fb23e94936046850d1129492e16381e3206d492630b860ea48f0ee40d652459e5a121c79e4e4d9c9a121c72452438a4e11ca920c7190a32154291fc1f9050148f60278084a4771e3c3c48bc8a46301ac91851b98aca46e28ccc55d233148e63108640a46f131c2628dc49cd7390c34f8e6aa46b37340be8db4a46705d40c18e80a46301bc2d7522f81f203b46e551898a0a12048c48458a45b0aec15f8e3ca08b1a7c822522b806e131c04e5225851e489276ec2bf1db948a624584871d25489e02c814ca44b026c53e905aa44719cc12152218a1e1a7c07184c7013a1ebc41f84aaa1b343643d9521fa0be026a87fc04721fd487634f86e6a437024c16b80daa4331b0c35b47c9891215c43e48074a42f03fc0818db68f931f24092521589de02d43658552909f018c4275213851e07d482d521180ba00ca907c62f0eca1cf2402c2b905ce201482d520d857207cc1468268a417149423951ef8a3e47ba904c31907aa0cfa903c3b91f910e163b083850ee5481607780b4a40707343c0520187c60c841de51ff9dda0d2473c51fd8c3e18f28fdc55b0b6615d28fcc8a3112d47de09e8395067d47d62b285f082a3041c0d6414b82a2006c0a54fe78abe3f9a8f9c6bf0f0147c61d08772a3df103423751ed8d9e1e028f5c55f0b0147a631d91bd913622b2226d1bd09a1110e221801f0899479e07880b4a3cb015c27084070889478e4118330a3c31ce4325486790ce13428efc5f90abe160a8eec31b0785476e1128340a3b30e541a151d78352075a8eac7670b61474e3b38368a3a315742c251cf90f215ca8e6c55d0b05472e1e68780a3930f3419f51c7887a192a8e2c76702ca0da28e1c6270d6947062fd84b70bdd46fe2fe91b8a37b22a443151bb8ece05942d551b9835217c28dbc84310dd18a63158629006546d62af85eea10b0bd484251b387921e028d8c143068146be09b8582a35b04840dc51ab901e0a5a8d4c72b0d6d469e13c86b6a34b0c0c38d51a38626) (ReplayFast.packedGroup 6 0x2386241847b1af50e860cc84ef039611dc03780691c9e360c79992f508fa3cb20ccc4ef039638d4302923108ee035c065854f09ce17fc0cc89111ec20e84470491180de01a46968e6108fa39620ccc1990395238623b92e91d72258a277c1cb25fe34ac0ccc0cb039a06640f641cb9c6a1814918806d00d601a498781cb25fe34ac27789110a22244c6bb8dab1a7a357c07482bb0b2a238412b92bb1aaa3fe40f8822f069a0fbc6c649138c0a48c423b8d26922301bc0348605246201ac6ce8d9f1a6e185c2c7897289df4bfc302923100de01ac277891109163a5c0be858f033223ca488c06f1da63c8412b92eb1cd513be97f8605246201b4035848309023c0474f8f2304ae4bcc71c8ed8839738d42778e5f0c0a48c423b80d7019601bc2aa90b90396398467e8910839711dc30292312172035c065855508fa4c0488581cb12254bce288805f03c2165447080e50576225442787a3000601ca85cc4771ec225442dd85c11ccb0e8c4c74e5f89de25de71a8605246211dc06b80cb00de01ac2aa928912ee120c741858f12a125de302923100de01b40358f331d0a3bb47a185950c9e1a0c4bb44ef9c6a1814918806f00d213bc6be8d830b1a2542693c1991ec124460e5910a89df349c9878e350c0a48c423b80d701aa032c037806b00d2005c01181cb1cbe32146bb8d9f1a7a1654885855121721b4436184ef12220a0c7328d20a17301a464287809cbf38d4693930f0396397c0cc92f32215397e30281cb246211dc06b80d5019601bc0358069002e008c2a88e5f190235c469b858f0f021b4436184ef12220a0c7328d1a9cbf032c23b80d70aa218140e580690b1a11ec72f92fb1ade01a491880d5002e008c3c086d10d8613bc48882831a32399685c92f89cbf4bdc92f87809a4f11dc03780691a5234946388d2d08f6349c92f8e5e92a311dc06b80cb0aaa25cc38185d312a225ea72fc3f30f0134ae0378d2b1cca397a695c06f00d234ac694530f84b64bfc23b80d701961c642aa52ff80de4bfc986d30d0906120479e530d9e664c2e2458f30a61333f42448cf4a60f07d452d5305841e0cdc981d2750c854c0697b8cf8a07f0b0481f52eda5da154292fc0d7019613a43238550a1b31d9c92f4eb98b8216d44b64df781ca01bc0368eb91bee00ec14990d911750cee0ef907e8397066401080170676072c0a352ff80de01a46be8d8308fe360297ec01108b54bee0378069190a320423d8c7ea5f30a3c1498d4ca5ef009400b87430e82112297ac025002e139c2bf8444a5e7008400b87450e860532978cda50992347a975c0cb00de06640f681af039241ec70d4e359c6a4b964778fd5931e1e244ca4ed380de01b477e92eb1df539ae76a848b1da5397e72f848b1cc139962418e578902399a722c67d089123363b8879f119934ae696847f1a55390e39b87310b5938d63c88e349c83216c3fc4e3d858e41fa71cc06d1e020aec065817303da06bc0e4906b1c3938d647789a78f1a269a718cf6925c938be2ff91cc9227035c065854f0aaa4a2479a89131cba38bc7188e5709ae4aba718c06d1c6a193c164851301ae032c2a784c30aaa1c0c06a802308021ed434e869f1c820a0c1e48fd49c5f01b471a8e5d0c9e0b2428984c30e0603540118e2f1cae10043da869d0d3e0a247204e2f80da38d438c8e4501ca397416484c301aa008c26b84db221637141e782811c820a3c81f87ff1175244e38c84d509d6139c88583c5122639941e280d500460f3c1408f6902e6391c6e68e6b20ee390a489c06d1c6236ec1e7806d1c7a38e406a802305021ae4717828f0d3e244a977c47d1e554bb63468446a5b712dc35a52518da202bc27f518b83e24b6a782c40124aa423c2534e8781ae00947434ea58802129a750c1d924a13a6e10786428c8f009400b86c90c8e111a743c6c90d7e13026c2c95b1af924ee49d89369a7f004c002918a884b00f403a842510861e924bcc61f0c75256e24084871e4d25562fd91ca92a31a544bc493b8a6a24ea4a5c7a31096114a49cd18d013924d601280170c8e1122498c7930a7123be4778939126224d41cf8e86926b01bc0348daf09023d72498c699126223ac1cf8d84926323bc49c806f00da01ac03483a30d323a1c7a08daf1d4a3c147ae834b09020e4449848ef927223bc1d18e870ee601ac03785af0d32035c06a875d0ec21a5437f89351a7e3a84245895512a21b6c4ad4935926a252c23f8e9a91df1a64477875f1ec10e463b083910ee53bfe3af8efea5d701bc036806908fe122c6ad52e9a5d216cc2e3894aa5d325342da89729ed749d431d4947a3c647f2477c8ef1ec23bfc4a348ef91ea3d844758eff0b8e23ba7b0cf611ed625cc2ea894a9ed716fc2e1894c9ec323d447585bb11e53bfe037806b1d5315742d64947928e173c2e5894c928f25942ea89469b43210c2114939873e24e269fc06f00d601a46d78d3f0b22368249cc9390ee53a86037806b1ed63d842c88ea892733a1c06b80cb0eba1d8434c86950aaa3bfc75089389d0f035c9744d8581ae01ac6c292eb25da05f49748e86a5db4bac06b92e91e814bae6c280d700d605ec0c38ea525d3498c30a4d8581ae01ac03492630c2a36bc6c2817f1a7d4b9e11b87d702c13f5606b80cb0a9e3cd47ea4f6981963d6e1e881ec9e6b035c06585550d92))) (q (q (ReplayFast.packedGroup 6 0x1f5c0af4d6d83e20b1c1174d6381d645ea6a8c55f0be1351e39e90b51a8b18c40194c81880a444263dc9eb13b60dd4520497b87fe1314253497787d20f141e149658cbe4b024a8c1ff1f8d24ee16383471f6524ce06f921f00e524660c0807291ef043482448f387a63cfa25ac6c30c6612d435a46f9803e101c95b831925991bde37b80d90df1236e02b80b08fff34b40bd8e268feb1214265804301c614141fe87f525a6213481a884310e2108c2e585368feb1214265804301c616e42df8423236e14da1fbc5b90b7e1714602429b80a2127c04241998c9e4b3a050c0d7019601b403584770332028414d83f70fea120c01c847d090239e47498e9f2572096c6f18e8101be153c94484c31d4e193c12b8e731a561ffc96847f580d601a408c8d3d08fe11ec69d8d3511b625442c68ed884231ecc3fa821091c301ac71c847d09023a4246ec5ff0b0d191e0df80b2853f0eb414f43f783320fdc0ba80a10536191c47086050b2a48c446e88f291c3191c1fb819902ea0a6c477839d11ed191e050879125ca18142ca923112e50fde0508199023201a41fb847f08f616443238d9311b625cc2e988e091b711dc012801711b6384a470c29b08ee23747b0464783320fdc0bc80a10b220a6c08c864708ee035c065854f11b625cc2e988dd874625ea46dc06f00d616bc717860511de25942e385cd131d191e037806b11e616bc30288f511de174c47b43f785360284470819901fe191c0348dab0a0a01b40348d5f00be0fdc1f78d771b1a0aec074834d03be406c46d838911b923860348c8500da357c14d819908ee035c065854f1e6a0fbc1f98d8d11c21e041a68389072a079c2ff89331202048448c4935839e4432323c069190a0a6c050847702e6191c6ca84791b560fcc470c0d70196153c79a8f7903d9191e034819902e632140368d5f0536046423b80cb004a005c4708dab03da3da41f78d8d069a4b8c23b806d00d61dec49a86470b0624ec399873b06dd23860348c8524be035c06588e085370664034829b12ee05d40bc8d8292ef028403580691a62120c74248e19c62153a14dd2ff00d225dc050829b11c2360a14dc19900d201ac4bb8d3101fe01b46ab8c7b014211dc06b80cb2172345c01f8d47098613542738d7f0a1610042aa829b0fa645c46ee8d7903b23514974910a8537021c03680691aae035402f802310b61ec43cb8c81095207c46b1869d1aa20a0c145829b013e03846b64ddd92ee01a40cc806b1a62028407f815b0b22360a6a3c47701ae032c2a7497792ee4bfa3f9c22904c10cee0f0859502b50286050819900d601bc19d8ceb00d2046423b930d033a3c0a19dc0a1033211dc06b80cb00de01ac012801704b60cec3f992331e42122c78f92ed00de4ae470180df0072130c6a387a500e5351e06f806f00d639fc0368ee1007200843d8809d013e095c0d781b11d863acc1488d471e124564923834d1e2d1fce23b833b25ee0664050803900de032c012801701ca37740ba80ff1bee4ae476982bb20861e943d58fff0fe6205c12b8e6b03e2397c27884f31ce2112431c8211051645740584e718196005c2b78125035e420a72fc0cb004a005c0598445035e397a732c4d51c27477c2224df79bba05d4072803908ee01bc6fb8ed320861e8c3d287d10f621fcc12b8e6b1c2638642458e1a9c2707c401280171cca0a4c26182110c72111a6fbc0d70196009400b92ed098603fc0ba80e5007201bc03987a30f4a1f443d882571bee45c473283ef1c2539960378023013a027c0d88d2b05160a3c7328eaf240e3af26eec0e5007201bc23b806b1d32122c0c18e9700e61e943d587b1102e4ae46ee92f50986027c14982571ce14bd6035806f00da39dc15d80d70196009400b8551088e1c0c32482eb052639c295cd2f72173035c065801722be443427591e69d9b13cc2234e6580de01ac7388ecd01fe45c219dc0a100de3994037930904b611dc79a83ef07e601bc23b80d7019601b403587810a9e180c0f6817322fa039485c84891d1a3bd419d8f44a1730394037806d00d63a6477e8f4906770aec19d4e659cca122c2448f4a9ccb3d342438f589cbf15bc0924d9b8bf613ea6a3c06f00420aec16382c11e2e491c78440a180de01a40cc8d7d217202846cf4c81811607d43cb41c18ece0dba050c0cb25ea171c2e680a11cca07b2050c47725ea15bc012801700de01a42b88d8f088a130c49a806b1a6e05e407f811901aa008c0d786031b36346c01f81c11a8e075c0ec83cb07ae056c14087d31ace1ec404e80a101c2397a0e0c06900de32040e087809b3711dc0128017088a01b403780691ab601ac69b91e509d602bc6cd8d9d011a140c12d8d71057603a442781d92572351a97ac11925e94be630091cca5eb01bc03591df12c616bc30288ef12cb25942e9896ca5e700fc0d88124a5d71f2c3f152e9804207041d781aca153011c85450b980d201bc0358d371b3e163c76cc5bb0b8223bc4c74eb98bfe15742c34e5f852235c41288d529c6b0aec71a4e3980d601a469a84791a7538d61608d609aab1b3434d4d2b8526027a693c60d11261f6a489c3451f651e863d0853a8c1f07c411744ef8db619421d0c7db1126183a0e5c73b0e6a16c20ccc47701ae032c0e584ef03320e8448984e70a9d244e0378069122323846be84891e4d) (ReplayFast.packedGroup 6 0x16f42e98b92a57300cc194928b8ad21cf2922c621237b46f431d51a38ad2059c8ea507381d241ca7bfd2451b050bfe2a0826f8a461c6a02fc05f01ab4ae406a80af07ae12bc259809503d2423417f82b504de3dfc0d3821d2515035601180d505110bfe14480db03f20bfa7bfc5fb1efd3f5e8d18fd7209946f68de86a4a57317ec0d48f7f9efe17c2609c6d718253f1622886509783107c7e2405f80be17ec2f8872d0bf63eba5ddcbbb17814a2e14480d50065473e1b88772a14317ec828c5f10e5a46ca80dc5c70b662e8a659c375214132a641190a0992f20741994c9199221e2c3c48c66992341446354305819602a41828032991722d44564c7d8f121e3c597492796621e2c59643058a920c1427f805d0569017e02f8926906f31043c48c3e8fd731043c58c3c8b631cfc7d742a3989a1e2c624405f8bf60f243c0827503560f2402f82a3095e12cc04a85b118fa1fac41b80328b6309d40d583c900be0a8c2fd84af0966025427f8c7d0fd616c40194c7d8e7e3f5263bc5c70b9229ba4b6c5c70b922eda4b5cfd1066d1fa62dd8bf680bf017c48f87e8924f0254257891f0fda249a496c1ff05aa0a22493c91f05fa24961e7901a923f0334144802d0359246e3a08fae9213171c2e485b3174d24062e385b313ed1fa6257805f079e1fa247ec5bd14151fa604a88fd059a1fa247ec7ed20351fa6144802301b5017e15185ed0bf612bc2598263012a0a2c1e481ab07760ee413a878100be1fac01987e9106f03ec10e82b48fd313fc2d8c05d05ff0bfc15a405f8e521cfc25284c3002e01ac036806f029e0dbc2d887e909aa246c493806f00da01a402f873f123e20dc47e8121121224044928375014120de6598ca91956328c6568c7103c6010c163851101be20da48fc06d00d632446448c8b191a04841a68900923724b43c489288fd301bc036806b00d2017c39f84c309fe106497b84770fd2246c48f88fd124a0484493c79112d92496036806b00d2231c4808c7d18ee0d34639491f996632bc6548ca318e2141c07181e3058e4a2a48dcc9118de32246498c971936322c64681e302ea039c28880ff0b2a0b1c42747e98e821cfc48f89252572249c49186210d4a156c8e788ac854717ec25784b309860a8414e84e109b60a8c05680a90fd202543c0873f1faa1fac48d896b196b30143c48c0692d71cfc7ea87ed0e7e0fe48b681ed01b6066c16c896b02422a545bdc789152d25ae6388ca1196632bc6588cb5091600ec28a92a092372c84481c78916451fae13880da8fd30a8c14e80970fd6240c48d84a50fd125a616c90568fdb0b5c923802101b51fa60cf8263035a00b414482d90e3625a496481b70fda1fa4457882f0d4a1c8c31083ab16f525a63c98c149207067c1318095094a06ac13a803312d6240c962891b12d14b1631086a511661fc40db491b8e821e023f5c2a3053a025c0cf891b258a00b401080fd03560434083828924360adc16c871b0fd64b263c68793154d1fae09091ad0fd621e48fd81ed02e61e046598caf1952329464f850703c603a442746fd85b21bf2962d24720370fe41ce81ec92370a8c14e85ed123600b401080fd0356043490d8289056e0b543c087290e7e07b40b985ab2572340c66a8ce319e6341465b806501d2078c1a685072035246e151829d12354ae62e485b3162d246e9238095035a0fe413880db00de01a41b880a10946246a956c5c70b922bf2950c0e725911ed628787b485cb0ae417241a1857a06828b7c05d22dd440610f9100a017076c805500983b640227fbc0e11fed39c60238e709bef11f46fb44ef8ea213ba944c0e725bd4a1e1ff92c48fcf021c3f3528581d241e2925c065249549262839248a313039c8c4518583c246123cac0e10f29401615d900491b3142446c47f781ce1fda46ac0e511a9246601c8918a4ef04049794d2b808234aa92fc1dd0349494e2fd92a0a4a31d0c956521581e24852920c51324a544560719114a46703ec920522385a242028b9c1df22e5453e071914e84cf0b0c13348d18a1e2342465c50b119518460f186109193019c46448c7806e231a841c5fd21053b662fc8ed892f7140c4bd51f78c0649428f3c3cd23ed470e16e9222a37303c48f3519f8bfa46e2153c0f1054d457e076915e9177037c45d4e73863639ca7bbc6c123850a7e16b829e93130f4c9434383826a0e0a0eac05303a9261616a8f76927b261449e89891ed220cc8cf521f8d961afc3649201243e033c82180b6a43f1b2c35f86c924021304821801f017148067b0915d016946de02a8228a3571a0c34b846ea2f7101c2c35171888e16028aec01d003e456614180d9098142e6327879ca10706a42f950438efa1dec7e3c1a91ef317c439d83c29ed3022404591a29ec3033406782830062130279fc5291e6b0b6406d4f1781da02d2781c29709a2203c4354ee1841e0a5a76cc1a91aa13b4e8d588b29d670c841b34eaf823e49da749c77b250a160273fc89b0c7939ce1e383bc9ce315c40934e6b8696183a6fbc3fd007a0d2c6fb87a31096403c22a80c50469397e39d836a9c730ff422b4e3181e202da69fc52305b21ac437d479d9a7e1e726fbc17b00f137760fa92009aff01640a74d23884248e20c2c1851a452efe5dd8bbf0dae2f125ddc6db0db22eea499c037126535e606280c3045e)) (q (ReplayFast.packedGroup 6 0x2a44346805f089a247c4338a55094a29245398a8d0c42083c2108d23112e227c45488690d42133436a852b16b70c2438d4a49949e1e345244b3fa3c6348a572c31106ea0cc248fc5fd07963f1a433c91f10ce1a24828486780be113448f88d7024212945958ad70132219c3c68a0f1876083c21084d110ca2d6c40e919490cf04844334ad795ca1e3456b486798b2283c2108866923f1a3448f4b1b95d61e3456d491f923e048422687ed00be12945f48f6b16361e345eb877f0bca179c1e1830f06422cfc04c8beb0d2a30fa59fc78d17be2f6459f93210c421d5440c879f0ab64b3c5e94bd780be113448f8f6b094a2fa40908bd701322fac8d6c3c5220a4c6a5ebc44d17ae18841078a0f078a44145a39057862249e419a4bd79ec22f9258dcf6b094a017c226891f17d204843f690570efe17942f383c306422f5c04c8beb16352f5e5f88be717c24c7c410887d23f64b3c5eb50579ed6129402f844d123e2fa482b809917d63d8462e50578d2a2fc27b5c4a500be113448f8be91e061e3434a8ada836b1fbc0da4f61878a4412781c69515d53b4e09084d110ca21ac43c87f10aee46b42ac819f0be12fa609087910f122f745f4809918822fae107842124892fa65f38a0f0c42083c93c931e97bb1e240908ae11592283c3108421157a3dac6594b1b8d2a317248fc68d123d2abe31186df0d41247e02f84a513aa2c0c3108421123e2aba571c62115c5247e04c891e92071e444814ae38132108448fc4d1123e219230cc61922ba48041e581a903ae079c0a64a758e5a1e02226c44d14ea2b8c551ca810f1a29da53ac44d00be1a3413184a514ea2a8c58d8695182d2c6e13184a51636466c459880f16f6083c14b809917a32f443c68bcc96f72b443c68acc96db083c04c829696371a546044aa3894a017c131868d089a29d434a8b1094eb29d4551878918312a8e3c48bd115a23b4c6054a758f122c4a226c68d04c612942268ae314ea2a46551878d152129d65718a8d0c42466c456889b20ae29ce53a878d14e52a3654e878d1519295652f878d14a92b8e2fe893d83524abc39685f08c371e445bd444d80be1864346915d24023d8413184a5035e053c2268b1b024224f457185e70c364564595842110ce1e3456b820f01323c0a433cae516da0264433881e96572f743c68bea95c70f1488292af15c62cac5f44b6d95ca4c745b6493d8242098c252893d0bce456430d919b115a207444d9321264710849535321a63e1e3459f931d15894c7e5648b49263b083c8cac31106691e165ef878d17e1186e04a84a517b2186c3c6898315a602646e787850f06370c6e883e50a46036a30dcc4115c202646e7861b232a06ea98dcc5d0f1a30fa5eccbd90f1a2f9a49ec263255e4c6c396919b0be222cc0cf893ca6370f1488292af15be2f94595c09919112c6e58d88d791ae2caa58dc4a513aa466c4588869160610842688099155f2adc3c68aae96072c1c3c68b0293ab2c9c3c68b1a889b098c252844d13aa39728acc3c506420f8c1df4eb38eca3aca4eac2630f221e24620919b115a226c56e8be1041e348a472c19f036911364ea88e50f122c1c5938099084211348cd48e5956223945554ed3841e0264769919a8c3300b40179158860b1a2c22240d580aa02ca02fc3c900be0c1430c80d4a63349d419a5317913e2284411887d262b4c5419a40d5860609bc15682b100aa02cc06680f101a94c563928576a5bf21f42bc52459a464a7c26846198c32428634a8cb5996a1e343c88c1e8c331a5430c5057884218ea30cc68d0c32414672e8ff198d61e346254e5d8f221e246264e53a33622cc49ec7f10369247e44d863a8c3309d4138805f060a0c0c13784c1005e007c203814f123e249430c8121116b2aa43c68a948c3313042038263094a186461f8bdf18a618848cd8421115a396c3c287831ca639741da8ff10772104c2f892df0eee2d741888755116a156c6128763256d18663c68c5d17e2466c21088ad1cb621e430c8578924b2cc43c68b20923f09d41388263094a1e443c48b2317c22a5c62084210242466c65588ad236620742f38cb325be2d7a137c51704dd246e2b681ab0be12396210924491c70c8490747ed881a147c26043058bfa06a4828405f80be17ec25783c91f5e0c0c39782b1077a136c1f280d5a0ae469202fc0d50bf6246c02f87ed060a17ec58f85b125fe24f23f6c3050bf6017c8d9873f26024bfc3c48990860b0c142fd84af012a3ebc181872d0be2247c3f68924860b17ec25784b300be025413883c904ea42840d5830501b623943c688e2a5ef0f3c97b517b812a00cc0a3917a93f7174c2eb89faa14b02542c08583080e4292989c38706c94c46456889b254d4c3e987878b0f1a300a987cc1d0f26301a986d2ff26134c043c58789189d4c0697f8c510f1e314a97fc78d0f261e4463642a385462cbe3c6879318d12c7e5978b1f0f162c8a597c78d0f262cba97dc02f003e0532457c8af2335151e2a380daa5ef0bf415a52f58ace00ca979c87d113d4bb62e485cd17594b9639b87310b4d21de467881b10ee0ccc3928574a5c703e42aa52df87c64b5a60ac04f056930366068c14a59f1d7c2d34e4d9c9a3492606c6db18192ef636c86df17794b2636c86df1885303e36c86df181d26ee090811f137524062e58900a58b) (q (ReplayFast.packedGroup 6 0x2b16048802910192af65d885b518492ade5fd85bb17391d263a4874f0e962da2558c31b02860e5c19f4aaf8c461b5c3514aab877e0f0404983269547175c2de85d313ed2a4654885c50bb22e82548c9f90b82286a193c327065200ca547c091011e075a546c6a504c60f02539c74d0e9e2d5252bc74124fd278e20384c091630dd41bc89e28d27149c23641b980660c9c6a3405f80be17e40dc88b1078a44143638692837306e48284a4f8d9646ca17cc2f904c11a4e3498a5483731a540dc49e58bf247aa4edc43d0b012756391833491671d94318873c91631e0c02f480d87860efc3f8c2d705051fbe1ba837913c91e0e3a186c90bfe4aba350c739077906e602f8743094a157c2fc8ed90be2067c95786cb243e1b1c36481b90fde2c9452e8b05156a2cc431080990fe2466c3508a4b101a0a343c147ef80be3b643f788b491370c441b983308fdf06e402f85f90e864abc3658b1b00be06e42fc8743255e1b2c36386c90abe17c43f7819f094a226c3c287f1155e1e343408c4491371d0c2fc92af0d921b1c52a4863903a226c19a89d50c811fc645988b10fe221a44ed47ef8bf2157c2528aeb17e2317410780990c42293a0dcc61900be06e476c861a8373017c3c4855f0bf217c43a192af0d921b1c365819f094a218c31081b90f222f8456e8099041e203420e8681176506e63108743255e1b24365879117c22b746238099041e20348fe8419113e161c3f78119037129562fc855f0b02477c203805b088d293e4068a4b88321602524c7630e79283e547923893b7026426881b913ab106408c8586924b314c5578c44923f17e42af805d00b2161a457c6cb234921ae18082b48ae7107c9548573113d218e43f8c5c8d132f2c3c68bb08c33240c49245ed80ba1122267c23f1d65133607680b0836f04744ed405f836e1a2402f86cb0d9218640db8aa3099a017c0db84a5099e18842f6820f10c60264406841d196a21ac3c68693172921ae3498b9e90c71b245e845ed8d962dea267c6c718161e345ff44cd94aa06de02f86c90d96129430c81b715221b243bd88d7099a17b42678b2a8bdb1b1c62c878d187513363658ad6836f017c36586c90c3212940db85ed10c622bc10784211a4621ac44f8869099a27543c6891f1169275645a8a970a5a1a4c53848af80be1b2c36486190d8e2a3443181b70bda017c3bd84a501323b4c20d88af0f121e344ea86c70d262eaa4eac6c7263522be02f877b036e17b443184a501323b4c20d86c7177222bc3498c5c915f017c363887f8f223102431c05f0d961b2430c8a73036e17b402f86cb0d921b1c252812110c621fc457867f0f121e1248dc55b0f3d22be36486cb115e238c3c68bdb2642295c55748af8f121b243c2487f8fda12943c48be511c62d04188875510fe19fc9588a4917c521fe2ac855b259e2f52431c1210d921b1c3658be7041e218a435c121262e48e2431c621094a18f444b88a11152208c8cd887f263d17b60db805f0d961b2430c88630bda293c3c4867f1499219696f889e8bdb017c36586c90c3206dc43185ed0f1219fc3658b1a8bdb129402f877b10ca06dc36586c90c32218c48d86c71d0e1dd42f68abd10d604845ee8cb304c622bc40f486b8cfe2baa432c05f0d961b2430c81b710c61b1c57087890cfe2b7a431c6cb094a218c3108865084221ac5258aab149d21ae36584a510d61e34991889711522abc56a486b8d921b1c36584a510d63c0a471c321141e0f8c3b0838b12a20d9a435c4210c422f7413191bc90cb1b243658ac90f1a2b12431c6c70d962b843c68ad2836f017c36586c90c32129443288e3036e297c3c4867f14b906de252805f0ef61df436586c70d92186443288e313aa2ac4210809909a2218c43588a90fe2466c1318f79033e06da558c4a511c61b2458387890cfe2c124eacb270f1219fc59248e391c618844ea842115c6297c52c8aaba3d22aba3c1c783061238224eac6c91605238e36389d48bdb1d9404a9159141e17b48ae925d11c600ca432c05f0d961b2436384a515622aac55b842117a61b2c3638ab10c42219494d46198ef618648214bd78ec20e2c1b34bd38cfe1e2455a444d8c461b7c7e2405f80be11342fd8f6119692b46188833095670c241fc4a8fa4ea0cda524cc8b155d24f63b2836a80bf11342fd805f0e824aba02fc44d0bf6017c49e8f61116b186c45a491f8c4219fc31e8a8f112e22a455748e5823e26c2433c69715fd017e02f8e5d0d2a3fc202fc05f089a219c2fd88e5123e2924559820f0bf63d84310812115a21e3482b8b5c95a3188482b8b7295673d8458d4a49894a0484507915904c6067c729491f8bf646b2472c1210f121e44620891f11ca083c310812124f232cc5af48e58bf62af49578cb30e5a20842f887ef11c9247e31087910f122b741078e7f094a22b48cd887f84c6283a433c9030bf60f1488289248fbb1e44591418990fe1f740c4486595662ada406c4d1253e1902267c42101323b4a226c44d123e219c5518867099e1a2660c878d1801133e43384cf0d1232d2267c86700be129452a8a490f1a2ffc3108b7b041e2f3404c8e7f101a21944568299099e1a84171852b0daa1c6a524c86700be11345248695183d2956589878d161129263c48a0f16262b446058b530c42083c18883752519219e226891f10ce) (ReplayFast.packedGroup 6 0x50c1a14ad78c023dcc01981310b05282e60f8a0b15ad3b663b38fe29d6702bc93e4eaf82ca0d9209ac135068539fe39d8366983f2f2c60f85c718a5282e2e685c9176524064808a0a9807300c61185b5175d3976084810b0e79394e36287809c130c941b34d458bfa17ba691c1f5201132ce2b685f096d30f9406d4a1f96d2287c2e785b514492da65fe8a190b862e7a50fcba90b72280a509ca1f14252cfe5b48b3f0b9e16e45d3491b804e246a5fbc4d90f01287e5fb8a1f0b6a27f25fbc5cf0b722e8a509cbf71426170c5cc4c5993fe2fae3c58a0297431e2c5d44b6997f6285c2e18b9c967f28042da8a2296134c0c19849eb8f1227aa578c1690b5906a60d485f494e70a4c4994a4b880a11c24e8c1571d092546492833c8d4b1084352491b8032053454748ad8dae3f1241bcbcb0f162f1a3f7c38f24c51d6e5f582988d4b107c5c742a38c02160a011c02316121a9415188368eab1fbc578837713a11a963c8802305462c2498d4023854641443ad87550c0225440118321061e1cec525878915ba2d7c10783750d49218e7b083308eb72544151930900460c6c590873b0eaa180456d830f0c42083c43188ad035217d4252891a8eab292c3aa895100460c84397830f05461e2465a930115ba2d7c3ad820f06ea2cfc5f04a4b80460c6c1518618931f083c98c923892a31e444a8875500460c8418d82a314952546011873b18b1008e5b480228d4b1a9419848cd8ec61cf4317c62f1a89008e1519051119a1d544a880230f122e82466c6210eaa263c4a881a90046456462c8a730ab21e244668b5e9743301c5a0c5b7184d263e4c7878916812da60118b68968325445d08b22958b10bc2c3498f92a20a8c590895105460f2c3aa8143068218044c78ac5168125463c88950992f0e1c5594a4b8f1a15747ec860116e629045988c6b15d60c441b98621041e0cc440f889d149619024a8cc9700470f2c56281a91f7e20341e189510045325e3aa8b698abe31625a0c21f042a3dcc2c14925842a087c019475585462c2498d82a316d22e845a08c4b15b62c8410787550e761cbc984875b17be348c0d485fd0bea225c25288a912371a0c492475585462d045d08b2116d24c241518adb041e312c310899318a60f2c0d48c9722b20f0c7df880d17be2d744a880231a460c443aa8c251236225a5a0c2a316822c6a011c3cb03520f0c103919f0c2607a40114b4196d22e841518b41061e1cbc190861920a21e3497f820f0eb61e142108d23113e228443e8823262a0cc408f81e718f52d0615192ff07962e840d485fd101a2d0464bc3cb03520f0c406820712a23efc56281e90eb6008c39688b918b131763b3838d1fc513fe36484fe97d310844328d2297430c6c1e581a91f7e3eda5b4c2a319692cbe5878536956320fc3d74a8d843e0d02471d311191523361888375119921e62e885b714351d6e36492be85472c24151875b0d2a1faa3adcb091ca60a8c1e5878d0f26316c7048e5c85470a8c5f388e305451a9640f889d149648e2151ce531cba0f2c3018cb3054621e43ad86210796180c659926d1ca61d7c39f81a9233e159493388b903d231749878b1f17421814857830f023e23bc25280db07ca0f0413182cd0d4a0fe44568371192d21e643c8e531cb921e61e5860319660a8c3ad81a917d22da40f487330e6e1cec5628fbf078620341318951004612bc84185250a5219dc5928c8b115a21e48f88b1f261e2e847818eaf0f16308a3adc75b17ce1d6c471cab11cba157c5f4475b8eb6394c3c9878d079606a42fe8e5d233e499c45c81e9196642bc58f8b2f13462ba4252862101b6083c73f83e5115a2a323adc8e31ca63acc3c9878d163e2cbc61b8c1d15d22dc410783110c421d6c2ad8ed89ed74bcc6914f61a4ea48e2558c3cb15613976471873f16120f2c0d485fd255e1b4c759875f233e15949368613215e317419481691cb93c5e3e0888f0c193c0e6038c2716463abc5154ed98f3e225c4784b25a5922c946284ed386220dcc08f83329d670f2c0d48c590e7620342af85fd1c122d060f38b409d0f215c44f4e5d8ebe1fb42d64e5387960c6c1cb8b69037a0cfa704c6031965351e30090e499671b248824c8b8c421a8a62ed25b101931662fe81a9237e2fc655b85f4852f083c74d829717d7203c4504be9835246448df84af0c292f9e1cf8fe497c7083c947454788ba105a29fc53f0a8d2b461078ad097bb104423a4bdba5e6190a584c68f16112e86513878b14552d0600e802d16812da618d839716d12e4e029814c918b156c4624a0b94162e4c2df89f496ab2d545d085b913f12f66067861497ab17545ce4bd3822205b25e8c5670e792dee7ff884c96d33efc19e4b558b6a173c50d4a0b8b7617545054b41829a2c12595c5b30b8e172c5d2926d13fd2c9636b8c4696134c342fe83cb14ad2c1e29084c0939f0ddc4e74b059e2e075a0e0c16503812c0e5f0841b17652b865708abc95c717242e685d113f12b862e585cf17612b5e60385d3173d2b5660385d714312b4e5698afd1642171c5884ad395a64ab42e98af895a72bec2e68b08957b28a450085c7142d2ade29086149213023c04a80c901a649a213dcabd12124b1455b40238046082413d80da957b2b545698abc95ab2fcc60285c117292b4e2db85cd17412b2650187891401))))) (q (q (q (ReplayFast.packedGroup 6 0x4c862949320a10712dc84153a98a5214848c046cf8e82431c27986cf24c14e9e030806300ce34da868d0d120554e962ae93a38ece05942d653a18e8617e43c0539f8ef61dfc15853438c024d0a05ac04b01694e762ae91baa737016c2c045979f86156c2cb539987b60c5c1d446ed8c5a1bb2618c107021617c2608c6010b0d28d604982d9264516e66188a350b72304273fc7331cfd4e5e819903ea72b3f2414192031eee08a285cc51321714e4e06f8076a7230b64144538f8a3211ca9c6c5ff0b1126664cc8915041e24aa108c04105260844695538b807601d2699cd33248e34ba9c4c02d028d4e1e0158446a70b00dc04d53838f124e063c78a3e8207040c0ad537fa4ba0a0285ec3b921794df614782e6a10f0a3c8434c81891e32029bdc03700e9278e28b89e2a6f306b49bac01b26e9379e04580891bcd031e15f80c6900b07cc1468804a6ef36fc6dc90c91b794dd60178446a6e700c4017832b21694dc615c82eea6df21243dc536d8d324b1a9b5c10d02d54da6026814ca6cf147c2068474a6cb00349b1c01314b54d862038b06926f1b0449b535f8a2a1baa9aec39d233b0f3c8ce535ba58e098285bc6cb216d4d661e79357873a2aca9aac4b723214d4e082816c9ce70f145b48e73211a0fe2851c05d214608a29a8c5030a714d3e02e8228a69b3f14019812b067d4d2e09e8584a693050c90444158e6e17c42fa8415160d4d1e39d87350b5527169a389c50b922702567cacf15b6172c4e453478bae174456653458d8644129a1cf730b01445e1319116a68309bc37786b4a67f1dfc2c15157879a08848ab533d897e17ba99dc78b15261a5445a53398ad216b299bc3811fbd455e1c09156a46301747604f638a1a141c28a8f62a3ab461c28c85a6a29b09f41388022a043024407c9020a12b03a484a506d80c241b2881c66722a5426e9018fc8a03b0d2c7f94fd583c2163c9004f258a224b4a77fc59125a539de07a80692135354604982d501b5269e285840108a5265624484c92299262e1428281040e1ad24c3c19303d91f2601c87c893070fac3c0497383c2440a4a6c3fd08f615c421146fd8d621bf249bc6270d6d23d62fc8d5091df0d3479248e181ca01da460c28b0135164e3d4807489df144c0f8901c87471ac4260438f8d3a1bea187c30f134e005a187c791002d009618c8fb6802f3f54037806d00d623bc3028017246225cc0128e770b1a39e2012c8ef0c0a48c44b9801700de01b42ca858f1df9005e477860500de01b40358017004a24dc3b0838f0d2a0dac4c586850d1e1a6439d830f130e260c4a691d50c3e25cc3ab84510b26230445384ef1329009600b88ef0c0a01bc1a5923112e616542c7815711ea0e8c799401781ae032c037806b00d21a5434c894d0aaa005c74b8d3709163a6200bc69501ae032c34c8555129a1a144c3868f004a005c470845108923bfc4b952d7913222ac8fe8c8b0416098c15652b581660ad28d3c6c5234d4a2616c925d25ad4a162829288a4a70afc942500586964012376c6bf0dd904d61ea8134835317f40d451af8c0246ba8e3c6cd238d34ae0708d2aa48b1b0c9295233892a48ca0d3c5fd034d480e1e392448df3041495a441388261be227cc3d1240513de27c877b09ed35b61a38d6ca03b193c80e8198a66b121c01e8074a6671ff43d48073000a08c2750c0891d414cc60268084a65f2264321532d87a6086c19e505982424162995c3d30f014ca602d8444a64f05c4992c31f067d4c8e07c904aa6430b4c840531f810605940ce52eda5da2e642e98c00a63b1ffc7278d8302ea3a1298ac2b505660bce1798288a6231adc4c28676a6133c547658e1120f63bb2980c08f012a13f296fc091012a17d2967c1670b5a46fc2d552c982ce0daa962cf6120114ac60b1836aa55b1ccc39a8116816b03ac05a41a181c2068294dc5fd25350da639c873106d12cfe59f8789143d19c6338873ca5570b043ce529ba2ee036a945c5170a9d49a602d814c97a3159c20b42278ece2f4210cc22704312f362eb8bcca43f1bc4934871a8ddb1bb435b4f078ec64a2a75dc09101260f0a659ccb31e8d37e67838ebb052637e2763cf0d1e2a0a3c7084ec1812a487a700ce011e16381c1488ec69c033b0414682931c013b066f9828f1d814a367b0928ca51f419c2f98f538a361852659cf530f0e3d520d3c1a719654a362b292aaa4ff42bc2f95269859a0b4c35b5267859a0a0288ac0432229496e0fc8286a48b0c6c19f47ff8ffe06040bb8d3ca47304340b4521f880e00ca900c0ff02b53de60778f78a3f70b5c14451eb8f12282a8f4c16b06d508661ea8218a3c70b7c38051bf8a4a11ba821d04315d546f61c18319206146ce18c92aaa06340c41b24f1f9aea3c6c23e8f1e9a8b17f42b681a71a8a469658385f49a8b17f46a285f10982069c7ce421984323f148d251ad8eca3d8439e51a5825e0cfa8cfc03900e9466e20292c2954710147e24a9195462a428cac36b22bb044439e50579e2a3b2c1468f0c96532bdc1328b28a08731ac1328b86a0131d9c9454ff18d761bc41404fe5825e00ca7e3cac10b922afa7e2c31d063e00ca7b0c3231ec13de6912871a95872b0c56d85c7159d3d861928032980b146c2a74bd597aa27d42eb8b9497ab17442e489f895c32b8455e8bd518093c0e327918a983f) (ReplayFast.packedGroup 6 0x477473184c91b95477626584c51b9143ae07390eb23b9328666389d7194149ee9f58d02a4830724920526581be4992920c053029d487602d814ea3bb13149a84d159a2a0aca587c73f0e86150c13d4a7b81ce122c29e906900e9297e587853894b3015c9dc42c5858a48724ddc01108a526d64da8a7b023e29620dbc9bb036e297a89cc7390d5e25da83dcd0f01b5405608981ac9fc703d49984fb18ae211ec4fa4f7da3960f440a54ebb82860f54547c601151d38ae04a8093223910f636685ff087a4c026b0d26f01262cb401187390dda2bca6a7c08f012644e268ac019005234526a6c08f0126435268ac3010451344e04a80930122343c2fb877b0e6e1aea687c0d3012a024493f4c7b85220a3c7154b2d878a3aea484c6d11ef910de3668909086e4c0258bc09301220c847d84b15811e024c576caed162a343c1468d14962b0a3c1488d4e95e7034c0688095012649ea1e0c09301220f141e043c7812602441e391dc95db344c6a682931ac129462b285f6935f47bc8ad84fa865700c4017832a93031b2c8824963879a4a62494c02f0ad606b48c84919806606ac55549078126025488f48e7856603bc059417793ae1cfc3a293e902ee26044838929135e239c48c89d90302340c1b88779190a03cc4b183f89397148c87e49638e521cb467193b514a21c1c4b180da935f24a40bb873f0e8626bc4e58c1b0242079c55249cb93ae4fa40bb890713020dc43bc8d0319c64ed438389cb1a0d297682f88ba94a303646818ce30e0e49024d7c73f0e8a249a494c90702ee26049f483710ef21cfc3ba87450e36246449489af13970fe40f582df1f2e036c29393ec935f1d0c39f874516221dd438d898106e2276408e8a5d0e8a1cfc49487290ef21cb41fc81e905be3e5c9de4919a78605dc08f81210e7e290439f81e71169241e0bb873f0e861d145fd93c7162d239e39f87430e8a2cb458a8c1a86ef03cc91e4177a7d2275c0bb8af311ce1d1439f890706ee1e2463d49079fc624640d7890719c64b1c91e824f1932331c83d8cd492331d0c3a2891906f2294457649198e861d144e589df024226ba483cc85030227aa473caf311ce241c0bb877927d20dc41fc89d70e521cb41a283e71fc6340c67193b501d2036c80a8c8512321eac40b925312c7341c2938962a02b0d14963923d049e335464c9015198d3f8e3a180dd01e607a4642818112321ea4415837b0f1226ec50c4af3920e0dc4394872f03d62bcc7f1816500da4f92579c90727d2275c394872d15e606442d593bb0b592bce9f48af313ae340c6718c8501d224649f7d06524a54eee0f5877906e20fe429288ff277649029f6c7290e5a169a9ddc7750daa1c6c9ed531f87d20b6c1304af3920e1de49f4837107f21cbc5798091012603444bb4af393ae4fa43bc837107f207ac5799241a76a43746834af393ae1ca439680d71a0e3e5c9dd49238cee1a6a483c789120e079c3a1874516322ff40908a8a920f1d1458c8379144905de0bb81e703d61de49f4837107f2275c6818ce3120e248c074837102321ca43968083263e32140ce898d12321eac40b92531a0e0b7c7cb80db08c6169a491c17703ce1e444914177a7da275c9f488e70ef20dc41fc874502ee06041bc8377196e32140798af30f122c62579c4770e521cb457984990b4d2bce0358ce31a061dd43a28f970b42341c38d8cfd0e0e494c579881506ba40d49208cd4a7db1e3c34b8789147d294608e8a50a78f047c39f8a2303ce4f1a9f5c48119f94fa64eb825d04a6092c6818cd5190a331c0c080e720561e8c8078d6d07e233ca9f3c1af12714f96394872d0b5616b429287770e5e47141f392df01b5338607380e519c14f8e15d82eea78b4194177529f81fe0572662ccc50e3232f2119c1f10465134e269929f0c854e063c68b7295fb1c8c1984abd9096220a4ebd3c3278a275c08f8abd0f124f0c9e289d7023e2af42e68a030d2e4e0255ec73f0e862bf455e86970f2628f29f0c07927bf424c4d34afd8e7e28a24ebc73f0e8a275c57e8697124d275e3a285cd0ba2275c4e64ffd9ffa18ea4ebc7450e7e276434b878f13ad4f762e98a0ca78b4f149edc73f26194f660c885ad04f533de244848b19ed4f5e15d8230a7ab221c2ed87910bb94f4e4258840a7a313ac8c7493981c6269c2638938a79f1ec404e53cd83be48029e5c0e726694f1e39f8745278d4f2626392a0920f4ed448353c7962e1cfc3a18bfb02422a229e2c6970e861cfc50581e727861d1439f874315a6048463b933aa7871cfc3a18cb4a7834ed4394872d23aa036a9dfc7450e7e1d0c56987411586083c4b6cc0912da30fa5ffc5cd17fd2e5e5d5896d172d4ef606d93bb8a4e169a5ffc5d317fd4ee63a0874321ad2bf639f874513b2173c57e4a4194521e3452053b794fe047c52e48e782321ddc3bc87430e8a2a3c473498182321ddc3bc873f0e861d14547898112dd2636397877913194ed6394872d00d601bc2d6498d9d76263258ac11f1479258e29485a6929b011c4a649238e861d145418b1502422fca483c7430e8a258c48381211245031e07480c687570c4c13283aaa68b17fc9a253b387262aca053c0a70569459e3a183d722cd4ec63a1836b232a49440b553af82a24642884c01d22114eb607981eca757121c78e49db8bfe276a962d2c50065)) (q (ReplayFast.packedGroup 6 0x11ac6da92ed1b6e17ac2d448b7a816147c28c85250a0201a4079849900923744a0782c904b236e40f8822b1b9202346e78dcb01d222dc6e2825f002a08bc3fc885b12f522de6dc81f1045603cc14d825f032200546da822f1ff24aea024c2df12ca149c01580da802b36e41a280f31b7601946e0834b1b6a45e485981911b6e006c07e816f010a0a6c9a8902f0112162c23b8dc51b8e372c024850507fa459400a47a1874e0692374cdd10e0e1424074864d056e03642c58465116e36d403181df120a36ec16a8dbd24b2224437286e90d3e1e1c6e487a11b9d24160ef8063069a241481b9011208e003c11b49058012002c97348b788d222da3d0c46904c61b846e8858b0c9a022c15b80cd0b4217ac6da8db700c607648398dbf0f4230145838dcb0d3a1c1c07489048f4319342f58db720e636fc0ec92170bc2477c6e6808b056e033464484c30f42372c7c584d90cfe2b840b9815b0fa61f840d283a71306370a839c2b7059e0b446dd8dc303ea0d3497647a183b2018c38380e920e61e842ea8ea0a5db08dc3eb92bca0e71c1c83946e19ba2036406685090a2614542878dcb1b8e373c6e484651b9a1b8437685548dc311943f68e2f1f1619fc50586e125da2f0c62585c7182d50766da835d1b85506e1ae817122bb043c8ae541983e60b041185001a00201daa0bc1691b694fd615c828d21a139de2c585951ced468e9168d0881030b6c644802d0226020439e90090ec6090a040c0fd005e00b40a980910b160b6c036866b04860d141a88dc1282e05743ed8fa510aa1ea40408dc723463e5c91286ad1b92269c9f4922e81030244293846f01b611dc04080dd27e9505e6da817f1b9950563e89415068a0d741a88db51b8205ec0af54158cc23dc2a09c5a11b9d504638382ea87db0fb46e04a839b82091c6dc48818d3a0a22201c2551b8107966e78165018a212c0b9922f03ca12046e686170b1a2a0c94292d308a6221c20188810bb5446e04582c3206d03160358173068a14040c88d091b9a505488d8dc70a16144c0628dc91ba236ec04a82dd01b5446e0b294131b96140488d865f1ba2143c6e481652822373c2808614a82314542888dd12822371aa0ac165245e504e28285030a12371c6e48dd12823197c9b35211892a4442062c0bf018a1404241850b0a2637246e8809501b60b646de81f5045e400403d41f7a16a484201ac06d191240ac0398db9006a07dc01e8033216a3712a06c1871b994fc61ae8dbaa7d709646dc52fd83e20aec07485290a46373c6e4808d0a0a019c9f4940d10a640d47fc9037045e07840ee83451b6a45e46db522da7d236fc074803b00ee1e8c42593f31ba214a42918dcf1b9250144d3503381e648bc68493e90076502273bc1711b690ed628883b51b9d35e61278d08800705fc15d834b25fa07c43078dd11af21ff4400900f1f4a21543d192bd02ba057c6db8011000602ec0ef81e10122114c0398dc31b9e4fa468482df1cee372a0cdc6d527d640cc6da825d1b7e48b40b9819b1b82502c97ec2bf0a26193c1a582350ffa20047d2885525fa0572916c0f3053637141fe922d205e4fc46e5522d81e60a6c6e293eb009e36e4916940aa7731a749068dbca45b4ee432788531ff24b42819cdd127d603cc0c8829b1b8a50446e58259205e36e400d825d049e42cc6df8dbb245a0d149dc90330c1d5046a078dd101e6064414d8dc507fa4fc29f5c0f30b164acc6da819127d60a6c1fe8dc4a7d706440b5801b205e4fac6e5540f84ba36faa06c4010a16269c22a8ffb1ba2193ca05c24f1b753fee2c5940b25663fec6da52b38b2237327fdc0f3032205ac9b5816f2566006c6db834505a60b7c16c82dd205e36fc6e18dbd1b76372c07481f51ff5502e29494051b9d50260738076a7e34fac9f85407851a0baaa02c58d1b99500e03287c514b6218400984aca60f022c98354018c9e144c81a904708aa4ffe0098198a7fb4fe49fdc2591a114fe607482c913c7120485c480d89aa278a1dac50b0a0a37246e580951ced0a7e15d806514b61f0c8c582ed03de07d44488db9051636f4372829f240e3f2434e83b510194fde0f181db1b9e17ac6db51618002002c8b053f580f6342283fcdb5246a41fa9f8d3f11a114fce6df93f1857e03a424090b91b761c1c1248db900764f1403b53eb849e09646dd8db909de4fa623f8dcca7cb4f940b4801b1b9a11fc2418dcb205e34229f2d3c3032234229eec195278f34249e1c4831b994ef616f913923c54eee85f810d1b6e076c924c3ef1b852e2e0cc8dc6916f0b2c284846d08de162c2d0864d1b9e37343c381e30dd2492444788b688d703cc0c88085003e37348e893bd08d64eec237446b9b8a11ac28c84f71cc6372c2428b8aa77b37348f793bb8d0a2b829dcc64f07fa144c22d53b5a35615529a8c49901090eb61d683d71f91197628480e70e0e452403d46578cba195a94cc49112c93d4609b815097ab160c8d7815095c72b8c6ca84811ea12b8e23c847d1b552b865708bd515c617649ee527f867a3f7c02c8148a3bb32d4737c619024222d26ebc5990b3e08026e9cb1b0f122b3e3c88adc955b2ab4148828d1bad2ab66e9828f1cdd27164e28ace948b06dc50c4a438b4a1cf24decf6123a526b64d689bd148a047c52149bd8236047455649ad938226b409089bc9cc7) (q (ReplayFast.packedGroup 6 0x2f433686eb0f8240dc4479035032a162c29f8dc70c9e4d8c22d453f8b1616843088dce832b04346db8089017a076c1618dbb00ca1bac3e288610f86224401781951b9e14fc3278dc726ce11c49088dc90922372c4bd8dc48a7f1e1c05e935f0d3a14fa0cac2c31b7604346db808903b61bac01791551b8e193c0ca893b1b8106561618dbb0c9e01940868db7011202f40ed90370f4e40d441d816f02e606549ee94211a1120ee1618dbb0c9e04346db8089017a076c48946eb821e043428a85130a1e373c6e38dc91f764d9a336cdd1058636ec032810d0c9a19b439887630a7e1bac2808515101318546e746eb8d3a19346e88db703b60f6404480bd005e006c010802d0f86224437587871b9e185429093a90d7a1df43628aab050114fe0868db703b60f641618dbb021e02f4016853e8cdb19346e8810d1b6e076c1ec82c31b76044408780bd005a322439e862d0a7f0f746de81f5074e19b4136869f1b924c1c087810d005e008401385010a2a142428984c11b9e372c6e3853f1f764442336c0fd10121f940d243dd85124b5414142c3821a0444010802705860374a1280db1b96145c28d85f6858719b46e38067021a36dc161835d1b86076c087811119120d8c39e8345011202f46bc8dd12646372c28287c31076076c05e802d218a0f746de83a50d5e4e42991c10d1b6e0b0c1a2835d1b8619b46e38d791ba2008401393229af3019c0ed8089017a008401385130f8620ec33a8d7920c748bc06d4d799b96076c05e851b20c6373a33ac24f288a3422336c10d0586043c0888c8906c61cf40b3802f0cda4d9c23a85250bed0b0e088810f005a322412182c31b8e19c633686750e790b0e6448111021e00b4121866b1ba204346db80bd0ce2093c6848d79058607746e7851b1b96511612593f29af303940cd4881895a0e9444042c3991219ac1278d091ba2144c03380890586425a338cd7919120444087802d048619ac3388dd0a12f470c7f74671804e008406d922f21024fca161cc8902e605bc3b1865b0e7902f615b86711ba200b4a2280bd0cc2090a05ec325068a19c46e882c3288a02f4644824b1b7e0ae415e8dbd1b861abc1ae835f06a21cf46da8dc1022a36dc6bc817b212e470e01d902ea01300bc01691c30ce61ab41929008a19700ec8658158a013402430746718ce25112944c66704850b0ea2282c31ba219c615f819a8587511415b80fd005a19c428e85270a52148c6e58dc71b9e3724a238243068a4fa41618db50b2a25cc7d389a6858700b4a2282b7288e090c644810d02220d8c1ae8dc325120b0aa23c661288919c6a2282b70042009c01680db0ce20a246de82b91b7e1984185c30b0df519c601382b700425114017801b19120c9c2b687010cd719ac33854459b760aec6df9443858e51061f88dc2a49f148c356924ea87f3734a1ec18728770fbc6e054398c2e141c44984911b8a23dc3065437a3de342430b8507284a12446e2933511ee1e8c87ec88b0c1923de03784770c2e50940f081dd03c636d46db8dc30122043447b93350f5a21cca17840d0a3e488c6df943708ca43f247bc173030e23dc6e050fd8a3e00f430b850714f61c0c38390fd1ba150de23a816b0cbe05cc32e8dd09e2f018403786170a0e50946449037112a1e9c4369335285e05cc91a8095081a147c78b858b08ea50dc0b78659003615b48d6543780c2185ca1290371e2e1e9c2c793351b6a05cc0b553f180c601949f88db4a86b1424289850f1b96371c6e4809511790b0e1618dbca86714241659036a863193ca16542fa84a14ac6e48e630a0614da825c2d3209550b61258dbaa8571ac491254298cce36eaa13c48b1b99509607392e6a847454c6e2542180ea001c22a541f88f244baa07c2531b711c463888554a007400c03d540ba4ba0a229a8d2351a114bb607292e78006342292cc0e52055485e1268dc0a2f3039415e90d107ba0a2c1468dbd074a2612817c2491b713fee01d8db89c7338e46e24b39911e214245bc24d1b751ff62c78dcc8c1f149c23a446b81ee45121f0c24f049609243308d091b7e36e400a8dc7245a0ed616e86fe802b00ec330852b0a4e454c00a8dc50d3a121ca0487a3100620fc9068dbd1a7e3724731822b8a060ffc254419b849636fa00ac2dd0a4e1bea001c19b1b8e000c00a8dc28337502c079849904b236e4115846b1b86097c6e083471ada1ff47d2882b076a37444b2801f26a206440cd43b5893209646dc846b1b86097c6e08d6d0ffa20ac7d2834704560ed40cdcdb5033637321dac0f3093209646dc846b1b86097c6e08d6d208e205412e8dbf24a6372c28c819126a2007c9da419b9b82370c0a9817f03be0d941be8b3902bd005612783e11b75000e6e6825f1b82093c12e82591b7636e40f880151b7e0aec307880110aa066c6e882df076a3fec079800325a636d46e28191053511ae24c88b708d520e614582e887c309646dc825f1b8235b482388150ffa20e412e8dbf068e0b1c0cd8dd107c236f416c809301e601a451a8dcb25fa036a1f0c2591b720a3417482e701760f82235c0f300d211ac6e3819b1ba20b7c2d4c8ff01b511ae03480f3243636f412c8db904ba36fc16081f104be08ac00a822f0ff2410490680491ba21a7c6e491ef081a19f4235805123be1122235cf990aca162c8f7864d081a) (ReplayFast.packedGroup 6 0xe9c9768257100a36e20cac163058637440868db705be370c16c8dbd074e065407e84030ff10b0e0b182c31b7e0b341678dbd1b76183c3fc86eb0c9a40fa375c60f0ff2058c1618dbf059e36ec1668dbd03ea2e2c0b182c31b7e0b3c6dd8065032a04346db8089017a183c37587bd284a372c06c802f21ed183e0868db702c60b0c6df82d11b860b346de83a7032a03f4201c7e103490b0e1618dbb021a36dc0b182db1b860b546de83a725da201481742c3a5da06540b180d9021a36dc04480bd005e0b0c6e785150c1e34243368dc708061934356c49908dd100e976918b260e36e46de82d71b8624ec201466da5da193c8c593ea8c1f0654032810d1b6e022405e9037206a1f0c7fc860f1b8e193c0cc8fb3002600141a2845b1fde162c0b9816e8c1f06540868db7011202f40b180d90222043c0178c8907ba11dc7d143dd8f7641b4326803d28450b0e01782c30a12144c6e58dc70b424842161d2ed25ce0654032810d1b6e022405e903702c6036401782c31b8e4f0ca0042c38b4211d4236864d08ee1eea0cac16301b203340868db70222043c05e802f0042009c05d81dd03b6373c6e18f9700060b6c6e88d091b7606546e3829fa78642e20cacc89053d058e0868db70222043c0178c8902c619b46e3819503ba373c14fc5a11f4211d20cac0270042058c06d922f07ba37442358dbf0e0e142406e81951b860b0c6dd810d1b6e022414f866d1b8e183c6e48163021a36dc044810f017a00bc326936708de3eec23b9153092a12646e68dcf1b8a372c78b8d088cdb0f746e880270042058c06d82c31b7602f406e8003245e19a69f490b91a11183e1ee8dd10a1e009c010816301b603740ca8dc3058636ec032810d1b6e022408780bd01fa183c6e3866902ce3eec1f48dcf074a0774806925e8cd3183c6e383dd1ba2143c013802102c6036c06e81951b860b0c6dd810d1b6e02f407e802f08ea193433688088c1f0f746e882c31b76193c3d043dd804e00840b180db032a370c1618dbb021a0444087802f19121f041ee8dc90cd21ab4448873d0d5e44e46de834502ce3fcc3fc885b0c1d1ab60b186690dfe1c0c08681951b86009c01080db01ba36dc05e80fd06c20fa41d282fb1b7e0bbc40987e124be223c6e74669991204340878111032a370c3e083dd1b92193433487a11b8d0f7635686b107ba1cf23e0c163032a370c088810f1912195c8f147a1804e00840b180db01ba0b0c6dd80bd0a16000c91793e90f3a3422336c065011207747d987c1068a1f94308c3e9074a497a307c69d0c5a12b430784011b8d0f761b0897682c7043408881631b8e149428f85f682c719b46e582c31b760f740b18dbd0a0206546e18065021a36dc04480bd01fa18446e885291b9e07743e087c30fca3fe492f90f31fe518460fa8501021a36dc05e81990c9e2004983885503ba18446e784010a423722336c3dd02c636f428080cf032a370c1618dbb021a36dc05e80270a3244a428d8dc71ba2373c32781dd260d0f760ca8dc30006342407283f11b7d058e28082c31b7604346db80bd02c607746e785290a4a146c0018dd11b8e372c684864f27d21e720b1c501058636ec032810d1b6e022405e87c10f8640dc3e287e51ff240d443083dd1ba2058c28f85171b8e372c32793ff0c2314049f4845482c704346db8089017a14041618dbb00ca1f043f287c510c20f746e89037206a033c0ca8dc301fa006c0168dc90c220a241d2925f1b9e149428d8dc71b96193c200907508aa342423b93e502c60212308cdc90a02022405e80650f8a218481b87a70d3a3ddc280802f003612b4255840107fe130c6e38dc5088e11dc2498d09287e01ea1eec50101fa00b429385290a46371c6e78dc924be10044404195858636ec032810d1b6e022408780bd01fa00b41ec81db032a14fc33687e507ba140429385290a461f146e38dcf1b92218492f8401074e184425643dd8cda1f940ca853f021a36dc0ed83d9058636ec0448111021e02f40168c89107619343348dc70f4236f41ee89130d3a1ac46e78dc90a22500a3d0c1db01fa1e82489c3dd0d5e1cf43b186149077009c01080db0cda1f940ca853f021a36dc0ed83d9058636ec088810f01fa00bc01688911076372448983dd0f4236f241dc02f032a290c41d8dc70a7e04346db8089017a076c1618dbb00ca043c08880270042036c44887c510c21004380869d0959290e0ca853f021a36dc04480bd03b60b0c6dd8065005e043c08880270042036c44887c510c219b43f283d901fa00b46448dcf1486372492f83a71b7a0f74357869d0e7a12b42008dc70b4a183a521cdb7122613042fd85f09227019434e86b11a4636f2448cc891122373c288850d1b8e3724307924f14852246644883b1b8e14146e588910a163722448c6ff0a9229e439e888f8b46185241dc5a10c1d19b60ca853f021a36dc0ed82c31b7601940448111021e02f4010802719121f0428080db0cda373c41d85050a06371c6e485a10cd24d9a41dc195021a36dc0ed8089017a0b0c6dd80650a7e1f0401380210a02418a336c507245d14fe010802701ba509406d851d1b9506561618dbb0042009c6e8819501ba509406d8dcb0a32146c28b8dc71b9e3724a02853e8c231a741ee8dbc8a7f495459c8610832b37440868db703b60b0c6dd80650112)))) (q (q (ReplayFast.packedGroup 6 0x16541288db7022a044c05e80fd005a32244b987db10aa2184808808b011a00346de8dc908b60ee4326892d04861acc1af873c87db0b0c6dd88611b8614fc0008dc701fa058c6da83ed12e61f6c42a87d5058636ec0f0859504a236dc0898063017a00b4808911b001a36f422d82d50c9a20141218dd123a61e1c4bf453f858622da1f6c2c30ffa36ea161c6111b7e00046e3853f1ba2193c16180011b8e058c6da80fd059a0b446de8dc3069a1e844b942c382c636d416183ed11010b0e0008dc70a7e374432781631b6a07842ca80bd058514fe3088dbf02c636d40f080011b8e165405e80fd05a614fc40283ed202120161288db7005a022c0468dbd100a3722308c61125cd20ee35893908c234bb40b18db503c200046e3859504a236dc05e802d0586193c6e88611011602346de8dc905b2201635881ab051118460b18db5017a07840008dc70b2a0c2e07e9235109d0b0e8c9936508b5094601382511b7e0b0c01092ed0c22036c0008dc7061619b6282922e861719b46e182511b7e0b0c97681631b6a07640448063017a03f43de87e106160d141f483a503490c2e04488051b76058c6da81d904a236fc976830b0c9a02f47d9466d84a236fc4028dbb02c636d41a6866c84a309446e88021004e0b4c29f90810c2309446e881631b6a076404480011b8e018c05e85010a4614a428e87c51b92373c6e588550c210c2e1288dd102c636d40ec80890002371c03180bd1b7e4bb441d87c510aa0c2c29185290a3a37246e78dcb0c2310042ca93e908a50c2e0b18db51912067c95682511ba236fc161830b068a20146dd834d1b86223c6e792ed03b202f4044806310761ef43f080fd0c21223e0138021005e006c01693bd07d24ae430a483b82c636d44028dbb06160d346e18345058609446e8819f0002371c017801b0042009c280850b01b6372491286b107d20c9c4bb430b858600046e38021004e0c2c6df92ed107519b616192ed107600046e38021004e0c2e280850520c50b0e1288dd1100a36ec0b18db503b202f407e82df05b2370c6de83a705860692128c8051b76058c6da81d90002371c05e864f0a2609443368dbf25da223c1a6830b1b8519b612880011b8e20146dd864f02c636d41668dbd256641ca128c0011b8e20146dd864f02c636d412892ed110236fc1f6c34d06960fb46e142518002371c28988051b76193c0b18db503b2022403180bd0f861f147fc8855111e09446df866d03323424009800508b6055c7f7425182c636d44028dbb111e0d2c6e080011b8e144c0ec80bd0112018c3e18ff90c9e09449688db8911f00046e3851302c636d40ec80bd011220146dd864f1f6522060008dc702c636d407e8021004e0374a1280db1b96146c28b8dcf230a3722402c861033e220444781631b6a201416d8dc302b220ea402c08902c636d40ec80bd033e220444780011b8e03f40168243068a2012447c0011b8e058c01685131ba20b7412183250ada045a440c86102c636d40ec80890002371c03180bd0cc237441278513049a092468488951b8236e43d1817b20552186976819a907700046e381631b6a02240ec80fd017a201695990108ffb058c6da81598692485a000c00102b250a23f1d43b1b8505660b18db502b20d2c6e087bb869a4922185c2d105ae36fc6de92ed260d08de6e1921b1b7905760b18db50042009c89b80fb1b8642241a68dba800300bc0ae846f0f7600bc0ae846f08ee058c6da8021004e14aca1280011b9e08dc68492350616030c0ef81d91b8636dc9118dbf0922371499a87ad10e61f6429c85eb1cc51f66381870722463742307c03d21d6164e2f58dc8861700bc0ae847502c608dc6849235284a11bc23b858b1b6a03f4801815a846f00bc0ae86ac80035094017815d08de058c6da81e10a0e000424c8d08800300bc0ae846f08ee11d42c581631b6a02f407e823702b6213c7d280010b2508de0b1923482bb058c6da80bd01fa1404292851f0a32373c6e48dcb03c20234a12815d0dd6213a0aec1631b6a14943fe8dce82b3058c6da80bd01fa056428085250a3e14646e78dc91b96078404694250ffa40420acd2e7046e36fc976802f02b211bc326846d02c602f491a815d1f4a4ccca144237846e372c017815908de11b401080270c1e03ec45e904b211a1b8211bc02f02b211bc326846d02c602f4a128dcd000634243f1815d246a122c6df87d91f4a0c2c7fc87a91b7601d400282368fc700bc0ac846d1b9a058c0ae8fa5246a122c3d487e482b3058c23b81591f4a1ea40018d090fc636ec1858dbf246a1f96976807a8617009c644860f059e422445e94350616372a3f1c0031a1205647d287a90fb23fe423b80bd0fae1f8c6df80bf0c1d1f8e23b80bd0f831f0403b47d791c21f06002822e82b3058c6da815903c2373c0018d0902ba18523ddc4951b9505760b18db501fa162c91a815c82b3058c6da80fd02b21bae00193508c1f058c6da8063017a03f401786eb059e0b441668dbb1b8636f40ef808b0c1e40dca128dcb092a11b4237858b0c9a2c2c3d0c7d71bb91bae010802721010c2e2818dd11b9219cc804830a8c1f1f54823816121e23772201c24308ea0d142c592bc85871f8c82381f5032b0d34117416382c60b0c6e882dd1b76065416c8dbd05a636fc16f8dc31fe60d1c6e0810d1b6e) (ReplayFast.packedGroup 6 0x492c8238d6c8d67092c6dd82f70c22372c0018d0904a636e401d825b1b821204a0487a3201e35b4a20466b8cd6373233ac4951b8d19ae245861722925022334c5250a3e373c6e4808d0ccb12446e28dcd08ee000c68488f71e2d183e037860f01b51846326800d1ba2193c6e38519117a1254307c02b08dd08ce119803b200114fe0b9816888eb504c6da430b9b8e36ec1858db908ea37449fc92e686170aec03394250a0200049fe8dd10a4614a46e48dcf011a10049f4830b0f86225481b8ff90f4640d42298e77068a1f049fd430b800207846da8003280a34244d3885310aa3fe43d6807b0f8205cc185447585c64bf48d1440383c2078ca0e419b84963734245852500c232246df819b08ea162c2d08dd71b6a48d43f287a30f4e1f4429f824308060d146db815f03be370c3ec860f2206371229fd42505b60b5416e8dc31b7a37440ef808b2865066e2028dc5007a10346e48dcd09161494a12807721d61c1c6e882dd03350fb69fa8dbc876b120c1248db908aa1e8c4258483049236e422a87ab102e037406780c90a7e0eb41f68dc31b7e0af483883b48a7f120c1248db908aa1eb443987a3100600346e58505134e114c6e483fb049636e406780cd1b7e14fc37d8d3f277114fe6df8db901ba033c381853909861304a1593b888ab00ec06e807687db0b74036858d1b9e14a484043ad8002162c2c88db506ba05c21c7c2bb25da00043d3904700f61f5c0b9923506170d140b442d3880a4bb429e870725323742167cdc5007a122c3ec90eb1b920b0e3d687ab102e0aec97691ef26ce162ca1c8dcf0b4209446e187d905dd09466da81df20fd066e3d688730f4620fc28191531b8a48dc01e90eb07fe42542548703071e37420b0c4830912371c7c38dc482bb189c32540a180760afc97690b900ee36ec3d1806d10060afc90690b91b7a35446dd400d82ba36fc050800c817b36f49238db68143373407c92ed0e1a1474050819b1b7a1e8c40181611b760b7405e419b8006342407c870d0a3a066c03b803d1b8a126c2aa419b8912120c6e28dc70cbe454a0b0c001201e3fcc1a290bf0f7636d2050c0031a1203e41b8870d0a3a024c16c8a35228a01bc0508db51b8e373491a859100f6424c4d38dc91a7e1ac4326880d1c7100360ae8dbf25da1c3428e8dc1001a11dc2508495093634246e38dcd1b8a061c03d83fd04a21e8c401884b201e03e405e8dbb033636f40498a35228a05846da80c31dfd066e07c851d00023fcc80e83451b6a05c48a2858b0042114a05ec06d0cc2354412486fb1b7a36e434e920c801b0574006852b245d00366e08dbf0e1a14746e682510336036c0498dbd017a00346dd419b9b9a01a4035806f1a12067491a8dc7090623aa05ecdc11b9a0944976870d0a3a02f480787a30006066a128d2ed056e0b7c16c82dd1b8636f46dd83471fe6411c80788150f460b9c1468db904b2066e684818700f612242418dc51b8e058e202929882c301a40358d09200a36d20aec70d0a3a03ec0ae864d04ba198432f8d091b76371c343855104b637046e68483030e05846e284d51b92142c200845510aa1eb403c82531ff5058601e83fd030e37dc03c8db50f4601ac4258081004211520aec51d1f110456401815d022a36f20aec50f033607fc04982db011a000417192ed02ba09247b8835d27e236d444a81d91b6e491c1dc9207075a0a2436282b482bb0b6c036884b19121934333865b0cca371c200845b08aa162ca0d8db51192373c9f483ec822b1a7c0cd920d205d044e200850f109611543278dbb00ce0234a188dbf27e64bb46e588950a5648bc41f806d03c6373c28d8d51119636f205ed03f0c9a1bfa040c0fb209500860008029003200ac04a8dc90a16371c32f84952585003633086fe800300046e382511b6e0034288850b0b26373a006c021004e00346e78113022a374429480db245e044c08a8dd1100a00346e782c30c2202046dd80011b8e058c6da8063017a0084013800326424fa46848dbf0f7e057442988551ff21eb43eb815500f505760008dc727d200346e7861104a236dc4d38592822b044c0068dcf004209446db81151b7e429c6e580011b8e02046dd82c3017a000c33441158002371c0408dbb001a373c0898021004e000c8c38d0927f2372a089c611010236ec0068dcf04a236dc0b18db5017a03f42f58dc9011a044c08a8dd105be370c0ef907c822b044c1288db7001a373c2f58dc90c2202046dd80011b8e058c6da80bd0c9e241492b8dc30d3e0b5c6de411381b218440068dcf02c636d407e80bb284a4bb46e58dbf02ba0b4c16681611ba236f43e9885b04a236dc0008dc70bd6232c6e4408182c636d40008dc72566000c6848081059e36fc97681631b6a0b6c6e181df05aa36f404580bd061502060068dcf04a236dc08a811302c636d405e80fd005a322416186110a7e374433588050a52090c1a2901103be370c04086148a7f14fc1278d09000251146e346118002371c0b192b31b6914fe0068dcf0042009c1f6d1871b950b0e010802701ba509406d851b1b9500361618dbb10c209446db83ed001a0d1401682c31b760b6c1218c89022a044c33591971b7a022c6e8864d02c636d40f080011b8e018c05e80210f8a19d442a8dcb119240846e4400d858636ec1f682db02c636d40f080011b8e)) (q (ReplayFast.packedGroup 6 0x1c0c2a884c30955058612d8dc9011a02846e38519004201bc06b80151b760aec9768161260e0b5411b416181ae00546dd82bb25da096c6e4808d0006342401080a11b8e14641ee864d02c2373216ac02101ae00546dd82bb0006342497680610002296c7d98005068a0d347f7853f1b690b466e1851903be078c6da8dcf0b42185214fc0a10ce9096e0508dc7092a02846e3840d0a324ed2119c0031a1200040b9818702d20d3c6e040218142371c1198dcb00420a7c6e8850f1b9212548f7423384b6373c06b80151b760aec97680031a1208cc1288dc30142371c03785090a0637446e480951f2d0a7e0508dc700de00846e8850f1b92408c28080d7002a36ec15d92ed0006342411982511b86486c37084951f31008612d8dcf01ae00546dd82bb25da000c684823304a2370c0508dc700de00847cb425b81ae00546dd82bb25da000c684823304a2370c0508dc700de141c28a850d1b9637446e482df204508ce0508dc70002096c119816a84b702846e38001018a05c4119c5a11b9e141c28a82331b9505561a2800102e60554a0b41138c9e08ca050c0a11b96044c119c00d1ba1044e0018d0901ae00546dd82bb25da0a7a050c44f01ae00546dd82bb0006342497693f9061612042828dd10f3a19340508dbd01260b6406d806b1b6a044c119808d11be372434b8d3e8467018444a903720da1efc3d19047000a01ec0ab822e8227077c1198dc2814300546dd80031a12035c15d850525da12043ce864d27f23744227830b0142370c16f8113046636d48a280951b9210048f1838f0d3a2174256423385be32240ec81e11b6e373c048912301b61c2497485e30f01044e00a8dbb03ea022c28280031a12120406b82bb25da01840008895206e1efc3d190470b1601ec117817302ae044a050c0151b7607d404585050006342424080d705764bb403080010142225481b87bf0f46411c2c5807b045e05cc1a6811382d636d2050c5050006342424080d7002a36ec15d92ed0002077c6da80a1045e200480787a311c201ec003817302d6162c8b240a183be36d400a8dbb068a0d1c359401581ae0b8c0018d09002a0b746e881131b9602849f98dc6822b000c08a8d088143044c6e5801505aa36f415b80d901ae000c68491031b8a00f424380a0822b4fbc3084113802a035c08a847705aa36f404582db1b860b746e882b725da000c68484950936371c6e28513007a01dc83687a303c6076c0898dcf0b2636da08ac01505aa36f416e8dd101ae04546e3866723de08cc6e44115802a0b546de808b05b6370c16e8dd1056e035c97680031a120184289811504b63724406840709aa1a7449b844727ee01743e18db91016483212dc01505aa36f416e8dd101ae08ce97682e30d3e09249bb4115802a0b546de82b701ae000c6848dc5007a11f4050d2ed0006342412480771b721eac14690ce802b01b400a8dcb2046372408a80a11b8d045600a8dcb00da146406d802b0cce12548ad40a1802a372c03681151b9e146c6a88dbd001a374434f800d1ba2146c06b80031a124f0c050902e822b000c68493c30a16023400a8dcb01ae4bb40018d09001a374415f8115238641b208ac0031a12000420181e303c2370c6da811502d21e8c0b9807a802b00546e380d705c609246dc80031a1200ec30887ab102e4fcc6e892ed07c21c0c12d82331b79096e15c9406846701b406b82e3000634249168d50802b035c97680031a12199c124819b1b72373c01d8507002a3744383866a802b035c0018d09049236e43338527002a1a5c30740d78466372c6df80d700de0b44129824b1b7236ec12d87a3201e50649688dbd1ba2149c846425b8006342401d9427281108ce6df824b1b76035c28c806f211a36f412d82f71b8222f40488db70ff6510206bd42d04661c6406b8dc70006342437d8dc90e1e371423e8dc701ae08cc38c86fb1b921c3c6e283fd001a13bc6e8470f89361bf626a85508df7371c119800d1ba2100433484ef89de503a334c003278d08ce06b8dc705a2372c1198dc90cd236f4049908d211236ec0358db50006342437d94430fed1bee0ef94408d674eec6e04669846637246e38dcb285a0b440018d09272e41d2119cdcb0cd2035c04a90891b76371c16882331ba21acc37e8dbc8d6714140018d0909025094955466981ae02548448dbb1b96371c3878dd104670b2411940d79b8e0b4406b423380063424a1289e281af036406b80d300063424129824b1b7236ec01d82331ba24b44400900f10aa1e8c3088dcb213a145c6e78dc9280a4952308c481281108ce0018d090076000400685291b96373ca129189090239dc1a2823285a30b443598dc685a3184412d864d05a2372c38c849524663e1c9c791ef09fa498c6aa42d18c22000c68482531b7200ec1258dbb0c9a0b44280851f0a4e37246e882c90cd219946e2840522ee11c2332c52b090e398c87583ff28121b5c3d1883f09510b4603780031a12094c6dc803b049636ec0f8825b1b8219340009153211a37146de848701160b04a0487a3201e35b4117901d1b860d146da82d102e2168430786651b9d18461298db904b637041258dbb0c9a1dfc1a182f705fa18446e586b31b8e1bec03791530c1e036c6e28691012a398c27b890f12ba083c48e46fba84a1404292851f1b9e372404683f11b86) (q (ReplayFast.packedGroup 6 0x40ba00ac1e9248d003e004800b1b76003c00280dd000634240309096801f3224045808d011236f46e48db703fe0ee4903892d0d8a179c4c1400b801a000c68492350012002c3d1900f0fa200346da800500020fbc0f48dc1203a449405e400b800a48bc06e80031a12509c03d4009800a005400280dd00063424030800d1b6a370c0ef8009206e411c3ea88950f46033c08a8dc5001636ec1a68e3d1f661f5c0ca80c50c9a01c400786111616371c2c590fa8017000c68491c3001a36d46e181df00063424030800501ba002444a87a3022a37147f7817b1b82091c0508db88013370c0068db5000a032c0018d090002022c0468009001636f46e481131b7207e49188dc5022a1e8c3e8900f032a36ec1238dc102f645ca08ac005000634240aa922e822700346e1800501ba000c684811304a236ea089cdc3000634240068db50226000c6848009001a36d40ef800501ba056486540a1800a033c050411382f6485a062d22f0009028681991031b8d004e375800d800a03dc6e680031a120014006848b245d003600680131b8e16846e78dcd000634246df80a11b76001406e838f10e203146e585070c2e14dc29e82d3246e1c1c6e28dc91ba2055432f82c2818b03e400240139b7e02846dd82bb001a162c06287a31096403c3348115022608c40098456822b00342c580c50f46212c3348dbf014236ec15d8005201e00046e5850508a6004c117834501af07ac0b440c58006342400280dd000203140b48173278601ea062c0031a1236fc0508dbb001a162c00280dd019603240008c89068a1d9c0628dcf0b363734241845500ee01ec6dc803d04663e6c0fb8dc4818b0aec0018d09000a144491793e90c221f5c003916510010286006800501ba03240018d09000203140b4876706aa0d6c6e080a10f46503401a40a181ae371c6df80c5000205a41ad800d0ece162c64481150c9a196c050873d0b36373a08ac2491b7237340018d09007600141da8dd1022a48ba06bc0031a1236fc00080c502d20d546e0835d1b860d6c0068767068a001406e80c90b4237346e78187080600d43d1883522f240ba062c00d000a03346448165018a371c2ce85a504024a22062c173000a03740018d09018a1e8c815902e818b212c006816502e6162c0628dcf000634246df800501ba028432682491ee20fb46dc40a18a22212c00280031a12028422c40c5801a162c00280cd1912166c2d18201245e4fa412185050c9a1162006c00501ba03240018d09000205c40b58173001a371c0628dbb06c60d6c01a87a303ca2f6400240c5801a371c000817102d605cc00280dd019e000c68480c50226372c240807b0f4618540f240c5804236fc15d80031a1200346e3800102e205ac062800501ba1e74050c481245d0036002922f000a003400ac0f71b7d003600a8dd1000634246e6848b000205c40b580c502e6001406e80cf00f61eb4439800d05a6371432f9367285d00566e68021002a36fa010c0f7000900560018d09091600040b58173000a033c32e800d8c2e2022002c0031a12035c0508dc7001a372c00285250a4e373c6e880151b9a122c30b865c802b05840508dc7000a14946e781e31b86000ca1f8d08800b000c6848005246a02846e380d7002a36ec0b080051b6a077c6e181d91b6e024403781e11b9e3e5c6e8800d1b961c1c90d8dbd05764bb412d87a30f56403c40b901d280e370412b8db8800b08dc0068dcb004202846e3806f01ae00546dd82bb00063424000817102d60d140b9825b0f46403c7f9822f046a36f4002864d01264d9c87d80db1b92371416c86651ba1096e11b800d1b9602846e380031a12035c976815500f6371423b840508d908de0068dcb0142371c03780031a12035c00a8dbb25da08dc6e1921b1b7a096c326903f201e1e8c6e6943d220d096e11b8dc302c200346e580a11b8e000c68480d7002a36ec976825b1b6a07846e78dcd246a122c03d9153059d096e11b8dc30b1600346e580210142371c00a8dbb01ae4bb40018d090b4237346e7943d0916185ca1b838f1b9221c429b82d3246d08de0b080a11b8e077c0f1847482c300346e580210142371c03780d7002a36ec15d80031a124bb400082371b7a05846e2803d090e055483687a3011a002c8078dc9045e147c1a2921b1b860d1c1a68dc1217e36d20b0c2371b7a024c0068dcb004202846e3806f01ae00546dd82bb000634249768061080a058481b808d1b92147c90d80db1b860b6412d864d0dd2458423b8f9884b702846e3808d1b92147c8a94161846e36f4049800d1b9602846e3806f01ae058412d846f2436036c2368dc305b21ba212dc0031a12018406b92ed002a36ec15d80a11b8e147c6e485251b9e4934408800d1b96149c83c8dd0846f00346e580210142371c06b80151b760aec0018d0925da01840459307206e19343d381551b8a10140b092c1018e37420b0c0031a12035c00a8dbb08ee0e3a0aac03d090e5022006c00d0142371c28c806f0006342406b80151b764bb40b082d1243636f411b864d1f0e371401e825b10ba1e9c823807302aa3fca12dc29f0142371c28c82370c9a11bc1fd825b1b923744037816105a2486c4688dbc846f096c6e48dd10142371c28c806f053e0584168921b1b7a1a7c00a8dbb0042035c15d903f0ff2200442d883d0dca) (ReplayFast.packedGroup 6 0x12f42f985f51f2e1cdc39d855f0ada15ac1da86b50efa1b1480c8b050066065c9b481f91f6d34c67d3810294030f4c10d83428e23022c15c903681f703ec2aa45bf8b162a445d885bf1401116e388845a9a4f296c84789a69a4b1cec2b08563124a0312691ca9114462e9c2ea8c2491b713ec46d84f49a13187c9524c8993b61cdc8e34c618aba16049d28c61273931b669590272075318620291be98bf15748e693a5155e10142c04bf39ec200cc31a9250962700649c34a81891211ec6944a45811e0aaa0dbc1b7148a2a0408d8b1297bb009c0a34bd7805e007c0a74bcd82ce045a5cad1bf1c852e2e37a91809623017432490de93b3084c10e8032937326e49db811d02362c424dcca17137204844ec4b558ba22f3259cc24b125a0aaa16ecf7104860b7449b4b0d8af23aac3df4b0b9d560cd2584c7350e5e1ceca054afd835a17d2571c79317d92b163c68c38955f04b409d803290a703e4860479d8f3a214a556c2bb24250b1628782c4925312cc4944aab81c2421a551c50921292a0e35f9340927700b449d41a183b6068252dc50b1d49290e262822a911f1cac447422d81f608b229fc0690a7d2836282941e822b1b4408a4a078bfe2b12502c0df26f5278e18190b693ab00dc9c949d382f23f524dac58d1e4901b60368d5090d71b2c43549818bf246d2201c1c9080525fe0438de692e703c49e844138ece104a4aec3252329252e35f8ff09277006c6a242e58a260b92489c7452365243e35f921e90d70f3c43548b3864622ca17fc6c905fd103e202840f0b0d2406693920091fb1ad435d85271e6923de1e28aaa91d703b48c7448f891e443a470c85f25d649da323c0ed0c8d237e02c8fda91a3051c0a5805b13c9040e0ec810291930a3c9c246fd8a2e1bf245ec2d90d62468245bc7331cbd08c61188ae3090611fc23d8d92846308c445b8489090a367245bcf4b0916363a118c2311e9922466c28f30911f1cc439c83e091030504098862e8ff7187c2db87fa90f33a1c7b748618d96459a429c0230da24afa3fdc7fb1f8520f61e893a090670f5c4c0480d827610ec2c248098ff62f02402c42d0b01200611f93128fff1d748f847fd888639623fdd26b10f51fde30f8650846308c47ac4237879e08da3f2c1210af1123629a848c8fc718f493a87be8e231c4463086df18cd1c4636c86db18bd116e6328c6d0dae31aa116c51d0e21057e06f803700e61e8c3e8884b010e01840f08511067616547f7801102be08b422d47d9a06205a23ebc6bb0d6a0b6437f47c392022d545ca8a0d0b862fca3e0c5ff0b0119ae3358aad1ba91efe18983348f7709843d7c2db04851e861e68397067a1cd43b9479d8d864afa3adc3e3064247120aec6c102b91c9e021842326de0272387c20f1132206c4ea863c8df7083c44c881b0dd72bf431e46e980421cdc9aa46e58cde4472370c76b26191ace18586371f9a00740a346a38c3e1d5c393467586262c2200ac62700421b340ae924503f20154150801480df01bc55146739b26131c6c8466d9bb63a3a335c097155a39b41498e7a8cd310442364665803a00b40a4465d827e04bc317460f80b6449a2f1c9b50bc6047409089d28bc7284408d8b0c8b4b03b405b4593872a25d229fc0f3243514be42687a508a602fc03a4515892a443a277c1010f9112b63088505129511d61328aae88b3042c97a4457871a08ec1f38eae87531a8c41983a887370e6c9964455879e1b2c9d0440381da0fb602980b287c3104423843dd8f222f821dac6c325b50eb60188281050e0b6425a43ab8c6a00821c7c75b0c790d8e365821d10d50d6e378912c86ab10fc46e4351879a47621a6c3cd004a016499b4245879a0c64012838104890c2e017801f028d0b561fb82d50ba2175c5f942eb812a148406d42e38efa0fe216ac3f7184a0fdc2e58bfa85a70b4c5148a170b66288a006d31d001a0b5471081831a610b560be81791a490b4e169887914190b4e2e488fc85a3281450385c914110b3e7d6861485871d048f6429f8d1a4c3212dc2651bf1094615f906a846f0c0c1fc42339b5e36c43c38d8c84632b8c2438d9e84030f441e281ac83ef18b4313869a83cb2f5c12583f88337021c15c828f05d906563d787a3102222ec9c9852f05d50616189820f0756099477081b1066905862ae89da82b30f4c18f812f23b504562fd81138e8a4caa065c82f222d03161ea91b081871b0c35a40c18f96049205ec6c504f21aea050d245085e00d6019863504fe008625b9146802b02c406680f10aae0a0a009c0f10161003e3688eb2801b1ffc0bf81870309002e28381e3112900261e69336800b1bdc37f85230d75000e36191808003002400280f71b7e0af46e182b91b7a0afc6e882bb1b7603040018d090002371c00587a3282a0eb46e6400b800a48bc0018d0901ee36fc0008dc70902002415d8dbb001a36d406e807b206605ec541400180120af46e182b91b7a0afc6e882bb1b7603040068db5000a037406780c9000634240008c890ce63dd41a8835706be37045ee817b0b1600d4a0a87a2801300346da800501ba000c6848009018648bc0058dbb215609443f1400b8016371c0018d090a0e14246e78dd10ce6066a005c66d000900260098005001e00346da81d91b6e00240058dbb004236fc06e80031a12000400a8dbd27ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e245dc46f38de61bd406d430d861a3f4a618c4192595268e43087430c020f2c4d14bab912e22a46454a6f8aba23324d8c77b0569175e53789b10bae29aa4fdcbb713f62eaa468cc3111a119b6336867302f634767078d1d098e13147054d1d9e52132c70646738ce64bc426284cb1a39383e7078f3909923caa7abca55130109f61eb827c91cb273447243418cca0d0241bd23b106d2e5632087230fc9005e00b8b949b3b005c6ce4227802e089a6c2c0171b0924de00b89368d5b005c3564c5f802e317a5f9c01717e5237e00b88de9a4b005c69249d9802e2762557c017155d23de00b88f691fb005c47e4881802e2202429c01710a51b9600b86e485d7005c1754459802e1162317c0170c5d233600b88cc8cbb005c32e435b802e0d6a024c01700913d2e00b90229e7f005c9184081802e020279ac01721b926f600b89bc9e63005c8d64919802e2462314c0170c513c9600b9342946b005c51a4f17802e4752739c0171ce53bfe00b934c9dc3005c9904ec5802e4a6a760c0171d813afe00b928c8433005c10c4b69802e2da256bc01715ad3ace00b8fc49d57005c7b04925802e2492193c017064d06e600b81b89d4b005c8524e9d802e45ea747c01721193a1e00b90809cf7005c90d4e77802e488a736c0172109398e00b906e9cbf005c8c34e5b802e440271ec0171f2d0bee00b82fa9c73005c7c040db802e036a019c0170065388e00b8f729bef395472d85951c4522ae45588a49bd3094c38d49cd824204744e64de786360e649964db78e8a0f548f9444184ca0ea2218c6d10b6109fe316931084fb1b4405782b2802b1d0413e8733002909f600b84b70c4e451c13f93550d4209f41d984410862246201ac42f087e00d213ec017096e17ec35f85570a9236dc1ad827d0d711a8600b93550356470425b86bf07721b9435c8f970a9202960528d9a84f309e435080bc8143005c050843f248935e66bc83b926a935e636184b700421ae431691228763470484187371af1005600b86c11bce241c3138d23076200526f3c3cb23c135e62fd84b7004242f42f943b18042110413f83b11af11a965ce86a5176d15ae00b856b267a00ca6efc3cb23ad00d600b844726aa06ac01a4ddd8cde1cf26edc5f911d21054337c0170cdd254600b89509a4717ec85d45bf8b7e348a53ec77d1ef915b62fd84b70d8647042f98f7b0ada06b2133c42f0f810106020829103e6026c53e8266982b165460a4dd7802e04fc7f24dd5820a05aa6e8d15d02d519ce3398d18915b188c4564985859226126e7c3fd0845373636486aa818b050c062873b0b05268e8f98022861f1b248e54017802e1e4c3c689a30d2a0c3a404c41f0c3e20226e5c5f90b11372628284529b8f0f5c0578dc58da20ad26e1c0bb00e9370643d861f24d536fe0a183d518221cec19f4dbb8b223bb26dcc55b0eae187c20f8ffc82271b2c08948c5883e23120c2c897114220bc40788230309203639e83bb26fd01ae3bd8dbc80d304f41ca806911fe2032034c06900d60672406c13d06a2479c39d858500ba01bc2c185ff0ef60e5418f873523e20f347ef8db9101a36ec9864dbd8d6a1aec16c937e9b772acc0f58259033a05c42d38c051f2e2d6a6bfc78917052036406934d085a35fa6dcc31d23cd36de2a0854920f536d6300858890ff1e2443f4d9d8122036a063c509018d364e56d878915b91f963f2812116150ef6043808d1bd10b561e483bc844f1d9c2d68e430e76089c96242d385aa0b4a6c2caaf0b09109e2b88047084d2fbe3c4878f17dd35fe7b9934a9af31cf42b5c56d0ad600ca6b6cf430e0e3c52336cddb0cda377c2658e9c9aab141428485031ead354628487070a7935166bf921d0c9534fe278918e9a2730f4614860718b50e8e29183a2982b28348c6916a972b024c79f4b058112427a560c58f02050ede1db9014930b037c85c4937a15a07ac86e48b79d7e37c41478ec48d5b18cc31a8aae8d571d0c87745e5878a0ef22d4c05f130114fe5ca8f94876b17342e48ac084130144225420786ba1eba0d3c5650b55045e582819f034e045c16b82df040e18cc25f86bc840f067c0d38b05022e0b5c16f893705b6036410483ef040e1dec35f86ab0d7a35442f891f50e661dcc1da867709323e621dac0830d35081e16b82df01a2064403483b50d6e1ae42f287390c6a35e208bc19104120fbc079806907e20fac10381170a7e036c01580951a1e344c3bd861522661aec3568e42822f12f41f488b70bea17dc3bd85290d721ad439c87310c66045c2d4836a916f12f403487370ada15ac45b85a91a7e1dec35d45a983fe26147ce86c500963052103c06922b216a4103873b0ada15ac4bb827f1a89081e25e85f50bee1dec29486b50d721ce41038633022e351603e8f9c960b069c9d646ab8e6e1aac2fa43b585be0b5c8d48982841303cc0cb81ec834f03cc034819f0bfa0ed43748d3f1a8a025425f80db21ba0b6c6aa88f50be2069c39b873b0d6e1df43629019160a00cc0cb9369220208226aac19f076a01a40798d451aaa1cac3558d6c9af3045c03e80329adb17f44c14c7b98f600026aac19f00d203cc1da8d450bfa34fc04a90dd0d6e1afc1f78d518c2a498c9864d458bfa34fc2fa87370d7a343c86e4d3f81a612f42f985f51f2e1cdc35e43b58bfa03cc03480930a7e) (ReplayFast.packedGroup 6 0x47443248ad943a270c4f089ef0c461b5c80e48a78ab615cc79889c7145a229c4f84441872e1a141ea8bf508822b2a455cb4d16662ae445688a7915611d243dc3970d0a0f5450889c10883188c36b844083133e5c43d89ff14da2cec5d28b9b1bc204740ab818890f73e5c5fc887b150e288408e868f1852219620f8865255121ee7cb8bf9072e05b4600887b14c2055c3428aa70dee2a7c36f8e8890f73e5c5fc8c011bc221ec45386850d1e156c2b98c5b18aa1d4e3a9844c9803156c3478573145d2fe65fc8c1d142a0e5c0b68b4f02ae1a145f6c6f7181e3a225edcbbd17912c96592930c965714b45f64b25872a0f348f887ff0e6a1bdc19f819716562c947a18d8718062e645d6c48909063cbc5258f3696571ffc37b879316552e8e27484e722092cae1e683950f4247c439a833f032e04e43ff8ba317922e6c5de8b2b1e852e8e1ca8173174607ac10d8253049202c41644ba38b8e16ec5fc42c99e86360c78a8eed1c220b2407293c522792e663c58bb292b7256c23c8d7a9427438c30a439b91ae284c1cd433d867a0cfc02c8f8c94271a6464849cd88b627321cdca1307363244034926d0fd31fa45d18b990b662eb23f4c7e9203616d461047e98fd230021cdc39b19212c767968f7f04b24e3c3f8cd8308fa3cca1cdc3cd072a47c439a833f02721e840b981eb0736094c1248259042a02c478a8b1d1dda360c70890770fe23c3251dc5351842300461d8a39883e2f6c5e04a139472284c51d8bc30baa312a509c3cd072e3f743d092630ee6284c399873507a6085412983f9059e07b406691a112ee17e47528980947328e46484c3398ce1e4c6254a399f8628e41cb8fdd24c605b45b589d118653126624878d18d13f0e1cb87a10ee61d7437b82531ada322e7d692e2978b1d8418c8025072e0f34122824906a52c26584834287ab0f3417e8c8b1ec2086c1ea913485e73d841794bbb97762f127cbc397079a009400483190ec22ce4082904e9e6328bc4568a2c8c5f483c3178f308ff7107c3fd42b38126023c1594f178aba1f0268ac6cb0126023c68a82b09a9f0f3c9d040a79a9e39b405380da959b0a345664eff8abe469447a472186621c843b84a5388d22bc2007d1f71d82003a256c3fd0959273637b8f4291cb27344728a52932b03644ca490581be241275dc73b1dfd0c36364830c8cbb0f1c32e4d5181d23542464c0df119139ce43f931a9bcf15f47ed4ddf86e649ca5eac5fd1bbd09e61e48278818b1804062493b805e24ea1dec0890779281e2b08a06871707e49ca41e5871607920cac0e30329104e0178412833703840cd4b39863249fa4cac0d31e2d24661e38e72920b010c4ca44ad890212b2277c18309dd0b1e1638904814323a405045b98abe2f521e0c3c1123116de2db85b8959b039486846cf81da1b3a561c0f927811f260c187c8876b0ed456148ad8eae22b210cc2191bad1d3e3a783111fc21dc21dacfc7076a174c5664b0980b644d20b6d35302da0c7c8e44a019ec20bf41c98a0104361a1c1ea913507a70e4c50081451ec20bf475d83d286c702b41b14399873228046f3821b05fa42c4496819704c10f56029804d167209821e9c2fd19160e4c10d83d5028a2c2459c80ed01650bce368821b07a62804996831d05e644d4056931485e709f41798dc69d77086c858892d16134cb410d8261258e021493880cd1611307e7cb84c102a23f0a5bac6830dc12a3620f841d16e9183e3a2860f151a449a1eac3d5183d349675d81431a493bfe18e8b0b06aa3aca5a0c3991d662d022b1c393079a1cec2b1856112a1301e300919896833bfc0168950854b0a949024351843e04e41a848058b06201455745c9980e17245a0502b87ae02ac1b15027803a084c95a4fcd879e1b2c7e689e2a0470edc0a8833e9f971b1c3a08fca93bb375c10f821513b9408639d831f15e1375e1ea9163068604fc75949dd87aa375c759833e937f26fc4ee4341863a0d0280ec31708814066364883ca02b3f34156501181da0ac2806d1af0b7d40267cb91dea00b1b44355500388660c745854a6f8e8629ba800c0f101a93ff62ae85ff04ce3fee55791cc8aeb0c4c2ba4ff98f121e445af47e586261f927f8c1eb16d13fbe72e81489fcb15a47e942238ac6085e111821700653f6e08592689fab03e42a94c07980e16f45fe4fd38ece4b3a7e6c0d505613f162a4854101b516de2db8bf50b8a28422dbc5d10b6e287256bc42d15ad325e1e283e3192d3f0e47a85211f2d3eee4c586b89f67372c9bc88f49f2f157c2fc8afd020e17d21a9c35306d53e5602685869f131d0c7118f308a97150c2a580da9f0317bc3bb873c86a70c641a9816b020a0cfa752cf7d1d492c2e0a28b0a8b1317fc2c485830b0210bc55745898bfe15847118aaf087e16227bed39b0b053dee2ec8ba892bb157c4ae4f7587024d22585c1330065292619292b092bb1d0c48f90ec899f0f8c1c384ce919b25748f445758ab60484585857488cb11949d2465d8726480c18d8fb7042a087c7b0874508b22924466865d0c5a04cc0958f6e949311645244f738ace23327b7c31b078a3edc1c9821f1f7e480c08381489adb35b479e4f6186360e4c9964d259a4a160a79cce0d0d113ca67f581ec9c1f0f349d94e0d8f1241725d7c78d175d382e17e935b25ed322e1c98a008deb)) (q (ReplayFast.packedGroup 6 0x369c6d88d6b1b5e078417248a9823a1be419c8351079a07ac10d80b126ae3ef4124869504f61a0c3468309072a05cc1968fbf11520abc9218231089224a422142af86121c0c5ad82c90d92110c45588ef055e0d2c4f7d2291d3d22ae4558d5e91530e540b983cd0e8a442c45484e7088527367ef89f091531c0c3a2832d0e1a0b244ad938f115248424adc39b11b223be69e834b139923668be82bb070200dc4ad48ab9df2121c78042af855e0dec41587a9227a37ec2438dfe914f3adc6fa82911db520b687184728fff0a3c60a47e98fd2357423f8d5a8fd3120c2458efa873727bc6af434787360d1c4778e84868f0d2c1a38e8a873747fc779415f82be3d021cccd5f1dfa1204780438181ca0bbc8328072823b0e0408e88ab19210e061c0811d0f4232421c0c3930442086c12989c707023dbc08e8c33079a0e1446c43818442271c105811d0702315c61a8c1714722f0a1c0c32d023a08844e3839b02e60dfc41587a91052205412983930fd2086c10f820b105a1ffc0f586f70162229c1cc913d189228ec70e4245870209124f8d3270339279e4f3866d168522b63a28339025622b24f7cef908fa3bf24f6c0cd03d927860cb834293bf3b1c7428f411c223ccc79e8c151e590476370811c939b0dec15788251a5e436c6a149c78ed62dd434d433d879a05b418c833c81f7146407d40818102444433b411d823a4c32456c6630cd310447ce8668848b0f343a282449153198c20848278f262eca2b9c039006e000229ccd6b1b621a7c6d343d59ade11e46b842f3977e2f6a08ec8ab0d0a0bcc37b811d06e214e49c7882d07aa31642b9818702f62f140b687a1043e092407c80b11bc63a6473c89851d4d15ce08e853905e61e843428371105a0f5462c8f6f271e1bdc129821f24b6430c07c8bc5016205bc9d388271a7a35ac6d88d9f1b5e35dc69085730a2607840cd482d8d0a4e3c1e683510a9a4b8c3b980d30a2e1ccc3988b411746105a29cc68505e61bdc08e83710a720e6462c818702f61e841ea8bc502da3dbc34283cd04a609241fc90e308e63a7c7408e991cf24fe47534399865a05cc1a881eb06fe20ac3d48a0500f201ec01d882d01660e64058482d81ce38141298df08a731a1417986f7023a0dc41e683850f421dcc129824904361cd41fc833f0df214e47b78c5921c611cc41388a71b62357c6cf94011029209e50f817f177a3502339cdab02fe34ea29cc7a104360f3408e837107f23ef43b98735067e3fb4179821f070a23fc342868f0dee0cb40b981eb16820dfc1fd8827104a20b4414885b10961f444398815114e14e448c8501097222b445484c3088619ca454c4a71b522a8c6b9453987f605cc1b886f907f21bdc8b690e307d2284c4548473056e14e44e389cd1252132c4e8cb8d0f162e424e6cd8f1a6a16446e449c79aea35a4070937c8a73110c20384c3115a355407185370a72185c5df8db28f771eec1fc495180b601741a142f3823a0dc41e682f3070a1e841ea895085e70bcc08e832d02e60dfc41388291056216c40a87a9079a07ac1a881730d0a0dc445589cd23e21e8447f87330e62094c10d86f716820fe405883fb1f7a271c1188f9908e614044e88489091644f470a49d18ce622b425384851b2127361e681eb06a205cc34291f10f4223fc399873104a6086c37b8b410162270c4e3d2e3271e145c20b49c3914e381489e807312b700f470b48a99a1634448928d0c85e71a3c08e8371079a110c45482f3070a1e844a8cf6f04a6236679483f891531a14525868f088604741b883cd065a05cc1a881eb07320dfc0588449105a20a4415840710e620543d488a90f42094c12c86f707f23ef45d188d90906122c89e8e1891b322b423f8d1b1ae22aac6b348ad9b5a369434f8d68915322a4455c2590f4122a634784430bf61a3c1e68443115213a488248a983d61a3c221839906a202c40b984c30d0a292c3d082530dee229c89e8e1f1c3a386c46c8e06914f36ac6bb92531b61224691e8085028a0d0a43dcfa906852196448895b25de36023f8c7f10baa16ec51147f19452170c61246658bfe0f342b187c10b0610bc0998ebb12a111d623a8d8108fe35f223ac48326150d4e0f8902d27ad0626611878d186d055e585833e823b0f34592811d167e0e143d0839702da1dcc39a875d143e0cfc37b8059029200bc238825902ae2ef47448f371b0e16440be89f682af055c5d68d8682af1b6460786df0b6a30ba08ec189106e0e4c08e818902ae2732122c00916721d9472e4157879a19f40ab83190eca091411f835282af05b474284750cca2fec0ab8b5088eb11d450b46658fe2055c33247f194c621945b146659512219461544418fe23cb208ec1890726273460d8a3d154a04747278665079a28047b78ae7170a0a1c94041898d0a11040c483971f2e05b437b8bbf1d1215ce5f5857302ae2e822b9c78b16791106220818888eb11d42ad85730f1628ca23ac78b14491106342868f072e3e5c0b683d51ede110443d88a708ea1e2c61648a78d1e156c4e885730f162d9243dc8a7144a22b44f083db13dd11061cb83d51ede1a147cb816d10f622a44558b4b17fa2de41ed8317088122ae0ab88aa91531bdc5f68c131d1121ee1cb83d51ede28644ef89ed07b60c5c43d4475a552225c4548865150a291c23a8a6490cb) (q (ReplayFast.packedGroup 6 0x442c7e5832d037a40a437c810b1efe1c0c3418249055e11cc455850100ca066c0bd89ee843f0f340a2874522161a544f041f7879a051401291cb0e2a0e4c7db86830c1d05160a2806b0c02079c3e18703065a0e4c1848e0f0d2a1a0c124821b042a07340e881c32412480c0b68f391f92003458e882d12b5051603583cd072607341a1406b872601aa095c56100ba02066e6844680d7020403483cd00d603cc448406b81020f340a2806b0d7e4e82035c145010201a41e6874505e6254410f81f700d6258c01289751f3e0d0c47f873b0e6a0c7403790031d821a6c0958dbd060e3ca417143078d3607dc12583070de619da095c6c505fa4604330826080d702040a282f3043e07dc1e689510e8a086c10a88ff0256158c203833924060cfc2c1873500d50ce61e682f312a2086c0408145043e088447f82150256101c2b1869b04a607dc3a283390afe195c8c086bd05c6481c2fa421f879a1a3c0408145268a01a410f40c782fe35dc6a58db103b2031a1c5c48b0902386a1a8c4b901b50d0635b8d56867b1aec564419b9a9635ac6908d77033634f2116ce05045a0cf40bd837a867b2094414900f102a3fcc9f18f0a82170cf4085419b83b2066a19ec66d15910bce4f28080847b0a0c14380cd01b224620aec9570f1e25620a2c23d004a25d418e8145079a27a20a2c3cd010208f44ba831d068605140ae88ff02560bcc801857f085e1b4c8e542f3847a1e840408069023a25d439d87c10a9a16043bd87390c96009479c82311f320f341a1814502ba02e40b6869b138e199c13083f1068e2d1c33688a8847b0204034822111fe199410fc2cf1ead047608e85be82bb020403483d282af0bcc5dd412b9d66055a08eca910fe102060408393079a21ec12c8080821724945c8408187260474095833d0102057438186bf1c1e2364110821f042a086c86684b50e361a5434182490dde1bc49218b3f1cc608c4564800d06720524083810b004e0d6c5ec85f7117a277c3ff89770b2605ec1a2822d9d02235473e415d810204ac1c9811d079a08f4116802506822c242b5815d0d3508b611e8081072604ac19e811d079a088410f821504360d4425a838b045a21d405c8c59111e2f141fc87af13a219b44e586bb115a26146c08d7d1af61fd468b49858ce605fc69b8d350fea342a456cd951a42132c6d5488f847a088434d4875845a088410d811d072604ac10f8215096a155a35dc6930d7621d40be8e831bb2261474448759c223ccc4c28f428d77061c0bd8e991d4e26146f146938b263bb40be8e748b27061c0bd8e78896b110c22484070d8612d401786330d760b642c9438b823a0e4c0958081047a087c10d8351045a08c21a8cf9908e211cc921888f005e036435a86bd02920e2c171427fa4060fa2122cd5b08f6356211ec08102560e4c08e83cd0c5a09141a889751f3e0d0c1308735226a199c11e866100a61a4c13f883787d20b8a349c6c525ed0d460958685023a19f41c9821f042a086c3498351106d1a4e31684430892101c3619147005e2e2c2c9c2810292480a1a8c22d0436085410f812b023a02041c982311f3218b43a2865f0cc6460435e8fef21360b8a16ec34b137d08b60958c8a81030e4c095811d079a0c2417e825306822c244ba8f9f0686057439a873924ce44d400f822d01021e8434d408191fe1a1479c823104960202116cf990d261af2095c393079a04ac0128593063a27a41a8812b004a23fc2c98eb3063a0e4c7cf811d079a08b4130856b03d621d416e869a90eb08f443a80db21c60b8a2b5c6850f7508b608e83510256164c39c831f063a0e4c7cf82fd24ce22b42b588ff1d66273479c869b045a08c47cc865f0d79273609587a0915b0574760911e8ad7110c7609146825704742b583cd03d60c2435f83510726273409588ff16820d6c3378b5b096a2a0c83048758de608f48c084bb01b508b62a6822d096915ae10a822106a20e4c08e83cd0ad61a6c43a81eb139a22b447f8b410de612d42218231106d21d61e6856b04421a6c1a8811d0a9a1b0c89981eb16821bcc25a456b879a08541108351023a1a140f588ff168221d42b584430d8625522b5c02f0c6627ac7cc920b11fa1dec2b549c3a27a122470a437f86fe35742448ef686ff122c2428d5885931dac4f5924310560dfc6b682c8905720a441588150f52270a4f5c7330c6612fc20b490f9dfa3be423c8f0091b300941e689751f3e0fe439c90cd121e0fa235bcee709023baa002c0050d6d0b9635b86b9012a19ba08ec3cd11b204741c9887a823b0f3417288d90682009408e839313d30c2434187ba91df016c22448d985ca0ddc1c988d88fff36ac6bb8d951a7a34846b58d9f0ffe36ba46cc2e5023a086c34a8b3f11b20f34196833d07f23ef4866868d0d06087c1248f6f204623bc36487090b4a27a400682af1e7127a62218149005e11c44f0c2311e7124963c48b8e91df04741728b5b244a07b246cc309023922a64f589e88cd34eac791439589ae4a2a172c395079a0b9412c89e085cb0e5408e83cd06121a0c4e682e5004a25d4307c31d0f750b9608e86951e72047437c833902560d441e681eb043602c49ab8fbd0492085434a827b0d061a34184839502e61c0c3a288a90122408c49283e3123212e43b4860f0cd20e6c11888d90e1a146c6bb8d3d1b3e) (ReplayFast.packedGroup 6 0x33c37f40d18dee19bc35786a701a2056210fc633043d0b6e12c8230855f2e5c5ff896c855730746098c1884ff103422e87d6847b239c156422d845a302420d841f17c908b620e841f179d05167b68144844b1cdc5798e22844311bc96091ef01b23eea10fc6bf12961ad210cc02f0bf212fc57e42159b1a11f47a441b5925217ec6878032833f1a640bfc69726190016140800482bb1e4451541598c660b947ce86fe82871e442e88a2a827f1e143c483dc827318cc35e41358f1a3112099cbf10be104be25e917682270d44762410b80121a5c004806f8d324c32004c3930011019615582b50d8a502a004c00904b20192034c4110b59019600483cd10f50026085868d072601a40378009021604bc08c8025041601943b3934907060c641a68745224e04cc014802b0192034c34a868315c20734961830f1b6e153c1188112826701a40378393063201943b38745001227742b392b7039a06f42fa4113928a253c4a48be912a5042e037915700de0194034839326920c641a680250e8a042c9318767224e03240698555005605741188767049243e41b5410b80de0d3418c806500d20e4c004812f033d01be034839300ca0f34037810b027208940ac88f3131238e409a91631bae101439a8af08217044c1818237039a07449cf82d704fd01be47f8069072601bc10c8031079a019471c81e7021604cc11087ba82670194034839300de23fc1e681e7026607a417b8fe901b61cd49a385252041042e017876314a501be1c9813900d2042c34a806e8217480c01181cd1b6d01be1e6839300d205fc09c81e7026607a41fc806511fe1d1419690e307d23ce473d8f3505b604fc19f873b0e6a0c7c6038ae115e2003403785fd061e442c0858187060e3dfc833834b037e20ac1bd413f879a0e4c03481e702661c0c3a2832d028607340e48ae11b6e0c3c88584430462061c1838f7f02160d2c4f3822d0a7104e603483cd072604e419f813f025e23fc032819fa4c61d1434d8f7313b904e603481e7063e1cd439d88ff00d20e4c03289dd24c604e20bfc25306120e4c0349163079a019447f81351bae0d0c09792630e6a1cec09cc13915e105260178fe4827311a434d4069872601949318069261a1b244aa4069872601a4931806480d34c3434a830900d101be4a8806e82171fb437691ee818f13246934069872601940858069004a0c640b2814880d30f341c9810b00d20fe409c83e921c60b7c830871b0d8e110c1c9810b02720f341fc81eb00ca438c83083e905be3ce416b8fcd016e0b6c15b902300d21c0c196817f02e608c418e819d0b42031c2b98380818f031c6908dab1b5e36546a590a91a59061e1bf88aa82ff418438d86c71e7207ac7e680b712fe1afc3bd81730e06162c8038231063a1fb485782af018e381419c40c7818e0ed209cc3cd07f201941e38ff1240604e4803817f08ce2d020bfc6130b5d05ee4ea87ab102e0bbc5558edc82170f341c983f900ca042c0128009069a0c643b383e322da05247c7816706ba376c9d841498ece413a085c3cd07260fe44f6810b07d104ce803932502d1042e1c98f9f04420e4c7cf820b079a0fe490190e100b2046418d83a503da03740648fad20c227b473183d90e0601942c58745065a19747b08249042a116408591f3047a3dbc3808fbf026616040cf8ea50832454c0a4817b13f6175c32181b5113d05ee23a87e902f6122c24181871d2e0b7470c417b9c6a05ec1778815102620a442d821f02fe0d2c1bd421f9a6634dc6a088cb1a7105ee6ba847f1ae105260a4833d1a4236ac6d38d9f098e349a0a4c399043e0aec177881510261e9c8208149070a2ab489e817b1cf90e161c58e1c82f701c40bd8f3d0c223cca0a4cd21155a35aa085c39324061dec085857f0885042e1e683931f5a418438d81ed0192480c0328f9f00b2085422c8f6121c20c6c4f68e630e8a27940a4802f020e3e8c1e18231117a042a19cc37f05760bbc40a88170f4e1f5419c84890916270c795817b1d210ce619c84851a6a365c28392ba867336043398d3b0206352218ec31d067212242458f1a867335d42428d6e863b19a46bb42f3945e107c50a40c7818e12146b28d6f051e34620b6c62d02d90b26380871a8437465c528416d9e0e3dcc019412ba3de4b047bb40c79aea347c1478d68818b121c2408f1880d700bc2244065818a0e4c032806b079a0d0c0f38376818b3ea4032c2f30d1e01ac1798397079a1dcc39a833f0e660e143d0874504a60fe40e681bd00ca1e7450985f080cb0bcc1cb87730f4203143428253079a1cd419f806b039a1d141fc8983039206f41c288ff1cb6086c12481e702861f0c0b6832d0256153436982c913d63e6492183bd0cda27447bf88ab00ca0c1c0bd80c70ce50c1e74f92291a790bce062930c825704ac6928442843f35dc79184811e4105165e38b8f0a662ec2095c6010c06110a062c14500d60f3410f868d05e6050c062812b0b050bce3468145061e110a10fc14500d61804301868d088507de42983f883371bd45db4145879a1d140a291f300d60e4c8e581130e2a008c1fc821f033619fc1c2882c8337087c1e68393028a01ac8e5871507f21d148f981130046066c90486831059066e10f8f99079a0e4c0a2806b1b7e079c3e191cb0e2a1d148f981f70226008c92d86c90e12)))) (q (q (ReplayFast.packedGroup 6 0x3f143418c97042608740a4800f0369029e1b884750a721b842b1823707ce1b2c64b82fd079e159c0ff886b1c16029c86385930aed159e23a86e10d0614e41b885630ba2052411b83e724de27642b381e90225159e93789d9043a082c31c84430d960bf41e78fad0592398c830866f21aa2d6c35886d50ace2f422e8c4550dc1159e22787890eda1e4416e8c468ac708dc1f3926f079e07ac06d88b903d6079c36582fd03fe409c10e82490ac514e62e88475021614e42b386e48b271cac54145678d061dac2c945398ace218429c85d183ce159e23a86390ace17445ba85d28ccb08fc3b288011c1205aa32ec7650c5a3e249d8873b1ef9174e368810b0ed60dc434d823708aa052c59f8789036e32c42fd89828ba3159c08585d10d061b922e8c56708ea1dac31c869b08aa18e4221876b03fe042c7d6847320c20b6c564878906f21f722b3c4750ace2dd41e7876b200a164e3c48791196a383462387fb184d15de124892d13c5159e3b5837103fe084c10e8249261a158e17e83cf192e1b2c9ac926f03d640541f380db23f62a0c3988a490cdd155e00c802b08924c0229cc10b0dc914c60498a4489a700b4191823923d1134656b8f2488eb1a5c37043b18d86180c1e58a7507611186085815c8287050c56a415d82ba11d43c8846088eb079c05044619162134a13fc46104fd0f4e7118ddc876312dc0d443758d86486435a914d07a50b463538cfc84f31dac5aa82d082bb1b840ae845504f10576050876b03ce1a0c3a487890fba05747fc83750ba21dc21bac15d0ed6233c40d8ed3196902860858375076100d62af88e90f063f9c8e09355006a06ac7c580f1014100d62af80350aad0ec608584d107621b4423a85ff0e863eba23ac9030dc21e243b585390d2e282a1d8c6e104f3240c3c48acf041e11d205ec4b7017a09e439b83b089a3042c2684185830a23c2268c4d106eb240c1ba8ff889a7273c57744d18f1207fc481876b261a082c23ac7911ff20c441eec94706a31a0c623432fa2124d3a162c23918b90a6623a9314840f10842bb41ff8af621fc3b5930d040e07fc3c483dd040e1e2414c876b0f221dbc45a8add0132083c34b8e0d0cca10741ce8ec9252e37aa14cc10b1646174c43341ff83fe0e7443583510ac6100c34b91d1152107fe4358d6313c60c2411b867704c2100c34181ff0cd9081e3c483dd05320bf41e787890de60d443b58791261a1b2c4f1886b1ac60b141ce869726b207ac2c982611766100c81380b30d0610748e8801f188e081c613865708e211446fb8f27065e3b3a162c76b261a22d43c8867714560dc41c3811b0e9e3fe214cc78907ba1e24379876b261a1dac3818791116a2b7410780990d2e2ecc20e8e9b052e134c44b889f114214c44518869101e208c268829915ca4dc440a88110d06411c42c8c471fe60b143a5831e86a31dac986857b0ed639cc34b876b23d60d44379839d06121a5c2b38c970f1219741078acf10d64d646b1840304c20d740ce465d8f121dac3c888b5196a2c0c3f28b828acf1bcc08587890a731dac3c888b5196a14e42b543518ed64c343b583510de6159c1bc865c8acf1bcc085876b0f1206dc2b38cb48de71dac377c10b0c311bb610780991bd91b9663e837927051b4e090820f262e3a6a00ac9070029044e01581128433157c10c46c78bf23bfa35ec77f14f9099e2b082668d77403413d46b7821643b2350c7430ce1065601b819487631a846bc83b08d5f17e446891de8d4f11f467c46a58f1206da33bc2371f5a03b473d446788ce28fa339d2751d3517462e88cb485f70f1417d8b6907f117ce04880950be511d602984748b8b15746c242ab855617142e08a0285573dec5124157855617340ab466d840e0672334c7890b9119962e985d91455198680491df13ca101c60f45f7871217da2dcc55f0bf216e232ec78902b919662fc8c608caf18547a986538a521c6a328c55d239a3df432842c993da3eb483082c88ca30c2c7e981468c970f8c8fd45f78bee0982308c38704c1183e0b2819d274601448cd45f783224c4a2ebc7911c1a170461345b98b7204ca2e5c1e715c116fe1ad871a8b270f3c47582b48af71dac14f456b8242159e38f88770ee1158e475886a8a732c8c1ba8b5e89db3ea42c144bd94ba44f225cc171033912d628e88da894707c4816819888eb08f41f680cd051111a60f0890088cf171461b445d9506036a22cd0b5078d10be32c8e42883715ec39e4411805200ac31b43d58b42128a1e9c4b101b50f365d588f0878f3e6c8b442a580aa0a9217acbdf179e172c50442d78d96033417a82d7202a0ac4276871a877b2b8c5ef439780ae4c52062cf1f018a0f521c9c0c901090e2e22882dc845b08b43524005847208ec00243858132134a034c56700d10e0e88490b50c6d0dfe0198459020a16aa1bdc03b0c210dae63d8e2886a31a5c570433f8aba04f419f434d80560254064930111b61514224431d863a38aa1a1c033097e1b9219fd33f1fbd0cf620586368673157c25b93af23bd0c7e30f8652863b1cdc96f430f94aa402217bd1ef21d21ad2110c0d90485087e8f782210062087a172d0e50239034631a80d0842b0bdc172821485ef3d146c484831e8d0b96244847b1b15034633780d101260b9216ec61f0ca247e431e42ab8556303c6064159819a) (ReplayFast.packedGroup 6 0x384479d87b122fd003e1f1800f1fe9151e0728061035e00141a2808b11aa0ae49b88eed1026204484587b1112a3a1446481d91c2206fc75a44d1870e1344559869a859f3f741c3811d000a0b3c357814b0962393a268c3870cc9133e042829b1f2912d6346868f261912c635289b888bb404480a4457a74a117c557438f8ece0e3a109c32504250f662fd84b715f900167ee829f1fba0014739422384ce322411189da85230a4478443cd8a3e23f219ccfc509fd0c3e54e8b270242302a0ddc7eb0f1a1e4c62d41819fa206ea065d01f07f101be0008c7b052638fa007c3d107f207a41f3812e800b042c00780050b7202440379159128223e44c98181133e032c93792fe819718844958639133224543f180cb0232047c485896f07a22a3a0c0c181079e0bf46a64181821624ac47c80c9003200a431c8999122a08a43c989a1061238ac30e86970fc602140c08b14840f0aec7fb40af949a046c4e4400580de042c007863906e2001419c83d907a215d434a8309192e2acc1f38683040e1b2c34b8035015e100c1e6830e840f042c10383cd8c3232d408f8a40840f042c30c8cb520a22c6c10783cd0f0a10841038725131d0f3608586191636083c82883090d923f142e8871b0f1a1b5482183cc87b30ce403783710aea0c241ec83cf046e1b2c1f38fad1cc600d21ecc5750d060014037800f0aea0ce40858695192e26e430c8b1b041e17443c6866a86730014037800f06e20ce42ba83090d7e0f641e881e915660d6c1f3871b1f8a036c28a8e5f25ca2a0a1ecc6970d2a042c31c814b13720f64187cae1061d0f6634a810b1372052c341869715c2052465885651a4608049aa438f864a4b221bec0cf096212d47dd433986e20ce41e885fd0aea0c2455991f303d20f9c395845c867301bc0028fdd05a6042c0a5800f137218e42ba8c97059e15b434b830f845a1ff210cd31923f9079619083e3078a0792002cfdd067e0014037800f06e24c3410c830f0bfe0c2419c83e70d06115417f43398bfe0c2411b89ed0d060bfa187c2190d2e0c240858683061e19ac30c9051116a2c6c3c680cb17010c3e36582c88433406410c81e907a22acc1f3860102261b1c8b691cc84334a8c22b403585620ad40fc864a800b19dc0028639006a0ce2097c6bf01b60d6c1378fba800b0dc40378677043217e434e8743000a0f8c1f3830f025e036c33680dd001e042c1a283cf261a1c0c30c88b50f0a2c6c1be861f02690df604c820f0c7a0e3c450880f10462db415c9371102a204c414904106fa046c19a87bf062a09b2187c45702a2477a002c37100de19dc10c85f9000a0f6403785f902161942002c33f0bf21d0c3368639061e1a5c002436581f23d6a002c3cf0efa0864303800506c908662af85f90e8608fc26788b3043219721b4c54709a100161b480048a8f050421d8c10897712ec21685468cef1d0c30083d10cdb47cc986466b95d631ac5548b3101962e1a1c5c20f071519665128a031432202451b460f8e6e1cec4664607a6d6115a2fbc41f1601174e20f85388b731d848e742079ed6081a226c757255247e422643d98aba43947be842d137a059c5f94391883a21e4684423ba226111c2c24185864a04140da406f872208ec0078173068a0df441287d100de023c01580270032024c014810b0c7226741ec89a124de0c244cc8229122a1a5c6f289592586404c0c281650cd50f66037800f252108ee037800f0d0a1a0c8a8418592fa264c49580d3003200a431c8451030a2c5c4cc82290c2a26ac3038ed6830b16ec3ab861f12820c4c47488c512dd032e107818480df032c34b806f0197003c11d810b06e215d434a81e70612325c34190a10b720f3c365823707b2186445a81210d12107c2e98c45170217444bc820b112e032c15645d3883e1e342e38c651b8215e22dcc619116a2c6c090820f0ba21e345e5841f0b7117466228b810c3e1f8a2dcc78d0b8e2c345c345979012309a2b1d1fb1d5d004e02a80128a73171c3a884510c0e165a11dc1e7047615d434b8683192e054432c84578bf2115a11dc1e706e214e42ba85630476164e1e79004847717fc184868305fe0f9c11d859285ff1b247e282ff244a2d6a2c9ce7f22250bfe3648fc501b60bfc46d45638d061a5c64b86390b26158c3bd8dcb26f2115a29cc1e706e215d434b83090d7e1a0c2c9853900fe0d6c38d8fc5049e09641f385f68a730c2435f85ff0e8614e44c19113049239fa29cc53904c1164e31c8309192e158c32b8fb28aeb3f749864145828a313c5958bc68ad3497411e4135826a31922b3c35704c1158e120855d23a2052430744578abe04ca007d2830216003a0dac23f1279003e3c4800f0ed61e4430c83791455003e085800e80430164114400f8ede1e240da81e7001e1dac1b885630eb6090422b82810f22186465a861b15ba2e0c090820f161a1f8c210861d0c422f8401090508ac706d40f3800f0ed60cfc3c8876b0c3232d430d8add184e2e0c1078574867f325c98641b586e2003c31c81b5067d14e611c8588867f1dac9868c970b71090619182391db106d619f81b51ffa0c8c1208ed8867f3f6419f876712ba07fa23ad3d31b9d084e2b48bcc836b44c42ff8c60814f47ec4968366801f14e423a837105fa1b842b180a7001e278c4358dc70ced003e11b83e724de)) (q (ReplayFast.packedGroup 6 0xa2c149828f1d6e3b6c02e80ee81ef027c06480cf0016033474380f31aae3bb407c8eeb199e05cc34981831c66375408285a30b42166c85a88df00ee3b9a04fc0c9019e002c0668e871dbe03cc6ab80371dda1bcc07c8eeb0986131c2658ee91dca101c9b0869d013e3bc428482bf0e0e03dc50287a310b21b9c3c68a7a81ef03cc6ab8eed0192333c0b98693030638cc02d810d020a19ba04fc4c3001603e477584c71dd2132c77285eb1d624d8434e85e10192033c0668e871dbe03cc6ab809f0d523b6c15c828f01ee09ac4018194821b032402d81050ab503de66783a701d7260c77140779dbe3adc075905f1a55002e07c8eeb1dde002c30b8eec80173bbc03b8ee701da37d4079800b0dea3ba2005c0f31aae00dc00580f91dd6141c37992a101ee3b7c0798d57010e019c07c8eeb0a0e1bcc06e80cf0192333c26184cb013e29e47728edb080e0ae4260869d08d6201c820880b0f4e1ef495d8a0501d6077473a817300ba3ac4086855a88d70a3c15c806704d248340f78eb71e7e1bfc2ba81dd03c23ac40868e74813f130c26583a3080e3b92005cef10e12021c03380f91dd6141c37980dd199e0afc6a8887110de21b43d387b1112a002c58280f301d607847718eb11aae1bd473a8037140a3ba4086809f02e6132c0b4936b1dca0d842b28f9b1e7d0dee2c68eec81df192413b40eb9aae0dec75b407781f23bac777850700ee1abc774840d0dca37d407580ef1aae3b7c15f82b908d63bc476d887107461e9c27086f68dcb3bbc37280f91dd6141c38486f308d621c437fc7a713a91abe07c8eeb0a0e1abc43887a70dfe1c2607b8ede8dff1bcc15f86ff1bea275437246ff81d6355c77880f91dd6058c37bc1551dc91abe37980f91dd6037429b84c7098a37d477280ef1dbe0afc37b407780ee14f60768df488d71bcc07c8eeb01ba14f46a887030d5e3bc203bc0f91dd63bbc28380dd010e01dc73a806303c21f14449860d0b1e3bb203bc0f91dd63bbc28386f301ba033c06680c901e611ac6ab8edf006e01dc95087ad099621cc7728d510def058c77846f59aae00dc07c8eeb0a0e4f24379c0f91dd63bb424586e581e6355a36cc2771db51b3e0b18ee68d8f17ac75846bba4ca34ac145828f1d6e22f476d46af8cbe056204fc09f013a0a3c0d792471db51a9e7e28d9a8d4b390452d4035806a0fe21d8c3b100451a8e47289f514d2046c57c468982ea12f22c9c5931a590db624592a086873aac1b641ab83560d0a0c0c11b0302377a33bc6050a1a3d92336c9b308c226e2335c7590ea22dca332cab101390dae28d80da80df01bc1b5465d803a4e221ccc7e9073105765b7815d16c118865708e4e83cb079419f443d8282388a111c43d044518761ed879317320f6e5d78bc887530f6c1d4460f9752183c5d486950f162e92307c789174d181e13d86bb0e8636d42b090c700ae1b3c7664573890215ca2c9ce571cc10e4e00c83928ae715cc03a455b82d63afc0b4443981da03521cbc05d072d0f6636485450d1609dc21c805509ee22f46f442c58d2e1a340fc82c51f9209dc02c805517a90f2e0f4835a858b0b1416c923f0796095c55942c584a60b1435f871b04ae0f64178923f07962aca1ecc2c50d1a09dc02e805524890b16011925a84ef07e4085822882db3e649c78a4b09e90586107913e8293156c351412d8aba17fc13381611c5e1f047be8c3f023210640858b21025a052454a816d04164c0c3034149825a042c590855d0f821064717811902c230fc2ff8f7d04ce46bc514814916ba0dcc13b8ca9114109de4c9803302162c842c9899313b209f413b83d882db099c4c985ff0aba3df4096803302162c843e084191c5e04640b08c3f035e051c0b68897114220bc411861d15b60f3c368860f16ba3aac162460f85fa314c156826304ea4e645c046078c0e183a30ec20f0c3a183e19a831116b905b62ae810b16421f0420c8161187e05b42c9ce9b15b505b62ae812d13261f0420c8161187e05b41ecd2a7189505b62ae80bd07b104b60858b210aba1f0420c8e2f0232058461f85ff1efa1d0c016812d026204245148149152a2d746ef8373103e22740b6820f0b262b6a0b6c993141e312c0b6913f1889052671791310c1e05240c2c3870309183e0858b210aba1f0420c8e2f0232058461f85ff1efa099c4c9814717e6312c30e8adb13b2183c13e8c4f04c6238c36c8c528c3b083c303460f860227646e34607932600145f98a0f1895167e2cf85991f35174602a91b9200248548f045b98cbe490a2bac0e10e2115b628184c511a5151e33e91be8a2320fc4bd44d38fa2212c2ca851113760cea268c4d717ed11065da878b17710dde6b58f1308fa3c42035c01b00d50bc6066913a85cf244422042cf801a05ac00d802f022208ec224423f896a003a099c5fd0265067e399860e801f067c0074235870e467208ec02d003608a2007cfdd070e047416781af07a21344007869b0c9a1d9411f84d3070e001477683e307ce0d141f88f15057608d4823881505ce4b1c1bb930885cf3bb478a82bb1b06098407282e7051648fc8db8ec6801f0f9c0d78387000a0c240f48f1501b60bc46c192c706ee3844765886b20d6003c15c8f0c85e314040028f150e060f8c67780e50a8e3c34007828b10c21b2c48482f10886431c13788131e5a) (q (ReplayFast.packedGroup 6 0x13a426a8df50d563ba40278fa90316355c73a80c78906164404dd3df1409013e0058f5a8083002c0b9804f1dd6031c6ab8eed0d26060c71986f9200e1d9c0208f5b1fba2b842ae899520c237349714041999e002c0b9804f1dd6026c6fa80c71aae1a4c77681831c66010476f80d70df2401c3b3810503da06bc0de8eb102aa3b8c73f91bd0342265476d8fd5146a44c4778922704a23ada0aac0c71aae3bb40c18e33001605cc34981ed037a0734803804f1dd60f9c7a5928e81af11dc06f87030a8607b47ad81cd0f020fe43858e7b02f501060638d571dda060c719804f1dd605cc0058ccf00821c5c27c81ec8083031c6ab86931dda060c71986f9200e1d9c082809b1bea037c0278eeb02e6002c0f683f1035e06f47718e7f237a3ac44ca8e8f1faa3b6c8988041244e3ada063c04f1dd605cc0638e3309423f8a063ceed02f239d47c885fd009e3bac0b98f8502323bb40bc8e751f2236d40058f5b1dca026c6fa81d724724dac7ee858b15c2159423b8497253a3b9c2f580c71dd1026e04d81c91c66013c77581731dda060c6ab84a1258d013e04d804f039238cc06b8173009e4b1c23b81c91c6606fc7588101011206bc0aa8ee700160a6c34c8db51dda0fdc094c06700160a6c12c8ee51d6e0ff40238571141a21344218fff0f2e109c106812882ab013c0b9815509324b1a135c053039200247da4155809e035c71981c9013705cc00581ec809f026c0278ee502e6002c349829b1aad026e0278ee501361be4140410d80160a6a04dc04f1dca05cc005826b02d2438400d8e3301363bb40c18d570926021204dcdf502e609ac8708e33007e48e475881b102aa05a4013810d0036162c071852b00163b9c033809b1dd224e423b80850681026e0b990e11c6600fc91c8eb1036205a407e802f003600b41f88ee303b6402c76d82cd11ee026a135c04f1dca09ac140ce3302e6002c14d80d781ae355a135c38f0b1605540278ee51bea05cc005805b053609ac1158093012a3b6c7748281035e051c1f883190fb10a066ab803701c614ac91592210f663bc481a81631dce0d044d3426b9aae00dc02d858b0a5610242058407080a244c7748ee706824f9c7da422b80b60fc41a142058b16333c20984051dd224e47734077812a3b9c02d8ccf0b4e237c6ee807709864d820aac04f1dca05cc005829b02a906560718a5f013905560278ee502aa042c6fa80e302e6333c6ab8261006e502402e86490f4a1ec47768693030638cc37c90071f6a379c3b381af11821ada0aac17300160a6c0a6cd57013f122c776404f9bea038c0b9800b0996013c23b8479090e3b9c6ab8259010a097475b801f1dbe0a4c69589650f6e3bc440b82bf2821013e6fa84cb00861064295804f032a027c0aa80951dd213dc1ff8423021615bc013801902e624740a6811f1c6505566ab84cb0086038c086815525421eb44398930813f013c6ab8df51092027a0cac04f1aae3b7c6fa86ff09961ecc42e8871117634ac551828b051e3adc7788edb03f222f416c82831dd21a74115404f9bea09ac00f804f1d6e132c102825d1dbe34ac3dc887315463bc44b2819484d737d40b9800b010a081624c81959dda1fd4773410d8a12141c7788ee11ddd03de265872681df042c0a5409b810e0a0441d828b1de2026c165903c81bb042c0a6409f8f5a2752005c09f0015035e0c18eec819b132c5979114813f035c04f87390e6a333c0798d57021a03dc77280c9019e03347438edf1cc637d40798d57013e1cd439d86f301f23bac6678a050f46200c06e84c3098e3ba420385eb160e3ac434e80ef118e06c4719810900b600cc46f82051d6e483476d40ef813e0334064828b05260a3c75b8edb03f60174193828081bb1bcc50287a50f6200dc04f87350e76037406680c9199e4994695809d05160a3c0778eb7035e3b6c75881fb00ba1adc14081b1064e10cc18d8bd71c6503de06480cf019a3a1c76f8e631bea03cc6ab809f0e6a1cec37980f91dd6037466784cb01ee3ac40ca914f24ca06c414582931c663adc084805911be1adc1fd8639084906560798d5701ae027c39c8735199e04360b98dd10d2503de06680cf1cc637d407c8eeb099603247438edf01e6355c04f86f301de499477680f70d2503be04f87390e6a1cec0668ccf05160a3c07740d781f23bac2c580d71dca04340798d5727961e8c42587d1107e283477385a11cea040c758810f8bd625ec774410d81e6162c06b8ee501f23bac6ab810d1dce00f4256410d8b421a4a06bc0f91dd6035c28485050d9e3bc2077c80d1db5035e77680ef013e03cc6ab80d70d26060c1ac90071c65035e0778d570b16027c37980cf019a398c6fa8a050f461f4406b8e7502063ac40f483b681af027c1ac810f01ad03be2c5809f0de6033c06680c91dc603b46fa80f31d0e355c76f82bd1dda03bc0ed81df1d6239d42d08ee701ee28143d1884b134e17ac77440f782e6060c91c8e33064245b2077cd57006e021c37980dd20d9027e29e80f31aae3bb400580f91dd603bc772809f02e61a4c0c187f51c663b9c2d08dd4813f03bc772809f0192033c0668e871dbe03cc6ab8eed0de603e47758a0524ca1e8c3d6828b05260a3c41f88731d6e3b6c84891a11de21a743588a431dd103be04f80c9019e03347438edf01e6355c37980f724ca) (ReplayFast.packedGroup 6 0x11dc02084951dce142c06e8df5140a132407ec7a3107e129a06ec1c900a6013c7c7809b9dd201dc00384770082002c73a849509423bb47738d570b22037404d8df507da130c69340799aae010403c40dd80f63b9402081af120a07246fa407b80ee126c0034077809e01dc772805b00f604140c580dc80f739d47758eed00f63bbc03b8ee5000e11dc02080fd1dce164424f8d57250a3e940818eb10bd63ba4693809b0986068207ec0771dca124400340fb90961f44229801102b501ee03d8e75020e18140de81cd23ea1be203dceeb0a0e3bb430b800701fa355c07d807a81fb3bb42c781531dd6185c30280771dca001c02080fc820f3bac2838eed0c2e181403b8ee500b6001c02780411f1e39d42c780fb00f6355c07ec493032e16bc50d407b88ee010403d40fb8b1e078487e407b81ce1e8c03d40779dd603f477785071dda185c020800b00ee39d42c780fb03c23ac40de81ed0c1a065c4468d570f4e4f2a07dc0fd1dde3bb477580771cea163c0038041158203ec7d28ee70f524f2c24c8d5680ef013c005818b009a07b403b8d5681fb10647768eeb000e013c02081071cea03f40cb93ad0d3206bc0e481bd05a637d4758858b222a460c08140fd809e001c20c81071cea3bac0208d5727961e8c3e8883f021e3ac4081858b01f9041e37c83d5009b0414026818d01b903ee6988a0c80ef01040d781c9229e37d2003c0071dca3bb403b8fa91aae122479c40779dda001c772800b01f6498c03b8eeb090a183c07e82671dce1a1490540fd8082355c9e587a3107e25ec55b8ee881f73bbc9318eed000e3b947d486f91aae39d4244858f0c1d001e07d8ee7000e3bb407e8eef0b1a183c241817881fb013c0038eed04f61f0c07d8ee7001601dc775847f0c1e16440c58e7480ef1a547c540078b1603f407d8ee7009e01047768fa91aae120c08381091f4a04ac775850501ce001c42a87ad140a37d40049240800f130c07e80fb1dce016c0278041134e114c77483fb000e479426f8ec111de01d46fa862b0f4a01dc3d88eb1013a040c0d78f8f1ce904ae02084eb09aa37d40aa8ee8820f03ec773804f00824ca42038ee902aa068207ec0fb1dce013c0208105020e3f0473a8eb101fa162c0818fa51dda05e4084c7a90082120c9428a051dd613ac6fa40fd809e01ac776868f04f503ee02d804f199e435c2028445098604c475880fb028200b407e8109020a39d409586251e0e39743ae827b1dd904ae0ec8405008247bc238846f21d204ac774858b01b2140408187d30fc2216c0d284ab074a0a2494941418216487207dc04f00b6101422290d70c0603ec0148027086e19e496140fb828203ea0a8d29313f90506027805b21ae191402d90d7080a11143668ccf1cba198c0b1847105ee3bc43af8eed0d1a055c22d40fb809e016c86b8405088a00cc7d4814102c63bc475b8eed03de101426186391aae00ec0a8868d0cfa151c07d91ef1dde3bac7b1861706d905466ab8eb70986010476f925904221eb46fa887309d642447754141880a085a098c04f00b6435c04881070c52101422286cd0262180c0e2867d135d04c602d90d7080a1114366810b1a8901de08381bd00123512027c119008215bc0278eeb1dda04c403b8ee7028239d4102822b1aae039c4f2840502a227e409e813715f629ac0dc85db1106221c3e887a9020628149c5896b036506e62c5858f08da1494777415180ee3b9c4f284050afe15f40278eeb0456355c0738eed0262050473a82050082002c66786171dde14948df846d1f56162c0a88eb102063e943d48a05271637d475b808f0392167c7fd81ec82a3016c04881bd020e06e40a8422b82623ea2102c48b02f105060988eed009e3bac0058141090a122c7728d570afa15fc0c684ce82833bb40278eeb026201dc77382051dde185c02089f9031a26046ab81411f3108167b389e482833bb40278eeb091601dc7738131008216847778617031627e203bc1311dda013c775856f0082002c227847f0502162c2ae82bd020a0ae430b8eef1f5209ac0c590070b46355c6fa88ed03da0a0c01b8155035e050477282051dd23aac1158076857b0a042ae8eed009e3bac23f844f026216b43af8f3885730a042c58eed009e3bac23f81310ade01044fc85db031a221c9428d5685033bb40278eeb08fe04c415c860e826304c44f242678b22099c0c68e74826304c423b8eed009e3bac2b78435093e12446ab8ee703420a0415cc5910df239d2140c041140a1ea444387a30fa205542ed8ee90c2e3bbc37c85eb01ae39d2098ceed009e3bac020800b199e162c2ae913105023b9c15c91af028204c46a3829b085a355c9428fa5080606f46fa8eb102aa040c7748e75012a376c2ad42b9809e0a0477391310b1611dc7768eeb0ade010400583ed1bea0a0c772849f1aae4a140aa8fa5110e3ba42ed86171dde17ac0f68eb10316040c73a4283941a010c2658474850312444f242678b22375473a41d7a79613141ff8da10f49013e4f2849b009d06862018df483072af42ee404f809e002c2478ee71dda15fc02d8041199e0bc42a68c051e963bbc774858d221646e46fa815502f33ea46ab404f8016013c773851902f210d47c386830aa905ee14984bc82f3099c3e0855d24210556241809a81af040c758404f9dda01044f284eb086a))))) (q (q (q (ReplayFast.packedGroup 6 0x18244b38894812f3ba429187051de101ce776804f1dd6185c6ab848b0a0e01040038e33007201d43d688730a6e130c3d4888714f61c0c8ef807308860694773857b0b1a177a039cd571dda3bac24580071c66010401c80750f46222c30b850714f61244773858d0f16182a027ceed000e38cc6ab80390082002c28b804f0a9e11dc03a87a31096126c0058eed1dca26d428a8ee6809f145c0038e33007201040058ccf0986136c26b84d509b237d4772848900ea03bc3d187a5035e06c441a87d10f623ac44e98d9d1cea0adc1fa898322ea3b7c77183a50d76078c1ef87871de100fe9ef8074802301cc76f803f1aae03dc008805d0082192402788c705160a3c36c407384a60046008803f800e38cc04e80ff1cea043407b40118022355c02089328023055c6ab80071c66027400880f71dd6038c01f80970082002c4538e8f00e61e8c3d2884b0f6248ac774815b0a3e14847738eef06f6372204ec0f701823bac0038e33007e025c0208eed02f2101c0ca809d1aae03bc50288c709861e941458fff024a048c2b7832d03663b9c28281c51d6e229c10783a31de205142218699038e1e443828a7a838f28c40f38a9a828b15ec34786910289071632490a28367001c719803f00823bac07b8eed02f2065404e8d57140a1e947ff81250ade1ea444380ef018212440d2c4c307b6110c7cc85330b1615ec2ef409d81ee05e40038051013a124c7cc91ef022e38bc0a6c67d21ad045e2038e12813b3bac07b8eed02f206540038e33007e0104773809d0986053409287c70f9e1f7c44481171dde163430b85da822f101c0038e330bd62c1c758885f03b6045c771414d813a130c07b805102f2101c2b7912a813b3bac773850501ee3bb40bc819501c6001c719803f008202743d987b90f9621cc09285370ade16cc24f814d0c1d065623f81411dcd05e677680f71dd6038c0038e33007e010477484c7013a1ecc3dc87cb10e604940bc8d57032a11fc2e38ee71f2609740b18edf0e0e3bc20cac0f70082001c719803f1dd63bb477484c702f2355c028856f01c602743dc88730a06025c29b86170b663bbc49c8ee7080a124c8df8449088a1a14366927d18ed05e624580ee81ef3bac77280f7090a3bb207bceeb1dca01040038e331dda44543d987cb01c615c487f801101ed030677580e3000e38cc01f80411dda05e477284850ae2445407b87b3002203020bcceed0e063bac07180071c6600fc0bc8405034a3ba42638503013a06543dc847710e614ec3418617237e3bba0d2c179080a3bb43818eeb000e38cc01f80410282069477786170a0e065453d84c31aae01442498e12834b05e40a0818d1aae124c0d0c68323dd063604a8041140a17ac029c0531d6105e677687031dd6038c0038e33007e025c0208ee708fe14140ca84c3098e3ba404a8179031a17842f585e91d62160c0d08d5700a615ca0d0c40700a20c14104418d9dd63b9c2828eed08fe1c0c0208eef0b1a185c3078a7b093e355a0bcceeb0e063bb47738505000e38cc01f804102f23bbc2d7861714f6355c086c191021905e63818eed1dce14140038e33007e11fc0ca84c71dd2101c26180e3001614842f085e9160e0bac8e6869d056e45bc75b90d31db63a3c0ab849f0299056e23b800b02820d0438c86fc82af355c75b804114e63b7a0a7c4e10016463c00392f90016001c0a7805709c2101c348844a829f13848c792f923c905368f28df501c63b9c282800b00a202140c8858b0082002c73a85af05d60adc75086c6828311dc20380071f3247bc0a685e1028247340ab8d56829b11dc7cc91ef080e001c0bc814d029e13740ad417988ee101c28f8f99001605e42f3818d0a9e3baa0c6c52b08ee001c02791cd00a211120bcc4771f3247bc203800709aa1374027815ba39a055e0288e44810f021c0038e330082002c07f81e1109e0adc6ce414f9aae050423b814d09aa013a0a6d1ef001623d424784431dd619ec2bd86790289050623b800b1dda122c77584d51809014e0038e33036204043d187a50fbe1ec40d180071c6606c400581dd03b63bbc77185211cf639dc0294131880e014424e8e64825703fc2ca83a10675043e4da8b7b21fd042626184c7088a015c6fa40dd81aa07fa06bd3cb20d215b205fc10b028d026e24f860e80f71224776407789063bb2029cedb11923b7a027c14d1dd5010e77882bf1dbd001e0208ccf009e001c23b807700f63b9404d80dd035e014c26184db1bea010c0778d57092e01347768ee71cea164405f809d0f661f540818eb1038e134205fc00700ee010423b80dd035e014c261809b09b637d403d8ee5008603bc6ab84971dce3bb4027804d1cea164405f92d310a206f47d280d681df281406f914a80a703740d780770136145c00384770082002c2a980531bea128438c8d571dbe231c1458293051e3adc1628eda80a7037403b809b0a2e014a06ec09b00ee002c06e84db07d9037606e8d57009e03bc041800681bb001c03b84771bea010450287ab102e1e943d8809b0a2e002c06e8eb7020e154c26192651a56229c7478ede820f1c0c38c870d1dbe3bc415f903a81bb001c03b80410136145c027800b00b211dc08586910d2e053c2a9802d098608a4145926480a7014c90a81d5199e074a04dc04f013601346ab807b1dca3ba41ff8077000e) (ReplayFast.packedGroup 6 0x15c426180dd0bb9014e773858b1dda163477780531ea63baa029cee71dda01140298f911aae120c0278ee90082001c719803901ce01d43d1883f00e63b9404d8df511d6130c52d409b9dce013c77484c714b502460278ee9000e38cc020803901ce035c03a8ee50f5a21cc29b84c3098e23ac6fa40538b16011466781e702de4dac0cf8132808b3b9c73a8dbb00a6013c7748ee7008a1f4c42d8a5a80cf0ee48fd4045809e3ba47738e7500a61004285809b000e38cc07f8067011a010494f833b02064f341a28eef1d623b8c12c8eb7008a0244254885d0f3207cc8cb8eda8123002c0488e3d009e465c949409b9cea3b9c0278ee9000e38cc0208d570072026c058809d134d02c66ab80771dcd010e0038e3301fe013c774808d0082002c6678c05218613ac27384e9008637d406f884f03be03aa04dce751b763b9a039c04f1dd2015602093cb0a221e8a029c0071c6639d407f804f1dd23b9c28580410016333c26180551dd601cc77284c91bea023c04d929500a63bbc28d8e5f0aa6174417c409d90a221547d287ad1b86480204dc0071c6603fc0278ee90a1601040258d630c8e06bc7588eed03b211ec2c890ff01f61f1a039ce7500aa3bac2618ee70016026c6fa809d1aae12746028eef03c202c40708072816302746ab8eed0b2212740038e3301fe013c774850b00ce0234020800b2402213c3ea825d00863b7c2a887e70a3a3bc204ec04f1dd201040638eec813739d402a8eeb0986013c7748ee70a16001c7198041199e25cc0df8eb103b2026c76f809d1aae00e40728eed0906164403a80fb0f4502764b981cf03a21274885854c813725cc02b82a7218d0156261804f1dd2131c2628df51dca015c4758647035e3ac40ec80071c6603fc02a87d30fc2068a02ac1d9000e38cc77380411b764802021c7190e1a010a029c33b0b2a1f6c42a912e809f001c0298df5009e012c04d80551dca1384249811680ab02c40d7809d1d62015477781dd000e38cc0808eed008243fc88c87c68163014c6fa804f009601547778eed000e38cc020800b0166136c2708eeb1dca121430b85710162176c2c780b79f2239d2058c6170a0e1214025800b0166130c44288710a6e03a48a18ede8137014c6fa804f009601547778eed000e38cc0058ee70b1a026c05984c309b613847758ee5141a4f4c4a6409b80aa3bbc7768ee70b1a013c0038e33013a3ac408080531bea01040d7810f1dca053c0988eeb032a026a027c0551dde014c6fa8eed094a002c6678d57009e03540728eeb1dbe145c26d80c1054a3b9c24180b103a2073c8a08552816316340038e33008225cc0ff8ee50ae2060c4da4055816e014c6fa805509ca138c6678fae80ab001c71980531bea02dc2708ee509b63bac9c684e50986027475881010016333c02a90c7016101560038e331dda15c402384850082007c02580551aae3adc9e587a510863ffc4a6842b1ce23b9c10789c1157e067434390f4816f001c719809d1d6204040298df51dda010400580e31dca03bc05b80b5035e355c87f84ef0f8e02ec88c40ef800e38cc0718ee5008e027475881010112014c6fa804100160a2c077801f009601545838d571d6e1a7403082eb056e09cc76d81f304d2201c3d3879927960ff477580c11dcd03be0718ee50bd2001c719809d1d6204040298df51dda01040058ccf016606bc87f87c70fbe0744077893b082a068c05d81d903b61f2473a8ee31aae448485940ef87ae333c72940e380a637d40058ccf24c217849b0918f07ae394a04ec0f700a637d40df80e300a637d4252809d1dd603547768617000e38cc6b184e11dca4e342b88a7681c702747758eed035e129406a80071c66185c28380411f2239d42c7846881ab355c073804e813b014c6fa84a50016333c28b84db0bd63bbc2f3809d035e358c0598e311aae013c00f80e509823b7c36283f4813b179c00391df0016014c6fa84db0a2e3bb4719809d016638c44b980d50036007c77281ff035a13042b88a7f07921b14882409d80a606fc6fa40539dda0254020809d1aae038c7738483140a014c04e84a5021a03da071c4a5013a04347778d571dda1b1c06f80071c6606c4277818d02823b9204ec0ef01c6125c04e40e381de147c77680071c663bac00881af03623ac47c88e7501ee038c283858f010d03be77680071dce048c77281311dd611fc07741239dce3bb409581451cea16440038e33008211ec091812501de3bbc96990c30a261c3477841459dda001c719804100160644042801b00a205ac77291d11f6104ae23b84a101dd04962b893d510a1048e4e98fa7136903be7738eed000e38cc0208eeb002206bc0d88eb11f2239d42f58eef0c2e03ba07bc5eb1ddd03be2c8850503c2134c09588830f12177a04ec0071c663bb4005809d09aa3b942b8840d0a3e3eac8f78f990aca03bc0d380f70aa904366ab80df009d03de0038e331dda3b942b88e2f0cfe19e457082af237611845ce84890322355a077c0071c6601042d085eb1cea3ac40ec88e08183002c24a84db013b147c2a740979aae01ce12e8ede809f3bb47748095000e38cc6ab803900c20104005804f1dd6122c30b850700ea29ec3d187a90f5a212c42c888710e614dc261809700e63b942b889b50bb63b9c2c587ed26ce1a748ef864d0cbe3bc406d82b726be)) (q (ReplayFast.packedGroup 6 0x173c01f4073965a01ca063c561097503065f783bc817b03e460240158e96005205dc38d048100ee01d9098816f0b7c16b40b184f20bd2054c63304fd02961728ae0813f18b4068409d8d7e087a04dc68d2475025e0cd8695088102463c583da811b202401f4087963e240c34a8b20810315741b4407b8f3a1cac1ba407580ea1bba03cc2fd079e0f8c82a4077970635fc5c086950f162dfa03ac00506e62d72036c3cf1ca5018e085892680bf02640c04055800a1182029cf7508c1013e5e092f31a1101060f28460802f235c36f8b30802b1d443ab8c38802701041d880170bf61b240298041009e12dc036801504ee0f64022891f0025013e2fd86c90082005c02a804f0bd60f14957872f1f7d013e020868d00c6005c2fd86c900a60114341869704a6092400986ab0abe247c8c88277075e013c38682e11f89004e36480130bda13d202ac017008217ec36480530d1a011402f85a900261a0c02740138d9215142f6801309f9005e346801700da0152031c6c90bf6018a039cb690bc901b636485fb096e0c7437483ab0d7206ac378835b1f8a0292031c01911d20d3202ac6c90082005c01185fb0d061a5c3c192af0612155c39785e507ca0bfa027c6c909f63de446d4017878a17ec3648017096e013c3c084af0e5e0efc73d89690619014e3a292e0809f0ecc2f587810e8a017a00bc5fb0d924abc04986c90bf6130c39685ef009e366c27e85410a923f140368e8f002e0adc7a9858b0e061a0c7c38053197a339c66f8ccd19ba07c4352819880a7014c6698c8d19a232ec52d8ab11a55014e029805518da324a02ac1f100aa1fe440981992076327202ac85b0f62296c6958c9480a7332c6618cc10a263c12027c72d23220ee40d48779009e15249ab81ec809f1cb40d480410bf61b2407688da80831b242fd83c900a6295c08a8d150602010415a82ad015209c400b8fc50e35010602086c90bf60f243c08a57022a3454029804f04e20a84353404f86021cbc1e48d150d920ac416a80a91c7a1c6c2a08b688083014c1e486c90bf617ac25780410f020f24397830125aa0f0c73d80a90a92013a020c053096612bc2f580950bf60f24364802d00360ca41e083c31cf639b413880a9056a0ce400d85fb14ae1a5c02040538bf617cc02985fb07921b2453a85ee80a702f408a805e809f0f2436482b1056a13fc13a8f3e809700142308754808f196451940458062007c1144043842a08cc659847d1eba1e1c7af4041810217b201fd0a1261d00466ea816b02221612005c265062e0ea2003c74b0cd5000e001803f000e12447724007800e38cc7768571008201146ab804f1dd200fc001803908ee075c24a8eea800701146ab80031dca01ec0018ee5007e013c774800b0022130c262910f1dd5004600380031c663b947768571008a013c77480111dde14341ff8d5700722112008c01100063b940228d57007e001c71980410b4216640ce8eed0b0a15c424489f480230044775804700863d4c777404780063b94022807b1aad010e0038e33008a355c01c8079009e3ba4286804300063b941ff80fc80870044775803f0016130c8874011809e3ba40018ee5008a01546ab4003800e01146ab803f080a000c2c58c81149611b477585010a4a3bbc776848b0c2e02440d780111bea1a1430340038006011c0218eeb009e3ba401f81631de2143c20280451aae0104776848b00963bbc30b8b8913f202447ec81088097010c77580451aae3bb42458003008e00fc202804f1dd2001c020800b0b4216640ce89f303da0a8c0844003808e01146ab80431dd6039c0278ee9007e058c778850f080a001c71980390082002c2618eed091601d43d68873154614dc76f86171dde168429291bf033a3a3c0018150808f010c77580451aae027c3074043807e002c887803f1902013c26184e7008639d47b3859d0bdd010e005803f008e37d428c804f1dd2058c778850f008a355c02580431ddd012e0228d5701be001c71980390082078404392011d621f4c0d893ce808f13ac88740459dda00fc0238493080a002c0288085032239d40dc80071c6603fc0278ee9008a3bac281808d0082058c12c825d1de23adc76f82bf01d21c1c427904503c2077c76d8eef1dc6149473d4047800e38cc7728047009e3ba40228eeb1dda15c42429286808b00fc24b8519000e01146408f8700a205347179060808b011405b80451dda3b9401f84970a32333c12c8eb700a637d4025903922be0f3c8864053800e38cc07f8063009e3ba41ff8047011a01cc3cd8797102e1f4c0294073809e3ba41ff84c9000e38cc2b8804700ee10a407f8041041a049c3e380730f9901de0038e33108e2104039c8170fa2014e4e98eef020e430a022c04f007e125c28c800b199e443c7c186030d9224d427e403f9dce011401f805309420512029cee71aae01dc0038e330072014c0278ee91dce01049f0403f807e01147738477028a0d0201fceeb007e039c0748096807f011402080071c66013c77480531dce269c42a87ad233e355c0c8803f035e00446fa81bf1d620404775808d02523bb201fc053008a3b9c0278ee9000e38cc02080731dd63e446ab83410072039c01f407380a601140278ee91dce10040038e330082002c7c88d5700723bb40aa84831bea269c297897310a2210c7728887129a) (q (ReplayFast.packedGroup 6 0x4742076c331010d027e31986270c6a1b140198d15013d038e07180eb82ce03aa071c0e30216052c2bf810b0296061432840eb8ece124499c40e3871a059c1c7802f003600b4013876726720dfc2929102816b02540478d1d10ca2512058c0b51a3a02c498440e19b6a4b2c96c843c81bf329c3c040d58ab230c2061c67315a102461cf804e811b110c22480571b89013e34a810b163e498c34a808d03121a5406f930f0122023434a869907b61a3c02783111b7206ea027c0df0d2a035404680910ee61cc434292631fba2dc45ab8b4f0d321a3c1ed8b6101c616d420f804f089a3d345a28b6b23de490c06140df81aa2792023c0d513ca1a6493187c3011a1a5434c83db0d1e035419680470ee61ccc34292631fba037c0758d1301c2393c72c82f3083e0dcc5a740df8d320f6c5ec920b1f160b6c118825d049e4db49988e47121e000472c8e671c5a0aec06f40eb808e1dcc3998e6901c3052c2fe81bd0be1035634a80d5011a1a3c62d878d1879035620c808d0122011c3b987470d0a498c7ee861f01d61a545b880d515761c3c1078e9b0fc622944508823066a0c5474d88a1101e083c5ab861f0d320f6c071838b0ea61954371822f0ff2411c820881504da0a5c14a80e105dd0356931808d01d63f7434a8b5716e2024430f86390832011c3b987470e621a1434c80d507b6082c071863f112e228445188230ea61fdc3df8b6b0daa469c59a40eb8d2a0c44048861f0832011c07593190c7d03ae04686390416083c06a8ae90f1a2b6206ac0d508621b4427892f681ab0bf41e786990ee61ccc3428fdd088644243dd8fa901e60a8c2c18d3f136102363c5869901da03ac38180910d0a498c525808d0c3a03546138a2b08a20dcc2e18f3281ab498c342870301da03ac525808d0c3a02443b987330a6a035451283730baa3cf42a680fd09ce0d9488240d588a216ec7ac854d09aa3d4c27385ee811b209c075808d01ee498c3428a4b01da024402387730e661e4c61384510b6a00fc276857f1c96064412780ee811b1e4c07680eb24c6011c0488311104e1a147ee808d0d1e035462084b90432083c2bf820b15ba0f3c17e843122121eea07bc0f701da03ac19681e703d605cc048868524c63f7439f868f01aa12e40b8921d0afe03ec7b88249049604042d88fed01fd040612582491fba1a147b8868f0efa1eec884843109e603fe700879315b903ee5258703068e260c1f88261055203f407f80fb1e66360c7428d6d1c22448c0af40ff8732187207ec4e90a9903ee381861d06963a643c9810c81ab03549ba40f781da011c7d48191049e393c71d834b1c4d03b634792631fba2d64075841901222d9430f863b113e215c34c8b3d16be16ec24640eb81221dcc39992631fba03ac3c58b590d1e2d940768699167903b65af8391169220243e08b5281d71e4c34c832d01d60dcc3c580ec81df38dc1a58e2481db03b4381861d01221dcc399926301de0236613808d0d1e3102076c7030c3a024402387730e621ccc34292631fba03f407d86dd0db61b5c07f91ef08e24e3c076802f003e061c0b8834b060e03dc2c2819d143d03fe30e80fb0202040c07f864f02e2041472a8a811cc1040e7b88103021a1be4694410384960924081917d090611f40728f1121923b42081c249049645f4072810309123c3c8648ece82073c4c8648ed48203187408080ff1ee2043408481071e26092412581031da904362288c2682133dc430e82311a6e359c1a482150492092c6a98d71051a0fac2a6902515b9041e7b8848909063c3c124824b1d9e040e566917c82030d2c3278e991a6e122474640ff8736091424484831de903f630e868524c616e40ac82310a3a155207dc0fb01fa3d7c7aa847d1b6103f607e8f4f0906366207ec47b0912368a07dc471271e03b4017818702e20d2c74a8ea7090a3a8a075c68524c603ac07d8b9905ce4e3c9218f7f1b0e122479740fb81d6024419686d50db61b5c5d980470ee61cc4399868524c60b9c8f78471271e00bc00f8e4d01ef4b340f38bd7189a3a4c35a40ed88e211cc018822081d71dcc399804701de03dc07680ea81ef011c9318fdd0b723ea47248e4f1c9611ec30785911c4206440b740ef9f521612076c68f0622011c19980910db6498c41180ed012e183c0a48b9e81db024438186db24c631042cb930e81d73ea472840918d2a1a140488c470f16310a048c78d01d5011e34a80470d0a024462380eb8f26318a048c0470d0a1e2c3c68c42808f046402391df007d011e04880eb0242047c02392631516079c51240478ade03ac08f812101221dcc39a811923921a1493186990d1e03b40f3804681db15bc5388809061d03ae04887730e6a04648e4926316321a643478aff10122c9a048c7730e6a04648e480eb0122498c090811f0d2a1e2c54381e7144102463c580ed0242047c04886950d321a3c0f383db1526174c54c40918ade1a6404886950d1e289c179853881db1dcc39a8119239203ae3c68086813719a4075846110fe03b42de878f0f12026c3458c50813703b42e0809a81db1e443c48c2681d71e242eb8fe701da03ac8ef81370cc103b63b5833e81d71e3c3c484670d2e0aaa073c10b047d038e5b3845116ad037e2658c6c81bb11845ae40d791e2235a06ac02d004e162403540919406024434a8ac881a3) (ReplayFast.packedGroup 6 0x13c8568feb117d013e01a817300221a5400d86970d1a3ce401093ad0d0601a4036809d009e019c2c1404f82e615745e982e70afa0032010c14b0cda188200dc6950035007634b8259049e2b84963930880370f4455981e900221afc184803502e6006c47f835b0d2e438c38d80691cf6442c1ca86b880371a5c1e88ab307ce004435f883d03d206bc34e8309006a05cc0348ae1218e47cc78a8e11039a070c3ca8f0d012639ec11f812f1506084c815809e80230c24381803502e6013c34686970d060074010801b068a01641e88ab30022172c0068f151b060d641ae83610006098446a8f0d03f2029a008c3d115660c2443080111b9a36d41978567020d016600d8173006a013c00e80210d2e1a3402c80110d2e1a0c01083090ca238bc3bd82c8802305cc1678011001901660b98035009e1a5c00e80210c42007434186970d1a013c184803502e626e42f186a3136e26cc3a585d90ee2233c44c88f104160984496857720ae26b200dc01b11fe05cc01a804f003a0084341869706123eb44f6800d228a20dc16487010619006e0b98035009e0074010869700d200341e88ab30d061a5c346830900361b2c2bb89091c16438c8f190611bd1008634186970d1a016403283eb0042073403380698e862b8467740678d1a1a5c79c806507d60c244c1910b0d921b2c98f832f014a3dfa010c3090cba052c3dd91fb1b9a00cc01040658d061a341848ab3046e0f4432e802104c227b412140598d061a5c184806500b22acc85682e309f21af40338651047d019e00c8bdc80cb1d0c0a585cb19dd0166341868d0612016403289830d960084014802d03fa07ec11f9251244d01963bd81cd219a052c38d9225117d0166341868d061209841af8357205201640e686b30836052a02cc30904c20d5c1af83eb0d061a5c34689831f9e442c3648059029606bc2e58e111d963c541288f4280b308e402c857d0aba08fc1f080b480b31cf419e8580803705a4016801b21161fca00ec059006a093c001869702e64b1c12c804f061203cc14d8085003e46ac00e88c309fe02943868e111d963ccc78a84a31e85007612c869702e64b1c43580f3010a0074143801f05363ea402c804f0d1a00d479c824f0612130403281ff00ce01a455a8ac715be02bc20e8e4880d300d46fc806f02362ca2033caa1149a096c5334065a58e21ac1c98309035e418407080b080b305cc01a804f04b21a5c963886b0726093c18480d9019e0a1414d93ad035e0384570930880af0f9c06d4047a1c63cd201ac04706e600d2023c057006a05cc1b8804680af00d41bc8075000a4e0201ac371009e1bba019c6cb06061172012c03501f602b407f80250066015c3b3855d0e861a1c22c4057a3a2351c02c925100ce15740808920806b03fc3f78057006a218434d403580ae0024019802501fe02b407d87670aba1d0c92884590d66009407d83cf0aba161c75c877b0069015e012821d079e40142ae80ad0e86483c3b380251f3603fc3f7844700ae161c0c288df1f3a03242a7808e80af00cc3008057030a02fa02bc55d015a1d0c90780ff088e474201ac38705fa10e401a4033815a00cc02b93a50aba1d0c3388c5c80af4e749d285250e864b742374033a74a059401280ff015a03ec3b3855d0e86248422f83c6804b03fc05680fb0ece15743a1802502ca015c019892100ca01e405d845680af02040128fd902ca02b43b383cf0aba1d0c8e8858102761dec159823d00d249745574033810200949ce93a50a4a03fc05683cf0aba44249ba8b13080a317c01991bf0ef61a8402b81c11cee0ad2040c02502ca157489886d11e2e444c21f80e280f3104439e406782161aca032d13101fe02b407d8767079e15743a191cd01de474492882a30ef610ec07582b314de032a012c065226203fc05680fb0ece0f3c2ae874300ce494401291cd01de0a8c3bd80ca804b03ec03280ad00ce03fc9288411004a1acc04082031a8e127c17e861080cf1a1c032c0b3020603fc0568767079e15743a1920f00ce1dec3688587088e015c17e8079046a0f9c0324067879e019c17e82ac80cf0f3c15980b3015a494432d855d0e8622cc08180fb00ce29bc051829d262a0f8c3b3905281470f3c05680fb0ece0ad405580a30c960dbc4c3836680cf1d9c0b3821300ce0dba059c3cf015a040c07f87ef01f61a6c3658301055a0ad43b3855d0e86494492e8637003e42d45038c11016603c47bc41078ece1d0c1c192508207040c3f786cb2619040e0838109020602b492880fb01fe18dc2ae87431f41040e08180ad24a2041c318853e8213040c3b38ea8820f02b408187670e8601a2071c3cf056602b43b3855d0b5a3ab420291bf0aba1d0c928862f1102038a081c3cf056603fc05687670aba1d0c0b389e500b642d4223803324ba09f408580fc8203059c05f40ff879e17e416140fd81c6051a065c637078e00742b440ad86460c8407d80cb01fa0f3c2ae86d1015a0d5402c931481fb007c00c83cf0aba3df43bd8601072e17148e88fb90531032e1e793a111d20c8c192803306420c641e7855d0ef6317c07e8e9d035a051c7d680cb081e42bc0e540fd85fa23a419181e9079e0e1c192803307f20f9c089408fa4de02540478005070e34744af878f12c103ee3628d4e81ef1b148b340cb86b20d3c06540ef885a)))) (q (q (ReplayFast.packedGroup 6 0x6429293db0e06193433387b519aa1a7c1638cd71cf633ca01bd3db00321a0c905401b817a0062009c0750e821d0c00984430035004e03a801b19fa1d043a1806b00ea120426193db00f61ddc3968d0319c6135427580e51a02326401b801315fa296c0d7866480331ddc3a087430e5a027c04d808500ea006400d844309aa17ba00dc2d10912120c67a4019813e02149ed80190d064e3a00cc07327b6027c04d808500de1c3401c80791a0e0afc0348519011e103433b802f0e52039403087030e861d1439685ab04ae331c0c9904925f633cc65881e30f0e019c00c81b70516006a03cc0750e521cfc3a1872d09122b8413d89d700f216aa047c68308dd01e60c78caa80df01cc042809f27b61c0c03d87770e821de43a18775088613ac2028c810986155c47785ed00a632840378c9918da0adc5614073810a01d404d809f0a564f6c03d87410ef21d0c6718483011e33742028b11198a014c03740699a0a01ec672808500ea026c04f87410e8612242418cfb19fe110c2758b110986326c0398cc880734f6c04f80a7007201a2039c0d102f501a603d87770e5e1de439683f901f201a42a1809300e601e40f391750be101e62a1854500f603e43bc83f90eee1ca43a187450e5a07b448d805702de14542d340698e7e01a43bb87790eea062c03c80de8073029c04d809f27b61c0c03d8005006a02044c680af0316022c34b8683016200e44eb8d0719c60afc1c040b18e7e1d0c6558cb11f0e4fb413d40af807a00144c68081006a1c0c0f5808b015e0e0415b82bf228a2b0c5878d06815f01ec67184890139029e394872d0b56029a056c2930d11029e9ed873f0e86029c04f807b0eee1cac394872f0ef21cb405588ff03d60fe42f88f81033a45b428b8b6881570204677409b8e521cfc3a1872d013632142d5808504f5026e04d8c85014b01ec63c87790e7e1d0c3ba874513ae31c40828b93244e31bc15a8c7505262712051c9d70145026e04d80a3831631c204fc09f190a027c68193db013a01ec9ed87750e36029404f87290e5a121c0518cf8814b4f6c04f8c8500f61dd438d86970b7249ec03a409fa7b61ca439f87430e5a027c0a985ab014d027e03d80a5013e33840748c78814b4f6c0528c82814f1a5c13d40a580f61dd438d87290e7e1d0c396869700ea09ec67b80a382c6169a04fc73f0e861d1404f8c8718e6141c30b89d718e204140c5926915c2052c5c98c7f08ee06bc0668c6e813f4f6c245809d8d2e01d204dc9d71909025e0f384cc812703e473d408f80f631e42448cda811b328c1a9800080df01d43a1806f277d022e03d877903ed009e3a0873f092a009a044cce909d6323a042c73f02fd02063a280350e821cfc0258a4080f70c249ed4079823200a203bc05b21ad01d60488f3880df173401f406d8c9e000a02cc79101d9014e2f6808c80431dac98687910f121dac0108add003a1a34739402180421e440028789004a00fc02987710e96311c037808700da15ac51581e7152d014e3c88025079e265c3b3876b0286282c1c481e7046e07ac02c805280431e440028789184e1d343b8809b0b92175c35f883d0d16186c620802108aa2b72037c681001101b608f871e80771cac3a089228033006401d406780320bb2014c02919dd01960858387001901760e890c7106601a202cc56508c6184c2d3405386063cd473d86cb115e151422e404f883a17da021c28f05263af2014c9d7194d009e32f869a801f042c012800e804732c4638817d193d0066014802300861e24085892f000a02240458c97070e250c00c8f691fae23ec41881e7103a1a344869059004e25c41078455122d010e346802308c2009e01380228053008c3c4878f1349009e3c4899a804702444d4878d13210076010876b116a015400e87890ed61e441a8930c803b007402989030ed6083c4a3879106220c4c06e81e500ed0076085878908c20794002876b1206083c37d8791261a233c6bf801d0626282c4a38681188d00863c88789035e0284002876b0216021c107930d192e01dc18983dc803b00143b887210e3a49e200dc70d0036042c0068173070e0e7c3468f39061207a447f86830e26095c126801d00420bc405e85151e9604bc4c5883d15c2110c02183772086118443f40218e260f443018fc505c20eb48ad883d0f022b846718c851a0e32e46798cc719fa3354072808903b6144c781401d8e260f4447f8703037e06f40e1801d09863f1415b883d0f022b846718c9918da328200ec1e907a20bc47a5898b107a1e045708ce3190a335c6808d0719420394822401b87a2042c00683091ac2008c00d801d0d2e0fbc0f4807b20c22a0c39c872b077e070c885401d8e1a006e01186bf1ac20c241e5871a801b1a0c34b869502e600d400c868d078a325c184801b275a00846e689e522124dd43dd816900ba051c006401b8d2e1a54034801b0d1a325c18481af13461e7400e844315c23cb47bf822d08c2025a00dc3c515660f9464b830901f207b40d78d611346152c34682fb1f8a110c28c809115c23cb41168461012e0074173401982e600d400d80110d2a1a5c03280590d06013c0148019004e02541128afc809f013c341869702e600d400d80650d2a08fc328805880cb1a5434b85f900b3052c2588620809f05cc34a801b061200d434686970042) (ReplayFast.packedGroup 6 0x164210813e80b3047c02c40798aba3df48b840759ba6001c9864071819e034c1e6406f80924c12034c03f0665019e006808880bf022c03c405b873a022202cc06924ea0582010c7670041015e23f807480ab173c03a4053891601d2027c45100e901362e380748097016c07e40198d860062006c10b0019010e31980c680230e1c0f38011011100e601c80431bfa0a34701404380860a42024c41d00e900f602a803d00b100fe189831100a900f63ac83111ce6083c828861f0112006c02f889b10c600f42108023009d00e675e8def051e3b0a019c1192399008e40f8819113a1e7c06a8640803b14b403a400788aa1a5c34686cb000e0224570801d035e0134040844300960c0c78e8009001a01d4145886b1c2e09541238d951df201c4103401d8d2e00240038089001a11545708075079e0c0c34686cb0962052c01c801d1cb2110c2788053080a139c43582550b25007603a80231ce5001e22a869700ea1a3473983cf24de0c0c365935d03ce07ac3418085003a00cc38d86d505be01241ad9051000e0fa496b83a5007e229418f805711c6107c65a4057879e0c0c36587030516098c0fa82c113c60ac482d82591a7e4104062881305d100ce02b801d0d0602149ae83cf03d6079c22a869724de1a343658853007202dc1ca80db1f8a1464019808108863dc410d827b1e9a3be43278f5480af0f3c0f581e726ba49bc3658e3d115e0dac05b8038803b07ac9ae926f06061b2c02b801d0a36194a00ec6cb0d1a0f3c34b8455073a0014937808d02ca02ec9ae81eb00ae0c0c00e83630a821c6c0248066803b1b2c34683cf0d2e11541ce800524de02349ae81eb00ae325c0f38303006601bc2df8a830a2a0072046c27b007217ec04084431e5900a62bf937507de12e2007c00f0051022e0078ac48113003c5204063801e018a00bc00f002d021600781348107003c0964081801e08b203fc00f133101ee007892a80f3003c6124077801e2bda039c00f15e901b60078b5c80bb003c6294059801e2dda02ac00f166d013e0078b7c8083003c598403d801e299a01bc00f156900861908036801f15ec007887e803b1cdc94e400f80aa010401e801d0c7200840ff800f08c10086105804f003a010407b820b0142008446788990c7a1c8c40d810b00b1013e08584610042233c44c881b00d9003e17e853103ce003a020c4610dc2027400e8021119e206c01e8477021601741058041265e013c8268a8c80bb0c0c1e786cb03fe0ad41c381e700b900f62fd801d0da200f2037c92d071a02ec2b1401d8f120074567406d8dd6035a035c6c9007101861e8806080d3083c19b400380060f4a033c003044d018600191f280a3000c9b9404d80062422025c003218d00fe0018a4e807b000c7d7403b80064aba01cc0030f0100de001873c80532cc41898b868037012c00d402780061e7200dc0351481006606c837c8027107c03a400380261d0c00d804d002600640418081004e000c394873f0e861cb412f84990d0e093c6788ceb0b5a01b42db401b80260064041808104be00a200cc0190006004c03d87410e861dd401b871b007600e402890d7003500ee01b8075004e004c2428fa913ae32ba01bc03b0a32004c07a803700f61de447f83f903ce4b8c5b4910f125246aa01dc037004e004c394873f0e861cb49ec4039806e009c00989d7032e32aa01bc01301023ea401440278026009c12f8cef03220202013c039006e32dc03d8ce30006341c01380130e821cbc39f874500361a6c12f824f036a14946778cd506964b8c0ae87071a0500e60018d0700f6338c15f8cb700261c0c12c8cc704be093c6778cd5010239ac03e9047102a40ec64c8839012d00de009825f010602aa00dc00300261ca439f801a804f004c12f80ab0026096401b8027198d00de0cb8012804f004c127825f196e34146778cb119aa0d2c0f090168037093c01d40038006006612f8012800702140018081002601ec39487790e7e1d0c396807f003209ec1fc88ff1c7a06442d5401980060204009807f11fe02140018081002601ec3bc83f9011638f47d481911e6a34146588cb70a4e05dc2ca8cfc8007021403a800319da00643a0873f0d36197c675847f19dd000e00984a10a3a004c07a801900f633643a0873f00ea154412c80270d3632fc675824f0c9a000c1a9808908f633ba00cc70d19da33bc00d801919d5006e0098163093233a42428074803311fc04e4013810a004c03a801b090600649ed807b0e521cfc3a187750e5a09ec01b85ad00721c6c0b18cf68073006405e801300ea006c39487430e7e09ec3968019090600dc2d6851b13ae122403d80391956329427590e71622440c326808d194100e6009807500361ca43a1873f04f61cb400c8483006e16b428d8ae127b61d140f38bd7235500de4eb87430e7e2b8413d85a1031632b200dc013003631cc05180a48037004c03a8153003631fc3a0873f0e860abc011c41f007d006e00987410e521cfc3a1872d04f6275c2d6807718e1004e642801900f61d043a180130036338c67c844314b210147b384c3193223bc2f68cb7196202b4663401b80f6338c00993db034200640098075090e340c9ed801b006e168465b858b0e1a341c15f85490986039401e87030e861d1468083ff007246fc1c0817302ea4bec01140398a1e)) (q (ReplayFast.packedGroup 5 0x1e02782dc800332d437780070002047c02c4007821618640068387261a0004040800d06e201a4410887d196a0e740048088800300340858001073a052a000c10b23ba4c3400086c9021600341b88cb50c32001c2fd803b00d2208443e80130013003c00485788027016c006400f8d2e0152003c3870019000698680070b4a004c00780008027042c8ee400f9ba622d404c813e801b4c34006808903ce1a5c3468cb5001e0134739801302164c340038ad3076a282c369933a801f4c3400680890d2e1a34739801303ce042c737810b0c3200cc45a9317172900263468e730d2e004a002cbe7000a001c012400597ce00dc0048025001e39cc0028021002e009c78b4017800a009400780090036008447f803706120e747ec804517ce39cc00b804100961dec856852b16b607ac0234021806e01143c185f90081006e00d8257001d006e5f380670049003e0128be7001200dc739803300360e74010801b1fb22f9c0039039001e002401b8e73002e0184184807d0c3204fc6e988b5009202643768df3052e111c02b8263080a00e2010c00f0a56006c5f380071fb2002400b8005061209843418f7100c216940108dd280c32f9c01b8e73000a3c5c3c180279c5e106408c802680372f9c0048037000e006c0078e73002e0014030805300c60fcc6e6406397ce04fa029c01d00a601b2030cbe700cd014e024801d010e030c6c94009802e0022025cdd3027e00cc45a80490709009e0038dd30c3200cc74d803f2631003e5f380371ce6009c2ff810b1e2e473420c81190106186498680330f1a1b2401d8643001e4c62019c619261a083c0038dd2804f042c029804b17ce00dc7398089006a005c00280730c02009c0198dd300c2018c03780c080671804019406180c21864828803f17c501ce5f38089006a00dc7398017116a01cc08d861880e7374c30c806f027d014e5f380371ce6005c7ec805323a2439409e813b0ef61dfc03980b9116a374c30c813f00921bb2039cfd905fa0ad40f583ec80a7005c004841917ce3f6401b8e73116a012c6e98619027e083c1c2404b97ce11549864041806e005c03c40378d1a009200bc6970049002e8288073006e010403b8017001500965f3930c804338045768053116d001625a810b0bf21fbc0028fd9011201949864005a39a001402590e4800b0094010800521ca4e9420c840500f602ec7fd407b9ce624fc03f867500f5008601391cd011643942ae8021009605942178c608117009c8e690e50096119486c4081a61a1a340134075806a01660f38088804f009c02c89a326190166986810b03ce006c04480751ce61a0c65a86ef010a) (q (ReplayFast.packedGroup 4 0x1e085808500064c34000800f1ce6001400a90510066003436f86971ce6001c042400da61a017434b8009261a04fc739800108aa042c00e804a80130004002805f010a4c3434b804f001202240008005044617fc364816d0f06042c0018455061201ac32b855f11ea26047a8820111ba00b408e84e1050e00e46e94009a61a00041118e730f061154042800320a2188c085803500ca002c01f8be31ba5000e0bf80030d821afc34d40038006000400684550bfe1e0c41e80190011003e000800500bd0026002861500110036000800304461a6a004c4b71301000e986800108aa20f40018089006a01943468e73027e042c029804a80071a341ce83090002115400180050012034c06c80cf150604bc39b86350d5a0f1464b803b1b0a08ec559807d0051002673980090002001430a89808013000441e830908aa0254137800916b61bc40f580da8013042c295804a800700241ce84bf0c6600042b0802b0062000c021842d100a105c3bd86b501520c2449b4003897e18cc0008561000a000c20b858108e61dec0384003800200242b091af097e00bc00181e50bf22bf2001c0010ac212fc00f802f005600c408580050ed2014400185f90bea26041dd86150a5204e2004c01f005e00ac018810b00020014073876900060cac040830b23bd) (ReplayFast.packedGroup 1 0x48930d0d06000498684551ba60a7c0018009021600049868455000a021400a90510c4639cc00380810022079c03a800b041e00f401f80232099)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34948 : (runProg 6 (evenMask 217) (s34948,get4 s34948 0) p34948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h79 h80 h84 h96 h108 h109 h112 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4847,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5770 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z6978 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3716,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1070,(R Z5020 u127 127),Z1070,Z1070⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,⟨(R u116 Z2698 116),(R Z7244 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4062,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),Z5363,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1977,(R Z6658 u108 108),Z1977,Z1977⟩,⟨(R Z2877 u127 127),(R Z7623 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z560,(R Z4620 u127 127),Z560,Z560⟩,⟨(R u96 Z1421 96),(R Z5570 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2183 u108 108),Z6843,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),Z4873,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,(R Z5798 u112 112),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z7043,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z272,Z3783,Z272,Z272⟩,⟨Z1108,Z5052,Z1108,Z1108⟩,⟨(R u116 Z1863 116),Z6114,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7284,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z459,Z4276,Z459,Z459⟩,⟨(R u121 Z1274 121),(R Z5401 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2018 71),(R Z6727 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z7714 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,Z4724,Z620,Z620⟩,⟨(R u96 Z1439 96),(R Z5673 u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2233,Z6866,Z2233,Z2233⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z4903 u127 127),Z958,Z958⟩,⟨Z1757,(R (R Z5842 u112 112) u127 127),Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),Z7110,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3833,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5251 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1920,Z6374,Z1920,Z1920⟩,⟨(R u126 Z2803 126),(R Z7508 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z484,Z4416,Z484,Z484⟩,⟨Z1339,Z5458,Z1339,Z1339⟩,⟨Z2059,Z6763,Z2059,Z2059⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7763 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 Z681 80),Z4774,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1497 u125 125),Z5702,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2250,Z6891,Z2250,Z2250⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),Z4963,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1794,Z5866,Z1794,Z1794⟩,⟨(R u116 Z2646 116),(R Z7154 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3939,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R Z5302 u127 127),Z1177,Z1177⟩,⟨Z1957,Z6514,Z1957,Z1957⟩,⟨Z2839,Z7581,Z2839,Z2839⟩⟩,⟨⟨Z519,Z4548,Z519,Z519⟩,⟨Z1386,Z5496,Z1386,Z1386⟩,⟨(R u121 Z2117 121),Z6818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7831,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4804,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u32 32),(R (R Z5737 u112 112) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u109 Z2323 109),Z6912,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z4857,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2420,Z6989,Z2420,Z2420⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3732,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,Z5027,Z1075,Z1075⟩,⟨Z1833,Z6030,Z1833,Z1833⟩,⟨(R u116 Z2703 116),Z7256,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4114,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5375 u112 112),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2905 116),Z7636,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z569 u16 16),(R Z4659 u112 112),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨(R u96 Z1426 96),(R Z5656 u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2188 u108 108),Z6848,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R Z4887 u112 112),Z915,Z915⟩,⟨Z1737,Z5804,Z1737,Z1737⟩,⟨(R u121 Z2541 121),Z7083,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z289,Z3801,Z289,Z289⟩,⟨Z1121,(R Z5056 u127 127),Z1121,Z1121⟩,⟨Z1894,Z6134,Z1894,Z1894⟩,⟨Z2748,Z7291,Z2748,Z2748⟩⟩,⟨⟨Z465,Z4306,Z465,Z465⟩,⟨(R u121 Z1280 121),Z5413,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),Z6741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),Z7742,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4731 u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5679 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2237 u108 108),Z6873,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4930 u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1762,(R Z5847 u112 112),Z1762,Z1762⟩,⟨(R u116 Z2602 116),Z7129,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3841,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5267 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,Z6390,Z1931,Z1931⟩,⟨(R u126 Z2812 126),Z7523,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z488,Z4476,Z488,Z488⟩,⟨Z1347,(R Z5463 u127 127),Z1347,Z1347⟩,⟨Z2072,Z6774,Z2072,Z2072⟩,⟨(R u57 Z3019 57),(R Z7778 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z689 80),Z4782,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u126 Z1535 126),(R Z5706 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2254,Z6895,Z2254,Z2254⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3677,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z4992,Z1046,Z1046⟩,⟨Z1805,(R Z5870 u127 127),Z1805,Z1805⟩,⟨Z2651,(R Z7167 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),Z3988,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5311 u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z1962,Z6538,Z1962,Z1962⟩,⟨Z2850,Z7591,Z2850,Z2850⟩⟩,⟨⟨(R Z540 u79 79),Z4566,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1390,(R Z5502 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2125 121),Z6824,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),Z7847,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4811,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5748,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u109 Z2332 109),Z6926,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),Z4863,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z5781,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2427 u45 45),(R Z6997 u108 108),(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5038 u112 112),Z1082,Z1082⟩,⟨(R u116 Z1847 116),Z6066,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7267,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4218,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5380,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1995 7),Z6718,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2914,(R Z7663 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u80 Z577 80),(R Z4667 u112 112),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1430,(R Z5662 u127 127),Z1430,Z1430⟩,⟨Z2198,Z6857,Z2198,Z2198⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z4892,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1744,Z5809,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z7096,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,Z3808,Z294,Z294⟩,⟨Z1126,Z5202,Z1126,Z1126⟩,⟨Z1900,(R Z6154 u108 108),Z1900,Z1900⟩,⟨Z2761,Z7322,Z2761,Z2761⟩⟩,⟨⟨Z473,Z4322,Z473,Z473⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5417 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2043,Z6754,Z2043,Z2043⟩,⟨(R u121 Z2955 121),Z7749,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,Z4739,Z657,Z657⟩,⟨Z1478,(R Z5691 u112 112),Z1478,Z1478⟩,⟨Z2241,(R Z6880 u108 108),Z2241,Z2241⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z4937,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1773,(R (R Z5851 u112 112) u127 127),Z1773,Z1773⟩,⟨(R Z2634 u52 52),Z7136,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5276 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6422,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),(R Z7542 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z492,Z4494,Z492,Z492⟩,⟨Z1372,Z5471,Z1372,Z1372⟩,⟨Z2079,Z6796,Z2079,Z2079⟩,⟨(R u57 Z3029 57),(R Z7808 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 Z693 80),Z4793,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5716 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2258,Z6900,Z2258,Z2258⟩,Z3422⟩⟩,⟨⟨⟨Z156,Z3691,Z156,Z156⟩,⟨Z1051,(R Z5001 u127 127),Z1051,Z1051⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,⟨Z2657,Z7208,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z364 71),Z4012,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5321,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z1968,Z6566,Z1968,Z1968⟩,⟨Z2855,Z7596,Z2855,Z2855⟩⟩,⟨⟨(R Z545 u79 79),(R Z4587 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1394,(R Z5507 u127 127),Z1394,Z1394⟩,⟨Z2151,Z6832,Z2151,Z2151⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u1 Z814 1),Z4820,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5752 u127 127),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6954,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z899,(R Z4867 u127 127),Z899,Z899⟩,⟨Z1712,(R Z5785 u127 127),Z1712,Z1712⟩,⟨(R u64 Z2460 64),Z7017,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z267,Z3776,Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),Z5044,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1854 116),(R Z6086 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7274 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z440,Z4254,Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5389 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),Z6723,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2923 116),Z7705,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u80 Z584 80),Z4688,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u84 Z1434 84),Z5668,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2226,Z6862,Z2226,Z2226⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),Z4898,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1751,(R Z5816 u127 127),Z1751,Z1751⟩,⟨Z2560,Z7101,Z2560,Z2560⟩⟩,⟨⟨Z298,Z3823,Z298,Z298⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u109 Z1908 109),(R Z6278 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2769 u125 125),Z7494,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z480,Z4350,Z480,Z480⟩,⟨Z1322,(R Z5447 u112 112),Z1322,Z1322⟩,⟨Z2053,Z6758,Z2053,Z2053⟩,⟨(R u121 Z2962 121),Z7754,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4749,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,(R Z5697 u127 127),Z1487,Z1487⟩,⟨Z2246,Z6887,Z2246,Z2246⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4947,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1790,(R Z5859 u127 127),Z1790,Z1790⟩,⟨(R u116 Z2642 116),(R Z7148 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3881,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5295 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1953,Z6494,Z1953,Z1953⟩,⟨Z2827,(R Z7557 u108 108),Z2827,Z2827⟩⟩,⟨⟨Z514,Z4508,Z514,Z514⟩,⟨Z1379,(R Z5480 u127 127),Z1379,Z1379⟩,⟨Z2083,Z6810,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7823 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4797,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5732 u112 112),Z1553,Z1553⟩,⟨Z2262,Z6907,Z2262,Z2262⟩,Z3428⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3710,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1058,Z5015,Z1058,Z1058⟩,⟨Z1819,Z5986,Z1819,Z1819⟩,⟨(R u116 Z2693 116),(R Z7223 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4044,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1215 84),Z5353,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1973,(R Z6614 u108 108),Z1973,Z1973⟩,⟨(R Z2873 u127 127),(R Z7608 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z550,Z4610,Z550,Z550⟩,⟨Z1410,Z5542,Z1410,Z1410⟩,⟨(R (R Z2162 u46 46) u58 58),Z6839,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z843 65),(R Z4842 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5758,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6972,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4848 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),(R Z5771 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2394 126),Z6985,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3725,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1072,(R Z5022 u112 112),Z1072,Z1072⟩,⟨Z1827,Z6010,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7250,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4082,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1223 96),(R Z5366 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u7 Z1981 7),(R Z6674 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z7624,Z2878,Z2878⟩⟩,⟨⟨Z561,(R Z4650 u112 112),Z561,Z561⟩,⟨Z1423,(R (R Z5571 u112 112) u127 127),Z1423,Z1423⟩,⟨(R Z2185 u108 108),(R Z6844 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),Z4874,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,(R Z5799 u112 112),Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z7045,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z285,Z3784,Z285,Z285⟩,⟨Z1110,(R Z5053 u127 127),Z1110,Z1110⟩,⟨(R Z1866 u108 108),Z6118,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7286,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z461,Z4278,Z461,Z461⟩,⟨(R u121 Z1276 121),(R (R Z5402 u112 112) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),Z6731,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z7723 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4726 u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1440 84),Z5676,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2234,Z6868,Z2234,Z2234⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z4921,Z969,Z969⟩,⟨Z1759,(R Z5844 u112 112),Z1759,Z1759⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7114 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1924,Z6378,Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z7515,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z485,(R Z4419 u127 127),Z485,Z485⟩,⟨Z1340,Z5460,Z1340,Z1340⟩,⟨Z2062,Z6767,Z2062,Z2062⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7765 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 Z682 80),Z4775,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1498 u125 125),Z5703,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2251,Z6892,Z2251,Z2251⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3671,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨Z1796,(R Z5867 u127 127),Z1796,Z1796⟩,⟨(R u116 Z2647 116),Z7158,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z3947 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5308,Z1182,Z1182⟩,⟨Z1959,(R Z6518 u108 108),Z1959,Z1959⟩,⟨Z2843,Z7588,Z2843,Z2843⟩⟩,⟨⟨Z522,Z4554,Z522,Z522⟩,⟨Z1387,Z5497,Z1387,Z1387⟩,⟨(R u121 Z2119 121),Z6819,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z7836,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4806 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1580 96),Z5738,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u109 Z2325 109),(R Z6913 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z4859,Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5778 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2422 u45 45),Z6993,(R Z2422 u45 45),(R Z2422 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3750,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5028 u127 127),Z1076,Z1076⟩,⟨Z1836,Z6034,Z1836,Z1836⟩,⟨(R u116 Z2704 116),(R Z7261 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4116,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),Z5376,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1990 7),Z6714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2907,(R Z7639 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u80 Z573 80),(R Z4662 u112 112),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u96 Z1427 96),Z5658,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2189,Z6849,Z2189,Z2189⟩,(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z4888 u112 112) u127 127),Z917,Z917⟩,⟨Z1738,Z5805,Z1738,Z1738⟩,⟨(R u121 Z2542 121),Z7084,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z290,Z3803,Z290,Z290⟩,⟨Z1123,Z5197,Z1123,Z1123⟩,⟨(R Z1895 u45 45),Z6138,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2751,Z7308,Z2751,Z2751⟩⟩,⟨⟨Z469,Z4308,Z469,Z469⟩,⟨Z1282,(R Z5414 u127 127),Z1282,Z1282⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨(R u121 Z2951 121),Z7743,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4732 u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5687 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),(R Z6874 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4932,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1763,(R Z5848 u112 112),Z1763,Z1763⟩,⟨Z2611,Z7130,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5268,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,Z6398,Z1937,Z1937⟩,⟨(R u126 Z2813 126),(R Z7527 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z489,Z4478,Z489,Z489⟩,⟨Z1349,Z5464,Z1349,Z1349⟩,⟨Z2075,(R Z6775 u108 108),Z2075,Z2075⟩,⟨(R u57 Z3020 57),Z7798,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z690 80),Z4784,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u126 Z1536 126),(R Z5707 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2255,Z6896,Z2255,Z2255⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3679,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z4995 u112 112),Z1047,Z1047⟩,⟨Z1808,(R Z5871 u127 127),Z1808,Z1808⟩,⟨Z2652,(R Z7169 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z4002,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z5312 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1963,Z6542,Z1963,Z1963⟩,⟨Z2851,Z7592,Z2851,Z2851⟩⟩,⟨⟨(R Z541 u79 79),Z4574,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1391,Z5503,Z1391,Z1391⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6825 u108 108),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3071,(R Z7850 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z4812 u127 127),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5749 u127 127),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u109 Z2336 109),Z6949,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z4864,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),(R Z5782 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2438 109),Z7002,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3757,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5039 u112 112),Z1088,Z1088⟩,⟨Z1848,Z6074,Z1848,Z1848⟩,⟨(R u116 Z2709 116),(R Z7268 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4238,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5381 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1996 7),Z6719,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2916 116),(R Z7669 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4668 u112 112),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5663,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2202,Z6858,Z2202,Z2202⟩,(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R Z4893 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1746,Z5811,Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z7097,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z295,Z3809,Z295,Z295⟩,⟨Z1127,Z5203,Z1127,Z1127⟩,⟨(R u109 Z1902 109),Z6158,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2764,Z7346,Z2764,Z2764⟩⟩,⟨⟨Z476,Z4330,Z476,Z476⟩,⟨(R (R Z1311 u30 30) u58 58),Z5421,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2044,Z6755,Z2044,Z2044⟩,⟨(R u121 Z2956 121),(R Z7750 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4745,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1481,(R (R Z5692 u112 112) u127 127),Z1481,Z1481⟩,⟨Z2243,Z6882,Z2243,Z2243⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4940,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1787,(R (R Z5852 u112 112) u127 127),Z1787,Z1787⟩,⟨(R Z2635 u52 52),Z7137,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5292 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6426,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2821,Z7547,Z2821,Z2821⟩⟩,⟨⟨Z493,Z4500,Z493,Z493⟩,⟨Z1373,(R Z5472 u127 127),Z1373,Z1373⟩,⟨(R Z2080 u112 112),Z6799,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3030 57),(R Z7812 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z695,Z4794,Z695,Z695⟩,⟨(R u126 Z1544 126),(R Z5718 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2259,Z6903,Z2259,Z2259⟩,Z3424⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3696,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1053,(R Z5005 u112 112),Z1053,Z1053⟩,⟨Z1816,Z5962,Z1816,Z1816⟩,⟨Z2658,(R Z7211 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4014,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u96 Z1210 96),Z5324,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1969,(R Z6586 u108 108),Z1969,Z1969⟩,⟨Z2863,(R Z7601 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z546,(R Z4594 u112 112),Z546,Z546⟩,⟨Z1397,(R Z5508 u127 127),Z1397,Z1397⟩,⟨(R (R Z2157 u46 46) u58 58),Z6833,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u1 Z817 1),Z4838,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5754 u112 112),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6955 u108 108),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z4869 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,Z5786,Z1723,Z1723⟩,⟨(R u64 Z2462 64),(R Z7018 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z268,Z3778,Z268,Z268⟩,⟨Z1103,Z5045,Z1103,Z1103⟩,⟨(R u116 Z1856 116),Z6090,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2713 116),Z7275,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z452,Z4266,Z452,Z452⟩,⟨(R u121 Z1268 121),(R Z5397 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2012 71),Z6724,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2928 u128 128),Z7707,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4691 u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u84 Z1435 84),Z5669,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2228,Z6863,Z2228,Z2228⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),Z4899,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1753,(R Z5839 u112 112),Z1753,Z1753⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7103 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5219,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1909,Z6350,Z1909,Z1909⟩,⟨(R Z2770 u125 125),Z7502,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z481,Z4358,Z481,Z481⟩,⟨Z1326,Z5451,Z1326,Z1326⟩,⟨Z2054,Z6759,Z2054,Z2054⟩,⟨(R u121 Z2963 121),(R Z7755 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4750 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1490,Z5698,Z1490,Z1490⟩,⟨Z2247,Z6888,Z2247,Z2247⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4948,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1791,(R Z5861 u127 127),Z1791,Z1791⟩,⟨(R u116 Z2643 116),Z7149,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3895,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1172 71),(R Z5296 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1954,Z6502,Z1954,Z1954⟩,⟨Z2830,Z7568,Z2830,Z2830⟩⟩,⟨⟨Z515,(R Z4510 u127 127),Z515,Z515⟩,⟨Z1381,(R Z5490 u112 112),Z1381,Z1381⟩,⟨(R u57 Z2086 57),Z6811,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7824,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4798 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,(R Z5733 u112 112),Z1566,Z1566⟩,⟨Z2264,Z6909,Z2264,Z2264⟩,Z3430⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3712,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1060,Z5016,Z1060,Z1060⟩,⟨Z1820,Z5990,Z1820,Z1820⟩,⟨(R u116 Z2694 116),Z7227,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4047 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1217 96),(R Z5356 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1974,Z6618,Z1974,Z1974⟩,⟨Z2874,Z7613,Z2874,Z2874⟩⟩,⟨⟨Z554,Z4614,Z554,Z554⟩,⟨(R (R Z1415 u20 20) u32 32),Z5545,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2169,Z6840,Z2169,Z2169⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z845 65),Z4843,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6974,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4849,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5772 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z6987,Z2401,Z2401⟩⟩,⟨⟨Z189,Z3727,Z189,Z189⟩,⟨Z1073,Z5024,Z1073,Z1073⟩,⟨Z1829,(R Z6014 u108 108),Z1829,Z1829⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7253 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,Z5371,Z1224,Z1224⟩,⟨(R u7 Z1984 7),(R Z6690 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2886 64),(R Z7627 u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z562,(R Z4651 u112 112),Z562,Z562⟩,⟨Z1424,Z5584,Z1424,Z1424⟩,⟨(R Z2186 u108 108),Z6845,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z4875 u127 127),Z908,Z908⟩,⟨Z1735,(R Z5800 u112 112),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z7046,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z286,Z3786,Z286,Z286⟩,⟨Z1114,Z5054,Z1114,Z1114⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7287 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z462,Z4290,Z462,Z462⟩,⟨(R u121 Z1277 121),Z5406,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),Z6738,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R Z7737 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4727 u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1447,Z5677,Z1447,Z1447⟩,⟨Z2235,Z6869,Z2235,Z2235⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),Z4927,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,(R Z5845 u112 112),Z1760,Z1760⟩,⟨(R u116 Z2589 116),Z7120,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3839,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5261 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1925,Z6382,Z1925,Z1925⟩,⟨(R u126 Z2807 126),Z7517,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z486,Z4472,Z486,Z486⟩,⟨Z1341,Z5461,Z1341,Z1341⟩,⟨Z2068,Z6769,Z2068,Z2068⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7769,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z683,(R Z4777 u112 112),Z683,Z683⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5704 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2252,Z6893,Z2252,Z2252⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3674,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z4970,Z1032,Z1032⟩,⟨Z1799,(R Z5868 u127 127),Z1799,Z1799⟩,⟨(R u116 Z2648 116),(R Z7159 u108 108),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3971 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,(R Z5309 u127 127),Z1198,Z1198⟩,⟨Z1960,Z6522,Z1960,Z1960⟩,⟨Z2848,Z7589,Z2848,Z2848⟩⟩,⟨⟨Z529,(R Z4562 u112 112),Z529,Z529⟩,⟨Z1388,(R Z5498 u127 127),Z1388,Z1388⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6821,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3059 121),(R Z7837 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z795 80),Z4807,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u96 Z1581 96),Z5741,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2326 109),Z6918,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R Z4861 u112 112),Z873,Z873⟩,⟨(R u65 Z1698 65),Z5779,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u45 45),Z6995,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3753,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5036 u112 112),Z1077,Z1077⟩,⟨(R Z1839 u52 52),Z6050,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7265,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4119 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1228 96),Z5377,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u7 Z1992 7),Z6715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2910 116),(R Z7648 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z574,(R Z4664 u112 112),Z574,Z574⟩,⟨(R u84 Z1428 84),Z5660,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2194,(R Z6852 u108 108),Z2194,Z2194⟩,(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3587,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4889,Z935,Z935⟩,⟨Z1740,(R Z5806 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2544 121),(R Z7091 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,Z3805,Z292,Z292⟩,⟨Z1124,Z5198,Z1124,Z1124⟩,⟨(R Z1897 u45 45),Z6142,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2757,Z7309,Z2757,Z2757⟩⟩,⟨⟨Z470,(R Z4310 u127 127),Z470,Z470⟩,⟨Z1288,Z5415,Z1288,Z1288⟩,⟨Z2041,(R Z6744 u108 108),Z2041,Z2041⟩,⟨(R u121 Z2952 121),(R Z7744 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z646 u79 79),Z4734,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1475,(R Z5689 u112 112),Z1475,Z1475⟩,⟨(R Z2239 u108 108),Z6877,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4935,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1764,(R (R Z5849 u112 112) u127 127),Z1764,Z1764⟩,⟨Z2613,Z7132,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5270 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6406,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z7532,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z490,(R Z4486 u112 112),Z490,Z490⟩,⟨Z1358,Z5468,Z1358,Z1358⟩,⟨(R Z2077 u112 112),Z6794,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z3021 57),(R Z7799 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 Z691 80),Z4787,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5710 u112 112),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2256,(R Z6897 u108 108),Z2256,Z2256⟩,Z3418⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z4999,Z1049,Z1049⟩,⟨Z1813,(R Z5872 u127 127),Z1813,Z1813⟩,⟨Z2655,Z7203,Z2655,Z2655⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4004,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1206 u32 32),Z5317,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1965,Z6550,Z1965,Z1965⟩,⟨Z2852,(R Z7593 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z543,Z4582,Z543,Z543⟩,⟨Z1392,(R Z5505 u127 127),Z1392,Z1392⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6829,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u64 Z3078 64)⟩,⟨⟨(R (R u80 (R Z806 u79 79) 80) u112 112),Z4816,(R (R u80 (R Z806 u79 79) 80) u112 112),(R (R u80 (R Z806 u79 79) 80) u112 112)⟩,⟨(R u96 Z1637 96),Z5750,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2339 109),Z6951,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z4865,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z5783,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7011,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3763,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5040 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1850 116),Z6078,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7271,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z5383 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1997 7),Z6720,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2917 116),(R Z7693 u108 108),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z580,(R (R Z4670 u112 112) u127 127),Z580,Z580⟩,⟨(R u96 Z1432 96),(R Z5665 u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2207,(R Z6859 u108 108),Z2207,Z2207⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3606,Z35,Z35⟩,⟨(R Z942 u20 20),Z4896,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1749,Z5812,Z1749,Z1749⟩,⟨(R u121 Z2551 121),Z7099,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z296,Z3818,Z296,Z296⟩,⟨Z1128,Z5206,Z1128,Z1128⟩,⟨Z1903,Z6166,Z1903,Z1903⟩,⟨(R Z2766 u125 125),(R Z7358 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z478,Z4334,Z478,Z478⟩,⟨(R (R Z1313 u30 30) u58 58),Z5428,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2047,Z6756,Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z7751,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4746,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1484,Z5695,Z1484,Z1484⟩,⟨Z2244,Z6884,Z2244,Z2244⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R Z4945 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,⟨(R Z2637 u52 52),Z7145,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3868,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5293 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1951,(R Z6434 u108 108),Z1951,Z1951⟩,⟨Z2825,(R Z7548 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z499,Z4502,Z499,Z499⟩,⟨Z1375,(R Z5474 u112 112),Z1375,Z1375⟩,⟨(R Z2081 u112 112),(R Z6802 u108 108),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3031 57),(R Z7814 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z696,Z4795,Z696,Z696⟩,⟨(R u126 Z1545 126),Z5719,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2260,Z6905,Z2260,Z2260⟩,Z3425⟩⟩,⟨⟨⟨Z163,Z3707,Z163,Z163⟩,⟨Z1054,(R Z5011 u127 127),Z1054,Z1054⟩,⟨Z1817,Z5974,Z1817,Z1817⟩,⟨Z2659,Z7217,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z367 71),(R Z4022 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,Z5325,Z1212,Z1212⟩,⟨Z1971,Z6602,Z1971,Z1971⟩,⟨Z2864,Z7605,Z2864,Z2864⟩⟩,⟨⟨Z548,(R Z4596 u112 112),Z548,Z548⟩,⟨Z1398,Z5532,Z1398,Z1398⟩,⟨(R (R Z2159 u46 46) u58 58),Z6834,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z823 1),Z4839,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5756,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6961,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z4871,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,(R Z5787 u127 127),Z1724,Z1724⟩,⟨Z2507,(R Z7027 u108 108),Z2507,Z2507⟩⟩,⟨⟨Z269,Z3780,Z269,Z269⟩,⟨Z1105,(R Z5046 u127 127),Z1105,Z1105⟩,⟨Z1857,Z6098,Z1857,Z1857⟩,⟨Z2719,Z7278,Z2719,Z2719⟩⟩,⟨⟨Z453,Z4272,Z453,Z453⟩,⟨(R u121 Z1270 121),(R Z5399 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),Z6725,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R Z7708 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4704,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5670,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2230,Z6864,Z2230,Z2230⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),Z4901,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1755,(R Z5840 u112 112),Z1755,Z1755⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7106,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3825,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5221 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u109 Z1911 109),Z6358,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2771 u125 125),Z7505,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z482,(R Z4395 u112 112),Z482,Z482⟩,⟨Z1336,(R Z5453 u127 127),Z1336,Z1336⟩,⟨Z2055,(R Z6760 u108 108),Z2055,Z2055⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7759 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z679 80),Z4768,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1495 u125 125),Z5699,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2248,Z6889,Z2248,Z2248⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4950,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1792,(R Z5862 u127 127),Z1792,Z1792⟩,⟨(R u116 Z2644 116),Z7151,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z334,Z3915,Z334,Z334⟩,⟨(R u71 Z1174 71),(R (R Z5297 u112 112) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1955,Z6506,Z1955,Z1955⟩,⟨Z2832,Z7577,Z2832,Z2832⟩⟩,⟨⟨Z517,Z4532,Z517,Z517⟩,⟨Z1384,(R Z5492 u112 112),Z1384,Z1384⟩,⟨(R u121 Z2112 121),Z6813,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),(R Z7827 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4802,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u32 32),(R Z5734 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2266,Z6910,Z2266,Z2266⟩,Z3439⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3713,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1064,Z5017,Z1064,Z1064⟩,⟨Z1822,Z5994,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7234 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z387,Z4058,Z387,Z387⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5361,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z1975,(R Z6638 u108 108),Z1975,Z1975⟩,⟨(R Z2875 u127 127),(R Z7614 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z555,Z4616,Z555,Z555⟩,⟨(R (R Z1419 u20 20) u32 32),Z5549,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2171,Z6841,Z2171,Z2171⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z847 65),Z4845,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),(R Z5760 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6975,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4852 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R (R Z5773 u112 112) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2407,(R Z6988 u108 108),Z2407,Z2407⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3729,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z5026,Z1074,Z1074⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7254,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4086,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5372 u127 127),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u7 Z1986 7),(R Z6698 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7633,Z2888,Z2888⟩⟩,⟨⟨Z566,(R Z4654 u112 112),Z566,Z566⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5586 u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2187,Z6847,Z2187,Z2187⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,(R Z4886 u112 112),Z910,Z910⟩,⟨Z1736,(R (R Z5801 u112 112) u127 127),Z1736,Z1736⟩,⟨(R u121 Z2538 121),(R Z7049 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z287,Z3789,Z287,Z287⟩,⟨Z1118,(R Z5055 u127 127),Z1118,Z1118⟩,⟨(R Z1893 u45 45),Z6130,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2746,(R Z7289 u108 108),Z2746,Z2746⟩⟩,⟨⟨Z464,Z4298,Z464,Z464⟩,⟨(R u121 Z1279 121),(R Z5407 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),Z6740,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7741,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4730 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1461,Z5678,Z1461,Z1461⟩,⟨(R Z2236 u108 108),(R Z6870 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z4928,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1761,(R (R Z5846 u112 112) u127 127),Z1761,Z1761⟩,⟨(R u116 Z2598 116),(R Z7124 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3840,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5266,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,(R Z6386 u108 108),Z1928,Z1928⟩,⟨(R u126 Z2809 126),(R Z7518 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z487,Z4474,Z487,Z487⟩,⟨Z1346,Z5462,Z1346,Z1346⟩,⟨Z2069,Z6772,Z2069,Z2069⟩,⟨Z3018,(R Z7772 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z684,Z4778,Z684,Z684⟩,⟨(R u126 Z1533 126),Z5705,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2253,Z6894,Z2253,Z2253⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3675,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z4977,Z1044,Z1044⟩,⟨Z1802,Z5869,Z1802,Z1802⟩,⟨(R u116 Z2649 116),(R Z7163 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3976,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5310,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1961,Z6530,Z1961,Z1961⟩,⟨Z2849,Z7590,Z2849,Z2849⟩⟩,⟨⟨Z535,(R Z4563 u112 112),Z535,Z535⟩,⟨Z1389,Z5500,Z1389,Z1389⟩,⟨(R u121 Z2123 121),Z6822,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R Z7839 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4809,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u96 Z1584 96),(R Z5742 u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u109 Z2330 109),Z6920,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z4862,Z882,Z882⟩,⟨(R u65 Z1700 65),Z5780,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2426,Z6996,Z2426,Z2426⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5037 u112 112),Z1079,Z1079⟩,⟨Z1845,Z6062,Z1845,Z1845⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7266,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4212,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5378,Z1235,Z1235⟩,⟨(R u7 Z1993 7),Z6717,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2911 116),Z7660,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z575,(R Z4666 u112 112),Z575,Z575⟩,⟨(R u84 Z1429 84),Z5661,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2196,Z6856,Z2196,Z2196⟩,(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z4891,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1743,Z5808,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7095,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,Z3806,Z293,Z293⟩,⟨Z1125,(R Z5201 u112 112),Z1125,Z1125⟩,⟨(R u109 Z1899 109),Z6150,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2758,Z7313,Z2758,Z2758⟩⟩,⟨⟨Z472,(R Z4311 u127 127),Z472,Z472⟩,⟨Z1302,(R Z5416 u127 127),Z1302,Z1302⟩,⟨Z2042,Z6752,Z2042,Z2042⟩,⟨(R u121 Z2953 121),Z7747,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,Z4736,Z652,Z652⟩,⟨Z1476,(R Z5690 u112 112),Z1476,Z1476⟩,⟨(R Z2240 u108 108),(R Z6878 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4936 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1765,(R Z5850 u112 112),Z1765,Z1765⟩,⟨Z2632,(R Z7133 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6410,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7539,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z491,Z4492,Z491,Z491⟩,⟨Z1370,Z5470,Z1370,Z1370⟩,⟨(R Z2078 u112 112),Z6795,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3022 57),Z7802,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4792 u112 112),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5715,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2257,Z6898,Z2257,Z2257⟩,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1050,Z5000,Z1050,Z1050⟩,⟨Z1814,Z5954,Z1814,Z1814⟩,⟨Z2656,Z7204,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),Z4010,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5320 u112 112),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z1966,(R Z6554 u108 108),Z1966,Z1966⟩,⟨Z2854,Z7594,Z2854,Z2854⟩⟩,⟨⟨(R Z544 u79 79),Z4584,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1393,Z5506,Z1393,Z1393⟩,⟨Z2136,Z6831,Z2136,Z2136⟩,(R u64 Z3090 64)⟩,⟨⟨Z811,Z4817,Z811,Z811⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5751 u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6952,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),Z4866,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,Z5784,Z1706,Z1706⟩,⟨Z2459,(R Z7012 u108 108),Z2459,Z2459⟩⟩,⟨⟨Z247,Z3775,Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5041 u112 112) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1851,Z6082,Z1851,Z1851⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7273,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z436,(R Z4251 u127 127),Z436,Z436⟩,⟨(R u57 Z1248 57),Z5388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),Z6721,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2920,Z7698,Z2920,Z2920⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4672 u112 112) u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u96 Z1433 96),Z5666,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2210,Z6860,Z2210,Z2210⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z4897 u127 127),Z943,Z943⟩,⟨Z1750,(R Z5815 u127 127),Z1750,Z1750⟩,⟨Z2556,Z7100,Z2556,Z2556⟩⟩,⟨⟨Z297,Z3822,Z297,Z297⟩,⟨Z1129,(R Z5207 u127 127),Z1129,Z1129⟩,⟨(R u109 Z1905 109),(R Z6218 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2767 u125 125),Z7491,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z479,(R Z4342 u112 112),Z479,Z479⟩,⟨(R (R Z1314 u30 30) u58 58),Z5429,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2052,Z6757,Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z7753,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4747,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1485,Z5696,Z1485,Z1485⟩,⟨Z2245,Z6885,Z2245,Z2245⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4946,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1789,Z5858,Z1789,Z1789⟩,⟨(R u116 Z2640 116),Z7146,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3875,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5294 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1952,(R Z6478 u108 108),Z1952,Z1952⟩,⟨Z2826,Z7549,Z2826,Z2826⟩⟩,⟨⟨Z503,Z4504,Z503,Z503⟩,⟨Z1378,Z5478,Z1378,Z1378⟩,⟨(R Z2082 u112 112),Z6808,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3032 57),Z7822,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z703,Z4796,Z703,Z703⟩,⟨(R u126 Z1546 126),(R Z5724 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2261,Z6906,Z2261,Z2261⟩,Z3427⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3708,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1056,(R Z5014 u112 112),Z1056,Z1056⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨Z2665,Z7220,Z2665,Z2665⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4042,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5338,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z1972,Z6610,Z1972,Z1972⟩,⟨(R Z2872 u127 127),Z7607,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z549,Z4602,Z549,Z549⟩,⟨Z1404,Z5540,Z1404,Z1404⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6835 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z840 65),Z4840,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5757,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6964,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z4872,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,(R Z5788 u127 127),Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z7033 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z3782,Z270,Z270⟩,⟨Z1107,Z5048,Z1107,Z1107⟩,⟨(R u116 Z1860 116),Z6102,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2735,(R Z7283 u108 108),Z2735,Z2735⟩⟩,⟨⟨Z456,Z4274,Z456,Z456⟩,⟨(R u121 Z1271 121),(R Z5400 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),Z6726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z7713,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,Z4716,Z599,Z599⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5671 u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2232,(R Z6865 u108 108),Z2232,Z2232⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R Z4902 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1756,(R Z5841 u112 112),Z1756,Z1756⟩,⟨(R (R Z2584 u52 52) u58 58),Z7107,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3830,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5248,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u109 Z1914 109),Z6362,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2800 126),Z7507,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z483,(R Z4396 u112 112),Z483,Z483⟩,⟨Z1337,(R Z5457 u112 112),Z1337,Z1337⟩,⟨Z2057,Z6761,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7760,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4769,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1496 u125 125),(R Z5701 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2249,Z6890,Z2249,Z2249⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4951 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1793,Z5864,Z1793,Z1793⟩,⟨(R u116 Z2645 116),Z7153,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3927,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1956,Z6510,Z1956,Z1956⟩,⟨Z2836,Z7578,Z2836,Z2836⟩⟩,⟨⟨Z518,Z4544,Z518,Z518⟩,⟨Z1385,(R (R Z5493 u112 112) u127 127),Z1385,Z1385⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6814 u108 108),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3047 121),(R Z7829 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4803,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u32 32),(R Z5736 u112 112),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2267,Z6911,Z2267,Z2267⟩,Z3441⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3715,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1067,Z5019,Z1067,Z1067⟩,⟨Z1823,Z5998,Z1823,Z1823⟩,⟨(R u116 Z2697 116),Z7241,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4060,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5362 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1976,Z6642,Z1976,Z1976⟩,⟨(R Z2876 u127 127),Z7615,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z556,(R Z4619 u127 127),Z556,Z556⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5569 u112 112),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2180,Z6842,Z2180,Z2180⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z849 65),Z4846,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5768 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6977,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34948 ok34948)
