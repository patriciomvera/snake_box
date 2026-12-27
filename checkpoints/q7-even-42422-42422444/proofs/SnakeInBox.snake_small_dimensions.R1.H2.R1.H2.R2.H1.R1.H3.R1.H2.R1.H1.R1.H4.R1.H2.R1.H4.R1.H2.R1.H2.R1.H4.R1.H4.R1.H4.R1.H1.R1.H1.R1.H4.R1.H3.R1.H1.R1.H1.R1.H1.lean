import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s42018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 123156108132496) (lf 1035940071326973980) (lf 123156108132496) (lf 123156108132496)) (node (lf 14295867589) (lf 1053965465221333056) (lf 14295867589) (lf 14295867589)) (node (lf 9076870068535266394278) (lf 138004279394374) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 100064014286859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637717129) (lf 8265096202707324796972) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898132676) (lf 8634112174264247173210) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796814) (lf 1044917583901933590) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46731190509587) (lf 8264916047727113371672) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695672337) (lf 1035926878798266420) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531270608053633044) (lf 1130491477332590612) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 1071984267011932264) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635262088) (lf 8855491081263790243864) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341803) (lf 981901273039798330) (lf 4228341803) (lf 4228341803)) (node (lf 123710025162959) (lf 1130517866685792292) (lf 123710025162959) (lf 123710025162959)) (lf 3490073))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1008926169741606940) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 7896161338824648720460) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1908967) (lf 1130534363923857512) (lf 1908967) (lf 1908967))) (node (node (lf 1187975) (lf 125351036977163) (lf 1187975) (lf 1187975)) (node (lf 90068884532267570048622602) (lf 8855473077860397006892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1080989263351119972) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363537) (lf 101165807894560) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 954862087250813074) (lf 8633895965198249279512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466419) (lf 963870381587300406) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1130496975025029142) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2105565) (lf 1071964470836396100) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236565) (lf 98959939239964) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 1117012562409111610) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 1130534359494672422) (lf 123710025212113) (lf 123710025212113)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 128651317035036) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 8634040113371674230868) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224435015574619766954) (lf 666609716570521612) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 2214731785) (lf 1008926172358901850) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 1035926877187293236) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 1130493675550572552) (lf 15101206735) (lf 15101206735)) (node (lf 2056439) (lf 8191210143922015158310) (lf 2056439) (lf 2056439))) (node (node (lf 118209782210711) (lf 1053925882802470936) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296319140) (lf 9150539923744552026166) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426865689) (lf 1130500273828397082) (lf 66526426865689) (lf 66526426865689)) (lf 3252619)) (node (node (lf 6375858207) (lf 963870381587218460) (lf 6375858207) (lf 6375858207)) (node (lf 12819284126) (lf 128651317035066) (lf 12819284126) (lf 12819284126)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (lf 3211583))) (node (node (node (lf 9739988966106397196292) (lf 9060220956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 1026915279751823404) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398221003) (lf 8855446079352376918102) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574823) (lf 1044916484390453268) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 810731499300290584) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 1130488178260787212) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 909831590682116158) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573015638421454868) (lf 8634040080386325397528) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 112155286831162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 1130507970812559392) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 18143888220177) (lf 131948912001052) (lf 18143888220177) (lf 18143888220177)) (node (lf 14161633475) (lf 1008923970718318656) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1130514569895690302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293521)))) (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 1008922871206674460) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 1053967664244621376) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720846502) (lf 1130525565817438282) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112159850864772) (lf 123154362794042) (lf 112159850864772) (lf 112159850864772)) (node (lf 15637880969) (lf 8265105209906579554348) (lf 15637880969) (lf 15637880969)) (node (lf 8707854107422429315212) (lf 9150639022727563657306) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317645164718) (lf 1044917583902081046) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46731190509573) (lf 810731499703140376) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124826914795126800) (lf 954863182198292534) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098999269653364932) (lf 1130500273425743892) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 206716307046488) (lf 104459510792254) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 50029725442067) (lf 810742494416699420) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 1117009263874179130) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708973726) (lf 1130534359360454692) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3293467))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 1035951066443415580) (lf 12148056227) (lf 12148056227)) (node (lf 15637979273) (lf 981896877409255500) (lf 15637979273) (lf 15637979273)) (node (lf 1908965) (lf 828750301493461000) (lf 1908965) (lf 1908965))) (node (node (lf 1302663) (lf 128649974513675) (lf 1302663) (lf 1302663)) (node (lf 95669055742114) (lf 9150638997438796218412) (lf 95669055742114) (lf 95669055742114)) (node (lf 14966972619) (lf 9150666050922397696102) (lf 14966972619) (lf 14966972619)) (node (lf 132506789224625) (lf 855785095276511268) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30238650343447) (lf 954846689523875864) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 1035927976698970166) (lf 3691405347) (lf 3691405347)) (node (lf 1108007568553951382) (lf 1130511268676403222) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563640414) (lf 1071967769371279434) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1946378253) (lf 963869282075574300) (lf 1946378253) (lf 1946378253)) (node (lf 34638576148527) (lf 1053965465221333050) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345375905) (lf 1130511270018580522) (lf 141302345375905) (lf 141302345375905)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8412724220483030745172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 101164465717260) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436088337) (lf 1026943869403299936) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 954862082686713908) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432081) (lf 138001058430984) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 1044926379995103270) (lf 2056419) (lf 2056419))) (node (node (lf 7896026205551489900678) (lf 7822338305145354944536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1098979476296204436) (lf 8634040096878999814198) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558297154224275530) (lf 137999044624410) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 14966595743) (lf 1053942375476805660) (lf 14966595743) (lf 14966595743)) (node (lf 4362592305) (lf 1008918473160097856) (lf 4362592305) (lf 4362592305)) (node (lf 15772475619) (lf 1130531061630828592) (lf 15772475619) (lf 15772475619)) (lf 3178821))) (node (node (node (lf 1122437) (lf 94561892663303) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 94566456180780) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 8634112172065223917654) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833839) (lf 738672808166719510) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3422773267) (lf 918817891967795224) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 8486466143189543338036) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1130496974353940492) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 1044939579503476798) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929301) (lf 8265123213309972791320) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 123151745286202) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 1130517866417356832) (lf 69825498701915) (lf 69825498701915)) (lf 3162383)) (node (node (lf 35736342700049) (lf 116553870213148) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505150531) (lf 1080981565829988416) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 1130531062570352702) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 1080980466318344220) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1080990361923141696) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 1130525566220091472) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 139271) (lf 131948912001031) (lf 139271) (lf 139271)) (node (lf 1044936279761125512) (lf 8412697176895033917484) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465223) (lf 1117012562812010586) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913457) (lf 720660608680460314) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 8264952076524132401176) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 1026920777309962294) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653250196) (lf 1130514567077117972) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410180968632) (lf 8191264200311683235902) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85231410240267290920763402) (lf 963864884028997660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483357) (lf 1053959967663112250) (lf 483357) (lf 483357)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (lf 3277089))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 1035953265466703900) (lf 125906229436579) (lf 125906229436579)) (node (lf 127557309071496) (lf 1026932873683042380) (lf 127557309071496) (lf 127557309071496)) (node (lf 2040041) (lf 101164197281800) (lf 2040041) (lf 2040041))) (node (node (lf 1695903) (lf 9060728896) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 819754092523339828) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1080992561886003306) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 8781505953182282924068) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517438318590189256710) (lf 1053925882802421784) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 100064014368822) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 137998776336406) (lf 53332287348821) (lf 53332287348821)) (lf 17249018081)) (node (node (lf 2214846491) (lf 1035926877187244060) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705567) (lf 1117018059967332410) (lf 69823216705567) (lf 69823216705567)) (node (lf 9445746397716005126304) (lf 138000118513706) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211569))) (node (node (node (lf 188423) (lf 963853892201398296) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 810742499382820908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 9150621005030519259220) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 693635712381304852) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 123154363039840) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1026919677798383668) (lf 3288719403) (lf 3288719403)) (node (lf 15101206673) (lf 1130514566271811592) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 1044936280029069354) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 8486457120597125791768) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 981884782781349942) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 1130525562596212762) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567)) (node (node (lf 12819095703) (lf 112155286781980) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1008922871206674496) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 138002266783818) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 106507) (lf 98960341893127) (lf 106507) (lf 106507)) (node (lf 15637815463) (lf 1026915279751872556) (lf 15637815463) (lf 15637815463)) (node (lf 1495239061920055308) (lf 9150666042126304673878) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110620845065368920025317422) (lf 792716003695263766) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 1035911484024258584) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 8486484157588052852788) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 1130511268005314572) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 127555697705030) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715631349911) (lf 8634085116382599184408) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614297269) (lf 131948912050234) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701855) (lf 1130534359092019232) (lf 69825498701855) (lf 69825498701855)) (lf 3293455)) (node (node (lf 87046200935750735069642768) (lf 125351036977180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042021381) (lf 1026940568519524416) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 138001863344196) (lf 56631493189671) (lf 56631493189671)) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 1035945568885194780) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1117021358502264896) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 138004279394392) (lf 15638257893) (lf 15638257893))) (node (node (lf 253959) (lf 119852807749639) (lf 253959) (lf 253959)) (node (lf 58827831877675) (lf 981879285223211052) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138928) (lf 828755800662294560) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136316053) (lf 819738698957897752) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 1116992771199549494) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1130488178931875862) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 1071961172301512766) (lf 2056429) (lf 2056429))) (node (node (lf 10604470418) (lf 1053936877918584860) (lf 10604470418) (lf 10604470418)) (node (lf 434221) (lf 1026940568519524410) (lf 434221) (lf 434221)) (node (lf 53332287299617) (lf 1130517866820010022) (lf 53332287299617) (lf 53332287299617)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 1053968763756265500) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 9150666036628746534988) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 999873890375745544) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 1008923973335646294) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 98960341942324) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 1130484879457419272) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 679987) (lf 999900283486847014) (lf 679987) (lf 679987))) (node (node (lf 118208171548823) (lf 963853888912883736) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557072917) (lf 8633995060882726027318) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 1130491477735243802) (lf 53332287348761) (lf 53332287348761)) (lf 3187075)) (node (node (lf 4228112411) (lf 100059450884124) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608856825886) (lf 1117019159478976570) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6913040483) (lf 138001058758704) (lf 6913040483) (lf 6913040483)) (lf 3326257))) (node (node (node (lf 1237127) (lf 3892543495) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 918828887084318764) (lf 12282290339) (lf 12282290339)) (node (lf 129207314768067) (lf 981902374967394390) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 936849887495585812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 126452293746699) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 98964502741044) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1130531058946473992) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 999895880608448560) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346057) (lf 954846692342661144) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091751) (lf 1035927978309894198) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 1130494776672829472) (lf 14832853205) (lf 14832853205)) (lf 3227913)) (node (node (lf 1318945) (lf 123151745237020) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 1080980466318344256) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 138004280049768) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391821))) (node (node (node (lf 1155085) (lf 100064618348598) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 94566456229932) (lf 12416589989) (lf 12416589989)) (node (lf 121509793849485) (lf 8634085152666482901082) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192058063) (lf 999900282413105174) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 83571339657240) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 8486529193584326639668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 1130525561656688652) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 122058139484248) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715631349897) (lf 8486529178191163850776) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 1035940071326974010) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 138001058660388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162391)) (node (node (lf 123705863905425) (lf 136347495432220) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369543875) (lf 1117012562409111616) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777063) (lf 138002265882694) (lf 131407277777063) (lf 131407277777063)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 1080976068271767580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369609413) (lf 1080987063388209216) (lf 15369609413) (lf 15369609413)) (node (lf 1071984270166999206) (lf 138004682096710) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000834017453136398098442) (lf 4295442439) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589961) (lf 8634031084182186917932) (lf 12416589961) (lf 12416589961)) (node (lf 8117504253868195217548) (lf 8855473103149164445786) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317913796782) (lf 1071939182068809750) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004497941) (lf 8633850929201975492632) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446929) (lf 1080962875072053300) (lf 62126769446929) (lf 62126769446929)) (node (lf 1531272257522401300) (lf 1130493676355878932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1693419988264484952) (lf 882809985267433534) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269787) (lf 9150638986443679940632) (lf 1269787) (lf 1269787)) (node (lf 4228341787) (lf 1035944469373550650) (lf 4228341787) (lf 4228341787)) (node (lf 123710025162911) (lf 137999715860516) (lf 123710025162911) (lf 123710025162911)) (lf 3162395))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 1035947767908483100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 8043744298613848326220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145189) (lf 828743704423596040) (lf 16175145189) (lf 16175145189))) (node (node (lf 1302673) (lf 126450682822663) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 9150620983040286703660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 8855491124144743727206) (lf 14027448523) (lf 14027448523)) (node (lf 141303419363505) (lf 8560226086891635212320) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 954862087049461892) (lf 9150404799263056248856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691421747) (lf 981884780365217846) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 1130500273559961622) (lf 135804653068439) (lf 135804653068439)) (node (lf 1941725) (lf 127550328864838) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236557) (lf 98960341893148) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244511) (lf 119855223881786) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345490641) (lf 1130500274902138922) (lf 141302345490641) (lf 141302345490641)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 131949851967516) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174300739) (lf 8855401042256591503444) (lf 58829174300739) (lf 58829174300739)) (node (lf 9224444022773874507946) (lf 693631314334793740) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288473609) (lf 1035947770123173978) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 1053941275965210676) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948559) (lf 1130494775062216712) (lf 16174948559) (lf 16174948559)) (node (lf 2023651) (lf 8781505954281794551846) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 1080947480969347096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319124) (lf 954863185017077814) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769369) (lf 138001058578458) (lf 66526963769369) (lf 66526963769369)) (lf 3285391)) (node (node (lf 10805829787) (lf 1008906378532012060) (lf 10805829787) (lf 10805829787)) (node (lf 12819218590) (lf 131949851967546) (lf 12819218590) (lf 12819218590)) (node (lf 15772459235) (lf 1130517867491098672) (lf 15772459235) (lf 15772459235)) (lf 3244351))) (node (node (node (lf 1188959098322862084) (lf 123154362794012) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 1053936877918699564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173263995074) (lf 9150593984532266614870) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69826572574799) (lf 828750302432985110) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1543675923) (lf 819738698689249304) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 8855392017465150701620) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 1130491476795719692) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 936853188446388286) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573011789929414664) (lf 8855401009271242670104) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 116553870213178) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197329612) (lf 1130511269347491872) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3260685)) (node (node (lf 35736342732825) (lf 136347495383068) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 1026938369496236096) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041038983332) (lf 1130517868430622782) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 1026937269984591900) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 1080989262411497536) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1130531063375659082) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 126452897726522) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 828759099600830600) (lf 8486466138791496826924) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854109071898083468) (lf 1053962168028708954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1076488969238724782) (lf 1071939182068957206) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801187861) (lf 810731500105793560) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 963870381587251254) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098999269653364884) (lf 1130507970007253012) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284712) (lf 999903577189695550) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 50031738724379) (lf 819749693805658140) (lf 50031738724379) (lf 50031738724379)) (node (lf 532539) (lf 116556688949306) (lf 532539) (lf 532539)) (node (lf 1008928926708908190) (lf 1130496976098770982) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178785))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 1053965465221333020) (lf 15369281699) (lf 15369281699)) (node (lf 15638077577) (lf 8486529206778466173004) (lf 15638077577) (lf 15638077577)) (node (lf 16712081641) (lf 8191075019440519381000) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433735) (lf 131948912050183) (lf 1433735) (lf 1433735)) (node (lf 128654538801323) (lf 1053936879261270060) (lf 128654538801323) (lf 128654538801323)) (node (lf 16040714443) (lf 1080990362862747750) (lf 16040714443) (lf 16040714443)) (node (lf 9445818464107210014928) (lf 101166076330020) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47832447000599) (lf 963853888912834584) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 1053942375476887606) (lf 3691405331) (lf 3691405331)) (node (lf 135254360342678) (lf 137998776188950) (lf 135254360342678) (lf 135254360342678)) (node (lf 1720444884563640382) (lf 1071984262045827160) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888187405) (lf 981883680853491740) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148511) (lf 123153758814266) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564942032) (lf 138000118366250) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 819738704125280280) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137507) (lf 8264952087519248678956) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 8486511196778003169364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 855760900920426508) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 1035951068658057312) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 963869282075672628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 1130507969201946632) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056403) (lf 1071947978161979430) (lf 2056403) (lf 2056403))) (node (node (lf 7896026205551422750854) (lf 7896161310237346398232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 9150548930943806783542) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1130514567479771162) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3416479)) (node (node (lf 10671579287) (lf 1080963973643681820) (lf 10671579287) (lf 10671579287)) (node (lf 4362592289) (lf 1026932871938015296) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363)) (lf 3162439))) (node (node (node (lf 10268844169) (lf 94567060209708) (lf 10268844169) (lf 10268844169)) (node (lf 15637733541) (lf 954857684640202796) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921869) (lf 1035945570495938646) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 747680006213517334) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570256915) (lf 954846689523630104) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 8855401024664405458996) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 107764488273988) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 981868290106933272) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 125351036977210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 137999447425056) (lf 69825498701911) (lf 69825498701911)) (lf 3211535)) (node (node (lf 53328528744465) (lf 117653516058652) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021443) (lf 1117010363385823296) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1130534361105285182) (lf 57731273252903) (lf 57731273252903)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 116556688949276) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1117019159478976576) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 1130531063778312272) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253969) (lf 9060728890) (lf 253969) (lf 253969)) (node (lf 1044936280432230536) (lf 8486484153190006341676) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6376005711) (lf 1117015861346893920) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 1044919782925336602) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 8412526029114077249560) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 1035927976698921014) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 936853182003937342) (lf 2056427) (lf 2056427))) (node (node (lf 85232590831888008332066826) (lf 1008900880973791260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532533) (lf 1117010363385823290) (lf 532533) (lf 532533)) (node (lf 53332690018385) (lf 1130511269750145062) (lf 53332690018385) (lf 53332690018385)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 1053967664244621340) (lf 12148121765) (lf 12148121765)) (node (lf 15570862216) (lf 8855473095452583051340) (lf 15570862216) (lf 15570862216)) (node (lf 1925227) (lf 855758701897170952) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 8456241163) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 7822239241346715402292) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1117021358905032810) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464106941382832) (lf 1044925280483475492) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84023517546404981246148614) (lf 83571339903000) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388643) (lf 7896125297933001785398) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1130525562327777302) (lf 66526426882133) (lf 66526426882133)) (lf 17248952545)) (node (node (lf 2214846487) (lf 1053941275965161500) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672815) (lf 125352782102586) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564843680) (lf 1130525563669954602) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244337))) (node (node (node (lf 319495) (lf 1008889888475185176) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 819749694476828716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206375243971) (lf 8486484176279750525014) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676909) (lf 828750302298767380) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 1053968763756265483) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 1035926877187342388) (lf 3288719399) (lf 3288719399)) (node (lf 16174948497) (lf 1130517864806744072) (lf 16174948497) (lf 16174948497)) (node (lf 1728691) (lf 8781505956480817807402) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346069) (lf 8634031073187070640152) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578662) (lf 1008906380545622070) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 1130531060154433562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3383707)) (node (node (lf 14966579351) (lf 116553870163996) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1026937269984591936) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 138002669437008) (lf 57731139018789) (lf 57731139018789)) (lf 3293511))) (node (node (node (lf 221195) (lf 98965106720820) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 1035922479140831276) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082885) (lf 1080981566769725526) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332567638062) (lf 855785094336987158) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161191059) (lf 1053925882802176024) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 8855419039062914973748) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 137998105100300) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 111063023157322) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 8855446045267516456984) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 136347495432250) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 1130494776941264932) (lf 69825364451415) (lf 69825364451415)) (lf 3326223)) (node (node (lf 87046201075363972919820304) (lf 126450682822684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953868503918561476612) (lf 1035947767908483136) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808136231) (lf 1130525565414785092) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1053959967663112220) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 128651317035072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 138004682096728) (lf 16175145191) (lf 16175145191))) (node (node (lf 385055) (lf 119855827861568) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 8486529189186280128556) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1035953267077333092) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792259289136) (lf 7010555469509138186272) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 117110136283269) (lf 819738699360550936) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833297) (lf 100064014319670) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907527) (lf 1130491477466808342) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056413) (lf 8781650082664010203198) (lf 2056413) (lf 2056413))) (node (node (lf 14631026843) (lf 1080958476085461020) (lf 14631026843) (lf 14631026843)) (node (lf 434205) (lf 1035947767908483130) (lf 434205) (lf 434205)) (node (lf 1585320401457315920) (lf 137999850078246) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 1080990361923141660) (lf 15369412773) (lf 15369412773)) (node (lf 50033081294923) (lf 8265105231896812109908) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630361895557480490) (lf 999873890375893000) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 1008923970718318603) (lf 2214731789) (lf 2214731789)) (node (lf 3288703013) (lf 963869282075623476) (lf 3288703013) (lf 3288703013)) (node (lf 101553901350691461298487312) (lf 1130485978969063432) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1666396739890462770) (lf 1044936279760633894) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782161559) (lf 981868287690801176) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387137825643986964) (lf 918834387998048310) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882073) (lf 1130493676758532122) (lf 66526426882073) (lf 66526426882073)) (lf 3195139)) (node (node (lf 6375596059) (lf 100059853537308) (lf 6375596059) (lf 6375596059)) (node (lf 96114251527134608588390430) (lf 126452293746746) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181475939) (lf 1130507971886301232) (lf 7181475939) (lf 7181475939)) (lf 3391797))) (node (node (node (lf 1368199) (lf 9060171804) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 954857684640153644) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226456770) (lf 8412724221582542372950) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69826572574827) (lf 101165002588180) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879587985) (lf 128651317035019) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 8486421107193269551156) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1130534357481406472) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1044931877553242160) (lf 2007253) (lf 2007253))) (node (node (lf 18143619751945) (lf 8043744270026546003992) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091735) (lf 1053942376819408950) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853197) (lf 1130496975696117792) (lf 14832853197) (lf 14832853197)) (lf 3293449)) (node (node (lf 18144022470681) (lf 125351036928028) (lf 18144022470681) (lf 18144022470681)) (node (lf 6644359235) (lf 1117009263874179136) (lf 6644359235) (lf 6644359235)) (node (lf 9003074085041039229124) (lf 138004682702958) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178833))) (node (node (node (lf 42334217805837) (lf 100059853537291) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879620745) (lf 8043699245025388494892) (lf 11879620745) (lf 11879620745)) (node (lf 121510062301381) (lf 9150593986731289870426) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058031) (lf 1044936278686892054) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 774702703086764056) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8855464075059188760628) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1130534357749841932) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 127555697705048) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 8634103130781108699160) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622837) (lf 1053954470104891450) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 1130507971080994852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227927)) (node (node (lf 88521290481808) (lf 8456241180) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747289283) (lf 119855223881792) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 138002668585030) (lf 131407143526567) (lf 131407143526567)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (node (lf 123156108083344) (lf 112158642372636) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758931077) (lf 123153758814272) (lf 13758931077) (lf 13758931077)) (node (lf 1108013067185963174) (lf 1130517869235929162) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 112711552835717) (lf 4295442443) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637881009) (lf 9150539918246993887276) (lf 15637881009) (lf 15637881009)) (node (lf 8707800064226900869260) (lf 1035947769519194202) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855513644349823500462) (lf 8191291199919214952470) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 774702707247513624) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 100059853570102) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 1130494775867523092) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161192) (lf 882809986475393086) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50029859676187) (lf 1053925884144992280) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840811) (lf 1053958868151468090) (lf 3959840811) (lf 3959840811)) (node (lf 122610245099679) (lf 1130525563267301412) (lf 122610245099679) (lf 122610245099679)) (lf 3195163))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 10773348927599370608674) (lf 119855223881756) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15638077637) (lf 8486466156383682871372) (lf 15638077637) (lf 15638077637)) (node (lf 16175145189) (lf 828744803935240200) (lf 16175145189) (lf 16175145189))) (node (node (lf 1433745) (lf 126452897726528) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 1035922480751755308) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 9150639029324633423974) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 999887084515426336) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087250813060) (lf 819738703521300504) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959857203) (lf 1008906378532094006) (lf 3959857203) (lf 3959857203)) (node (lf 135254830145746) (lf 138001058545686) (lf 135254830145746) (lf 135254830145746)) (node (lf 1153058959936815324) (lf 130849266401350) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 2214830107) (lf 918833285130780700) (lf 2214830107) (lf 2214830107)) (node (lf 69823350956091) (lf 1026943867054456890) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025113761) (lf 138001058709546) (lf 123710025113761) (lf 123710025113761)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 136347898544156) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 9150548947436481200212) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 720652912099065868) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 119855223881735) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 1080962874132086836) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206733) (lf 1130496974085505032) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 999890383050162214) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 1116976278525181976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 8043744286519220420662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 10805829783) (lf 1026920777309929500) (lf 10805829783) (lf 10805829783)) (node (lf 105015575691422) (lf 136347898544186) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 138000521166896) (lf 15369789635) (lf 15369789635)) (lf 3277119))) (node (node (node (lf 1188963496369373188) (lf 125351036682251) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879637157) (lf 1080958476085575724) (lf 11879637157) (lf 11879637157)) (node (lf 1053962173398212802) (lf 1008923972731666518) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69826438324327) (lf 720658409657204758) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 83566776254488) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8043744285419708792884) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 1130493675819008012) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 104465953390654) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421454856) (lf 9150548914451132366872) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925142) (lf 117653516058682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 137999447277600) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 53328528777241) (lf 8456192028) (lf 53328528777241) (lf 53328528777241)) (node (lf 1017928978064244931) (lf 1035945568885194816) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1892455) (lf 138001460691006) (lf 1892455) (lf 1892455)) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1035944469373550620) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 125352782102592) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 1130534361910591562) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112161729937549) (lf 128649974464519) (lf 112161729937549) (lf 112161729937549)) (node (lf 1044936280432230564) (lf 8634040091381441675308) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1695823) (lf 9150666044325327929434) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 8560289131788860375062) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 7822230218754297856024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 981884780365168694) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098995421161226388) (lf 1130511268542185492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360888) (lf 1071961172301365310) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738740763) (lf 94561892663324) (lf 50031738740763) (lf 50031738740763)) (node (lf 483381) (lf 981902372551442490) (lf 483381) (lf 483381)) (node (lf 1008928926440472734) (lf 1130500274633703462) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211553))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 1080987063388209180) (lf 99517413499043) (lf 99517413499043)) (node (lf 15570960580) (lf 8855464088253328293964) (lf 15570960580) (lf 15570960580)) (node (lf 16712081641) (lf 8191102041038283653128) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695879) (lf 131950455947328) (lf 1695879) (lf 1695879)) (node (lf 128654404575394) (lf 1080958477025542188) (lf 128654404575394) (lf 128654404575394)) (node (lf 16040845519) (lf 1117019159881777254) (lf 16040845519) (lf 16040845519)) (node (lf 9445818464107210014896) (lf 7231979450987862016036) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 47832446984211) (lf 1008889885857628184) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282405043) (lf 1080963973643763766) (lf 12282405043) (lf 12282405043)) (node (lf 135254830145686) (lf 1130514567211335702) (lf 135254830145686) (lf 135254830145686)) (lf 1720444884563509310)) (node (node (lf 2214830101) (lf 1008905279020367900) (lf 2214830101) (lf 2214830101)) (node (lf 69823216705591) (lf 1035953265466703930) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714698912) (lf 1130514568553513002) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309867))) (node (node (node (lf 13221798021) (lf 83571943931928) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 8486313016404165951532) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 9150593983432754987092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 1044912086343942156) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 1080987064931844192) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 981883680853590068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 1130511267736879112) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 101166478983210) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 8265096191712208519192) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 963870384271835190) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 1130517866014703642) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023)) (node (node (lf 12819095707) (lf 100064014286876) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 112158642372672) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 138001461477438) (lf 15504007331) (lf 15504007331)) (lf 3211591))) (node (node (node (lf 1187977) (lf 94562295316491) (lf 1187977) (lf 1187977)) (node (lf 12416589991) (lf 963864884029161516) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 8855491115348650704982) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 747680007421476886) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 963853888912588824) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 963869284760207412) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 138001058463756) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 12348751942) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 8412724187497681911832) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 126450682822714) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001951) (lf 1130525562998865952) (lf 53332690001951) (lf 53332690001951)) (lf 3244303)) (node (node (lf 53330676293657) (lf 119852807749660) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 117656200593472) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365639) (lf 138001863196740) (lf 61029808365639) (lf 61029808365639)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 1008923970718318620) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 126452293746752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361844068098150) (lf 1130534362313244752) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 385041) (lf 116557292929088) (lf 385041) (lf 385041)) (node (lf 1044936280432214152) (lf 8634058105779951190060) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449747535) (lf 8634112179761805312100) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 738678305724858400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 8486313005409049673752) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686383) (lf 1053942375476838454) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 1130525562193559572) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056411) (lf 999903577189843006) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897477251082) (lf 1026915279751708700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532525) (lf 117656200593466) (lf 532525) (lf 532525)) (node (lf 53332690018337) (lf 137999849930790) (lf 53332690018337) (lf 53332690018337)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 1080989262411497500) (lf 11611185285) (lf 11611185285)) (node (lf 15570960520) (lf 9150621000632472748108) (lf 15570960520) (lf 15570960520)) (node (lf 61030076604459) (lf 8191210127429340741640) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927837191354318982) (lf 963886877550231636) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 7896026217641687826484) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192721) (lf 1117024657439916144) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818463007429755056) (lf 1071946878650351652) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84023517546408279781031942) (lf 918817891968090136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 8043699250522946633782) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 1130531059885998102) (lf 48934106603545) (lf 48934106603545)) (lf 141303889133792)) (node (node (lf 4228128799) (lf 1080962874132037660) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672799) (lf 1053968763756265530) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214430625952) (lf 1130531061228175402) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3260721))) (node (node (node (lf 581639) (lf 98959536390151) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 819749698637578284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314784459) (lf 8634058128869695373398) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 720657310145576980) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715081) (lf 1080990361923141643) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1053941275965259828) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966672) (lf 137997836812296) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9224480056518695862450) (lf 101166881636400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619768329) (lf 8855392002071987912728) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 1026920779055136822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 1130534358689366042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178761)) (node (node (lf 14966841503) (lf 117653516009500) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1035944469373550656) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 16845832280) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342663))) (node (node (node (lf 352267) (lf 98960341893131) (lf 352267) (lf 352267)) (node (lf 15637880999) (lf 1053936877918748716) (lf 15637880999) (lf 15637880999)) (node (lf 114912724082829) (lf 1117010363788755030) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332299202606) (lf 101165136658454) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 1080947480969052184) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 981883683269722164) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1130514566540247052) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 1044946176573243466) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349909) (lf 9150593950447406153752) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622839) (lf 8456241210) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451407) (lf 1130496975964553252) (lf 69825364451407) (lf 69825364451407)) (lf 3195157)) (node (node (lf 87046201075363972919787536) (lf 128649974513692) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931139) (lf 1053962166686400576) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 1130531062973005892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 1080981565829988380) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 131949851967552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 1130531064717836382) (lf 16175145191) (lf 16175145191))) (node (node (lf 647199) (lf 123154362794048) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 8855464070661142249516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8855491123045232099428) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074449) (lf 8560081971703559094304) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 810731505810817156) (lf 7822239225953552613400) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686353) (lf 918834384642506806) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1130493676490096662) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105589) (lf 999906875724726340) (lf 2105589) (lf 2105589))) (node (node (lf 14631002258) (lf 1116987273641295900) (lf 14631002258) (lf 14631002258)) (node (lf 368669) (lf 1053962166686400570) (lf 368669) (lf 368669)) (node (lf 1585320401457315872) (lf 1130525563401519142) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 126452293746716) (lf 15369281669) (lf 15369281669)) (node (lf 58829174317131) (lf 8412679184486756958292) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411765419) (lf 1044909887320686600) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 1008905279020417076) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 1130488177992351752) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056437) (lf 7231979452087373643814) (lf 2056437) (lf 2056437))) (node (node (lf 118208171532435) (lf 1026904284635594776) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740181) (lf 7896161326730020814902) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769429) (lf 1130494776270176282) (lf 66526963769429) (lf 66526963769429)) (lf 3219847)) (node (node (lf 4228112407) (lf 918834384642424860) (lf 4228112407) (lf 4228112407)) (node (lf 96114251522628260181950494) (lf 1080992560946430010) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 1130511270421233712) (lf 7181492323) (lf 7181492323)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3892543499) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 963864884029112364) (lf 12282355879) (lf 12282355879)) (node (lf 981897982156300482) (lf 8486511197877514797142) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856929871) (lf 999900282278887444) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027071633) (lf 131949851967495) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 8855355988668131672116) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1130484879725854732) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 1071953475720118320) (lf 2007221) (lf 2007221))) (node (node (lf 48929945329673) (lf 8265105198911463276568) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107859607) (lf 1080963974583681078) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1130500274231050272) (lf 15101305045) (lf 15101305045)) (lf 3178765)) (node (node (lf 35736342749209) (lf 126450682773532) (lf 35736342749209) (lf 35736342749209)) (node (lf 13624713411) (lf 116556688949312) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 1130511271360757822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211601))) (node (node (node (lf 80999653353768227677749252) (lf 963870384875814966) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 9150503889449974857772) (lf 12416491657) (lf 12416491657)) (node (lf 114912724033677) (lf 1008926171754922074) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994831) (lf 8191210135125922136086) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 7822194189957278826520) (lf 1220629) (lf 1220629)) (node (lf 35737416605713) (lf 1026919679543509044) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531272257522516036) (lf 1130485979774369812) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 130854232637528) (lf 16577650871) (lf 16577650871))) (node (node (lf 828746454143238280) (lf 8634112137980363456536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 112158642372666) (lf 16711622809) (lf 16711622809)) (node (lf 105785658223678075989245982) (lf 137999715713060) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277079)) (node (node (lf 1008894837821472912) (lf 963882476215304220) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840311491) (lf 1026943867054456896) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 16845045830) (lf 135805726941351) (lf 135805726941351)) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 963886874261880860) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 1035953265466703936) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365787996326) (lf 138002265997386) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 94567664820356) (lf 119855827861562) (lf 94567664820356) (lf 94567664820356)) (node (lf 15637815433) (lf 8043744281021662281772) (lf 15637815433) (lf 15637815433)) (node (lf 8707854109071898132620) (lf 8855491117547673960538) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080995317913600174) (lf 999881586957287446) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 46732801155093) (lf 6715425574329711493144) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678124) (lf 918834384642457654) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121510330671253) (lf 1130496974890811412) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161176) (lf 8781532989073698357310) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 32437539397651) (lf 1080947481909264408) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959775259) (lf 1080980466318344250) (lf 3959775259) (lf 3959775259)) (node (lf 1008928926708973774) (lf 1130531060825522212) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244315))) (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185315) (lf 1026943867054456860) (lf 11611185315) (lf 11611185315)) (node (lf 14027366537) (lf 8855401037858544992332) (lf 14027366537) (lf 14027366537)) (node (lf 16712016101) (lf 8191029983444245594120) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695889) (lf 126450682822667) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 8855491092258906521644) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 1053968765098475622) (lf 16040730831) (lf 16040730831)) (node (lf 141303419314353) (lf 1044923081460219936) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 83567179153432) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1026920777310011446) (lf 3959873587) (lf 3959873587)) (node (lf 122060220809366) (lf 1130507970141470742) (lf 122060220809366) (lf 122060220809366)) (node (lf 69826438225983) (lf 1071984262045827142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 954862082686615580) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 1035951066443415610) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890896033) (lf 1130507971483648042) (lf 123709890896033) (lf 123709890896033)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 810742495222071340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 963886876946251860) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726093) (lf 855785093665898508) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288604689) (lf 119855828156506) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 918833285130879028) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948557) (lf 1130500272620437512) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 999890383050309670) (lf 2023603) (lf 2023603))) (node (node (lf 7896026202252887867526) (lf 83571339952152) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098977826827436180) (lf 8486466144289054965814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 1130511268944838682) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 12819112095) (lf 1035927976698888220) (lf 12819112095) (lf 12819112095)) (node (lf 105015575691422) (lf 963882476215304256) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 1130525564072607792) (lf 15369789603) (lf 15369789603)) (lf 3350935))) (node (node (node (lf 1188963496839159814) (lf 126450682527755) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416508069) (lf 1116987273641410604) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 8486529212276024311894) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 8191075027137100775446) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812127763) (lf 83567178907672) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8265105214304626065460) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1130494775330652172) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 999903583229689918) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573015638421438472) (lf 963853891597418520) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076626847213796245654) (lf 119852807749690) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 1130514567882424352) (lf 53332690034775) (lf 53332690034775)) (lf 3326221)) (node (node (lf 53330676293661) (lf 112155286831132) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1053959967663112256) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1130525565012131902) (lf 61029942616135) (lf 61029942616135)) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3342697) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 1053958868151468060) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 1053968763756265536) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 138002668650576) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 128649974464523) (lf 139275) (lf 139275)) (node (lf 1044931881714614408) (lf 963864886713696300) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 1080983765792981082) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 8781695096670051434518) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190675) (lf 7896017195049270280216) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661712) (lf 1008906378532044854) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9003002017000365523092) (lf 137998641971220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933496) (lf 909831584239665214) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738707987) (lf 94562295316508) (lf 50031738707987) (lf 50031738707987)) (node (lf 483373) (lf 1008923970718318650) (lf 483373) (lf 483373)) (node (lf 1004422578034032798) (lf 138001058676774) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 123153758814236) (lf 125905692565667) (lf 125905692565667)) (node (lf 13960249480) (lf 9150611993433217990732) (lf 13960249480) (lf 13960249480)) (node (lf 1974505) (lf 855785093397463048) (lf 1974505) (lf 1974505))) (node (node (lf 1433759) (lf 136348502523968) (lf 1433759) (lf 1433759)) (node (lf 128654538793122) (lf 1116987274044571692) (lf 128654538793122) (lf 128654538793122)) (node (lf 1071978771065200842) (lf 9150666053121420951658) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8892402629997261095088) (lf 855774095059959844) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84022336846697872777953286) (lf 1035911484024504344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 1116992771199598646) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951382) (lf 1130517865746268182) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249018097)) (node (node (lf 1302559) (lf 1026919677798285340) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 1053967664244621370) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564941984) (lf 1130517867088445482) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178801))) (node (node (node (lf 73735) (lf 954846692946640920) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 8855247897879028072492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 8855473099850629562452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 828744804740546580) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1008905279020466228) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 137997836664840) (lf 16175079633) (lf 16175079633)) (node (lf 1859795) (lf 999900283755282474) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 8412670144302153367576) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 8486484158687564480566) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 137999044771866) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3514795)) (node (node (lf 14966579355) (lf 4295442460) (lf 14966579355) (lf 14966579355)) (node (lf 4362477601) (lf 963886874261880896) (lf 4362477601) (lf 4362477601)) (node (lf 8634112179769926238370) (lf 16845832262) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975))) (node (node (node (lf 1253513) (lf 1008900883591462956) (lf 1253513) (lf 1253513)) (node (lf 11879637129) (lf 1008900880973955116) (lf 11879637129) (lf 11879637129)) (node (lf 1495237412451287052) (lf 1053959969005453398) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438291535) (lf 8191102048734865047574) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 1026904284635299864) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 8265123228703135580212) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1130507969470382092) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 122058139484230) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929289) (lf 8486511163792654336024) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 128649974513722) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701903) (lf 1130531060557086752) (lf 69825498701903) (lf 69825498701903)) (lf 3260687)) (node (node (lf 87045020344130017658339344) (lf 123151745286172) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505150469) (lf 1008926169741606976) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808365607) (lf 1130517868833275972) (lf 61029808365607) (lf 61029808365607)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1026938369496236060) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 1080992560946430016) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257893) (lf 138003608223832) (lf 15638257893) (lf 15638257893))) (node (node (lf 647185) (lf 117656804573248) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 9150566939844758159404) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8855473108646722584676) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662138960) (lf 8560036935707285307424) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108257235077) (lf 8855247886883911794712) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686289) (lf 1080963973643714614) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 1130534358286712852) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105595) (lf 1044939574134636606) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957989897410068490) (lf 1035922479140667420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532509) (lf 1008926169741606970) (lf 532509) (lf 532509)) (node (lf 53332689952801) (lf 1130514568285077542) (lf 53332689952801) (lf 53332689952801)) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 125352782102556) (lf 15369347237) (lf 15369347237)) (node (lf 127557309071496) (lf 1035940072937799756) (lf 127557309071496) (lf 127557309071496)) (node (lf 1630363545429098570) (lf 8781505937789120135176) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 1008922873824018516) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 8412535051706494795828) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 1130480481410842632) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 101166210547750) (lf 811091) (lf 811091))) (node (node (lf 100615582834835) (lf 954846689523925016) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 8486421108292781178934) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1130534358420930582) (lf 66526963769431) (lf 66526963769431)) (lf 3162371)) (node (node (lf 2080595991) (lf 98964502642716) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 1080990361923141690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (lf 3309873))) (node (node (node (lf 1122439) (lf 98965106622492) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 94562295431212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 9150566962934502342742) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 855785094202769428) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 126452897923174) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 1080962874132135988) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1130525561388253192) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 855780692129726512) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233367) (lf 9150539907251877609496) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512780695877238806) (lf 8634112154473037873206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 1130493677161185312) (lf 15101305051) (lf 15101305051)) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 119852807700508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 1053958868151468096) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 138003608961118) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195211))) (node (node (node (lf 614411) (lf 1008905281637974068) (lf 614411) (lf 614411)) (node (lf 15637733513) (lf 1080958476085624876) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 8486511200076538052698) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090855) (lf 101165136805910) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 1116976278524887064) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 1008905281033994292) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1130517865075179532) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 114361558040656) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094446217) (lf 1008889887871205400) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297241) (lf 981896874993221690) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364418639) (lf 1130500274499485732) (lf 69825364418639) (lf 69825364418639)) (lf 3227925)) (node (node (lf 123705863954585) (lf 131948912050204) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295802051) (lf 1080983764853276736) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 1130534361507938372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 117656200593436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504384708614) (lf 136347898544192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 1130534363252768862) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 125353386082368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 8634112148975479734316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1053967665586847844) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074417) (lf 8781442900588476366880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954846693886673028) (lf 7896026202248525037592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1080961229026328720) (lf 954863182198341686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105581) (lf 1044942872669519940) (lf 2105581) (lf 2105581))) (node (node (lf 119857371898002) (lf 819754091852234780) (lf 119857371898002) (lf 119857371898002)) (node (lf 1564735) (lf 1080983764853276730) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 1130531060959739942) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 1117021358502264860) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 8486466160781729382484) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234498250) (lf 1071931485487562760) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957261) (lf 117656804900950) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 1026919677798334516) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595533) (lf 1130491476527284232) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007219) (lf 855775194571587622) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 1035911484024553496) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 8634031089679745056822) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 1130496975293464602) (lf 53332287332377) (lf 53332287332377)) (lf 3227907)) (node (node (lf 6375596055) (lf 954863182198259740) (lf 6375596055) (lf 6375596055)) (node (lf 12819284142) (lf 1117021358502264890) (lf 12819284142) (lf 12819284142)) (node (lf 7181459523) (lf 138000521019440) (lf 7181459523) (lf 7181459523)) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 4295196679) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 981879282807029804) (lf 15503581351) (lf 15503581351)) (node (lf 1053955576194228418) (lf 8634085150467459645526) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856929839) (lf 1044936278552674324) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14027202705) (lf 774702701744455704) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 8412670159695316156468) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 1130485979237498892) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 104465953243198) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233353) (lf 8486466127796380549144) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 1116992771602710582) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 138001058627616) (lf 15101305037) (lf 15101305037)) (lf 3195149)) (node (node (lf 53328528793625) (lf 128649974464540) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161584323) (lf 981902372551442496) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 138001460543550) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244369))) (node (node (node (lf 81000833945388945089052676) (lf 1008906381149601846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637880997) (lf 7896161321232462676012) (lf 15637880997) (lf 15637880997)) (node (lf 121510062301325) (lf 8634103167064992415834) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411994799) (lf 999881586957139990) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 15944596496403) (lf 8043555118842196099096) (lf 15944596496403) (lf 15944596496403)) (node (lf 62126769446957) (lf 8855473082258443518004) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522515988) (lf 1130488178797658132) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1117028512710705334) (lf 1044957171689521246) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 828750302635278472) (lf 8855473066865280729112) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1116994424628740248) (lf 963886874261880890) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123710025195735) (lf 1130514568150859812) (lf 123710025195735) (lf 123710025195735)) (lf 3293463)) (node (node (lf 123156108132504) (lf 1008918473160097820) (lf 123156108132504) (lf 123156108132504)) (node (lf 125908377182403) (lf 1035951066443415616) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996386) (lf 138003608223814) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p42018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c1798da1077e1e0c04c82c51b960b0c6db820d05a20d2c5438f949f7309f46ed4f6f90721e6a3c1ccfb01323edc7d48d71017601c438c87831b6e0b2c7dd81d503a2073470f8d371aaa068c7b781551f713dbe02888211f223dbc04f82d904ca36827ddc0991f4e3eda7dcc27b19b51e0e67d80991f6e3ea46b880bb1f220ba403882b10e2a1c4c15f82af1b12008401280331e8635540d1807d0eba1ce43c183c3016207540e884651c3e34dc70680e70a8e064a7dbc7190e260b2416682ef1f613ed605180a507853ece1668fb184260aba7d2c1c70e2a3e942c745a988ce1c5423b84751c0637dc70a805509220f4c7d68e1f0952162c2c785910a2616a27d7c8390f953eb624880550376027c3b4876d0e721d043ed87cf096e159c20d4fab90761daa7d4c1c71f4f0ba41e140998132376a7b7c0e700a23dba54bc09f15521e2a52ec715033502667ce8db7152e1d4c6b880991b960efc1a5835b06b234dc6d08051041a0b6413c8283049e362466d879b005e03040aa87390eaa017a3a9c1c7078502667ce8db701320acc6c482b719f6011416887151ae23e4413e8cdb010e028c3a9819b06960d6c1ac8d551a6e3684073820d14b93e0e073809f1edf1da43b5876d0e721cf43a0878b0f0a1dec0f881930ace04c27a1c1cd100d2abe3a0875900cd2a5e0528f9d1b6e02641748dcb0566362415b8cfb151f01140434a8780a6093c3cd87390eaa030c7c88a5d02aa000c02f4a5d80a605540978905849e23fe3be881d0f410e16097805f0ef220e43aa4099877e3e0c38a8385153224141e182f3077e02647ce8db70d9a1b041cf8d3706ce3e9c1ba83730dd22a5c47f872b1e7a3ce2482c7150d961b040ea81d11c3e34dc701852f0a3a2a1a1c2c3bf1f063e746db8a5d151e0f0c17983bf0e262aac5348099070a3dbc36686c11a6e0d9c7d3837506da0dcc26e8aaf14a224143718f39064a3d0c4158fa390822092547c6cb0d8207540e88e1f1a6e380c297851d151d3e1623a846094bb3e147d180990e2a34dc52e8e1f078602cc177858f1b6e144c7d3cfa70c4f0384073862694bb34dc7d180990e2a15cc52e85471aaa067c7ce80e11b6e3e9e02883bf07860d2c16782f3026a36843bf820d049e1d1c3d14a5d8ae615947d187150e261b2c3608e0d1f3a14bc6db8a5d070e35540cf802308ca3e9605983c29f471b2c36080a303aa07440e681c71c3e35546b88573150a14bc4c84fa19086204e41e88129f3f1e8c04f87470ee13e3e38a8f8e9f3b1c4c7cdc2ef05553e667a68e1e9f2f0d6c1df4099835e02641e14f91835e1c540d881b31f213e4e106824e813306bc04d80990e2a02cc17982ef1f2636846db8e1f041a163c28983bf0696093c3d087430efa3e5c6aa819f01c203d40778d371a2e04cc0a98e1a9f2f06dc7cacf831a6d0e161c283be9f271c540df81bb1f2334dc6aa8f8f81ea067a7c6c3051f17027c7c4c7af155320e43b44aa381960c143d787390ed2027c2488e02950b06840d18d1719f629f60218086904312747014753814602941e3474d8e9a20823a5c6df0e563cf43814385873e1d4c1c24627900e35521c2c7150e263e2453e86270c2e2a145548aaf152e299c55184db0dce16f439588430e96204c4138639070a1aea53ec7190e2e1c5438986c90d821af42ed870b08060fe45548a9714fa118c2208e0c8ea73e0c3a94f898e361b2c35e84070a11201e38a819e8ea73e1c6d08e1b0d961b24360839f1a6e1d4c71086010a56201c28c8e02900f2a2c2f58e028ea734dc70d87130d961b043058f411556185c55285bd0dc21c144158753100e17d428c852b151d3d0636f8f409f0f0d646ed4f85877e3e0e1ad8dda8783131435543bf878202bc1df4f818e260bdc34580b107851efe36d84010ac214223a8c7510f7d3dfe36b861f0e153df627f8f7b8fd21c1c3a7c74f10693dd67ba883e9ef307942ce4f778dbe1cb23ddc83d0f753dce36e8f729eeb1d4c41587069ee70cb41a14f7183aa0f0c059858c9edf29841c58a709edb1b7c3834215842a009a7b5c6eb0e591ef642087bc9ed301bc21a4f6782560d523c0c74f0f013d9636b862b0e151fae42087ea9ec71b542e7c0210046173a61cc6f10a7204ac28f4c338b361fde41788310fed30be26c84fc985b30b4617860d0c2630d2617cc390c1e30ca616cc2f185a184461547118e621c427b0c3091ebf1e6c41c87ae9ebb1f4410bc81d0ef9085610a82170da93d6e06a81c502de07ea7acc48f097515162a28f4d1e9d08162af848a83ff081405181fe9eaf19543924f55815e08027a9c71317813d4606d831e8b53106c25b85a78f96162641c87da8a5b1b0429485888a4f14b436285268b4716a42d387248b43168c2d087249e9f33442a38cd697231b7411d85e28b131c4c5c8424587ba09122c3c5890162161a7a6c1c90b4a12942c5424588e6128c22e4231848a08c40134f4b84320aa27a4c7050bae3d1e41687ff907a1ffa7a2c55f0e49152e220854a9e8716ec35d44c18982134405a4f418e0a3cfe3958f3d90563cee420883e9e731b8c29d87069e6f1b943834f359e6a0e2c1cb89e09e6b27dc1c88b7094ef0e5c1ce8a769e6727dc1ca899a9e6313a427580269e5f197432f809e9e373c6c78585f31d813cb610c82ed04c515262b384dd0a91) (ReplayFast.packedGroup 6 0x400c7df8da3041a325466380c11aba29747cc8d41049e039c3d087430efa04bc0a681fa992b2ab43c1813320063efc6ec80b71b7200f46c68da3041a400417080530e321c5c36486c10d7a0a2413e86ad0c0237246bb85dd058e17a404582510f3e1d0440d8c951b861a3c5508671200b0a645db4c958e2611f423a8dbd1b82174c31a8c94a007348c6ec80b70126023c099878320022ab46c682e1015e02c40ea81cd038e371c6a08d5d01ce03240608dc3198e4024801827d1b9217a480250098d9a1b041b383bea00b00f402987190e2635dc10482510f3a1e8c39e87470e761f4c802802507a20abc00982c70076022c23e8dbca00b1c5438984651b8236fc7e3c3d70a3a108a6ecc78320022ab46c682e100a61c4c6ec80af035e07440e681c71a8201cc04f876d0e821e7c6dc90031b9217a41288207041a0abc6d14dd9955a36343c190091f7e368c1e180b31bb23f1c8024dd9841a0b840298dd9201f0944806c5f31b7d37667c78d4120020b8402987150f3e1e8c3a087470eda1f4c04f8dd9037635746e38f4d02a6370a805c5f308394026389807300ea35046d1880705de401e01082aea00b40041708053013e1db43a0879f1f323f52801c27f0512400a7eac0530e26093c7c982071b460bbc1574fc794ba3f52099c133077d37660d881b31a823e3c6914133955a36347db8f9d1b460834675878320020b8402986c90d820d2c127879f0e821db46ec86090265376603881af038e027c05d8d5c826737646e18d8d1f6e3e746d1820d05c2014c1a5824f0f421d0c3be879f0e821db4675807120021c5436686cb0d8204cc04f80bb017235746638f4d1f8e371c1b38d2304fa0a246bb8dc9057217a46e285290a2e2a2a800c49f1b7d3f1e67580710e2a3d346e384a1013e02e47ad8cc69f4b12842518dc11b7e3e0e31a83d70a8e113a099c71502663e3c6a081bb0362371c7a68d5c9bb336347db8f9d1b46083417080530696093c3d087430efa1e7c3a0876d19d601c405f8495013e06bc0998f8f1a8206ec6e3805300e21254170879f0e821db405f809f035e1e8c3a387d30f3a1cf43eb8153095237046df863508d60f5c2254153892a014c38a858f0a2636fc2f98420826706bc1a58d8d00a6348c7ea81b3037e201c6ae8dc701c203bc7d28d090a2604cc0a98dc4955b0bcc6ec81af07852a9e3898aa1155a2a9a6ecc78320023e0c17987531bb12ab63328aac9bb30bcc1ac83bf07860d2c1af81d5039a36e416e807519da0adc05e8dd71a4a1284028809f0ed21ce43d783090d223f1c13b8dd8a00735746bb8cc71f9a348a800cf831f6e3e747e04fff8ef604ba7fec0e101ce3d0c69f4ffb80be000c0974fe5819612547f24fe39fc6027a7f3cfe7092a334a7fcc07d060a3fde3af8ff390761ec27c1cf8304ce3e0c1798f870f063e540d781d503a207340e383bf069609a46928ff31b713fd67f5809e9fe73f647e34217842e027a7f8c8290ef53fbe3898c1d182e19946084fed8c361ab27f5c77b1fd320a43b64fc79992014416b80c31abe350c7e3815501ce085e3b78217025d3f9e16b8fd719a63f9604f86931fc71dc418587b78e8e1eda7f0c1b7037634ca7efc00708393f7616b8f8d00a23f6e02a8d2a9fb301cc03a8d3e9faf032c0618cd29f070bcc7c183c29fa33f447e982b31fab35040db8d229fa734fc0db8d209fa334740db8d3a9f2335e41598da49f071c641798f87058e1e0c05181af03aa07440e681c71f8201d416e8f911aee347469d8d571b0a031c2508fcf1f0605546bc827319813f3e0d080870086340a7c8c78305e63e1c7e082dd00ea071c0e881d5035e3e446ae8d231b8e12847e68fcf198d3e0e0288f829f9f09cc6dc4fcd80a200bc06081551f97017c7e2c09f15532aa43aa4f918f060bcc7c38fc10416071c0e681d103aa06bc0588719058e0acc1ac8fc50e2a1c4c04880c701963e446b48f851acd3f2628e81349f8b0b7403a8fc50f5e1ce43b48fc79a4a375c02884a1013d3f1616e87150e260c243498d251ba601447c88f851ba13f061ac8da49f230b7403a87150e26126c31a8a95053e1ea439e876b013e031c69c85471ad93e1e3898219055d1e0e7c380988c4f1794211435986b20efa04cc62701321c643c181af1f2235c47d482c71f7f0bbc1e147839b423efc6e582e91f820f0c04c8783058236dc16c807500a6075470f88211f87027c3b687410f3e3ee27e0cfbf1b963ea46b880c119b63e9c0e883bf0d9a1b0414183669f7f189c6c48da10412026438c871305f60b1c17782af00423d0c6aa80731f7e3ef406387531ae13efe1778713055e00747da848d104202d40ea8e1e9f7b0b4c029809f0eda1d041df879f0696093a313c78301320b0c1628db71b9601d41688627035e07540e881c71c3e34dc6b8882100a2031c04f876d0e821e7c7c38da11f733e4c7ccc34b077d3e1e7c383be9f2b0bcc1e14a878e2a2a8c7c68e1510423e62313cfbd029a1e0c52e8d55077e0d2c7dc8cdb009e02641628dcb058636dc1688a870e721de43cd8f931b420d7c69b8627036e04ba543cfbd029a0efc3c18099058a372c7dc8cdb0186013c5438d710d9a1b043aa805f1f2a00b468b83c302ea0bcc1b34fbd950e35c47ddcfb503f53e56027814d02d2017c0168d16950f2a1c7dc8cda950f)) (q (ReplayFast.packedGroup 6 0xa645e14fc380a61c543898c87177a06347e14c7f86963e4a2f6c1d11f1e024455687830bda2b0e69e85f31a9117b63c1903903a202440478aad073e31fc2f647fd8e2a031c0658d591e9a36622f6cf8f1fb218d481f8d950bda179c6ec8d9f0c6a126c16b87190e261ff415a83871912298c5e08739058e08cc33087af15860e4c18347fd8e321c5438987fd04420acc1638a94a07f1c6438b87150e26151c6458661190e40f631786ac99131da43d3829f0542082c0c68d73013e0a040618cc298ff1e0c81c81d11f1e3f6404782b520791ff638c87170e2a1c4c6458661190e1ab43168625191231fc2eb8f771e761ff281ec20d00a618d416b8fb9853e1ea439e879d1f713e8e35d8fa30ff940ee1c38b9ca07302443c18aad1b1640de2f98daaa06b198432c8c8aa067034c547503180ea014c1068153205f0a7c3ce902d90761ea27f4cfe90f3d40ae0698086a00b1c4c8028ca2a03b196c642501b9b2e33440a980c31ec12a963898a9f154a196c5534fdf8362068c04f807f1f2f1da441c875c9c33011c0454df5807a021a3a3c7131776196c5da444d8e2a320c5db818b14750246048901b1f2e4072099c02b204e018c128875500221ce43e5841c812307447c780911f6e3e747ec8aad0d821b243048783011e0b5c38a8713026611346fa8747094611842638e19056e2a7c552865b154138666ec8ce719e632dc0a9849f204d37d60378df4889b1c5406380c3017a338c65b8f4d089904ce09980cb017a33da048caad0d821b2430481d11f1e023c3c180911c323f647ef902b1fae04ca815c747192b128c64a474785ae1c5438990230e8e031c0618cbf197a33442a286351901408e24d849f1bf11d1e6ec87150e261d1c6ca8d491bf2054c31a879f176a32043a0818d20451d1e81581530f46409c3a38cd10fa63e92815c7150e2634f46cb863507ae2ed4640841d031a40a63ea8749813e1d243b950278f361e8c39c87470eaa1f4c1234fdf955a38646ec86c10d9218240e88f8f0f06023c16b8d8b1b56331424f80c31fbe034c81380b3192a36b41eb841d0f961f4c39c87470eaa1e8c031800504a1409e0e88f8f1a7e3f6402c83c7016a0d2c25282551b661e7c0dd90258e82408e3b6809e9fbf1c6438b86b11b0538660e8871305de0aac1e382c306b60a2a6c1cfd705ae1c547ec8d3f1b5636bc662849f0d26320c5db818d189f027c3b4876d0e721d043aa87cf048f3f7c0314091955a1b04364860903a23e3c3c1808f0e321c5c066806f012237d46c186b1048e313c70c5021813e10743b6901f90521f3a80ec2ef1b49406e0e883c29c331c4c7cb828d1b4a0bbc6f8c2c30555313e037897f0e361b2c35e8289085218c42848ca9189e15046ea42479bb2074402c82d70e261b2c36086931bf636bc24f82ef048e0abc29280210289360e03781d1011e2ab43c187190e2e1c4c21584270d5a360c3488db505de0aac1e382c306b60a326c1c6c10e2e1af4385871b0d96142438c86c90bb61c4c4bf8c97189e32a42a08db11c3237c417782ab0ba60b0c6c14df59bb21b04364860905ae1c6c38c87170d961af4099842b084e1ab4284870b1bea1a444bf9019189e32a43d785410e72366c3cd81529beb37647008df51b3e127c1e98153083a403e3d187f50fa504ce03a8dd90d821b2430482d70e321c5c3588133201e054c3cd879f0e721d043d7876d20321a4c6fd8d4d1c22127c0dd809ea0331c4c6518bb705320c22807c07505ae1c4c6cc8d3d1b3a125434981bb19462edc04f82990ee21edc1844dd980a601546ca413380ea0b5c38a8713026612543498ca319062edc14c83090f5e1ce43b4879b013e054c0c68d3c82671c546cc8dfb02a6127c80c4091819a2ab436086c90c1207443c1808f05ae1c540488097018e032c0998dd9201e36646fd815320331e8c3a387d3083a10841eb85131c0a12a42c7500f8e321c5c38a8713085612947a686ad192a35bc6b386910c6a328a6ecc1d100b21c5412384a51e9a02d41778d5a848f074402c8daf1b3237ec17783c7016a0d2c25482551c0a1e8c1eb87470fa61072099c0cb01220b5c389844d1bb204cc1238daf1b320bbc7c2c2511c1f081c157424780de00f40e880590e321b3436586c90d821af421584270bb614940a4814506960d6c01080ed04aa0a341a18d8b0586091a6ecc7131b66384417782ab1f2e10ac161828c889b11343a1cf971bad113604882d70266054c7cb8d8e82a7083412841338196025c04887a30e8e1f4c0998f971b9d04ce20e842107a6145470784271be1023e55687831b1a014c17090010266376404780b70e8607447df8da3041a3e142268dc302a6371c80682510f461d1c3e98dbf084214546e2415383a20b8402981530fa61d1c3d1900e82a740040298153095236fc6e090178be63e961eb841c889b00f410681d11f1e35041708fa50f3a1e8c39e8747089a1f4c6e39015894a40040298715192a3704809c58f0a2636fc808c5f320070f5c2114fa585c2014c12885e9085637227c2cd8d03a23efc6d1820d1f1e350405b808f05c2014c38a8cc7018203146ae8dc31f2e3d341458dc7008a113439e879d201d113680087a90fae3e9464a8dc10c6a151c14f844d0562119c0454c958e2a1c4c7c247439bb202dc0498783155a363417080531a46) (q (ReplayFast.packedGroup 6 0xc040488783011e0b5c55687190e2e1b24360860911a600d46bf8d7d19822a5424f85f30e7a1ac46c08693204e18a4318825104aa325c654820f06a23d2239eccc11afa014c64a813319c900d63c1808f0602014c16b8aad041200d46688fc3204637e4061873c806b08243c1808f0122234c55686c10d92182483185ef0e321c5c38a8713006a17cc32c8665199e261c35884b1094611d42328071057a008c54c8f431585261e38c898702aa35943a982ef058e36ac1598aa6806b023c54a8209155a1b04364860900a61e0c16b82510f361ce43aa8035199e00bc02f81591bf92a5606180bd1fae325465b40358f06127c3cd87390f5e1d7404787150e26409c54f8c950946091465b8461199a01c415e803515292a7e3c1808f05ae1c6438b86b119a61a4c184901905623e746624a9588ce0202469c05305ae347465d8d2b0412030c24f85f30e7b409c12845ef860202443c1808f05ae2ab436686c1077e0d9c46985ef1a3e414413f8d2b1a3a17cc15990308bdf2ab404780910602234c14b80750d821b341df836706961e0c38c87150e261b240288fbd0c121cf465185ef04fe1d4c1638d7301660acc2328a9f00462a547dccf431a79328e38c87170d5a3ee239ecaad0d821b243c1808f06020efc1a586cd01220d9c46980510c120a5c03a82d7041a3e4c3ce873d0f520a7c1598ca30bde0a2413f81c71afa330452e849f01863f4482e4ca38e321c5c38986ad20ca413c17f8e010be6328a7dec07505ae1c6438b87130d921b046cb820d1f261e7439e87a9053e0acc6bf827f0d5a18048278e0a91a71e0c389905311a636b46cb82ef055e1d4c1e182071ace06bc0ea81cd018e38246a584a100e63ef2469c051077e0d2c3c182d70e2a1c4c36486c10c12410405982ef08ca362c6d58023093e17cc7a18c0f11a609547e9879f0e821db440d809f060619c2820c7130e2a1b2c36083c301620754232852f004a0abc8208d8aa0a71c543898d2d1a42413617782af078600940588464a08336ac6d985f30a3a31a223ac7150e26118467984751bf53ee638990408bdf01d40488783011e0b5c55685ef1a3e356481c8c19893e36522f7c08f051217b413f807501221e0c16b8aad1f720acc68e905f036635f424f905c8bdb031c0618cbe8603414c2f69057041a1e0c31a904d00a6126c03b808f05ae1c6438b8713077e0d2c1ba8f930f3a1e7c39e87410f52206c14f82b305fa0c0460c8c1b182e19c436f86ad0c4a17bc2f48f491811414e3c190570c6a414c82685ed093601dc04782d7155a41740d781b71f720acc833827f14ba34ea833c7190e2e1c4c36486c10d5a180483282ff194617a452e8d52a0cb1c4c6078fef0cc2306a82fd05f04fe355a7dcc20d00a63ee2831c373077d417e38c87170e261b2436086ad0c02413c6b7505d841a3ef282bd053209a17b40298783093601dc04782d720ae3e7482e905f1ab606cc04f876d0e821e7c8308cc5051209f46da8d750bd20824128506180a606cc04f876d0e821e7c3b487390eaa3f340aa8d7500be09fc0028db50bd2094282fd04d038e1d4c05283bf06e607ea82ecf9d016e031c06580c3017a356c6d78cc519d2071c0bc803d0116416e2628202a0b3073452e5057a09a17b40298783093601dc048808f05ae1c641589057058e09fc13e8db5198a1a440618f8b035e29747e95057a0a641342f68783093601dc0478aad0e321c5c38986c90d820bbc15787530042081c7a190551f7a031c0618d39197e0a2435686011ade1a442f4844ca0ab06cc0db8d38a0a741342f68783093601dc048808f155a1c4c8298d2105de0abc3a98021040e346c7a180c71a3206c47de505380ee0b5c38c8713052e18d41069051051209fc65d8d1d058e030c1599031053e2aac33087a91fe60c22828c7190e2e1c4c36486c10d5a180469a904f8d2217a4651504d955a0244804504b8a2e3152824c2b319c917b655685ed1b1d411e016805e8bdb1e0c556808f012217b46c586350e321c4c823827f058e35cc1598a63071629d2823c7190e2e1c4c36486c10d5a1804820cd9f0d222ef41c58feea07306cc144827f19863f346b945ed9a3e014424d807705ae1c4c17782ab055e0ac401082271e8635cc69e81b70ea640246ac80c71f9a330c7c582890d22367a048caad0f06074404885ed05de0f1c1ad8dcf0be6363a7e1cd970be637e22f6c09103a23e3c3c1808f05ae2ab438c87170e2a1c4c7ec90390bda2b0c7e18d971bb2365424f9043152a196433290410d623254251824519ce11846c982b7006a119c1848ff79fee0202820c715191e2f0c14c818d1f173e2c1844a95955a023c82187831b2a179c6cf90411529410e06580bd1913366464a8ce6952b1e0c55687130e2a365424f8dd9011e0b5c38c871720860c243d7873919122a546438fb7208b32543585043856635cc13f8d8ea0831c4c34986611b3232547db8ce7056e2aaa7e1c783155a07447c780910bda2b0c81c8fd91f8540fe13f8dd09f871e0c2f9820d00a6023c16b8df91f863ee454cc7830be6023c38a86670cb219948208c951f6e33cc54c8a69017a40fa820c08f0e321c5c38a86b11bf6323c5e180cb207f06347de4fc38f0617cc2f48e01011e0b5c38c871705660adc6be8cf3050232543588dfb1fae12543498fc30cca) (ReplayFast.packedGroup 6 0x9e483c83a31a8a1c4c7c3888f11b72aac531488f8e320b1c1338d428cdf2d6c5b743a39a7a09e46a08c9f1a8a0b5483c87190e26329c3378d3907463d4c531888f16de0e9c58a8f611a861e7c1b988290f560a8469f82af04260b34260c0cf03f50e8e3378d39194e327c65880591a7a09e46a08d4520f21b343608b5b06c60dcc1d180b70196080c2608d4c87472d6c1a5805305aa1c4c7c083a507463d843d1879b0fea20e43b887af06121a347fe88db013d3ff6389848d016a1a1c06e8d55092a35327b0c0530e263d827c0c0530e260c143d988290f3e3d867c9824f1c1e34fa337cc9f1a7a014c13c8d411a8a0b5483c8713036a0f340638b6f1152306c1828f8d075a1ecc24688290f3e09547db866f1aa9329e64f8cb1194e071469c4cb19a7a351436686c10e2634641b5834f16b62c52653c1af1a7a014c13c8d41193e351416a90790e2a1b343608713079a031c5b788a917ea306c5ad8f8d06d615d40e98d50993f09e483c8713209e00d482c8d411ffa34f402982d3077e0f0c7c0834b0162071c2f286871a72095434680c71ec1260e3cf824e9207099c1634279a0f2327c827907d20f2327c1df9079193e3ea469c904f0d7a1b3436486c10e321c4c1e181d11a32329c1b3906304f20a0c1428375197a354c2ee815512f6240c4c183190c262602653d04f078607546a881d11a3206bc7d48d3904ca09bc80c8f871a7632f43c18d3f1fb2128416e8fcc993f41c435e86cd0d921b0438c871320ee3514840831916b641fc1d28cb121060d8c132827104c2354c2ee8ca70c1a327a841c6bd0d921c643898279050a0dd46a985dd1966184c64f507fa0e241dc6a2908116b60c4418c86cd0d82420c1308363050a41fc6a950838e261a0c8328d54a10341dc6a290710e262aae55583a514e941de83886cd0d823e3c83b826d06d642045adc71316b60e841d68c1a96b71c4c5ad83a51655420683b828520e237a41c5907f8e261b2435e82790e320a142ee826d0d8229d46048319182e18343028c0ea0ef3e3c36686c106ca41c438990771656306c1d68dcca0ef1b34360836520e21c4c6e683a507422d6a838c6cd0d821c4c7a98a6306320c445de8b6f20e241fc7c7908106ca41da840c713177a3d4c35e86cd0d921b0438c826d04f20a141b585dd162a2ebc1d38de90c1a18145da507f9ea61af436487190e2635141d38b151a8609e414283751aa617745df8613175d41c61e181cd20e141f60e683c2a0e3350c7d48d39209e1c4c831828306b641c44985079871e41e283dc3a7162941e6389839516dd41de58a83a71b9941d6186868d0d0141ce3468682a0e334640aa8cbca0df1ba42b5872ca0db3734133826d1af60acc6dd506b88ea3782834cde1093637aa833c713055a0aac01080af100d41860188062a0bf070c52e505d8c1e3d2282bc0c9013e077c25b4f8f83963e3a82ac71520a1414e38a802d1a164146077819ca09f0bdc826c2e90069412617b83c294fb033c53e4f778e260bdc253869d0d0d20fe420883f1eed1dd63ba883b0ead411e69f86351a953d3e7a78cbca0871c5438b87190e263d3425686b50d0d3ede36486c10e263eda820c4a7016940e616882d31b1540de6ec8d8b1b56095412785eb041236d41408d74a06300140314ffd85f6406401a4fc980a236cc6d58ffd037e3f2280dc3d7002540661df82611f01401617d8713006a0bdc1e180b10d161a1c30e8fd104c20efa7e9c051198a05540334fd18d921b043024fbd893a36521adc1d106b60f1a7ddc0cd1be93ee60518a7c99ff3ee467f8cdd0342338267fc1ab034633fa7dccd011a72069c6714fb78d161a1c7d5c61d0c093d0e0bc80d503f5380682a8d190362346a6c3c1af1ab606c40d98d3f1f1e3482666c09f1f561ea2469c8d3209233a2651c4751a5600ac553c15500bd2a9638a871308c211d4233802b00fd2a7e10685f304ad2a660298f93206e095254ac8290f3d261e6908d07198a054409748d5818602f465b48d3857a0adc6ba47418f1e17be414875886a3014c82343018c6a365a048c051013e3fac09a408f81c2039c7dc4035955a1e0c38a87130d921b0404782d701220c0401a8d971a3e410c02886091b2a127c80483511b1601d41df834b0bde35640e38753016611940118f431a7a06dc073809f0eda1d043bd81350a2614742c78d9c8bdf01d424f805105ae1c6438b81b320721ab46cf86910bce40147c5403581222ab401a9008841f032c04f403580a617bc18080910f06023c16b8aad0e321c5c36486c120c600d413f827d0d5a18041078d2d19a2382c34885e912fe05546b3875305de36b4802901a841f09f413f8739041e2a947db8233192a1cf45db838d15fd1cf634986911c25083e39c8351152a0b5c10786910e8e0a646da47398bd217cc700420fa0c632ac46a90050cd6331469090611ab6071c7dd40358bde0c040478aad0f061c6438b86c90d8200d43568601041e35fc6c383510d2217a41638d75200a2a92107c6c90d7a1c642ee828f041e0d4416387390d2219646da82b315491ce655382b3057a36ac6748db50be6033401e8c970116174c23b8da886a31c54389904c841f082402982d70e323f0c705820f04a22a94348879b058e1ce417787af0ea60c240638d66841f0ac41598f9d1b5900d6144860b00a6)))) (q (q (ReplayFast.packedGroup 6 0x13c38a871305b63f346b384651aca436e1e890d98a3a106a868c51d1729432e83f90bf030609e40e181cd035e01dc86586351b4e356c1718da504ce3f346ba50cb869642fc02790cb21a217947e38d7d04ce373a86bcd8904ce376a868c0b1015e02a438982630d1608446c450cb80ee41fc85f81c3039a06bc05880af0e264344345807720fe013c2f28fc71bbe35948658daaa1a337ac6b88db721970b6c7e650bf90f6060c13c81c3039e07347c781af009e347c68d8d271a6641fc06090bb1a4201d416d809f0ed21db441c88290eaa1f3c85f834b219634b431a82471a6d432e05880af0152013c38a871308ca34ac01283d104c6179420e50bf9f1e073c69990bb039a349c43d8d1f20fe348416d81c31a3603040d7804f00ea027c3b7881d0f8a1db441487cf0ed220e43aa82471a6e1c9c1dd83cd1a4a09b46914247816202bc02787130d1617941238d2aa173165c25e4881816202bc38985f90d1521ee0e181cf039a3e3c0d780af009e42e44408d1b1a4e34cc06082df217621ec85f809f0eda20a43cf8ffb815e1c4c7c9824f1c1e348243dcf8f039a220469382df0386346c06090b90d9a1b04124836b030609e40278d23079a21ec83b4881838601744408ffb018217b46ae4ffba172070c7c781af0e2a434416f83851ad605548288d0091ff02bc3898f93049e383c6ad4385809e2d743fa87a3049e00340028384910342e40e181cf035e02bc027871321a20b7c47f88811ada05545ae87f50f463e4c1278e0f1b652d76027875b0efe3fea47fd0d105be42e40e181af015e013c06080b919c6415484d8d011ab605440718f9311fe04ba440d0d105be42e40d780b1015e013c3898881103a1dbc3d0824f04aa00242f2809f0d16295625088209103434416f90b91f1e073436686c104920dac0c18279038606bc05880af009e1c4c86590d71102295418c868716ba35c432c8f2f1fd33fa412a4a559636419c52a82991ab5435e3608249038602c405786c90e261c9c6b890d58d161a1c869c69f0c09434685c81cd038606bc027871520a6358406081552183017c3aa88390ef24302867cd6f0d3e35c2866c71516a20e9458650cb8efa4312864c09f07761dbc40e87c4a18f356c15f8d56a18b06bc027871502aa430609780e1033942e685c818304f2070c0e68f8f009e346c69380c105be430485883cd20ee22141d688b2a0ef3e3c0e18d1b039a349c1e681cf1a6642ec0d780af013e3e343b482b11072419c3d78d21061a0a64346907716e9430e6978fe51a6d43067c781cf1a6642ec0e68d2705be070c68d80c1035e013c05790bf013e1da441c875520aa33f4016815b00bd42fe03a80711a4242f684d8cdea177127469550b983860734027834f20a63584060815500be1d5441c8779216942de1578021033942d60e681c31ac205540e78de7035e013c82a8d0b01c604c428e8ddea167126404f50b19b760d3c69150af911e2dba856c771053a42ae3fa87aca1531c4c6bb8fb11b4542968528d54857f084c15f50a78f9e106a852c3891b6d428e2328dc0a1430b946c5509f8ee6108484ec7c70fa9426e38982c105554266389848d1832368417590978d3e1a1a7cbcf97013d42563b5809ea123027c84884b6a127027c25e90918b121da23bac02d009e03040d080610eea0432847c0c120be356283ecda3071236ea15fc713057e0ab26b5c15120f934c66b58d309a07013c05c908e99bb00ac0168d0319ba0b14684508f80fa0184846c5ef0ec1422e073812ea11301d414e5087a05e027a842c6790d921b042ff5083859a0b2c840c2e5055d41fe38982189fe3013c06081b303de04bc7f8878ea0fb056c68d47678f8e1d9a547c7f50ec90b1606882c5151d1d263a487e28433086417682aea0f71eb400990798fea1d1283bcf8f0e2602c40e7868720e334cc3938d36a0b31b04365852495532aa40304a97952e07ca817c81d0edd35ae6b58d1b02be32ea6b5c15902ae32fa698cd311ad6055466a4fe58d4a1a1a7c3c4db0a823df23a7c74f0fd1327e3fb859c91531b7c38247ef907a1fba417c831105d21263b8809e8fdb35147c78d268fcb1fb43fd8848874720f43f242798e2a1c4c83c8279193e0e8c7c788a91b76349c028905f1ac2031c0d98a5d015e02c40e78de71fca369c1578f87004a084c6c884651af60b4c6f0807709323e2c7e68dcd0d1a332c34382891bd61a446f44fe5818e1c4c03a82d11fca37ac343868d1f16406624e8dde9fcb12847f24ffd88ca37827f2c2d100ea031c04f8f8b0ed63734348883b1bd21ea413a829f041a36427c0c7170e321c4c05a86870d16034c7a9c61d0d6932c66e6869104ea37a2653c2891bd12d6e1338dcc92070abc6d348a99f1e22a433786cd0d821c641b5836504ba3e1c13382c711b522a636686c10e32236c447836b06ca09747c38902911f1c4c45443a3993e1c4c6a283a3111e22a65ad907b1ea5223e64f8d45074619be389866e87470e8c13c8d41193e351416a90790e260d2c12e8d3d00a6223c1788d55194e34e40da83cd018e22a47c6849f1a91329e6aa8d4105aa1c543898ca70792306c1d887271aa23d346a688a91fc9329e6aa8d410e2a1c5c38c87131ea61c9c6a88f4d1a9a1ac4555c6931779236e38988da911f014c69f8fd9041a40bc7c943a3993e) (q (ReplayFast.packedGroup 6 0x30416f83848ec71ed40ec8127025a075c1298155018206bc057804f1a7a3644073908b0ec63fc43bd8ce7034220a468287c31f72423c6c582db10f70e241db47b583b2049c09681d704a621ec69e8d91034a1ed2847c2b1009e426c1618d8d1ae60b54017830500be3f162f787b28f6b1d8c673812d1a7a094c0aa80c1035e02bc027871303de1e1c3c883a9071220746c587b50556426c15883051b191d8e0968d3d00e6094c0aa80c1035e02bc0278713034607bc3c38791071220746c5876305560ac4015807c8f0f039c0398787032121ee096834f1a8a01cc48180c1024e06bc051804f211e378c84c8029005600bc0188cef1af637740438089058a0ac423b90b11bc20b4c2478f8c84a705540608127025a06bc051804f04a60d2c1df887b069e35140398903211e378c84c8029005600bc0188cef1af6377404482c508ee42c46f082d3091e3f140335099825a351407381d9024e075c0aa80c1035e013c38d87150e2e01843aa88390ef204c428985b50b0d423e0968d4501ce01cc0ec812703ae055406081af0162013c38a8713213201843aa88390e6e1de4009813107a2144c23285871bc216448475099814600a4015803119de40e46ee508f825a351403980c1035e013c03087550eb220e441487370f1e004c0f883d5211e3772481c0af0e26081c1068902a11f028c0d081a31a1633bc021903988fa02223c6c04f00cd1e1e38a87870f0a20a441d877b0f1a04c47ffc1f116bb144c2c8858690f7094c1a583bf1b220e841d3812d1a7a0764051871b0e2e27940d081a303ce34146738bab0086022426285b484a70554060812d035e013c0e18d3d00e6422c3bc877d107220743aa876f04a6027c43d8d73155300bc02f487b8182028c027805f005200ac67382c5010e36341619038883f00ac5544253816202bc36486c10e2630647de8da11b3a1a2c0ea8d91079a363484c860483870554060812d035e3fd40e18d4104a634ec15f841f1a7d094e0aa80c1025a06bc05880af009e1c4c104838516ba0b843fa8d550f46094a0e1c1af1fea070c0aa80c1009e422c3bc88390eaa21ec675802b00bd3fd60aa80c105a60e1243dc04f02aa06bc845877d103a1e843bc88390eaa030405880af0e2621ec1c2805f05c200140178aa704a7094c6b5c5e50d152aa60d1807c954f36dc15f8d8890f705540d780c1083f0b641c241cd8d16372a0e1c04f02aa06bc0e1908b0ef220e43aa877d103a1e840aa80c1035e02c4057804f0e260e1402f82d305b20b84002802f2152094c84d85e50d1636da0e1c155018204b40d780af070a0b4c16c8d41213634fa096c0af0e2a1c4c0e7887b025a423c6ce412da17e070c0e78f8f016202bc38a871320fe107c0e6812d09321284249849d10421a1c6fd88bba1ba37e20e6c71b0d821c5c365807500e201dc6ad8ce91b5a36ac64a851d0a5e16c46d78597117504b620f907f025a42fc0e181cf039a3e3c0d7804f154e369c6ad80c102aa35ac04f876d155220a40018ffe9ad741fc6ad80b1015e1c6c36087170e261b2c17182d51b6e368c34386a50b6236bc2978dab0b2e147463283af171d2aa685f81c320fe356c0aa80c115512a9e85f81c31f1e2a9c6b581551f992a9e553812d217e07340d7804f2182000c829812f05b63fd2860caa7025a42fc0d7804f0e2a4302553c1c300ba03042f680b9154e357285ac2db05a236ea554c04f15513f3682a8d00954f060c13c81c3016202bc38980c1018a35a46718c9521ca359a20fd07f025a42fc0e181cf039a06bc0278de71ada36cc060807505b6107c04f876d10521dec862441f839e02c438a871321e242d4704412da17e21ec0e181cf039a06bc05880af0152013c38a871306962a9c6ce8de71ada41fc06081551b66375c03a82db04ce3614017820b1f9a017c3aa88390f961cdc8788e0908ca37fc01283d104c6004c2f2812d083d43c624b8dfea1df387c875c6351c112a9e43d80af0e2a1c4c553908fa11e42dc6c5508f90f643ac7de90bf038635640aa81cd1b22423c0d7804f00ea0b6c7e550eb805a415468250cb80620182553c0b10e2a1c4c5538499093a37e485ac46500460672553d0bf0386073402790cb0f9620e43aa90b5005e43ac5538d60a1d742d401790cb0f9620e43aa907f217e070c02790eb1ab62a9e0608aa6a1db0b8c6db50eba1961f3c414876d038606bc027805d00ea0b6c876809f018217b41368d5ca1cb18d47f28d70a16b432c3e788290eda070c0e681af009e42d413390e11af6355c03a82db21d542d686587cf10521db483f81c3039a06bc6d290b500ea43b46bd50b5a17e41fc6d290cb0fa220743be87cf10521db41a581c3035e02bc054821104c6099413590e51ba201dc85a90ed809e0b6c6af90eb8182027a874d07f0d1a36ac6df8d651bbe0b6c06190e7879a0c32872c0b1015e1b2436087130bfe1a1c38b87190d6a02c438a871321bb131c23050cb869642fc05880af0152013c38a87132196437486d821104ce098c6e885e508ca373c871c3d10839436e058804f0e2a1c4c6bf846521b635f2870d07f1b4a099c6ba50dda17e013c0e6834b2196189c83f80b10e2a1c4c86e8dad1b56437e86d84648c4f02c405780a90e2a1c4c6f084651bbe00941e8851d0c4e098a86ec075219642fc0e181af0162) (ReplayFast.packedGroup 6 0xb4c18c8d2299473e7c12847658002023c69990bb1a3e094c0968d1900e606bc05880af009e1c4c16c87651a6e1a2c34385e504a21e8c3fa8771013e2fd606180c51a461a9469747658002347c16c808f1a6642ec0968d190e2a1c4c3b28d2d0f43151c3c4c63520751d96129812d1a3201cc0d780b1009e1c54389846108ca34ac233802300360f441ee85f31a5200c420e87cb0f9a1f3c41c883b10521f2439d876d07e6004c04f84f701ca030467e8d1b1a4a05d408f43b7816202bc3899096811f00040e98d1f03aa349c0e48d1b0d9a1b041b580b1015e1b24389808f079a223c3bc8d23076e34941e68d2304a604b468c807305be03040d780b1009e1d943d187f50ee21d6c04f8445092a127c6518d2c8ecb0b7c12885e9050a34d2047c00103a6347c12981d51a4e0b7c05880af009e1c4c04782510bca1a2c69b83bb8be634aa129c0af0e26081c10682af1a41023e027800103a60754693812d1a32347c0e48d1b0182023c03982df0d9a1b041b581af016202bc38987a30f361fd441c87710f5e094c858830d0cde1a3479786871a6d094e0e980010392346c060812d1a3201cc68f81d51a4e0b7c0d7804f0f461fd43b8809f0f3e20a43e187ab0eca02c405786c90d821c4c1298d21041a0e241dc82a30cd60ede86a8d3684a704b40e98d1900e6072468d80c1015e1c4c155909b0562107c66f408f80e60b7c0d780b1015e1c543898ffb0f461e6c3cf87f5107220a43b887af0f86027c1db83891a420abc1558025056211941828d2d1a46126c24790c280031b343608127011e094c3c48bf5073e0dac1dd834f000234c480487a0951f00bc0314a87893e35923d0cdc70ec62a3c58243bb811e094c3c48bf5069e049c36686c1073e0dac00082df009e030c1dd87a11a622a1c70f4d31869e34c40004a8780e60b7c3898a871b660e2458d90e516292a1e0d780b1015e1c5438982af0556009415884651f1a126c70447a1809e0b7c1a780c307760004039812d035e02bc3d08f9d150e1c9c25090c8950f1c4c54390a51ebf0ac415543bb816202bc389868b0d0e17943468f5f04a9000616f812d035e02c4057871320c63d843d1879b0f3e1fd441c88290ee21d6c3d787c307761c9c6aa86870d1a00046a080c3061900060588713015e1a1c09681af009e1a946a680c50926027c0008062a0133e743b1818b13753e7638a900916192fd60968f9d1a8a023c1298903024e02bc862908f0f12013c8668bf51bd6434c85880c321f1434e0588713015e1a1c34586c90d82434a5facdcd025a35140398903024e06bc057804f0e2a1c4c17084a121f642c487e82510f461fd43b887d3013e43dc05c8de119de151c84d8bf50c6a369a87ec5e9050a37a287dc2e1009e030c04f87690eda20e441487af0f3e0c34128868d0cb2179483250f985a602c405787130d161a1c2f2868d04a23d7e7af830c9f3b02bc047812d0ea63e7469c4aa9855e356a3c4c08f025a02bc55490c50f1235143a98d38a18b07240ea8d608f1302bc093808f1552423c12980b10e263e74866878905a60b6417090c5216143d600380628f13240c073804f21ea09443d187f50fa643dc6f085470f1143de05887150e2611946ef83d10a3a127421150f5816202bc38985e50d1637ac2f98dde8f1301cc0d7878921e70e5c0c94827907a209c35d50cd920606bc02790cd049e1e8c3fa877f211605646f250cd816202bc38982d305b20b846dd90c59b4e37ac86282aa9f3b094c04780b1015e1c4c3a983bf06961e8416982d905c235746ad8d711f3a431618c86868f43013c09381af00ba1e82847cde70ea635b2554c253011e049c096804f0d9a1b041cf82df069e0dac866888f1552418c0398d31218a371c06190e5211e2c6a872c1af016202bc87282550f461fd43b8809f0cd63edc70f50e5816202bc38990e4a18b0d3c16f81af016202bc0278713151e2c6c86287f50f460954872c5e50cca1a2c70f50c5809e1dfc84581591c2d2a3e03982df015e013c3898389031636cc15782ab2136081c1588cf9049e02e4015807d151e1e8a698c34f05be049c0d7804f00ba07243d0cd310f42422a860c20d071242fe158829c8f431df440e87a111fd418e6a881c91a712aa61a790cd024e1b043658565217e418c1d28aa8a0c704b483185171a9d418e2b281270d821b2c83149839052260a85fd0cd20120e94847c18b1399418e2948b4ca013159409386c10d962c6c554c5730a522c2a129c08f024e04b405880af0e2a1b3436087130d9634f46ac875303920dac6c88d9d04a61de42a38d9708ca365429780250a3a0abc6c5838916160e9c5ca47798e2a43341d083a71745094e0478d590392367405781270ea6364436686c106d604b469e80b10e2a1c4c1298d8b055e00942328d970a8e1d8e38a8b2317f60eb45b34253811e35640e48d9d015e049c3a98d91025a34f438a86c10d960e245ba8b670ae614bc5b241c38a8e2fea047c76303aa094c0e18d9d011e05540608127035e013c80480670eaa1d6441c88290ef21e3c0988aa903e92abe55787b29feb0ac47dc4aa98e2a159c2b5906312d5070e7cc81c28f6b013c554476384a60554060812d035e013c3da87631fea423c6a28dbb01ce422c7f88779034620e4677875500c20b140178d7aa11f06bc3da876302aa))) (q (ReplayFast.packedGroup 6 0x379c0e98d27061205545574253879a0e2452b408f800202c438a87170e321c4c04784a109321274410888111761ad2047c68d025a000483f8fd9035e013c38b8719011e2ab4356824720fe09ac0e1408f825a000483f8fd9035e013c0478247013e070c3b488390f5e439c5ad4247a16a0b546d341c3813e3e2c3b488390f5e439c6d382b31af5023e00083590002074483f83bf0696023c1688da4811f04b4000907f1fb206bc027809f0ed21db441c88290eaa1f3c3bd824702aa422c6a14001825a06bc05880af009e1c4c047825303a207140e186870d1a22cc0008d3d1ab236446ce8fbd00e6030404f876910721ebc1db90e71b190ede12981c500023564060812d1a7a01cc45981af009e023c6ce8fbd013e1da441c87db01621c4c05781c30d0e1a3435290b91b31000605787130386094c0e2808f009e00041db8d6d0182434c6e383cd21f2081c10682af1b650ede45980b1015e1c4c0e1868b0bca094c0e2812d035e013c38a83b71a72030485d90c3055e00941038465194601dc6a550c39fb234fc85ec20d194542ee24e8d48876f22cc05880af0e26070c34585e50d0e094c0e281af009e01cc1db87491552328c24e8d649553030c0628d5d0d4a35a23a4c0af0e26081c1068aa8876f02c4057871303861a2c36486c1076e182c30243b7818201cc00088b301621c4c05781c30d0e1a340d7804f21a61d241db8f89813e0f346c9cf8906191d260578713093a36fc1e690f9040e08341578daa876f04b40e183b700e6094c0e2865701621c4c0578687217622cc0d7804f0e92364a1dbcd41076e354a85dd0cf1ab9364e0588713015e070c343868d21a6372434e90b91b85240e1c48b96800322cc05880af0e26070c34585e504a607140e8808f000206bc02787ed1ac2240c6f380730182406465148b381621c4c05781c30d0e094c0e888b305be0b4c16c8da70eca36ea459c0b10e2602bc0e1868704a607446c882db05aa362c6c6876586320aaa0e1c25303a2070c20fc41f05c20b8c6c8441f9b420b7c6f541c38eca094c0e281d1011e04b40d780af009e1c4c0e18da11aaa35c46f58e1f104201cc04f876910721d5420f8db7055e084c3d0ca8f1b11107e0968d5500e606bc0278821013e1dac41d87a90f0a02c405187150e260e24106829d05622a140c88195001e000c2a38e0d08c2380c2338fdf19f632547d68e1483871d9412981d1011e04b40e18d9d1bce354420f8db307121e8424f8dfe8f43107c6d9820d025a354403981af0162013c38a8713013e1dac3b6883b10521ea43e782a30c6a38242328dff07a2402a20fc12d1aa201cc0d780b1015e013c38a8713055e009410984651b0a3824017849b2075070e3b28253038a07440d7804f0e2a128420f87a1116601cc04f876d10521f3c6c990bb1ab236446cb8d8d0e4e070a85dd0bb03a2071405787150e26081c1048903055e42a43938d5b1b5a070e1e681c2a17712840d7804f00e6027c3b688290f3e07440e28ca3049e17cc1a58ddf0e4e42f485d8d670a8e1de285ec72721760f348478778a17701cc250871517f643ec847c5471b8122ce12981d1038a128409681af015e1c4c69e8d451a72350469f8727079a0abc459820721f51e8612981d1038a107c250812d035e01d43d08d3d1a8a34e46a0820d079a43ea20fc4a10eca04b40d780b1009e1c54389841f04f2423c7ec9047013e11943b68ac31a920f4441490978f9e1072847c12d035e02bc027909b19c201c4015903b813e40263b488390eaa018a20fc4a10eca094c0e281d1035e02bc054804f0e2601cc04f87690eda1dbc41c8829103a1d543e7879f0fe61e846c9841f1ab235846b38d5b218e1c9c2a382af0f6a15f401088ff029a144c1a58146883f12843b281af009e01cc04f876d10521f3c3d08d930ede20743f9876910721d543ae825303a202bc389903b0e4e40242a38dad0556426c158841f19e940ee03980af0e26369c155909b0562107c67750098eca06bc2bd85951b6202bc38a909b057e28940f281a30f6a33927cfc38317453e7638a8da71b5a1c9c2a38c849b2702c4057804f0e2a1c4c232802507a20abc6c5900b1b551e862508765035e013c039809f0ede20743e2876d10521e7c3e7876910721d7412981c503a202c438a86c90d821c4c3d0846108ca182423383d11f3a0f742588c951f3e364c8048cf303462a926c9c0731b26339c01881a300fd40260278ffb8be6054a7cfc04f1f3d3e7605887150e26094c0e881c5094206bc0278073013e1dbc40e87c50f4211941e8876d10521f3c7ce8f9f9ab2402c6b24f9d811e094c0e287170e3616c438987150162074425081af009e01cc04f876f103a1f143d0846108ce1da441c87db0eba3e74393838907722eec5d581e70b2e2a942f98d989f3b378c2cb84b68f4306bc38a871307763cbc3d08de09e5f1c9c1c483cb07710eee38a871307763582698c63517391d9612981c503a2023c09680af0e2a1c4c06080c30172031469c8d611ada35c46ae8ce31ad2426c64a8d5b0777359c1c486350a8e2e72129c08f000204b40d780af009e346468f8d3300e6094c85d87651a4234c469b82e10776328c06180b9217a348a698c001025a34640478d3301621c4c05787651a42347c15590bb04a601cc0d7804f0d161a1c2f28bf51946) (q (ReplayFast.packedGroup 6 0x23c6a081cd1b76071c0e881d5155a35746918dc70d16055407385e51b7e12745adc51d02623d7421041cd8002023c05880af0e2a1c5c38c8713039a40046e5868711021ad46df849721ba37020e6c08f039a36fa45dc63505460a84006839d0321189e16d8389001e00440cb844705450736096800120fe3f640478da305b606bc027809f0eda20a43e780b10e2a1c4c3138dc9039a10741e883d72145073605880af0e2617942f381cc8c4f023c00082751b71128628e87271729023e096800120fe3f640d780b1015e1c5c38c871309421a2c34388810bca1a3435a84b10c4e0b5404781c5039222ec410812d000241fc7ec82d5035e013c04f876b10761e140588d491bfe36ac695838901ce065c7c58547056e11d46fc48bb8e2e1c6435a80b10e2a1c4c5ad8dff093222ea5adc7170e321ad405887150e26127424b90dd1c11023e31382d50e2e02c438980af09421a1c38c800111021ad434585e5011e04b483f8fd9035e1c546b28821092e43746b34821809e313a313c4a1000202c405787130d161794047812d20fe3f640d7804f218a189c6ad8d611aca35b416881d1093a346c04f851d213d189e04790c50942000405880af0e261a2c2f2812d20fe3f640d7804f038a071c69382471bbe379c28e849d20521082250c08f025a000483f8fd9035e013c55682470c4e43146b08d451bd6369c6f381c50942349c04f80e70ed60edc41d85470f0a0e1c0cb46278c4e000483f8aad048e023c0968fd9035e013c38988210942027c60b876d1a72356c414838916ea2dbc3e7863516b5305e0e4808f00022ab483f82470c4e20840968fd9035e013c04f876910721ebc65887271b66375c1338c171b0932c6096800120fe3f645568247035e013c04f876f103a1f140e28627077232c469083891a3132c6096800120fe3f645568247035e013c04f876f103a1f1431383b90ed220e43d78755038a023c4108719196236948708267005e0b1c182805f11a6054453e8d06996304b4000907f1fb206bc1c4827905323f72410c12d000241fc7ec81af009e35c46db81c91c3e208404f876910721ebc86b8c1785660c12313c04f025a00040478aad20fe091c1e4862696b71284058804f0e2a1c4c39386650cc607246b3846521c63592331c0b1009e1c543898e0908ca438c6ff44a1950e128424f81c91bfd189e83f8fd9035e43146b08d451bce071480c8d27013e039c3b5883b0f0a0edc2a390f2876f06bc80c809f0eda20a43e786270696377c185c51d01210a7e000907f1b4e04b47ec80b1009e1c54389802f0416004c14f83d10c6a3ff2047c001016202bc389808f0d0e2ab418583b7079a32c46f543b7811e00040588713015e1a1c556830b076e41fc123812d1fb206bc02787150e322d6c3318d551b6e42941298b6716de0b247c68aa3088a385464a8e0c8cc704b4000907f1fb206bc027866296b704b4000907f1fb206bc0278deb0cc73e34389865d0cc6306a1dbc0b10e2602bc343800120fe0edc6f58da70d220acc6f4826b1af50ede17f80b10e2602bc343800120fe04b41db8b6f0cde42941309064876f0bfc0588713015e1a1c000907f076e2dd432d8db70566435a1dbc0b10e2602bc343812d000241fc85282990d2236d413a8da4861700040588713015e023c3438aad20fe04b438a830b076e30745fb8b71182e0a646db8d3f1b4e1c9c0c7818b075a36cc0e98d2102aa3fc21dbd07f079a41b46d3430b800241fc0588713015e023c3438aad048e04b40d7804f0e320edc1e6830b1a8a01e40d182c913350ede7ec87131fc630745b88c170cd642946f5430b81620f346f5830b092a126c24f906a861704b4000907f1fb206bc0278f8a811f000483f87170e32023c1858aad0d5a091c1db826b058d236e0aa908a9167408c70184971c190ede346812d000241fc7ec81af009e0edc0aa815f0eb236c446d82b311651d666f381d31a4d0ede346812d000241fc7ec81af009e1d641db8b5b00563ef415b88db1a8a068c68148db879a094c46d8fe314f219ac6aa4fbd825a074c000907f035e013c69f8da71a42068c1e680e70f0e3fc41d689fa8eb3013c017805f0eb220a43d9830921ce0acc6d34b5b800241fc09681af0146013c1db81d316b634746bd8d3b19ca3f3c6ba83890f0d2d6e1358000876f09ac6c2430b811e04b4000907f1fb206bc02787170e32220435a830b076e0b4415982b711662d6c0ea8cf90f1a32543aa8e09107243c43b4809e9167000445981d31b0a099c6eb4b5b8f1a0c2c1db82b705a21c5c38c800111021ad434681d9025a41fc7ec81af009e1d543ac883910521da43d9809f21d2439c24b8cef155f32546f048b382aa34741338d24876f0004047868d20fe01746d981d503a6091c6d38d2121ce3f147e9430b8e2e1c6400088810d6a023c346812d20fe3f640d7804f11660b2464a830b1b6636ac6d681d5092e091c7c5430b8e2e1c6400088810d6a41fc45982c9192a023c346812d1fb206bc02782d1155e07541db830b079a35246a584971fc52abe000812d20fe3f640d7804f1bfe382424b8f8a86170b44000907f011e1a340968fd9009e0edc1e6838906161ecc3d8882910761d643d49031053922ce00080b1015e1c4c345808f0d1a41fc8028247076e0f3452b8a79075a098452943b7809e) (ReplayFast.packedGroup 6 0x33b60278fbc889704d41f99093071204b4000907f1fb2198c0d7804f1fa6027c3b688290f9e1dac41d87d70f521e1405181c5039233b48118df31a66387c70483d501ce18d40c882a108960ac4233807b011a33e281cc04f0052018a811c04f21321c9c6fb8e0d1a6e0f5486c4ced8392071409a83f321260e24096800120fe3f6433181af009e3f4c04f876b10761e1439d8ced0052012c0268047200a42643938e0d1a6e36241eb80e70416004a802cd331a2a33e407381a7032133b60e481c5026a0fcc8498389025a000483f8fd90cc606bc0278fd3013e1dac41d87d70f521e146768207054643bc1c4902321320f5c81c4ced8392071409a83f321260e24676812d000241fc7ec8663035e013c7e9809f0ed620ec3c280a9004e03840cb90052132151c81cc7271c19401609a83f321260e240d7812d000241fc7ec8663009e3f4c04f876b10761e140548ced004e03840c890390fae1ea484f8e0919f20f5c8514ced826a0fcc849812d000241fc7ec8663035e013c7e9809f0ed620ec3eb87a90f0a1b24365801b07a20f9480283892046427c67681c5039234cc70480e70c6a0644863c39d054133b61c4812d000241fc7ec81af009e027c3b5883b0f521e1467681d31c12431c6b64ced871204b4000907f1fb206bc027809f0ed620ec3d48785073e075c6768d2d1a36431e31a82a3001a06940c84ced871204b4000907f1fb206bc027809f0ed620ec3eb87a90f0a039c0c8903919da338c6b390a38c6a0a8403d844a99db023c00081af009e0554676509f811e00040d7804f1c3e07240e98d711a6e055481c8ceca0470e2438a86c10d96159481181c50a5e42643938d371c1a14742a38b8ca1331b2c2b286c10a5e1c545d18b950a8e14746965093800241fc096906d84f2411c6aa5023873e06bc811903920d6068c1dd8d70a0d733d467d854720cb18d42275039814640e2811c389032a151c706872713c9401636483f30d960f9400d812d000241fc7ec8663035e013c09a8fd3013e1dbc40e87f30eda20a43bd876910721e2c0518db71a7e36b47ee90391ff91e1e096800120fe34fc0d7804f0f0d3ff6000907f1ab604b469f81af009e33a40d18ff11b661e1e0e98d2102aa422c3c383a103dd3fc638a87270a8e28927eec1af038a07246908db30a3a1c9c2a3857c9fa70b6c87643f38cc604d4096800120fe3f640d780b1009e1c54389846108ca11cc64a846707e636dc6d482e31f7b1f2404f43f387a2006c0118663026a04b4000907f1fb206bc02782db013e0fcc3e48df71a8e33c4393838900563ef47ef81c51ac53ef62b286c10d9614bc8688d288f931da441c8755009e41821f9c12d000241fc7ec8663035e013c16d809f0ed220e43aa83f3039241846f943f3825a000483f8fd90cc606bc02782db013e1da441c87c90eaa1d747de8d6319c600c41f9807f00c213dc67f814d023d3ef616d8663025a000483f8fd9009e3ef40e98d511be63f4c67c4fbd85b60e7c331812d000241fc7ec804f03ae3ef46948cdf1a323f4e0188fde9f7b04b4000907f1fb2198c0d7804f05b6027c3b488390eaa023c0aa8ced2196351a676c3890f0e068c1368cec8cc704d4000907f025a06bc027849f093a12444598d551b6e1e0c70f8e15192a37ac0e481d319f60e246b88d3703460ea60aa8786826b023c00080b1015e017438a87130d0e22043528135092e124470281cd88ca0f742184135839a023c0588713015e1a1c352868d0d161794096800120fe3f640d7804f0e2a3d747de8663026a108420e851d07a20f5c2328d2d038a359a09acfd9035e02c438a87130f9e1f44414881d0eda1df404f82db1ab634fc6d781c50972348423380e70a3a118409a8dad07660ea42a38ba28cc7013c05881af000241fc0968fd9015e1c4c34585e5039a3d7404786870d4a1a347e981c91b66198c7084fd39f7a013c05881af000241fc0968fd9015e1c4c34585e5039a3d7404786870d4a1a346ad8d690cc70b6c25e809f0b221dcc84e86629f7b013c05881af000241fc0968fd9015e1c4c34585e5039a3d74343868d0e2a3f4c7de84bd0b22198c3e787d1105220743b6877d013e0b6c69f8db303a6161c690851302aa039c0984663809e1c54210841d0a260f5c2c386629f7b073404780b10e2602bc34386a50d161794096800120fe3f640d78fbc9fa7013c05881af000241fc0968fd9015e1c4c34585e5039a3d7404786870d4a1a3485c8fbd9b5e0b6c4104f5d8e2a1c4c3ef87e310521f1c3e78773083a027c1e883d705b6340e2328dac9963165c84941cd800204b40e68d4506b2350a0e6c08f01621c4c05786870d4a1a3434585e5035e013c0e68c4f196235846f181c51a4e039c28e84210f961f4441c881d0fb61df425e81310b2205340ff4cb180020d640e38d5e989f43146f381c71ad9073604780b10e2602bc34386a50d1a1a2c2f281af009e1c540e6856503aa1d646f1815501ce313c20e87cb0fa220e440e87db0efa12f45ae8130989f001c84c41cd800207346f38c1786b2375a0e6c08f01621c4c05786870d4a1a3434585e5035e013c62781d1182e039c0e64c4f81621c543898de30b2e12f43ef88290f9e10741e883d71ff9305e0ec8001025a075c5adc3591a490736027815516b5023e000812d035e02c4057804f0e26))))) (q (q (q (ReplayFast.packedGroup 6 0x1e140c980e716b6349a3acc1871a1a06943318135025a000483f8fd9035e013c0c78759013e3e0c7dcc1d51f33369c16e8dea9f07000483f812d035e02c402787150e26075c3c182dd1ab634846d9851d0a8e408c6d6877d08ca20741e887d108351d660d281af0e2a1da43b6883910521e2c3bd8d290aca0754862875902aa3ffc8114d298eda20a43bd8d0d000204b40d7804f03ae0d646af8d2902aa3e648454d299a1a02c438a87131a66151c69684650f920f746944d0d834a198c09a812d000241fc7ec81af009e049c0e887591b4e37ac16e809f0ed620ec3eb8cfd1f06378267ec12d000241fc7ec8663035e013c0d281351bd6369c16e809f01621c5438983b788ca1f241ee8ddc830f069409a812d000241fc7ec804f0e2a1b0438986cb0316061c67e81d9038a071c0e48c4f1a4e14bc6d38deb0a3a0b7462a8635076d33f614f81d5026a0a7c3c181d1000241fc38a86c10e261b2c29783f30f0f0b746908db30a3a31543368c5887e70a7c0e8800106b2198c096907f1fb206bc027809f0eda20a43bd8d5f1a4a408c28e8dd6853f06943318135011e04b4000907f1fb206bc0278da71bd6358416e81a10346027c6858cef0ed60b147dc883b1af60ac439d87a9053d06963318135011e04b4000907f1fb206bc0278fd3013e1dac3b6876f107620a440e87850f521f3c3f9844b034a07140e48cf107e634340c88787001a0394073829d19fa0ac41328a7d1a3a0ae466f4d0d83920714000907f025a02c402787150e2642941c48fdd1a4236cc86f8dac99e33f6438a8cf11746065c073907099e342941c48d211b661c9c28e857c87e704b4000907f1fb2198c0d7804f026a3f4c04f844b034a07240e283f30eda20a43e7876b10761ea43c2808f03161e1c6788d0d04ca3ff480282b1053a3fd41058d1ca00b02c4051871b0e2a1c643898087011a006c023846509013ff636586c10a5e401467d84a119bd343636586c10a5e01e40d390051a2e128467e4cf1835e0004096907f1fb2023c33181351fa6013c04f844b034a07140e4878719da0fcc3b688290f9e1dac41d87a901621c6c38a87190e260994686909f2192428c7fa82b11f7233c47fe84869feb04b4000907f1fb20a74150820b1b12361431a90da9f9f09c43554d0d805604b4000907f1fb2198c0d7804f026a3f4c81d47878d961b042978db71a4212846d9444b826a04b405887150e26424c23287c907ba351a0d2c3f3025a000483f8fd90cc606bc02781351fa6027c3b7881d0fe61db4414877b0ed220e43c581a5089636dc6d78d5b1a1a1e1c6d987270b2e15ea225c1a5025a000483f8fd90cc606bc02781351fa6027c3b5883b0f521e141c4844b032134360d283f3025a000483f8fd90cc606bc02781351fa6027c3b688290ef61da441c87db0f1602c438a87131b5e356c3c38db30a8e165c6d684b707f7119c23041a5825a000483f8fd90cc606bc02781351fa6027c3b5883b0f521e1405181a507f633fc68a838919da065c00680e5053a34341588d75808e021a68acd5b0342341a1fdc1a5025a000483f8fd90cc606bc02781351fa6027c3b5883b0f521e141fd8389032e112e006829d05623f3a1fdc3f3025a000483f8fd90cc606bc02781351fa6027c3b488390fb61d5404780a31b5e356c0d18ce9058a010c0448d7508ce00bc25b81e500c10696096800120fe3f6433181af009e04d47e9809f0ed620ec3d4808f05f6062c2258d15034a00140178cdd1aea33947fa829c834b0fcc096800120fe3f6433181af009e04d47e9809f0ed220e43aa871b0e2e0fec2d881d32196069468d8d01219f054403050cb87e60fec2c8800120fe04b47ec81351fa6198c0d7804f013e1dac41d87a90316023c2258d150ed220e43ed80a3213e06946b48ce3011242fe23384b687f7000483f812d1fb204d47e98663035e013c04f876b10761ea40c5808f0eda20a42258d1503121dec38a83fb03a6161c28990bf2196346c68090cd82a204c2865c1a1204633f285fc12d000241fc7ec81af2192408c6718d5b217e355a864cd2119be347485fcfb9041642fa811c04f02aa04c268ac1a31ab6355c10582b905390fee04781350cc604b4000907f1fb206bc0278fd3013e0fcc0c5844b03121dac41d87a90e760e7c05880a90e361af438a87190e261b2c0eb90230342068c68a80ed213e428c864850907f611940138487040e3ee400982b107ae0a746d650c981da1af4366811f024605b41a04d159a26345c68a85970e4e2eaa851c0b101461c543898461011233d42a38cf8a13f000483f81351fa6198c0968fd9035e012c0218ced19e1408e000907f026a3f4c1cf8663025a3f640d780b10e2a1c4c6b88d5b1ada33b41dd8d631ffb0f74232444b84ca00021f9c12d000241fc7ec8663035e013c09a8fd3013e1dbc40e87f30eda20a43bd876910721e2c1f99093089636dc6d68fdd1ffa1da441c8755011e000483f804f058a2a3c6ba444b826a0fcc849812d000241fc7ec8663035e013c7e9809f0ed620ec3d4838920460a74158844aa04704d4096800120fe3f6433181af009e3f4c04f876910721d54818444b889604d41f9909307123f3e096800120fe3f6433181af009e04d47e9809f0ed620ec3c2876910721d5404780a304ca018c001802b005e06446ab8fcf19c9) (ReplayFast.packedGroup 6 0x438a87130d0e40242308465099a406e00f80b4a0132ea47ffc5471ffb00047fac3c31bc1340e24e882087e72ea4039871b0e2a1c643898d0309561184232846707a20f7424580791fea0b3c17b8aaf07e6377a7fac7190e26340c38a84ab08c21c6c23283dd0916007c00080b51f0303447c04d039752151c00090491bc12ea62a387150e260e245d4801d003e02ac05682af1a053eb603980010e321c4c1c48db320fe0bc41558d31055e3674704820704260b7c6c2802f1fea38442538fac9feb013c062848f013e1dac41d873b203637fa7bbc4a70d921b0438982f71eee0f1c345835f0c093f766f082f71fb93f7e26680b49fbb0d6c6e84ba98a8e0e245d48dab1a6237e27d6c687016a1a947ccc0d3059934c638982f1055e009438a84ab08c933f62f28ca297530e242a3818b031a01cc000804f0e2a1c4c24e81c7077612c406e84a7126236b45fa8461017200ac05a846700fe0b3c7cb43bb893a151c03980010e361c5438c8713025a12ac230846508ce00941e883dd09160eec06784a1016a0bc46d7412d809e1c4c6d68e0520fe0bc4062812c838f12742a38073009e1c5438981c70962129c4988dad1ab62fd423080c10056119c7ef82cf05aa2aa43434931894e1b24360871320fe0bc4343868b0d3a18120e3c49d0a8e01cc000871b0e2a1c6438981c7095611842328467004a0f441ee848b00f20eec2508bf511030bc415744a180e60fce0628fac87771c4c16782d5016a0abc0688da2838f013c3898d671b5a030483f82f1025b0abc6cb821305be02566bf808f813e00bc80440018e2602bc058812d011e030c05c80c5000235046708d4d192a3f948494001811e031405c80c3016202bc38a87130776071c0e4809508ea1284296800107e6379c7048e1f071234c21f9c0010942023c05c80c50162025423a83bb038e1c543898931173a2e8c440872707e522062508715126202bc058808f0186031404a852d0776071469b8881171a145c70d4931800202bc058808f0186031404a852d094202e423a83bb0392071c0e287150d821c4c36583891a4e37ac6f086350a52412c6f24001815e02c4000808f0186031404a852d09420eec0e481c7038a41fc38a8da71a4236cc6db87271102316428b8db091030eec0e481c50d821b2c294452d8e261a1c6df86a51bf5128604780b9018a02c404a8475077607240e381c50186000483f80af0d821b2c6ef8dab19fa0e242508e030a5a382439385291c0e145c5ca452d812a0eec0e480af0162000404780c3017203142508e0320fe36ac0e38ddf0712071467e86cd0d821c4c36585470c6a385c2968159126207dc5b78ba9111e14dc1b28377177d12863898687189e37ea04ac3bb0392071c0e2808f018a02e4000907f0e2a1b0438986cb0a5e220404a8f831f320e245ce8b8d17463ee431a872716b612846994fb99c3e147469b4f998d961b0429787150e26379c6938deb1bc633bc28e8c9507e631527c1c6cb0d8214bc38a8da71a4236cc6db851d0e4e316204ac8810d960eec0e486c1038a14bc0e3808f018a02e4061800120fe2fd467e8aaf071212845ad8547012a371a250cd0d094234a667c8c951c21343667d8c951c292d6e7068e090e4e426204ac00120fe023c05c80c5077607245fa81c7155e0e240e28cfd01ce220404a812d1fb20f5c2a38e1f0c6a2d6c1328d84955f379c6f18cef0a8e2aba67ec66319be32546974bf59b6633a46d78547192a36b2440c6cb0776072436081c50a5e071c04780c50186000483f80b1015e1c54389868717ea2aa44408d0d0d4a41f467e8dc69a1b1c546f18e11071233f628e8b8c9103023c06180b10e2602bc34383bb039202e44408c4f8d4a33ac6e38c95211d22061dd808f01621c4c00088810392031405c805d0e2a384467b85471c0a118423b84309553368c3528dae8777023c060800107760d646af43bb811e030405c8ce3018a35a464a8d67000241fc6ad8aa91ae218d438a87131ac20eec1c483d5173a358c21f847d16f50eee04780c10172338c0628d69192a359c000907f1ab62aa46b886350186357404a812d1fb235841dd83891ada074c68d80e716b609946ab4b5b809e00bc105907b05452aa604780c1016202bc3898aa90d0d1e1e69b8deb01ce112e1c48196826b380c6b288b3092a068c23a408f826a023c22580008eb30e2431a90c68cc734cc2a38d2c889709b46e743a987520b6c6ef43a9a0fe36aa14fc8290e7d06967e98f98830f013c81d4135825a000483f8fd9035e013c09a8663030e355469f844b05ba027a0c3c1a5026a000483f87150e261d640c3829f173a0ea40ea8da71bd633f41f9c6351bc10ea638a8759030e1c4c14f8b9d1746343409a812d0d921b040eb87830cca196c5cd8b9f0c3617fa14fc759030e34340d281af009e0a7c1f981d5218a0ea469343f38eb234343318135025a000483f8fd9035e013c0eb878307e6027c16e8f8301ce34821f9c7591a510a7e3ac8d0d0cc604d40c4829f03aa3e0c1f947599a1a069409a800120fe1c5436087130d9607640e381c9189e369c6f58cfd1a4e14bc28e8de10c6a151c62a4187830e34340d28663026a04b4000907f1fb206bc027875916b6027c7dc87150d821c4c365852f03ae1e1c3c14b5b9a1a0694096800120fe3f640d7876b1076)) (q (ReplayFast.packedGroup 6 0xfcc70650d78c123f0c5dd50cb9c0a383438b871905de0b946f086b11b821c9c34983831785408e2a38e05018a02347068a55037601cc000804f204602546d682dd013e1dac3b6876f107620a440e87a90ef61e7c3e290c700b6432c6f083c7155a0d2c46dc35f1f52198c46d8d66a197381470687170e320e2439380b52196036c869c6b11b8243463498bc2a197381438d87170b62359c864c5971755431e16e80011b2e431c6f083c706963cba863cd97041a0b740dd807307121c9c84bc29d072a0ee204ac04f0e2641fc1578d9704260b8404a5023811a12ba797c04f1f2537ce1388e0a87e70e240dd82dd0e4e0ef42a3871b0e2e365c797834f1ace198c6e88171031f16ac101408d80e6000402787150e26063c04683f30956118469884651bfe119c6d983d107ba37cc01890231c22325467c80b920620b3c17582f51b8e367415b820d053a018c2f787aaa06312ac38a871308ca007c7efcfdf0d0d408e039804f018a124481182cf05ee379c0dc903aa047124406287130d0e1a2c34685e50972169c85143f3811a01cc0278e0907e6408c16782eb05ea0bdc1788dc71b3a379c6d980c3041a06e46ff84a70e26125c65185e50bd61a0434e8e1ca0470fcc253808d1c1201cc000805d0e261a1c352869d1b8e3e046d9902303723f846f3835b078e0d7c149502385a21c4c34585e51bfe3866061849710410fce0468e0900e6013c3898e11018a123c70c80b3059e0bac17a82f705e2371c6ce8de71b6608340dc83f29c33023470880011c3240c46d990970372408a84bc7130d1617940468e09000243146f383c7212e37fc7d2c48f009e3e92862c7130d16179424780c500e6013c16d809f0ed61db441d88290f0a1ea43e786271bfe428e027841ca0631c4c343868b00021c5c38c82ab055e007405a831b1ea538660468e091c2238648188de6a12f0d2c704848f018a01cc02787cf0fa220a440e876d0efa027c16882d91b8e36747d4835f1ada236c331503180020f0a70cc08d1bfe0f5c053848f018a063c039804f0e2606e40e38db305b6027c3b4876b0eda20e441d88290fb61ea43e7841d0bca1a0c34684b908ce1104234846b054237cc67c8d03856238620e3c04f0e2641fc1578d9d04260b7c0478d84811b01cc38a87130376151c04680b3059e0bac17a82f7038e340c6ef8de11b76364423280c31f7a0f4484b8de90bca1a743404d03838e12c404682f105ea0bac16780b30a8e06ec0c780730e2a1c4c8188461192a11941e89099213e131c02787130d02179484b8d951a0636fa84bc04f093a409484b509f818602e46755097809e425a84cc1bb00e6013c5fa8dab017200ac24e903aa0630bc417a82eb059e02cc0278dad1b82365c0618d030d3a382c7de8df88f4f018c3aa88390f4e3ff615a829c9f7b030c24e85eb1041340e10687130d0217941288ca30f3e15d44148bc30f561f0c14e82ff0771071e04682f7059e02cc2a387150e26071c6ef8de11bc61184232846707a212820e3c08d05ea0bac16780b30a8e06ec039804f0e2a1c4c0e38ffd08c2119423383d107ba340c2f286810d1a40c46e18dfb1bde030c24e8fbca06306ec039804f018a124c04f876910723ffe3ed84b89a0706ec0398fff1b8637ec0618d029fff06ec039804f018a124c25090bd1b293ff602787131c0a37046cb80c5092608341f9c09f19461da42f288390d021ebc34682b5061102362a380010e2602341f984a70d0e3fd47eec7150e2640c21f9c0010e361c5438c87131fba0fcc0468ffe9fbb063c0468ffd0a8e06ec03980010e361b0438b86cb091a12ac6fc8de11fba38141e3852f0cc64264062834b01ce14742b48091171e0b442d890939f5237027fec54700023ff469890718786369a046c54700021c54389808d094e1a1c7cc903188ca007c7ef4f998002129c38986870d4a3e0484780b500b63eda7c0c713055e00747cc408d80021c6c38a87190e26023425583f388c2119400f8f80811b071c16d90310a8e06ec0c78073009e1c4c3318e0501ce0314249809f0ed21dac3b68839107620a43aa87db0f0a1ea43e7819120e2381406280a70776023414e41c78a8e06ec03987150e260fcc0e384ab003e1192818c54700021c4c02c9031094e1a1c3528f991fbe02d4847cdc11b5a1c6406e80d31ace422e67a82c920f70adc1294fdf8e2a1c4c7ef84609f331c6438982ab055e02d41098f98a06301640c780010e361c5438c8713038e0b6c81884ab08c211947c0c0b507ba3e0424550318a8e06ec039804f0e2638140628493013e1da43b6883910521f6c3e7903120e31a1c345868d0bca37e4825c493018a013c25e8567084140c603985471c0a03140dd804f0926027c3b688290f9e1dac41d87a90f0a1da441c87db0eaa016400080a71bf20eec14e808d0322038400780031f5b106c0308ba98a2605340a243bb809e40c2046c71b0e320ac41dd8087011a011c24043bb9c0a124c38d8719090e33d403d8b7d0ad212da0e3c547037601cc1f98d311b560eec0e343f39c0a124c096418f831a063c1f98ba901560bdc7d68de6975300045d490238786379a804c68d06192ea638983891f5a36cc00e82ae87e7062c0c68073009e2ea41f984b120120b3c17582f705e22abc6d390191b7602e401582b71f2e01f2804c3f3094e) (q (ReplayFast.packedGroup 6 0x6ec039804f073e0e2417c8da9013e02e406284751a1a1c9c5dd85f3191136a636086c90c121c4c6d4872717762f0432c8315178536a63b688290f9e1b04364860914aa013c6d08e031bd615cc20d4893812a00044498da90182030c05c80c5155e418484bcf951f5235a26d4c083011a224c6d4909714aa01cc0dd835b05ba013c04f876d10521e7c7fd80351b21425e01a8dde9b53023452a80730376020c449835b05ba013c04f876d10521e7c3e7876910721f6c3608713012a1b2430480010e361c5c7ca8da920b20e1c5dd8bc10cb2425c84ccddf1f5235942d890c8a12f17cc85c8d911f52356282cc001048a40ee1e18dde9b5336a46fd501b80023f761e18d909f930d2c1e34f958e2a1c4c7ca4da985ba00040278d991bc608342f983c70696095a449c08d0d821c4c04a86c90c12020c0dd807300020e2416d8fc90e4e2eec5e0865917863f7444980c51b51224e393871317821b043648609177619645e187170e3200047ee86b114aa013c04f876910721f6c4494fdd89463f72449c7270e262f0436087150d9218245dd86591786224c000871b0e32406c2308465016a3f74812c3dd01a2122a80dc7270e262f0436086c90c122eec32c8bc314aa1c5c38c84a30d5640942f9901b1b3140961428dcea0371c4c5e08659097a159c82c8b949f933f2405c80c51a193f266d0820d05b61b0438987150d92182452a804f013e1da43b5876d107220ec41487550fb61ea43e7829d1f92372c1f982b707ba33ec23b84629f931c4c38a8e0314aa00046f582451c2a3e5625180df20361192122c04f048937ae5dd844d8bd638841428dda848b1c5438985730ad2106c25b83d108ce118a041c0010106091483f8f951b4d0916046808306b629540dd8073048a113416782ef05ca377c6c88dbb0be61f260618820889b0914046808306b60254000815d089a1f0e1e1841e889b1c5438982af004a118c233846509460aac15886c10d92182452a81bb00e6013c38b8719013e1da441c875d0fb62d6c3e1909b0d621f242b48a41089a12ec6d4cd990be637ea520c7130cb619843a384a1831628e21adc7831bd509160418095011a29540dd8073009e36dc6c58da705c20d6c0ae902504890d6e0468db71b160b846d580950e2a1c4c059846108ca119c1e884a1213109163bd8001078e0d2c7e48d2106b63692041c095011a29540dd8073009e1c54389808301660b3c23283dd048a41fc1738da91b4600c4061903a848b025404180b3059e09141728a412127030c0629061a13e32546e14a41811a1b043898715012a1b24304846507ba118452a81bb00e6013c365809f0ed220e43aa83f30e4e1f241c18bc1177619645e184cb1756159c2928b948f931c5c38c87130d621f240c58bc1177619645e147c98e2629021f9c04f20c237da122c08d07e636da041c095011a29540dd8073009e1c540ae808320fe3f4c04f9085048a1f246d45085a0fe36bc6db87270e2e1c641c18f2f0d6243446d14f2f8e2e1c647e790ca82bb000438980b7018602e40628bf5055e007405a84a31b86426c67b4083811a0e7c20f86c10e261c5404a86c90c1229540dd8073009e1c5c38c809f0ed220e43ae815d0e4e0fcc15582af0562009423284630946119c041818b17822eec32c8bc30d62426c3e18b5b80560202041c4670562013c04f876910721d7436086c90c121c5c38c871301061f0c84d86b11483290c52089838cb228f23e1cce719e616a62f9882087e71c9c04686c10d9218246d58d8b0be60e0c5dd415d80e6000438a87131b6e0aac15782b1004a084c2318d8908ce16a4017808119f502562a3809521a6151c1f98dad012a0b3c0468e0d14aa06ec039804f07121c9c0ae82e71b82030c04f876f103a1f141e483b882bb02342a38e0d0e4e0fcc6d68389012a0b3c0558a55037601cc000804f1b2e08345ad809f0182359c3e1834b069e198c6e881711266050c0768e0702ba34423e1c04f077a260c3e14b5b8a8e365c1068727071206ec039876b0ede20ec40e87a90f8a425a1f9c095059e029404685471c1a29540dd80730002013c177907f05ca37846cb8dc10e4e030c04f876f103a1f141f983bd07720d3c1e686631ba2359c46dc17103f50fce04a854705de0e0c6f0409587e602342a38e0d14aa06ec0398001009e02546d682dd16b63cbc6f083c70696421404f876b0eda1dbc41d8829103a1ea43bd879f0f8a236c86350858182030c8498d669e5f36b41c48727112602d406f908e96b702342a38e0d012a36b416e83f314aa06ec039804f16b6027c06080c31ace37047d48de107121c9c81190cb1bf21aa48428e0b0bce2eea5adc08d0a8e383404a8dad05ba0fcc0dd8001009e1db4414877b0f3e2d6c6f083c706963cbc6cb88db91b62ab25adc7710fea207c3b7881d0f8a37e40568e0d05ba29540dd86c10d960e2439383bd07722d6c1a590d71b820f346b38dd102e214940a450d7a04637e470690cb0d1a1aa433a85e71c15432e3898bc10d921b045e182710cb217fc5dd50239c1a1b2436090d6812b02342a38e0d14aa06ec0398095018602e46e0909b19e90fce046854714aa06ec0398001009e38140629023059e027c3b7881d0f8a432c6d683f321a7413c6f043f3814a151c7028e0d0e2e1c641c4872707e60b9c86943f38a8e) (ReplayFast.packedGroup 6 0x10fa868c073009e027c3b688290f9e000438a83d721a22a3c05990d38b1e144c20d4a8f8ed220e43aa804f0e260abc1098a8f1ae543461eb804f013e1db441487cf00021c5438985f30846144c2c780b3055e08461038ca2812b01cc027809f0e260b9415f875905560abc1588207012a08446fc4ce581b616d2108c76b10761cec3b488390eba01cc0278d7d19e600bc108409580e6013c04f876b10761cec3b488390eba339401790cb1b2e339c1eb8094a197013c6944ce58ed620ec39d876910721d74039804f1afe33941eb802b012b025403e50c985c601cc0dc804f013e1db441487cf1b5a362c6d590c78002013c38a83d70be6108c7d285131b5e12942c750bf8106402c70688b31b6e41fc1cf841f037201cc027809f0ed21db441c88290eaa1f3c6f88e02a137144c0484df187ae000402787150e26106c0318513005600bc2c78cfb1b1202cc6f850598eda20a43cf876910721d546db907f1b420e7c20f8001009e1c4c55382e504121ed4157824f029a0074010834b069e050c69b500b837201cc000804f0e2a1c4c256858b0b22416483f82f50d0e36ac84c868d20161f2c3e7883910521f6c3b684bd013e0b5455450598e86418482c9099a12637e46d5848f126237ea849c497092236b44988e04a0c30b5416f8d8ca0b312b40dc8073009e1c4c04f876d10521f3c3cf900b1b5641367c282f11ad53e1602787131b2a36ac1788f84a0171c5400084ad0b1e144c0278c8907ae106a644cdad126204b23a1c4ad077b1b24360871302bb0bac86a408d81b602d2041c08d01060ef46ff815d1912222c6f387a10e863f823d0ce1f0f420b7424f8073009e3efe1068d298be6328a445cc8900e606e41c4888a991302e40628d289117387c16e87130e2a37fc24f804f013e1da441c875d1116371c4108bc31c223254251826b19f12f0e38b87190e2612c434986b1178619945de488b9c3e37fc24f82dd009e027c3b488390eaa1db441487cf0f3e222c3b5883b0f521f6c00082e71f2a384464490a30bce09c470e4c8985ba1c5438983d10022118c15184671e5e196c25c488b9c3e0b746ff849f0002013c36486c11b3a182410685f304ae222c20e842106960d3c00385131a66018421fc14d0291057604680831c3e37fc24f80731b6641fc6ce82e10be6057421f8de7037232220aec0831b660ef4061815d05ca371a644c8211bfd0ef604680831c3e1b2436087131c120ef406080c3017235b46e38cf91f52379c3ac8db30c6a0e246ff8c890bfe38746f5c5e7176932261428dd6982f367470f86c90d821c4c6ff8aaf8c12224e2f98bb48eb30b9484d43bd810638241de87591bcd1e8660b8d9c8eb3023401a867380023e9a21fc0011f7d0ef604680831c3e126c039804f03720b8c04f876b10761e143d483bd20fe36cc31a83890eb20a8c0068190877b02340418e1f093601cc0dc804f05c6027c3b5883b0f5236741de8db30c6a0e2410682a2877b020c6ce808d1c3e126c03981b9009e0b8c04f83bd1b8e10fc6ff86c90d8217cc30483830e8d10fe171809f0ed220e43d783c906190ef63b5883b0e761da441c875d010601cc027871305ca426c15582af19f20ac4103802b04232d6c03e843f012b06240094083811a000404a8083112608441de80c10172031455782f3212e2ab21dec083011a0254449821106b60b7452a81bb00e6013c38a8713013e1da43b68771107220a43fa875d0fb61f3c40f8c89155a36ec6ef82451bc61e84557426b856e0ef2122c2450d2609ac3394c89811a295403981bb01060254449821106b60b74027809f0eda20a43e7876910721f6c00082e71f2a0e1c1dc80011f2a1c4c38d871720b22f0484c826b809e1c5438986750cb209aa33ac04f0e2a1c4c6f543b99bc60d646e9426b897a12e42b3846708360f442314211837601cc1c4821105ce424c38a8713042202cc23283d105ce0b6c14b8a55009e1c6404f8c890ed21db43b787710e4e20e4414881d0fea1f6c3e787c5103e402c1dc904d192a0b24534826b0cea428c17f8dbe84d71c641648a690e262f0438b865917861ab4135827511a636e2108c05b0002084405b80c30172031405a8d0d09461c9c6e19061018a000402d80b7016a128c6fd80c31b86427e2f382711c25418636486c11776132613885fe84230b6c02d87130e2a2954000804f013e1da43b6883910521f6c3e7821119121c9c805904d0946118426480b4a09b1c5c38c86b11b862f0c39e82751ba5402e3898bc10e2a295402787170e3212c43588bc30cb21a4c6df8deba14610841e885671b5342fc2314c8994aa0b6c027809f0eda20a43e7876910721f6c3ae87170e32380c6e58c89096209143588bc30d2a376c13a8e2099131c543898d0d1c2a1e8615b84a3077b0fec5ad421194aa013c04f87710fea207c38980010e2e1c647ca82110e4e2f041de86591f9e2f0a1dec6750d1a432a108c0011f2a2954027809f0ede20743e2876d10521f3c3b488390fb61d5402d8e031c2a09141de834b1042179413182110f41224e0418095011a224c6448da9018602e40628aaf05d241826d4c08d012a020c4498c890e2a1c4c059846507a20b3c52a81bb00e6013c04f876d10521f3c826808d06b6013c6ef900b1b21322638a8713016611941e882cf0d821b24304829714aa)))) (q (q (ReplayFast.packedGroup 6 0x343204bc0830e2a04d406080c5012e435a871c34f21a718d458a50bd894a37ea04bc083026a030405c80c5217a030c6f78aaf071202dc000805d0e2a1c4c04b90bf213e32542308477085d42fe02d82e70169025e04184a9012d42f638a8cf71e9a338a84fc7150d921b0438983bd0c1205747a68d671ae2356431a889282bb381470a863502b937be38a8d5d1e9a370a557c715087e3d346ad875919c510fe67b87591b5d0a866db875919f5025e09a80c50172030c04b8083009e12942568fd31c0a370c67b83d70eb236bc1c4863502ba062441d87cd213e10720c4c7850f520a820aec6c90d821c4c5578d98826b020c00087150e321c4c21f829705b60e240ae84a908c2162c0c490bf026a10ec6df8a4108ea42f48708079056e380c33582c914d1290638b87190e2612c424a8e030f4f0bd46f741358e2a1c4c04184a908ca0f746f680010b1601cc6ca8135077a36fc1068031009e1e9a09ac7130e2a12a423086c90d82380c30484951bf63d34265813513c229044f250bf83121c54041800102ba12a42c5843f0e2e1c64389849f092242fc39b82f5087640c46f7d0d30d0d1cde38a8713095211941ee83d10046007c000858b08c2131416d80730002013c6cc8def041a00c4031875510721cdc3cd80131f260394073834b1a2634bc0a1816d1ba542fe38a8713010612a4000858b154b11842628e1483131c54041800102ba12a42c585910b1e144c389846507ba0f442308467087e0b6c0dc8073009e027c3b4876d107220a43ae87db0f9e42fc6f680310312365421d8dbf096e11d415b808088771c54389846507ba007c230871905ce3e5405a80d1040906260ae87150e26020c254846507ba00042c5846108ce0f442c78513087e0b6c03981b9009e027c3b488390fb61db441487cf217e37b4018876b10761cec3ae8591041a004c0c484b715490576041815d0e8237e4041843f02ba1d0438a8001091a162c1c48713091e10ec2228b7b21c622cc85ec2f52179438e24690e1077a22ca870c7150e2637ec6df8f4d1aca437e1e68b6ea17b1c4c34384cb1bf51d0638a8001091a162c2c881b9009e125c24888b31c0a3d347cc8d671c0e0bac0af8dc1079a019c3a081f482bb10fc16d81b900e6013c04f876b10761e143d4815d217a0a846fc50bd82ba10fc16d80730372013c04f876910721f6c3d7839f010622ec70190dd217a37e286ec7150002162c2c8871305ea1a1c34590d90bf2410c87450d985ce0bec389852d0d0e1a3425e50bd8e2a020c00088bb0b16164421f82db00e606e4027809f0eda20a43cf876b10761ea43b488390fb60e243898d95041a0a8c2208e031be61a043468f591bf6132c5be8b61074e3e4a6f9c04f19f922ee2568e0287770e7414e415d887e0b6c03981b9009e027c3b5883b0f0a1ea40ae82a111761da441c875507120eec14e8df3056a37026f9c0730372013c04f876d10521f3c3b488390eaa40fc85185e71be540fe02790f49177057421f82db00e606e4027809f0ed620ec3d487850542365c7e190bc85430e2416d81b900e622ea0aec0830e2e1c64389815d207e0a8470684ad05ea1a1c7cc90d38d1617e435a503f82ba10fc16d80730372013c04f876d10521e7c3b5883b0f520e248698d971b82083414e8153056617ac6bf903f1c15057621f82db00e606e4027809f0ed220e43ed808300021c54389815d05ce0a8470684ad0d0e3e642c5868d1c0a3fde2c884bc854310fc16d80730372013c04f876d10521f3c3b5883b0f521e143b488390fb61d541c4808300021c543138ff71a1a106c233844108d6144c81c82a10b1e0ac405384ad011633ea0aec0830d921b0438990d31c1a12b40ae50d3887e0b6c03981b9009e027c3b688290f9e1dac41d87a90f0a1da441c87db0712020c3138ff70002013c38a8d0d0836110428982a30b1e08342568da09fef0004027871521a63f4e25284ad1c293436027871508362d7425b443f8372020c03987150e2610fc254846108ca119c01283dd1fa6436c69882af055a0b941588d0d1c0636fc6f68495006211d47fb90d89a1b127c2488df71a1a0fcc018908d0101436e38a8713095200042c584611b5612442628dae9fa71c5400084a90b1e144c389846507ba0f4400f8025073e013c7e9907f1a620abc20f82e5013e1da43b6883910521d543e783f3217e436c6ca50bf809e106a7e9c715000212a42c585910e2611941e8846108ce013c6d590c90f961f3c41c88290fb61db425b809f1b5e0b3c8188fd2887f020c80588b3217e0b8c0dc808300e6013c04f87690eda20e441487db0f9e10fc83f8dad1b561e4e83f804f0e2a0f5c86484a50f2636bc6d18693097a2d7420d50c98002013c38a90d28f2741fc2528daf1f4a179c1388db4887f42fc17181b90106432404a843f010606e40398d9505c6013c04f87930156436e3b688290f3e1da441c87af0eaa0b8c000804f0e2636fc86c82b1055a00841038213049e35f41a5834f0f6a34ac0a68142a1b30b8c38a830506120f3434990d79aca3d346fd47938e260aac15782b1040e084c3b488390f5e1e4c1718dbf1afa00bc86ac22307260c1221fc2e300e606e4027809f0eda20a43cf87cf0ed220e43aa80010e2643446cb8fc304a209541038011000a0d2c1a782af0846017c69680ab0a26) (q (ReplayFast.packedGroup 6 0x1dbc40e87f30ed620ec3c280b300fe060c3898cf11f72071c157851d040e432c68f47678eda20a43e7876b10761e143b488390fb61d540dc80a7092201fc0398001009e1c54389841b08420f44003800f08c601840cb819308ce05341c484b720b216440f285f303fa35622fcc1b9092201cc02787670bf2027c16f8d9d191314546cd47d5814e080a3b3c4ab037202cc2488073009e1c4c68a809f05b60b7c6448d8b07ae1d64155841b19ce0ac43ea846b0ece2d6a68ac04f0ed61db441d88290f0a1f3c041841a8bf312ac059849109620174389876b0eda20ec41487850f9e020c85185e50d061a7c21a4097812e17ac6ce851d1a3d025e70e851d1a6902560dc80b300e61c4c01080e101da0abc0cb819307123452041c1b900fe01cc00783d7032e0e24644407f8002020c04b807f0182030c0628d831f4e37ba03fc00100fe02547d3803480ff025c03f8ddf08b70004824409580fe025c6ef407f81061c5400080950b1e144c04b8073009e01fc22d8d870bf20d6c556849f1b7637946c182d70362057c04f87690eda20e441487550f9e0184003841a8bf31c5404180010b1e025c03986c10e2e1c6438986cb05ea1a1c345901b0bca17e435a9043206238042958f771b7642d470c8de09b0f116c03f8095012e020c039804f1b0e0d6c24f8fdd0fba1f3c414876d013e06c401a8d838e2a360a6c3c09500fe116c84f8fcf092e020c38a80010b16025c3898d8705ee378c6f090c7898a11826c3c0010d921b0438986870d16181434e8d86a13f1b243608713059e1a1c34586050d3a36641698dc2a12f0f441eb8ff51c093f3e22d80830e2a000404a858f0a2601cc0278fcf2077027c3b4876d107220a43aa87cf21ea106a7e7c09701061c540d88fb705ee360e6f18f4d1ac1116e03f87150106000404a858b0b22163c289809700e6013c248845b20fe1d1c1ad8aad1b4e36ec16e8693097a1f7c3f188290f8e1f3c3b98421013e06345e1474785ea1f0a22dc49100fe1c540418001012a162c2c8858f0a26025c039804f19ca0d6c3ee8747031a027c7e4845a8e8f1b0436486091b061d1a672c491009e1f0c16782f705e2369c6c8820d0772106c1e883d71fea37821dcc7130f961f4c41c87f50fb61e8c25e82510d1a1794340407f8e2a020c00080950b16163c04b8073009e1b04365807f08760b9c672818507720d6c459901b05ba380404f903b1f9e3782700c183036238046b0907186be0f1a81dc3d70a26013c3b68829214d406e83f87150b1e1b043658da71f9f0f1c1af852a87730b9c38986870d4a0ee2672c09501061c54000858b00fe12c438d871719ca42fa3e1c4910e261a1c345868d0b4f17942d3407f812a025c04180730002013c1de835b093e3f3c3e18fdd0f9e20a43b6809f036201fc0c28d671ac20ba484b41858e2a3d347d48de280ff025c04a83bd06b6127c03980011f9e1f0c02780831fba1f3c414876d013e06140c681b10f9620e43ae87130872427c557802b00fe11044ef4fdd893e1c54000858f0a26013c7ee83d107ae3fd47e184209feb1c5438984648f870b3c3e14fdd893e43227e7c097012a0ef41ad849f0e2a020c000858b0b22163c2898073009e3f7422d8fcf0be63fd46c882dd1f52027c0d88d589f9f013c04a80830e2a00042c785130b16164404b83bd06b63f7422d849f0d821b2430480731f9e1d1a7fac7150e263f0c2f984651b1600948404747893e1d1c2d3c4210b4e12f222dc49f0e2a1c4c3b4876d107220a43ed87cf096e106c210846707a2116c7e14fdd812e02541de835b093e1b0436486090e2a020c000858b0b22163c2898073009e0f5c20d87cb0f9e20e441487db0eda12f425b84411f823f3e0c6809f059e0b8480d4fc18d1a1c4c5e08661176d025600080b3012e40ec00080b3012e020c25280951b0f0f0c6f14095812e020c256835b0952129438b87190e2602547e086b11b0e2ab46f08dbb0c6a1a4c1c38bbc9f931db441487cf0ed220e43ed804f0e2a0f5c7d2841b0be6144c6c685870d263fda7e0c097010612a46c38fc11bc20d646e84fc19f82361c04b8083095a0d6c04a84a50e2e1c64389863517823f245da86611f9e2ef27e4c6c90d8218842ff4fc1870e02526c3c0970106025425480b30002361c7fa8083095a1b043648609012e0d6c05980010e2618d45da85f31fb9361e04b8083095a0d6c04a82dd0952123405980730002013c0c6809f0eda20a43e7879f203608342f98fa504ae3f246f04095810612b404b80951b0e41fc5568da69b0f020c25684a50e2e1c6404a86b1012e0d6c254848d0166060c36486c10e26182409a82ab05622df40c68bb71b0717cc5e18d8c976f1d1c5db4b7d8fba01cc02790d11b822dee3498f8a8fbb0b5c1708d8c826b013c02e8da31b1617cc6c14095812e025483f8fc11b4d025604b8083095a0d6c25484a5091a02cc0398001009e1b243608609026a3fd43af80950eb2369c6c58fa905c2431c6c39028812b025c67780951f5206c4671475f8e361c6403c846b090e1c4c5bd8b7d0cca2de209ac097010612340598073000206340c5875f026a02543ac9070812b025c04184ad06b612a42468ce9012a339a3afc097010612b41ad84a9091a36b46cb809585c2025209ac02b07ae11ac03f87610ebe20a441d87cf0fba) (ReplayFast.packedGroup 6 0x1f6c341868d097a375c2558da51b9a37b603f87151a2a0e242b58ba29afb09b404a4c899ac20b6c6ad4c798e2a1c4c5cb8c7d18f20a6c1d78da681071db441487cf0ed620ec3c28fa52146020c6f0409580023e9c04a47b5954a374a0f8cfe9013d025603f8001012a07c46f180df0f6a123464447b5812a07c46f180df00fe00043da8de7094a32223dac09503e2378c06f807f000206ec3da8c89954a377c549c35b1b221c5436486c10e2617cc30488c319022e6c64280b50cb60b946418da706260a645494aa58e260bac7f247b5812a07c46f18d9100e6013c25184a71bc2377c20f844986b60f5c2f9902083e3025403f800103e2123422483bd0f6a231e38a848d0002162c38988b3218e37ea3dac715091a00042c58713093e2a944594449891a112452a8e1f093e3dda224c48d077907c62248095118e06e4039804f00020ef420f809f0eda20a43e781c71fba1da441c878b0eaa1c542c585911bf63d346b28dfd02be07c43da81a31afa0b1467941c78e2a00042c78513009e071c70148c780fe1c5436486c1094a12b47e990bd1b3218242f98b9b190a0e945f94449812a01fc000871508920ef46448d9d1b32368439380df1746231c05a8389214132260dc8073009e11241de841f1912027a25bce111b66037c25b4d0d83463fc2644c41f00fe000438a86c90d821c4c3048f77191217cc4618c81173632141c487270cb636cc6f68c8299131dac41d87a90f0a06e403f80731a191126224841f0eca06e4039804f013e1dbc40e87f300fe1b2436086091c1e36746d0857d991215f2707c1b900e6013c04f876d10521e7c059807f0e2a1c4c7e785f3173632141c483ad0e4e36cc70782569f9f06e4039804f013e1dac41d87a90f0a01fc686d0590712083466ec3bb0329112605981b9012a01cc02784ab094e38146cc8dfb07ae0b7c04f876d10521f3c20e81938e2617942f586830d3e384a04ac4490326364404a807f00021c5466e858f0b160ef4289859106b6377c38a86c90d821c4c20b85f30c121f2c6428c811072196c3ed84bc99bb01fc03984ad0952377c1ad8de10be60f5c7d28d050f9a16a641d87d68327064c224c48d092212541de8e02832702540c983bd083e112225bc2e50169112638a80010b1e144c1de80730372013c04f876d10521f3c20b876b10761f5c3b488390fb61d542c585910e26380c25b8467089211846fc444980fe01cc81f846b20ca33cc3ac8daa882f013c0e341938372025403f8073009e12b4254841f013e1da43b5876d107220ec41487db0fae1f3c0c98d951b2e36841eb8cdd1a19064e03981b9009e027c3b5883b0fae1ea43b488390eaa1b0425686c90c1212a4056807f082e37e40c9903f0891105e03981b9009e027c3b688290f9e1dac41d87850ed220e43aa807f00021c5420b8389032e2e6c070800f0006039c2f9841b00c22ea469b441780e606e4027809f0b52416204ac095082e377a7cfc4931bfd105e20b809500fe00041de8f778e2a1b2436087131bfe380c3048727190a2e8c64588c70cb20e246478dab1bdb0b946c34da9809e027c3b488390eaa018c0028ca29b0f1c4c1558d35863602d220bc095082e377a682d0650892369c235875919dd105e04a807f009e105c3b24cf18e4e3e7a3eac047011115f6393857c8ecb02cc03f87150d921b043898dff1c0618243938ba3191632141c486591b561d9464744178372123405980730e2612ac6fc8d9505be027c3b4876b107220ec3ae87850f521f5c0c98449000e189c6d58759055633cc158808083270b7c053807308ce11a42358ded19e61d640238dab2182022a04ac07f00e6013c38a86c90d821c4c2488095077a107c30481931bce36441ad81bb0be6027c6428c810ed21db432d883910521f6c3e784bd0ad6071a0c9c095077a107c248807f00e6060c000804f0e2a1b3436087130372027c3b5876d0ede20ec414881d0f0a1f3c3f981c70a26064c06d841708ca007c01180b505ca33c40a5814502e20d8a20bc76d10521f3c3b5883b0fae1b043648609092201fc039841721461f547e185f308923376832846b1207362c3ac8ce68fab387c28a8e1a882f1c541eb84171c1238343b3c7271909064e0278491077a1db441487cf038e1dac41d87d70f0a1da441c87db0eaa06e436086c90c1201fc38a87130bf2064c230846508ce0f4425c90352145064e25887170e3616c4248807f00e6064c8518fc30be6113c6ce8d590cb242e22fcc4b10e2e1c6c2d8807f0e2a387c6b890590b2e240a0c9c07f00e6013c38a8007001e0f5c20b80610326359c0f28c76838f106c21083d107ae3fd47e18e0c812b124403f8073009e1c5436486c10e2602546f38d910376071c1ad841f0c1217cc04f8c8519021da43b6865b107220a43ed87cf097a15ac21041c78166124403f8073009e1c4c2558de107ae071c7d285e50bd61a0c34f8de8838f1f343e7883b10521f5c3b68449013e11ac16c816999de1d646d34095892212c417d80730002013c0dc85f9083e12bc04f87690ed61db441c883b10521d543ed87850f9e1d9c28981c7012a1f540a6816900c2001c01690a31a2e17cc68247d5815a1c5438981450faa008c2c88da8812b02b403f8001009e1b343608095029605141b1814d02da01840178cdc838f01cc0dc804f013e))) (q (ReplayFast.packedGroup 6 0x27c3b5883b0f0a1da441c875500fe060c6d480630be6000c1ad90a5032d146e6dd835f1b95113e20f87dd013104d638c808d0e2602cc0c184b1011e04d415582af04260b34158802500e6013c04f87690eda20e441487550fb61f3c227851b095e2df46f88e0c8a371c54389846308ce11dc25c869307e504d636086c90c121c5c38c86b1026a36da227cd8d2152372c10490ca811f02cc00084ad011e0f0c0dd408f816600041e1808e878f179483943bb800202cc1e3834b1faa3632047c4ad016601cc389808f1b3a379c16f8da90bca17ac341862f1c39023e25580b3011a01cc02787130b520eec1578213025a36446dd8d7b05a6023a096c6570962023403f8073009e1c5438b87190e264184096809f07ae1da43b580831a2a20e441d85e50a3614543ed87d70d06113c34686b50b7a12f430586390ad62044420862b10561c0c64845a98956029c059808d00e6013c38990b5013e1da404188390bca1f6c341868d097a12e46f684671bc236ec23584691f1633bc6818ddc877712ac0468073009e368c6d3818585aa027c68a80958a2a36c2046c00105f60254173808d091a06141dd852d14aa10ee4638dfe8777061424682e7092e12740ca8f95154a22ca0cac7151c22381421d858a830b123438a8491091e3e7c2c5843b1bf1023604a82e7000202340ca81b91c023ea40c281ba832b0254173800107860654046809505ce41fc02d82fb00fe00041db852d077631e42d4844a87770eec6f145a986be2aa2225cdaf0777037c05a43b7a17a36ac1ac8ddf1bfe0d7e38a83890e4e2e8a1acce030537129c6fd4195811a0254173907f00fe01cc0008715032a0e7c1e3835906960d7c14d87b50f06112c07383b70f42163c80d851305ba024214dc195012a000417383c706be0d2c7d4808d20fe01fc039804f05361e0c22583b70f4212942548daf1c0a0b741dd43b78d821b2c2b2852f076d112e0ca809500020b9c1e3835f011a41fc03f8073009e34bc6908f9505ba34b41ddc09f1bee16a43b543b780e61c5438980e70a3a315462c866d01210a6e039871b0e2a1b0438b87130d9612b425381cd0b6214bc6d78d2f1afa039c28e8c55053602420cac08d012a0b9c83f807f00e6000402781950bf2069404f876b10761f5c1dd844b00e6013c04a907f05ce02340ca85f9034a027c02d807f00021c541db838917461c9c554c0b501be38522fcc2fb009e1c4c343868b154a2aa42f28de3212e0b6c8104195811a025483f8073009e06540e681a5013e17e46f184a51bcd17e63b5883b0fae02340e6809520fe01fc0398dfd111612942548fd31bee38120e6c4ad094e38420cac08d012a0b9c83f807f00e6000402781cd034a027c3b5883b0fae06541ddcda71bc60d6c7ca8df71bc10656039804f013e1dac41d87a90f0a01fc1db838903290ede03f871519e241620e6c073094e378c1dd8dae811b0254173805b000233b40e681b9011a38021d4c52b0b1d07367e78ced012a01cc02781cd0752027c3b488390f5e1f6c1db85f91bbe31e683f807f00021c543898dff0b16380c21d8dab07122e743c9c6351bf117e686e8dfe876f01cc0278095039a0ea404f876910721f6c1db85f91bbd0ede676809505ce016c00090d90b2e02346b241cd99da025483f807f00e600040278715076e07340d2809f0ed620ec3eb844b1b4e0d6c6f38df70b1610ec6f0444b8eda20a43e7876b10761f5c3c2809520fe01fc0398001009e1c54445858f0b16144c21d841b0f26003c225488b80fe01cc70f8db3111637dc70441cd812a0b9c83f87130d0e1a7c3a381cd1bcd1d1e000804f0e2a163c2c585130b221d1a0e6c4b100ba1c543898db3218a073470443b799da025483f807f00e6013c38a871318f2069404f876b10761f5c2fc8da706b637dc1db8de08bf333b404a82e700b60004046876f103a1fcc2b2809520fe01fc38a85f90e4e2e8c2bd83890b2e356a63ccced012a0b9c83f805b00fe01cc000804f0e261a1c3468c8918f202346b04c798aca31e46584c89812a0b9c67687130d161794343869f0d1a41fc02d8001011a12c4039804f00ba1c543898f5d1912027c0e680829ebb3d7485c4ced99da3f3e04a800105ce0f0a6fbc3d720c91e863d08db29afb1c545d18b970ad62e32682c1b91bbd33b66768d051bbd1e263c48de09a0b025483f8d7d19da01fc38a87131c0634146d58389173a18d46ff84a91bf1341638a8cf099db025467681b91bed33b604a907f1afa069403f8073009e027c676876b10761f5c7e78de706b612a46f083d71a093f3e04a907f1afa0694039804f013e1dac41d87850ed220e43aa8ced00fe37f41c48e0f832e000c0314dfda0fe36cc25487938eda20a43e7876910721f6c83f90590f2636b2676cd7d012a33b46fbc26d1b9933b6039804f013e1dac41d87850ed220e43aa84b10aca12bc03f87150e2637f41c48ba319da065c3938df701c2000c07283dd00c2345c231814d0096100408f4dfd8962421404a4d7d812a41fc03f8073009e12b40dd8d7d1bbe36ac1ddc38905b6027c3b5883b0f0a1ea40cac195032e00341dd41bb837206ec6f34d7d80e6013c6fe809f1afa383c16d8dcc9c1f025483f8d7d1b4931e6258871b0e2e07642cb85b118f137f66be84ab095a0254173907f0e261da404188390bca) (q (ReplayFast.packedGroup 6 0x113c046827f026a42d43da8ddf00e6013c04f876b10761ea43c28083053603a403f871507122e8c0cb800d053a0ac415b82b30f42013c04f876d10521e7c3b488390f5e1c4c7c98df3074e41d23dac083089e01cc027808d026a42d404f876d10521e7c3b488390f5e09fc14d80e900fe1c4c6cc8de3041a3e4c6f9834b0d021de4804444f837206c46c181ba84ff04d413f808d216a03a403f8073009e027c3b5883b0f0a1ea42278d910712065c006829d05620adc15987a199ce40cc6b9444f8eda20a43cf876910721ebc253804f0e263e4c0a9834b0bca17ac340868d0d3a0c343bc8de884ff023485a80e9010601fc039804f0e2a1b343608d991bc608340dc8389089e328c15985eb1b02384c13f83630ef22d9a09ac0e9010602343d084a71262427c6d381b902691e8607480830e2636646d78de305be0bc415782ab037217e610382b1089d03a604680e9006a116c074c08d01d236fa096c601190903a60468dbb037201cc027812d1b960b8c04f876d10521f3c041807f0bf241fc07445f99b96370c3c184a51fb904b60468dbf011a36ec0dc80831b8624c4074c12d1b45020e04687170e3212c4041848d0922290407486b50c5e03a22d3c389069e2c32074c491092a380c389848d0d021b24360808f8c421812041c08d011e00d40414099874a0c32041c099010603a46ef907f0962023438b8719011e1ac4041807f0e2a380c6d5869307122e7a074c0990962023438b8719011e1ac4041807f01d1113e039804f013e1db4414879f00fe3e34127834b0ef103ae38a86930e4e323a074c6c90d82380c30487a6813302340418dbe811f116c04184b1011a01fc039804f011e026483f8185048e12b40dd8ddf1b56027c1c4876b10761e143d48197001a3ff204cc0831a0a020c6ef84b10106023c32b808d00fe01cc02787150e2e1c6438982d5013e1dac41d8785089e1ad4305809907122e745d18197001a03ac07485a7173616f437385f5104e20222d3cdf31b290266039804f0106023c16a809f0eda20a43cf8099026a1c4c826444f80e6013c041808f05aa027c3b5883b0f0a1da441c87550bf2020c04780990e261a1c1788134813301fc039804f0e2602cc25681bb1b2a377c16f809f0ed21db441c88290f5e1e7c04c85e50d061a347c5830d05621de4155834b1f2636aa04ccd95009e054c7c2408f811a36fa041c4b1011a01fc38a86c90d821c5c38c871301061ac40478aad013218243d385a91b1a17cc20bd01d1901023e258808d0e2e1c6404186b1011e01fc000804f0e2a105c83f844f0f4206e40dd835b0b1e162c34987a70a2616442d347a18106105c83f81a500fe023425887170e321ac4227808f00e6013c38a8713013e1da43b5883910761f6c3eb87a106b6369c3498df709720fec6f047a18106105c83f81a500e6013c04f876b10761e143b488390fb61d5403f808d09621c5c38c86b1089e023c00087a10bf30e242fc47a18e2a36dc3498c8f097a1c9c2c8858b1b65105e258808d0e2e1c6404186b1011e01fc039804f0d921b0420f8609082e027c0dc835b0f4e36ea20bc6c10d92182420f84b10e2e1c6435880010e2a1da43b6883910521d543e7879f082e144c2c787830f4e3ee402c87a08f4f1a4c2d447a18a2600040278da11f72018c0338005029a093c1a581488f071b0436486090e2a36ec6c68dcb1b8e19b639385f31909020e04784b1011a1c5c38c871301060bdc1c3c6871ea61a2a041c08d0962023c0c280010e2a020c0dc81bb0b1e162c289859119c9061638b87190e261e9a041c08f011a01cc000804f0e26020c85a809f0ed21dac3b68839107620a43aa87850f9e1e7c2fc83891b2236a47c9806300ce17941a58007029a1a2c20d80ab0a2604ac0a48d26825b01cc027808d216a027c3b688290f9e1dac41d87850ed220e43aa829700fe000438a907d110e065c070800f0006039c20d80611752348a041c08d025a020c83082d31b21020e096808f00e6013c389809f026a34c41788d6b010504d6039804f013e1db4414879f0ed620ec3c2876910721ebc3aa807f0e26362c6d38da900c6179400180050d02065c127868d07420c32096c08d1b76368c69882f1201604b46e3408f8962023403f87150e2e1c64389808f20fe04d455686b1089e06140dc81bb06b6369c25486931bc218d4643418580fe0234047907f026a2ab40d28073009e027c3b4876b0eda20e441d88290eaa1e143e78185070e17e603f8073009e383a227c7150e2641f46e58b9d17460eee32d8b9e830b12c438b87190d621c543898da71b4636dc3498c8f190e1c9c3328db31f4a12a46d64135811e02cc00084ad026a06ec8388fe0826b02cc00083c3095612b405380b3011a01cc0278713026a42d404f8769010620e42f287550fb61a0c81c868d097a12e423381851c1211ac0448cf8830b164c6f68de4826b12ac256808f20fe0234039804f1b4e36cc0c28da2811f12c4046807f0d921b0438b8719011e1ac4304844f026a06e41ad85a90d260eec6dd45a98e2a1c4c6478c870cca320a1ddc04f1b1a0eec2f99026826b02340478035011a023c2278135052e01cc027809f0d821b2430484b10e2e1c6435885f90b5236746c88da109520e247e48fc3176d17e614b808d089e01fc2d48d9106be36822d4c073009e) (ReplayFast.packedGroup 6 0x403f808d1eee1c5436486c10be618244618c850e4e12da046c00100fe000c06180b9018a003c04186c90d8218243b285f30e2a1c4c6408c850cb6130c2d440838e2a1b2436087131b86378c70a843f07120d7c5ce8ba31c2218d43328e05173612a40ca8608801f020c2538aa50006030c03f8dbb038e000404184a7154a000c06280c3001e36ec1c4807f0e2a02dc44380b505ea03046ae86cd0d820dac46d83628107000c06280b9018602dc03f80010e2a370c6f1843f05d60e2444380b5010609b46e9408385360bac38a86c90d8236640c98b9b0c0a0a146e94003811a000c01a845b0007000c046807f0e2a1c4c04c830114aa03a413f808307122e745d1866b1c3e3d346b8826b879a2d9a041c00306022954041835b04d6379a180c099000600041dd830100b60bd481884171bbe125c6f044178e2612343438001206201fc38a83891f322e7421e80b5099a2dda180c4171bbe105c1dd8301013201fc38a838908763d345b383cd1ac910ee21d807f01320eec18081c7071201fc38a80010d9a1b041b1837316ce0f346b680dd03f510ee03f808d0106000c246809906020eec20b838908760a5c38a871908ea325415b82c914bd10ee04c838900fe1c545d180030ade2e5c2bb8b8d0932159414b808d211e071c000871b0d9a1b0438b836b027607ec2d7441787760c0404c8003091a000438a8713092e127420b8de71bc2431c2c544178006127424b8083011a01fc1c484170e6e1d0220bc2970e2a1c647048c95059233e41f9c2b714bd0eee04c80831bc637ec0468003091a06140418497093a381439b8e108603000c2468083011a00046e1830105ea14b481884971b810c060468dbb013236fc0018083011a125c24e8dc10e6e371a04cc0030106023403f809914aa03a413f8301093e10ea1aec3cd0ec50c0638a86cd0d820d6c6db8e1f20fe3d346b88e1b079a057c3b1893b06e60d8a13fc00314aa020c70a8e1104d7127c46340e9a002372a04cc00300be36ac24e909321b636ca02fcd312131003e6e18da305e23e02001c08d000600d422d800381d2020c046807f00e6013c227800320fe091c04f876b10761e143d4805f0132003c6ef83b7048e113c03987150e260e245ce819704fe0034072829d05620adc15984750f260d72007c09900be020c2278073009e03a4046800320fe091c04f876b10761f5c3b488390eba01fc38a8713001e378c1ad8df71bc23254251826b19dd003e04c805f0106113c039804f01d20234001907f048e027c3b688290f9e1dac41d87d70f521e1403f80010e2a1c4c1c48b9d1746065c007800d01ca0a7415882b7056609fc180835d06be199444584230a26163a1aecd1719f63624024902a86031c5403f8389174601cc05384a50946222c8358727010e345c0248d8884ff1c545d18713173a1c5c38c86b10776385204cc00320fe369404c8daa826b1a4464740998132000c83f80831b4e017c22780e9011a091c03f8001026a071e3bc8762826b41fc039871506960d747c18d210b1e039c84d4099800641fc0418daf1b4e017c6db844f00e6013c074808d048e027c3b5883b0fae01fc38a84a519e2222a02fc083089e01cc02780e9011a000c83f8247013e1dac41d87a90f0a1c4c17a805f0132378c253868b0bca20846ef409985ea016c041808d00fe01cc00087130712065c00680e5053a0ac415b82b30132129c818868b016a3e642f280d31c3233ca04ccd1319ee36040c28049014e021a02fc2f520fe1c4c6d784a70d1617944108daa8007020c22780e900e6013c09a841f013e1da43b5876d107220ec41487550f5e1e143d4879f038e09fc6ef807f01060a5c1db841f089e01cc38a871307122e740cb800d053a0adc23a800306023682001c083089e01cc03f8389032e000c0708715110e2e8c000804f1f26054c02f834b013205340a1878684ff071c6ef81c71b2a071c041844f00e6013c09a841f013e1da441c87af01d2023403f87150e2e1c64389827f03e2380c04c8c8b0cb240f464740998e2a1c4c332866101322e7213fc1c71b5507c604f876910721ebc38981f119460d2c1038779055a0ac418241c78106113c039804f026a107c04f876d10521e7c3b5883b0f521e143b488390eaa03a4046807f04fe071c1f983891b223fec1ad43f38d821b24304807f00e61c543898b9d1746065c5cd800d01ca199414e8d1707e60ac415b804b205633ea0e3c6c1026a1b24304841f0106113c074807f00e6013c38a8713038e36446d3835b0be632046518c85040e196c15682b11f15071e03f8083026a113c039804f083e027c3b7881d0fe61db441487cf038e36846c584171fba15f46ce441781662a3a0e3c07f010604d436086c90c12113c039804f083e027c3b688290f3e1da441c87af01d21c4c2fc87a1038e1a347c5830d05621de4156834b040e093a0e3c6c10d92182403f87150e26071c2f984170b51071e03f808d010609fc039804f013e1db441487cf0ed220e43aa80e9038e0fcc70f8fbd084a38823d0c7151b6e2a642f98b9b075a32122fcc07f011a020c09a827f0d821b24304844f00e6013c20f809f0ed620ec3eb80e90e2602cc25284a30f420abc2fc82aa8f4336dc44585f31f3909fe36086c90c121c5438b87190e2636643588e150be6105c64141358106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35546a88ac3093e1c9c20e88d90f9e20a43b6809f017210f464a8ce0860300d404180010602297436086c90c12000c0008d4d1aaa34f46a8821701be1c9c2f982e511ae02d2180c035000601fc20f800114ba031445980031aaa34f46a585f3001d085e001906c8107020c10b80b3015a00d483f82711f1e1c54000819f00420c0436486c1099109c60018279000235346aa8f95208d085e001808304e202cc13c80010e2a1c4c10b83591a92067c01082af1b5618d46fc8f951bf509c6059800304f2000438a8713094a3f4c2548d4d1c0a067c31a8021055e36ba10bc6c1006a1b2430480830166000c00086cb042e3e5470a8d4d1b3238442f98f8f0e4e34bc297851d18d5085e001807f006a107c0008a5d042d02de36086c90c1236cc09980b6842f1234059800304f21c4c6aa8d3d1a96411c03b8759055e338410380b92195020e05980ad006a000438a86c90d82020c10b843b1f1e067c01084c90601085e001808304e201fc01a841f042d09c6059800304f222ec254879304e1085e062848d0166000402787150e2610ec7c7819f0042038407782af1b5636546958d0f00ea0d3c0a8821681331234059804f00ba02646c58d2100ee0d3c04f8feb130d10ee0018d48882f031424680b3009e003c04c8d2d1a2201d41ddc02d02a23f2a041c03505c6020a1d7c6351a410b8e0008a5c826736dc2f98d8a816f36dc6c58d21012f1c9c1a78b58810712c400182791aaa020c83f8d3f208e12a46a8872707023cba041c0031aaa0b8c062848d04f21c5436486c10c1234f42f98097208e12a46a880830ecd025e001804f0eb204cc67040838006355469e85f30d821b2430482e3018a12c4246804f00fe12bc6a8872711b2027c3b4876d107220a43ed87cf0ce900d60018001016e00d438982eb0d0e0ef4000831d217d00d60418193087a000c00087150d821b2c24684ab095a01fc1dd80351a9a07347028f8f033e01dc697852f01c2147462c8b8d075e025a1ddc003095a01fc2468193087a0bac027827100ea0b6c04f876910721d5420b4035800612b403f84ab091a020c0c9843d05d6000438a86c10d9600d404c8d4b1c1201d416d8f8f033e34b429780e10a3a31645c68097875a024201ac09720fe000c256807f091a02b40c9843d05d600040278715006a3e3c0cf802101c203bc18085e51f4a003c3e882db103a36cc6908d070efa147486643018d9a1b04131826d06c900d604b907f000612b403f848d014e064c21e82eb0e2634fc16d8035001e119c234846b0bca351c6708683008e0c640454097800612b403f84ab091a064c21e82eb00021c5404b8d970132352c70482df00ea0c0204bc003095a01fc24682eb00021c5438983bb1f1e067c01082af012e0b6c1fdc2df1b15025e1eb8077032610f4175804f0e26003c04f85e50eda1a0c414869f0f9e025c20d43bb800612b403f848d032610f417587131a7a0b7c00785e50bd61a0c34f8d528107000c0008083016f29746a240838326000c000843b000600040418a5d1a91020e38982eb032610f41dd86870d1a1a2c2f280b705b601d4001804f0e2a12441de874700fe027c04187690eda20e441487db0f9e412c25c83fb1c1110f60018001018a10ee52e8d4c8777000c256807f0956123405b82db00ea064c1758001009e1c5404f87690eda20e441487550ef6105c1dd8d4d039a3e3c0cf8d2f01c203bc28e90cd1a25105e0018001009e1c546a48f8f033e34ac0778d0f005a433a1ddc0030002013c38a80831a9638247c7819f1a5a0384077851d219a3442185c003095a01fc255848d00021c540418d4b1c12365c180cf8f033e34b4070834f061502de0c98003000202dc83f8a5d1a7d0a6e20d827f9f5e1d520c9c4a71549023600180010e2a1c4c6a2808d1b4d02de1de827f05d6000c25584ad016e09c404c807f05be064a13fc0b9018a10fa0c9c077091a0bac001804f013e1db441487cf010635340e681931f1e3f1c69742718006000438a87131a9202346d540b78006000438a87131a7a02346c540998006000438a87131a9636b4046d007033d020e0018279088200d203fc1bd038234cc7c78d50806b01dc0278713001e027c2f287690d0620e43468ffe801f013c03b90291f49000e00180c10186003c03f8d5d006a0bdc3a9407f8ce6003e00180c50186030403f800f011a020c6f7851b1b8d020e046800100fe000c06180b9018a003c04187150d921b04389809905ce3e5405b835b1bc2377c31a82711bd217fc2f38c80816f000403f8003018602e4062800f010602641738f95011a02dc38a871307122e7485f84a504fe0d7c875427f80fe003c04c87150d7a1b2436087170e32099413682710bba38842ff870d17322e6c3078ba081330234000807f0006030c05c80c5001e020c38a8713013233bc1ad8c950f1106566c8835b0e2a1b2436087130c12377c2f98c8081331c540008003016e01fc0468389110e03140078297013202d41888a5f072a2d9a04cc71517461c4c5ce86c90d820edc3048b9b0cca11346d0408d80fe000c06180c5001e03040468def1b4641fc3c18dbe811b000403f8003018602e4062800f0106030436486c105422abc0b4808d00b641fc1738db31f2a112c1db82711b6a17fc2f38f9c811b000c05c890301820314557800f0542) (ReplayFast.packedGroup 6 0x1b2c256818f039a32f20c7c4ad0012000436086cb0602063c0e68cd68603000436086cb19a2073629282d8831f123400480db032e003c7ec8547031e20ec3e687f1039a05bc16c85130af2164410142e38c0a1a0a16cc16f00b21b343608149048b0a0c1b141cd8a8e3764256848d0326000438d87150e2e332c667838907ae2e8c0e685ab172d07362b5841a831f12b406d81930e361c5c006816f031d00363d487850a8e00040068cca8013064c1758059001e00040e68cbd1a9a34e406b80c9001202d20e6c3bd0326065c00784ad0012085c14d82451ada03240e6429b9c0a03246b3424587121c5c38d85b10d821b2c2a385251af9085e6f180c91ac100361c4800d19b9067e0008cbf0192334a0cbc001198a0a0c6d240999b6e1b243608dab0c1204cc7ce400f801e0b6c16c8d90801f0fec6d340099bb212b424681931fb2000404f8009001e026404eccbd0506350a04cc48d1bb2027c3b688290f3e12b40008099199636446ef828702a617ac6f44099869600040e38f4f0506374404ac5471bad003e2468dd9013e1db4414879f05d6003c7b08d3c801f12346ec809f0eda20a43cf84ad0d9a1b0400783631f2636446cb8d9d011b151c0e34067801a0a72007c48d1bb2027c3b688290f3e1dac41d8785095a00040078389001a0a0c1278cc2801b003410681971b2e151c6ce40359fa21a0a007c0010506332a004c76f103a1fcc2468dad1a7e36ac6d78db31ab6151c2cb80950af1000e25681848003000c82780010786000e001800905c63512004c0350006000402787150e26003c004805b20fe091c0468099012602740da807f0952163c2c58ff508c2019c28983d108ce3e3c6a08d491aaa34e42d2841b1a9a1f2c2c4824481331c4c38a80030002013c36087170e321b2c04c8e031b7e35246d580c31f1e067c03a802308ca118c24684a30952119c04f8dfb0d6237fc29787690d2603ac393883918e61f6c2b384ba8133000410b8a5d0131091634984b88133000c000804f0e2a350468c8fd91aaa030c24f809f0ed21db43b8883910521fd43ed87cf103e02647fa83d10836144c28e858f1aa1085e0018001009e3e3c6a08fd91aaa030c24f809f0ed21db43b8883910521fd43aa87db0f9e207c04c8ff500460f441ee8d4700623eb204cc0031aaa127c6a080c30e2e1c6425184a91a9a1ac46a8824501d5023602d871309560bd47ef818480131c5400780030002013c0048093013a01fc254858f1fea019c28983d107ba3e3c6a38d4900620a6c0314009806a418438a8003000200246df8d491b2a030c7c7819f01de0232004c035001e0b8c83080990006013c6aa8d411a7a2b0c24f80c31b52409c004825081331c4c0018001009e12ac6988ff500460f744038d471a82352469e8fd91a7e00c406180630eaa20e43b4879b013e054c24885e50bd63534340869d1aa5003e1ac800f013241fc171821684e30ebc69b41bf9b82368c31a8dca8133003c01a841f05c61b0436486091166000c38a87170e3235546a08d4b1a7a17cc04c81b500fe34e47a686b11a9a2edc34983b1195502662f9807700061f246a0400f801e0d62046cd2b011a343a007c00114ba003a046c34f02a20e12033c00300021c5436086cb075201fa007c00f006a000c38a87131a82352c16a807700ce061417a868b0bca38640da807f1e9a34e2033c3d7092e00d40018d4105aa030c69e8fb705e234fc106808d1a9e1c54000858b0b22163c2898003009e106c3e583b9107235343aa8f4d00ce057c69c408d800634f47db82f11a7e083424b807705aa030c13c804f0e2a1c4c03f8d51013e3ef465187690eda354c2f2883910521a043d787db0f3e1a3434e8309061a093c6a68299074e12e42208ba2801f00d40018001009e1c5438980b3091a129c256843d00fe003c7c7819f004203bc1578247011a37e46958d0f00ee0eea046c03501661c4c38a8001001e067c01082af048e03bc7c78003095a01fc25380ad011a02642f281be848f42d41238da2837f105c6d78e051b8601d470c40998d9a1b0438b87190e261a0c13186b504ea0d92046c0b30e261c540008035001e067c01082af01de03847c78003095a01fc253843d091a013c830809900ea027c3b488390eaa023421e8d991a5e344c0a88350811b00d48308003095a01fc253843d01661c4c38a8001001e067c01082af1f1e0384077809900ea1b34360836b0616071a007c003095a01fc253843d091a02cc02787131a82352c6a68d511a920b5403b800f013e17943b4868310721a343ed84bd0107164c6a74035800609e4000804f0e2a1c4c01a80831a8a1fb41ad819f20a6008c0778d0b02a2023403a82dd0c6a3784232848d094612a421e8de7037e3f2a046c083011a0b946d34083806a000438d87150e321c4c041830120fe0b9c52e8271042e12c42308465204a42fa180c30106b3000452e843a860300d420f80830006000402787150e260c042c7851306b21194012802307a2201c6aa8d3d1586127c21187d30fea1e8c8408003009e054c69f435981061c5400083010b1e144c01a841f0d821b2c1ac8f8f0a550d664598003009e355469e8d4b042e17cc1eb82bf084634ec3e982090fea1e8c12843018d8200d43648609083e020c0018001009e1c54389807f0602119401183d1100e)) (q (ReplayFast.packedGroup 6 0x1b340e9809105060d8c099c095038d035e1b58d2d069e2c4c5ac83a5165102761a7830b0712348204cc7130266025e1c490d2811b0004662838905b1020604c8db280130024000809c8013002414b808102d20afc6bd80331b22014c046906906b63784039841f0e260b9415782071bbe0f5c2f980971a4e039c0db80130e7620ec3b587cd013e3f1c05f80bb1b06379a04bcd91011a0d6c6ef85f30d821b2430480011996002414b81691bc21c4c17282af004200743ac871b0d9a1c64141835906c60ea40a184871bc605ac0b7846b19fe2802040c1b900e60234004871305ca0abc00e86cd0d921b0430480d706d6025c1d480811b2e34b47068fc3069e0642040c7190e361d6424382bf05ca1c4c15582b1055e007403981b906021b0436486091bb2081c14b808105420d441418d8e86a31c6438d8487069e34bc66f8d2b08d61d7c2f983ad186d0a863ac82970e260a841c0890306a23662150c7150e260a845a743818e2617cc6fd8cf306a311ac59c866516750a865ab8441166d02060398d371c2a0a845538e0301ce020204bc6cd0d8201cc0dc80d706d60234364860906a2365c6968e0d1f86025c704435180121c4c17282af003a0afc3ac82ab0562023403981b906021b0414380d70d9a0dac122c2450d821b24304871506a236846ca8d9d1b3e151c2f38b4e86a31b2c360852f0e2a0d445a78b450e723ee470143518a8e387c39c8190860322cc6ec800119a20d441d4809081af1b0404686c90c1222cc6ec80090e260b941578021003a0aac1588759057e0a5c38d86cd0e320c041d484870702035c14180b506c6050c0a5816b02de160467f8ddb076e240c6cd8d991ab216644ff846b1ba10ede6e78d5f1ba637542f9859914510ebe4e689b9074a26ea1d4c0df070b129405a4301811a002438982e5055e0d64048c6c10d92182400087151986336c6678f4f0cda335a046c0090e260b94157875900021c6c36686c10e321b2c0c98487012212b40468d511a9235146a58cbd1a7a3534670835908d60dac68c852f069e1474599408d8012024425687190e361d640c984870e260b94157829700021c5436086cb011a332c6f08de302d2379c6ef835908d6151c693852f0a3a308a048c71305ca0abc00e8d870d0d0236039830103261c4c00482e505560ac41578759057e0a5c6ec874321320e041ac808d1b2e34b46fc8e0519ea382416f834f01ce147405f8090811b1d0c36086cd06d63764039875903261c4c17282af040e0aac15882bf070a039c0468e111bfe361467c808187ae00cc23580bf0102004c14fc29f0ec10e1638c871b090e1c543318d2f19be11ac5bb8c29075a2cd21c0c00106a233421acc021003a1b3436086cb05060d8c292814a86a300046618cd3198232dc16f803308d602fc0cacf970101002636486c10e260024180906d037237846c88da706b618d43048ddf032a17cc0c68bb486030c046a2874300fd0c063a181ba848b071c0cbc5470cc60d3c6ce4009800200240c7c24519950026360818f0d9218240cb906d0d9a00241b583890602365c6968e0d1f860d3c5894301832e063c83686cd0d8200241b58300861b26e41d389ce86030e2416c83010d821b2430487130616368431a90ae86171c4c1a78d2b1a6e09c444943018d821b243048713162a2c4c31a8da11c0617ac1438e2085b300043898cc31976438c66d4197831e41b436686c100120dac6d38d8b1a420d3c099c6c90d8236ac304813303230e0c589418f8d9a1b04004836b031e351469f8d3d1a320d3c36086cb0e8635242978d510a3a0e04585418f8012063c36686c106d61d0c0c88197048b0a0c6e641978d961b043a1852f0712071c33181971b2e37e4704834f0a3a2c2a0cbc6cb0d8214bc33185471b3a37fc1a78b0b0a32385a0c8c6cd0d820dac0008715198632ec6658f4f0b4d063e36686c106d6369c6d68d8b1a420d3c69087150d821b2c3a18dab0a5e36cc28e8547168900260cb800920da06440c741cd9c3e1c6c38b81cc831f036c7ad86c10d92182406d80d70e26063c6f08d911bbe0d6c54985f30c6a12845da418f8d821b2430480d700b20e240c78d971bf238342f98bb7042f0c5405a418f87121b0436486090e361c5438b8713031e162c2da8287042e18d45da87391b2a179c6cf42178d821b2430487150e2636847018e210bd62e6c5da8441098a2de20c7c3890e26063c31a8bc10e4e305a0c7c6c10d9218247018e1f0a8e0a1c0c741cd8b620c0470a41918012065c0c880db05b205bc05381cd0b02080a0c8c1970012036c246800f1fb207342528dd90322365c6fc829b1f7e38320c8c0091fb2065c06d81cd1bb21294246800f032236446ef8217089106461c4819102bb05746fd419187121b0436486091bb2123438981910c6a06245da883b0ed6027c0648d590be635920c8c48d014e016436686c11b4235c410680c9013e1dac41d87850f520a741588a85032203840728d1702d609140a143018e2a0e241af8b970b2e35c20e6c4af09620a1c0e68de11c1238341c48727204507360e68de71c3e0e2431a8c16839b1b0436486090a8e0edc0c781950c6a0d6a0c7c71507120d7c5cd8da10bd6388206dc0010d921b043898cc31996334466d83890c6a18244498cce80130164175800901b602d400480010d82) (q (ReplayFast.packedGroup 6 0x359221dc053094e1c4c1e680c716de11042228b61099633f434043b780021c543898cbf079a2dbc1db8b66883f002403d826b20c2129c38a858b0b220c2c06980010e32331c01e8db904fa1314163808a87f71c4c1fd44178c4e106a1d7c715094e162c2c8858f20c200043898cc51b46356c1e680c7039a0ebc1fdcb6f076f11042628b60839b00f402b86cd0d921b043658359038e0dac09f842707ca09f40e643af837201cc0c581f30f2220743b79099013d0c2e02981b900e61c6438982c9076e0e2410683af06160fec67182b7017a298c14e844519990fee1fd838906161c6c38c8713079a2dbc2208b61084e12221fdc001197e41ec65b43af871200046638d5d19d6068c4c682b9075e35da1dbc1b900e61c543898da319d2356c0d180bd079a0ea60f989f513da1e44222908684d7014c0049061037201cc389808d01ae09ac1c483a906a2151c6b683cd018e2dbc222809f0ed620ec3c287a900ce0acc6c2827d1bad0d4635e87150d921c641ac8b67079a109c13e82890bc2358c6ab83511add0ea635e87150d921c646e3854706b2109c13e82891b7a17846bb8dc906a3174c5cc426b80f212c483081b900e6368c6ad8db317ea031c1ae8499013e0d2c3b688290f3e40da06bc7190592035c1c4826b0616151c6b6907b19f10c2e38a8b6714be0f3415b8ce284d71c546ae8ceb1b8e068c2a389d681af1c546d18ce91ab636cc0d183cd0a8e27b2046c0010e2a33146638cbf1e9e0e24135407b80121c6406b807b1b160e24046830b095a0d441de82c704fa363a1a8cd8d1b16366438d87190592121c673846b056e2962185cd8b07120ea46ce408d80f6362c1c480091b1a1c6c38a87171ab20f345b38547011a367203dc00901ae41840dc80730e32014c03d82d9095a0c2c1a88389041a0ef415882c7076e0a7413e87ad0fea1dc46e9820f891e083a1dec03d01aa1c6c36486c10e2e1c64389808b090210a435a83bb8c0a1a021dbc719058e0ebe13e8db886a312b438a858f0a2641840dc80731b4636bc0658350861712b438a858f0a26162c2c8805320c21c6c38c87130592121c1d783890616370c67b82b714c6297c2208a588617014c0dc8073091e0edc67580cb013e1db4414830b19e50ede2478053037201cc05f846b21210ebe25687150b1e144c83081b900e6368c6748daf017a0d46247809f0eda36ac414830b87ae429a16cc05320c206e41858351071208341d48e11091e0b621d4c71b0d821c5c36585470a4a16ac6be42d981aa01cc6e380cb05b2027a1a8c03d01aa41840dc80730e32368c6d98daf019612642a3809f06b21da413e8839058e1f6c144808b1b6a119c34a84b886171c6c38a87190592121c185838907020d446e18e11056e151c52f43818e320b2438a8ceb19f2151c52f88d304fa0d6636686c106c6071a1a8c71508d629645bb82b70a8e371a185c71905921c5436686c11b4633a46d98daf0a8e11ac53d8b771852234c1d6827d06c62cd203dc00901ae418438d87150e2e01ec0468301819a014c0dc8073036e0e24106829f05b31dac41d87a9053a0a861588df4853f09146e18d691c22031c8594245891e027c06580c91ab906de38b871b0b621c546d18d5b1b6636bc04ec3cd0a8e165c5f7407b8e2e002438d87150e32121c046871905921c6c38a87170b6206dc1c4809d0a8e275c5bb8b9716ce297c03d81e719c506de38b871b0b62368c6748d5b1b6636bc23583cd0b2e2f2206bd061037201cc0008cc319a6331466380530196123c1c4820d013e1dac41d87a9053a0ac415b82b3196e330402280d7019e021a06bc3890e361c5438b8099011b12b42da858a80131b3436087130d96002405781af011a35146a58d3d00ee014c16f80d720da355415f87590556126c69d8ce1056200cc0db81950176418c69c85650e4e07141b58d191a9e14a41a78517169906de0008cbd08da11ac6a384271a99035e69e82df00a6352c03b81af016202bc38981930d1635342f2848f01ae1d641578ce1040e06da06bcd4b0326353424780af01621c4c34585e51a7a06bc12280bf01ae3382122c2df00a6430a0e6c21f004d035e0588713015e1a1c0c980d6836f02fc65141918e2e1c643558e1519f638842358c2c82d7000466d8f4f19ae32fc1af8cc50eb2343465b41698a8e0d7c0e640e783160eba06bc3192009027667c8d6d1c22068c23589d081331c5c38d85b100021c547a78cd719a632fc2cb8b9681231c543898b15161a1104583408d811a00040c7408d8d82002405883bd0d921824366808d1b2e38347e180d701620ef47068fc30d821b24304871503a638243939023190a062c51e408d801202c41de841f0d821b2430488b31bb201cc0d780af0d9a1c4c0b4836b012207240c8808d052e0afc3ac82ab055e0ac41038099013a365468f8d59120635cc1eb80e7034600cc05d8013053e01f204ec34f1a56346c66f85f30176328a04cc001013a02646ca8cc30bce0a1c6cf4099813a02641438738813b1c540b540998002333c65b8cbf0be6068c4e3408d8d821b243048713011a0264143809d1b2a362c6cf83890c6a37aa0c8c6c10d921824000871519b6368469b8e03050e0d3c71085eb02d72c4c5a7818b138d024636686c102d20dac00480b1077a0244143824482d31b0400480b1077a) (ReplayFast.packedGroup 6 0x126c04f876d10521f3c1e680010e2a0a7c2c785132022333a14fc0010e2602cc25282ab05623f9a135c3cd037201cc000871b0e2a1c5c66d826b053b162c2da80cd007a1314044426b80a61c4c0598fd305560ac45514173a0c206e40398715013a02cc2c5858f0b22144c0b98d591ae22a1c6718053017a07f604f876d10521f3c8088d6482e706e403983cd018e07f467381a310be05ca0fec1b900e6014c0b981a319f6126c04f876d19e620a41eb85f30f9e108a0b9c7150e260ea209ac009001a1c540b98135079a07f46d08c191b3a151c44c805e826b1c5c38a87191ae235b42a3872706b20a2435681351add07f60fe80530936017c1e686c90d8218246ff82138be60e0c5b641fd818e014c83081b900e6387c52a8547013e0d641ae876d069620a43cf827d049e08246c4417380021c5466d8cbf1e9e335c1e6872717f5057638b9061037201cc000871b0e2a331c6c68d5d01d2372c029805f1b8e05740b9858b0b6a07f46df85f3202a403c0db41fd8e26081c10482ad058635da0dbc05304a105ce0298d5d0e2602cc25282af1b8636fc10380c91a51057602981b900e61c5467580bb013e1db441487cf013a02cc809409d8e321c4c7d982aa80bf41840dc80730e2a1b3436085470e4e0d640e38bfb06d605cc4b581ed03d215ec04f902f0fe5007638b8009001a41840dc80730d921b0438c82f9003a017c0338057013a033405a84a50d62376430481b707120574107876b10761ea40fe820d031236820fec29d05460acc31a8d891ae20f341408b710d2a38820dbcdb71ab636bc1e681698d263fba04ec009001a007438c82c9013a07f402f800920c21c540b484a50b16164418541698012003400e809d041a014c1c49061037201cc0b4883b0ed609140ae4169871201cc3d48189053a0adc67d409d8e320b246ad8ce9079a068c4c78095871e273a033c0010e26336c6628cbf0c6a0e2486f405f8012003400e8067011a0e2402f826b036d017e06b808d20c20c040b48d9c803b418438981bf1b1a368c83e8dcb111a2f045b783a7031220ec3ce8a9f1b7d003600480010e321c4c00682f105560abc00e8213059a02740678095016a017c1718cd103e30a246e840958e260034178829e80bf1c640048713001a0bc415582af04260b3404e80cf003a0a5c83081b900e6017c05a84a7095a376417182fd03e20a2404a835883e30bc438982ab056200046618f4f1fae07c41e38f8a85fb000466384171b8d0b8e25386c90d821c5c38c87130d6a0b8a04ec00d05e21c4c15582b1052e002483081b900e602746cb8dc11ace014c1e680c700be3e3204ec0090e260034178809d053f02c417e409d8e321c4c17882ab055e084c1668207003a0ac414b9061037201cc000805f013a12b405a80cd077a331a04ec71720c206e4039871b0e2a0d441de80cd016a129c2d88dd9053e36646ac809d1b390a7e03981b920c20a7c3b688290f3e1da441c87af0e2e1c6438982510bca1a0c34686b507f6105e2a3828906b10fee6b680c721cd0ef60008cc3197e17b402983cd1f190d46000871b0e2a1c5c6638d5d1b8e03342a380b5094e16c46e1859717de2e5c1d28c7c801b1c4c00680b1015e0bf6343868b0d921b047d541fd9ab241ec67341b79b3a151c1a840678012362c13581b6801b002483081b900e6000438a8719001a33446cb8dad00a608341c481fd05fa019c2568f4d077a0b1c13e8dd080cf000466883891b2e014c6e09061037201cc704806710761dac1d78e0507760fce0bc8dd08777129c06a81cd04050ebe0658493013d019e0008cd101aa019a17ecdad1b821c5438c82c919ea0adc05e8a5f053a29a43d4883b0ed6027c2ba8e091e9a38142488df883fb36b41c4800119a2370438d87150e2e359c1e68197095a162c2da81cd8d921b04389842b099e0eea0cbc71516ce2dd438d87171c1215a42d78b6880f736b46e087192115003600487150d921b0438c871300f6129c0e68f4d01ba07f41db8381001a00f40b783af06b105be1db838901ba1c547a69061037201cc38c85471b3a014c033883b0ed61e743e083f3013e05bc17e8dd7087e3e4a0b7c38901ba1c547a681b90e262dbc43d8441032e2d840b7905a87e71c547a690f080cf01cc3c287a90542019a006c7151e9a002483081b900e600046618f4f19ae014c006883b0f3a31fc0e343818712002483081b900e61c5438c871305920fcc1c082b7017a297c4348a630a8e11146ce809f041a42b21f9c0010e2a3d3c1f98cb6876f0e2406e87151e9a000438c86cb198e371c2a3835904fa0b1c6bb8a5f057233ac01e808b14fa109c3df8d091b7a371427d8b8083fb037438a8f4d094e41840dc80010d921b0438c8713198a368c6c58db300a612642a3835903fa00f41d7c27d08560b1c302808b098e1a020fec001198a05e438a8f4d1b6603740398ce9017a027c3b7881d0fe607f42c885791b6214546d541cd80f6129c00487150e2607346c58d8d1ab20e241e68b6f16ce11042a38b611b3a13142c541cd801201ec2539061037201cc38a871900a609ac2c5858f0b22144c18583af0712083420f83b7039a10ec21e841707f60bf46af829d0f5620a43cf824f087f0e9c534827d058d10f624b8d64882f014c0dc8073013e1dac3b6883b10521e143d487cf082e)))) (q (q (ReplayFast.packedGroup 6 0x9f46e6415d8e2a12b42c785130b161644065848f05a6014c1048ddf07ae0ee420d40e99b2201cc0dd8de70932151c6e6800119961af4364871904fa03a42138ddd0bc224c46bd8dbb0002332c38a87191b4e0b1c1598a910ba6329a074cdbb0002332c13e8d7b04120b4c02987170e321c4c6f180cb1946179407482f105121ad434140e99b76032c6bd80011996369c1598f8b0d2a329a00ec00d001237846b0801d01d237340008289199503a61ad8dbb0d921b0438b87190d5a18046f48691079e3fba06dc0011996379c2a380db0512373206dc35b1b761b2436087170e321ab43008de90d2216a200ecdcd1b220004665801d01d2036a0a9c2f10d1503a625687150d821b2c0e6858b0b0e074c29540db895a36ec6b080c703621c5c6c882d300a601cc38c87131bc6123c12287690eda20e441487db0f9e036c07480af070d03a66f187151fee162a06dc48f095a1c54389868d0d0e1a0405785e50b1e377c02fc513200500766b081b100e6379c24c801d1262000466584a71b76031c02982d3013e1db4414879f1b4e017c13e81c280bf0b4c02987130d1a1a042f28152803b35846dd8de70a8e1c5c38d87151bc616c42cb83cf17dd0036039800900021c540dc9061001a007402f81c91e9a036c6688d971b8238347028053092a032c349809f0ed220e43ed83f301ab03547fb820281b7003400487170e321c5400e805f1e9a1ac40e486cd0d82057406d80e906c60f240b48b71183a0eb459641698d26374a074c009001a007402f81c90e2a3d340ae80db09361c5c38c86b120c206e4039800101d205a466187fd1b3203540bc86930406164425e87e30f8e1dcc1078891074a23720b4c07303720024830800d003a1c5402f8f4d0392057406d8f4300a6126c38a8f4d1fae027c3b688290f9e0004029849b202e333a074c6c90d8203a414486010e7a3fba06dc0db1b71024604883a51675057683081b900e6372c6d08e1500a6123c065809f0ed220e43ed8ddb0196000466d80d502f20a241018e210b2204d634a84bc81d300046618fd719a6014c073c09f0d26364a06dc7170e321c547a686b100021b243608cc71b1a0a243008dc90bd20e0c5db408180021c4c6628cd3071218d4555405f801a0024000805f19a23834704872703e238346e08d970d921b0438b871901cd017e00e800d00120004074808100be036c66b81350512375a09acd9d0d921b0438b87190d5a180470e86910bd23fbc5db83a51955036e24d906103721b3436486c10e2e1c642a3872706b2071c1b581c502e2036c03984c10e2a231404e88d5014a027c101876f0b2220743f9857a80bf0024006801d010203a438a86cd0d821c4c096805f1b3a36cc16c83890c6a0e040ae8b9d111e04d40b7405f801a007407486cd0d82151c1af8359038e362c02f8135838a0daa096c001198a3d3c1af8cd68103371c2a3808106b103a600086cd0d82336c70f8547038e3d6c1b540e78d5a180470586910bd232aa06dc2890d5a180438a87130a8e1c9c2d48c8b0cb23212040cdcb1b8e151c3938001198e372c6c687150d921b04144900d0259017e004800d003a017c073801d01d2003400487150e26020406d83890c6a0b640b78b9c81d3002400e805f001a0e0404040e780021c5438c8cdb1b6e429470f827d0a8e0b1c6c480978566297a02fc001198e36346d183b705b10076006800920c206e403986cd0d821c4c00e80af00be365c6e08e0d1ace014c1e680c702d238240e9836b1a5a19bc1a78b0516620e24335865b1b5a3d7c7f1405f803a02bc38b8009001a000436686c10e321c4c02f81d306d6025c15580e91ab232fc6b88d1b069e09ac4478d5f01ce0a2458d86ad0cb62c5a074c2b10d9a1b041b581c720c206e403980e9079a031c337844502e604d468f80511fc6196c1c18b7482e7368409ac0531f1903a636686c106d6363485883cb04d5039e07381c6812f1b34360836b20c21c4c07481351ab2356c6b88d1b069e025a09ac1c7037201cc1e680c70cde11141388051013e1dbc40e87c5026a18d414f8d8a826b06e46d08db7069e21ea074c713037e41f4857405f801200340008135198e36346ae80e91b96371c029805e82bb1c543898b6716de151c31a8e1e803b1c5c004800d20c206e403980010e361c5400e8cd11b2e37047068d6700a60f34063815d02d238240b9829d091a0a8a0b9cdc11ace031c03987150e2633d404e81a3016627ec4fa858b0cd6164454b41699ace38340dc80730e2a2954393809f17f62dd43b4818b10721e2c0f985951c0d05766e08d67079a000466880571c1a1c5c38c871305f236b403d8389019a2dbc5ba8197016a196c25286b116e10076004800d20c206e40398715003a057409a817302d235646b882131abe0adc2c5858f0a2607f418187170e36000465f85b51ae2356435e86c90d821c643048d650be6109c144827d099e176c6b18d6f1aae174c64b42b780a62a1c38980b3094a0aac6b482b101962dea14fc34f04d70e0c58242139ae2356436486c10c12084c6b241fd80a62a1c0dc807303f905a683080010e361c5438b83cd04d6330c14e8da10d921b0438b8719094a1ac46cc860902d109ae06383cd037201cc38d87150e2e09ac24d829f053a0a8e029871301660aac1588f8c853f06e403980c700a6) (q (ReplayFast.packedGroup 6 0x34940de803f003a121c2409055007a363c1068f930f461fd43b887450fc2017c1fa802701c2004c0338d01006e355a033d0571ba5017e3b8877f013e04bc0718d010192344a01ac713006900fe1a78d8e803b024458e400d80a2014c68f4009830609e47c780010e2a1c4c6618cd1197e32ec02982df00ee06d41a7800919b6126c31a8cc520ce0afc3ac82e5055e0ac46608cb7004202ec0198195100e11040e78b510e4e335a004c07700a6000438982eb0326334c0cf848f013e1db4414879f0012095c103820d055e3312004c2eb00021c4c2f286830d3e33642f58cce800700040048003197a09cc6a140038012000400e800d03b2002483f87150e2e1c6401f805f0712000c13b827304d20b1c6e880671e9a1ad4039807b0e2e1c6438a8f4d0d6a1b0436485ff1bb6374c5e18bb680f71c4c6e481bf1b9637bc3478bbc80e70bd4821406787121c546dc8dd70a8e297c1598d788007017c1c4803f001a002483f800100ce000c0398267199101ce0008cc70e2a1c6466082c7012d000e0008f4f0a8a000a033c001198e334438a87170e32336c0968f4d0d62020202fc00920fe000466282731b4900fe004826f007d01060e280b4807f00041368cc8801b00340048001003b332c1398dcc801b1c5c006800920fe000438c8713003a33446e08d671b5a01ec1e6838916ea2dbc0cb803f1c1a196c3328b711fda2db201fc03d20fe1c6438982f5095a0614343808d04d20b1a00ec009001a017c00e803f00ce036483f82470e3222cc0208269058e37d2020c389037241fc7ec86c90d8209dc13982690bfe01f402087190592372c6b888d304a5019e0dc871720fe091c7ec87191b4636dc6ad849b018e0f3413b82690d5a36d434888ab038500fe00e8009001a017c0dc907f048e00fc1c4827704e609a435e8719058e1c5c360870d1fb21b2445985ff00fa3eec36486bd0e32177438d84870322010602086351f8100fe38b87190d62368c6db8d5b1b5e0f34349838316e10076004800d00be06e483f82471fb21c6438982f500ce12c425386870d161a3400e8073071200fc130827304d2071c163807d01060234020c0410132357405e8ce28133031c05d8cea811b0364263808a8107125c22290e080fb01546e74041813e1da441c875d008235746bb8ceb034600cc15c807c8083234c7c5403f8e361c5438c8713007e00f40208cff0912275c4ef844113a101fe09c852a80e7368c6ad90991b56031c02a8f88803b1c4c17a84a70d0e1a2c258907f01ae01e413081c70a8e2fd46278d6d07120f3400e8b6e80cf002417a800d0e2e017c38c8713030a12b4033868304ee1ad2033c26104e604ca02fd07f00021c543898cc5198e32fc046838900ce0f3417a84ad16de2d9c0c28687003b11042638b60801b0024000805f0012000400e800d001241fc7ec826f037241fc0d280010e26336c662849b0c6a0e24446818910761dac3e68819013e067c667849b00020f5c039868d0d5219c42f38cd880e71c4c4468bc1177a198420e400d8012000402f800905ce1c4c00684ad0d161794343868d032641fc7ec8715037201cc6d68e05053637e416d80550922027c3b4876d107220a43ed87cf097a2d742104073837200241738713001a12b434585e5032641fc7ec826f000233140cf8cd3199e0b6c247805507ae4082006c0090002003402fc26f199500360048001001a00761378cd0801b0024006826f02d50036004907f032609bc0008cc507120262004c7150e2e1c64004800d1a8a352c6a0906100ee007402f8f4d1a9a123c06580731aaa1ac43498d431aaa34f40298001197a1b24360827d051234ec3008d53041217a46558ca307622eda039cd410e2a3d346a680cb091e072469e80531a8a4184256858b0b1e16442898d4907ae1f0c20d82f10772083469f405f803a003469e80531a9601dc0048d4520c201fc6a880731aaa1c9c0418d431aaa35040008cbd0d7a1b2438b871904fa017c2138d3b0d5a354c2ee8d470d22174c65040839aaa352c03b8d4104f21c5c38c86b11a9a03ac06583af0d2611043b488390fb6020c7ac407380e6350c2538001197a05e41dd80af1f6d01ce6a890bb1a8a01fc69e805320c235040008cbd0e2e1c643898d4d01960ebc3b488390fb6350c0bc827d00be34ec35a8d5304121a5465180d50bca02bc341405f80020a2465e401d801a34f40298d4b00ee00246a290611a8209e43898d39036a0f34063801d00be41b46aa849b013e1da441c87af1f1a439c158865904220ab202fcd451a7a017c24b8d4880bf031c0da805300ee027c3b688290f9e017c06381b500a63e2202fc4ad0e2a1c4c34686870d0202bc2f2858f00be352200ec009001a351469e90611a86350469c80c71a9601dc0da80531aa242ec04f876910721f6c3d783cd000232f400e90e70d1a01cc6aa82890d22354a039c0530e26129c343868105e21794861401d9aa234e40638001197a352c13c871b0e2a1c5c6a685b10b2e2fbc2208f590d2a0a246a9400d80121c5438b871900e600346f08d911b7600740ec80e906b641a406d8f4d1b061ac4065816902ba37320b4c35b1b221b2436086091bbe1e9c2f9818d176d05760008ccb04fa35ec10482d300a6328c2f48ca681b7036c074c1d91b2236ec0008ccb01d207246c1815d1af6) (ReplayFast.packedGroup 6 0x9ae24b826a843b1b9410e41b983720d5210ec3550e0e06e63a8883680c313b4074402b8056018484681b8834f069c722421b8436087436a444380ea0b44424443f8412088a21ec11500f50b0606882c1011510ee373872a8847301c1ca8a9a884320fc415441f8b763d2220ecf470e09106e02c8526882f16ec2ec43fb97ae0e5454143f384f618e21e5c699078f1d3441943bd905a0e8c27f41338e6204ca0e4c49103920692099c6f50c6204ca1ddc15d0ead00361688305001a422206bc1cb01ea035a1dcc391071a268a1dbc3b707160e441c78233131d0ede1db89cf072a08cc4c643b7872e0e741198a568763274c1cb8b62875f16e42eb43a989b214c427f4389846601ca1c3c55d0e490e162ae8090870713b4097412581de0662090c125002e04821c0c65b0e550da627387be86c3139c04841958baa065440a435f8da202721aec5690b390d662ac84e702610d461d187ff0baa1adc27e434989b20e8c27e434789ce02321a2c24102850d0e31180ba86831bf4297430b8dfa0d92180c4e5012d0bf6203809885f31ccc26785b485cb139409842e3881a027216dc6fd02760d9216cc6dd0e490b0e2998f7c857f156c22a80e085731bf409d8528856f01bc21b42ad905a1c1a155c5c70b8a009a151c4e701c10a861898d34853f101c048429b8536219a14ec5c3028d0a6e1cb88a680ef01dc03a827084f720bc40a4279905e1c1a138c5bb0c7509be2ad80e884d70f5c134c1b1039309fc03140dd839203741c242638062030c0314257807a022212ac1cb01ea0662129c68f0bce19c2128c5b30e4216b207cc0f90331093e27685570afe038207dc199033603ec07042478d4a0c7a122c427042713940484211865a01ca06dc1d301b5083e2e180ba80830164020420d823e04940788072840f13943df41fd87a606ba0fac1b7002206c20f9c0d308fe02220f8c3d3036107be2dc8f4883b3133c35a41cd898e1ad20e3c6470e4901c605e8033057a01c20e1c3610d8e0da20dfd00f036101c60388ff8837b014c65141bb80aa409a072c0e50ee906e60388b5a80c7013c0314065809e0192030c04f00c106d6029824e8363015420e41af80aa106a0d2c0550841067e0298254832f29dc7994195906220020c9c83d0fb1004e4148012832320a43cb418f90521dda0c6c7fb0ff1062e3fd87e88313208c40b41859046202a0c1c823100505a6420816882f31f1c40741738f8e1f8a0b8c7f5101905be3fa879882bb20ec0ae416b90761e520b4c8250d75004e39f801282bb1cec009414b8e5e3d920a4c6d70e21051e36c85dc828b1b741a241438dba0d1a09cc05b04c504ce36b870a82631b6c285412f8e2a153a096c7130c8103ae38a855081d31c542a940e18e2a153206dc0590285036602c814881af01640a540d580b2051a063c059028902ee36c85da816f1b642f1409f8db2177a04ec6d90bc1026636d8510812f1b6c28640918db61422046c6db0a1d020e389864281031c4c31f407d8dba0d0a03dc6dd069101ce36e834080cf1b5c386405f8dae1c3a01bc7150aa900d602d8f2c8003000466a401d8f1e07ba007c655058d00367f987a88013131c2404003806e3744004905f0005002601b8dcd0006002401b800f00ee060c36686c11f1e0d9413c81c7088a003483f8269048e00741238db91abe06f402880c7079a3e447c6401d80ee3e3c7ed8072801b000c0c186cd0d823e3c01b836504f200240e3844500ee1c4c006801d20c200d452e80af035e019c6dc807b1abe3ec406383cd1f1a027c582876d053220a4683877b00bd01ee82a800280cf3e3c68d8d23018e41da01bc00320be000c0048037000233441398d9704fa35fc1048de120c23e3c6968051069e093c3cd88390f5e1b34360836b1b82060c13c8d67018e0f34582830505320ac48338dac806f019c139828904fa417c7c7800d00ee060c38980350fda36446b08dbb1bd235ec0d982d3018e082401b8807015e02c40e78de72032328c2f285e90d160d6a01bc20905a601dc0c1827901c203bc685803700f6328c128844300f901ee2f58dde806b3e3c00686cd0d820dac0338077030609e483081c7088a111c220807314ba02bc051807b1ab2355c1a7874911fe1e8c3fa87451f9a038c01a407b837a41847c7800d0102415403d80c7079a0a847c640818132027404083cd11a63e32040cceb1aee368c15c8033032901f600990790f4501ee0068d8d1a1235dc8588209120a017a039cf8f1a36348c68e81b5018e0f347c682b10566419c69040678002332c663905f05aa01dc7c78001198e17b465d8cbf00a206f41e690551972038c0a78a5d039e335c24c809f0ed21db441c88290f161dec0fa812f02620d2c2b381c680bf038c0a7812e80130004004826d04de332201fc023082900d601b80128013000c82f8008803b00fc692400f80023322004c001031e000c38a871300120b9485b400980063e3c36686c106d60024141803504f6003c0048283030609e47c786c10d9614ac6e88715003a13142c3805f0c6a376a02fc0b71b5500760e38271088200741a78d8b0c6a368201ac0031f1e1b34360836b00120bac0c9828304f60a1c01a831920ce003e0018f8f0d9a1b041b5800f1ba21b24366821f038e015c7c7800d030609e438d871900ee111422384411b4a))) (q (ReplayFast.packedGroup 6 0xc723bec77d10091e6e2b587288f3316e4370905c8ddf0c8c37781688f13189435a478789da126a37bc5c10b571bec3c443758e5e0dd218ec4cb0b55085e18e82168c5b1e1c56c43758dee18b41ba80668ee31b843b8479793120e544d147958a6614f462d46ab8c4a1aaa3c9c5bd0cca18da0c8c19104451e361cb878c8f2312ac05a478f8732263a3c6c39d148d011602280888f170bec163478984c218123c3c66515a51e161c989ac8f070e6c567477f81a602223bec18b0a051dee1cd8a0c8ef30a543bbc25705991dd61c989f28ee726941cb8ac68ee3183c382476f87da30ba3b6c6f90bfd1dae11b82c68ed314cc50a476783ce078c4b646098df21822348c69113e11d960f388f28ec71b7c13c461f8c3e14ba3b0c39317a51d7e0838f868ebb0c64166472b8dd60e9c39547598df214922c4c5bd0dc216223a8c9b1072e2b4a3a5c6110cc61ade35b88448e93184425747478d9e1b0c292446d880611b23a2c3e701751d0e35c84fe8e83184c34c473f8e7219c239ec82d0e091cee41687088d771c9435d450183161402331c6e70cc21ca2320c6410cc51ce61cd8737872627da392c39b072627ea38fc65b0cca2bfa38dced91dba1c9c76b471989e21b52388c57318b91c3e278813f0681042e085810711cd1c361cd89ba8e170e5c4d642c389b20b0a378cf7b0a051bb62cf87f70e11108621087068587042c16146198c32051a36bc65b0e950b0e37182c28d830e5c56b46bd8312211c39546bb936e0e5c56c42438822090c04e46b7905e22a2359c66108751abe31281468d3f08dc05b469d846e051a34ac82d0e0518ee321863a8d23079449e45979cb2394c2cb8e5c8d172b441cb89ae8d071a0c1cd839313d11a0e4d383971591198e4d9839715a9185e33186168d03188429746758c4a02da339c1ed11c119c65628391136919be29b894a8cd719ac336c39b071a2762335cabd072226b2331c39b07262182321c39307360e344e7464187260e6c4fa463f85e21a1a31dc6270c6b0e5c1c589a08c4f268c1c88ab88c2f215c1cb8872896f183c25b45558dce15520e4c0c50391094e24f8252887f00bc21f41d98e6607620e6c64d039903960ad80e48afb112c2be43af8c1a0eba303c3a71ed507ce02181f285db0bb47a546038c3a14ba2fcc62f086117b625682f10169178e259859a8bc31d3c79c45df8dc63dec2eec10706a9176e36886048377170c3228146800b0b8424f80c3000a06ea0eac4ad03aa162a2ecc38d0716242a2e9c04902450ec61d8838b072227a22d9c38b072227aa2d8ca1f07222e5220bcef51e0218d476841a787da105a0d0c1a1034e3a422d7c55d026116b637686e30dd232b22d4cc5107da30d212bc0cd04ad169e273812e8b4b073c09245998d0202cc341459582d61e7229cc5350a7214ec62644b78dc216e425b87048b27164c45b85371169164e29e8533117116262a3870489f717cc27d44439eea1ca20d5d0892156110a0d0c1ab0342390a2bec0590a4e02b405483590b1515ee37e836a8af31b3c046457780b61be4302457590661c222aac6610be9154e33083a70875154637187068a9f05ac3d8454d82321526431839b10ed151e0b4882a8a8b1b3c361852a8a5f181c36186028a1b1b7c394426988aa0202008c3750a190016008800504d114b62dc85d48a53156c16c451b820e140a0b8c1710962015c31884348a1f3f1418441718a5205c21bbc0ad015201642c6851b0b1505c602d81711d8e016474383770a1e14b405580a9014214bc1018ea502aa0dd4425834f078a3c520b8c3770a5a01642a28e8506fa143c02c80a90142080c73380c102be214c298884f00b239fc02d8e6f0e0202b405080570c621e342198e8d0eb610042f5817109aa1a3430a454586ee146428781590a5a14bc1ba80a900b63b14055884b069e0f14785452f86fa14b2287c05900ae38ec71385191c710dde02c85270a5a02ac05488b90a5e151444b854710a20ddc1e2850f10f9151e05480a100ae05340f682031c55151602c8527117e22e429680ab0152225c2a2854710a20ddc1e2887d074e39f22a3c0a9014201640a681ed0406399a2a2c0590a4e225c29688b9015202841be820310a207b40ac8ea48a5f016429388bf015602a402d80571d8e38b4737815910a20ddc44b83c510fa0e9c760452d8a520164293805b1df23bbc73c8eb90a32017c37988bd0bd618c477f405f8c62017a294c0ad015201642c6858b0dea146e276852a82af38c40ab8e248a23053c712415182a205540ad8e4e82a3394c0a88e628a1f016402b8e27069e38d2286c0ab0152016c02c83c30385142e329824106be01ca284c05b00b20cb41b341bb837606da27eca170a6e289a27dc2e1036d009600d801f004a3cc404b44cd814e0294345445d87ba1172264c6af0e3e1aca260c6dd1ead12ee21c8636820712ec08188ef020e282a081c1030216253a25dc913135e041456f44b7905a1ffc2ea44af8dc21c0a252c5bb0ba9128636f870288db1704236449b8dfa14920cac5bb032a18da24cc3310226050a247c6590b7a18da01fc3f90816009a00bc017007d122617d869888ff08cc03d447587ce025a236c6170175116e2208548889f01bc226c6210865112e2ae82e4889316ec2eb44478da2050a222c6f11ecd0d5626c853509fd) (q (ReplayFast.packedGroup 6 0x142618c880f10dd0f1e10188b900b218842a28576853f0f1c3824203853e232c48c88770a1221fc468890f0405142637d82f386da1422101c05b053e232c310852f0cae0d2c10185130022233c05680a911a2163440a85170a320bcc785429f8a920a7c101861f10fe04ac42988630022233c02d805706f20a44110823b1d763bc446485190be215d214fc2030c3e21fc095885310c60044467805b00ae183c464829f10ee08ec1bc8290853f187c43f8011119e183c464829f0a26218c2c98611119a1b8c1918707105a20ac1d189110b6e05a214fc4d909ba22dc14f88c08b27015c2c984070865187e35188630156028402d805705260a4444e880b063e08cc30f480b913a016c02b886305260c6440548638c1618bc466889d0022233c468866111111bce19081688d470db42a4454d8cc23a0a101c54d0d460044467805910a614ec1018e65113a078c431420381520284101454d8022233c02c854d10a614ec73b454d8022233c28980590a9a164c73b454d80b2015c2a6817c8d470de42a4461f872621da1ddc3bb00c5004602d805902e2159430f841b1172004473585151cd9004600886a310fd187e30f801110fd187e30f86a382e2159420d88b90a3a145c095885306fa3bb230fc63100b6015c48c887706f60a44119805b00ae0a4c05580a100b239ec73a85eb11961bcc30f80670d460c7a48cc39311390ef61de870291133d041d28888903b20741108297058d244e04482cc922322e41a183e7080e22dc2c98c2e86930d24416490f874e227230fc05b0c3d18d610d82ae862b187418a456f8c4215ba004c5610011090e32a824285c719441714511872618d2242c5570a2108be329822e86c315641b04483890a1c8c24141bf8be606fc27d4905863208cc14a40bb81761ebc01f4903866201f247fc9c9072e2caa46ec06f027605f246dc5691ed5236605780b10d0d04fe09f85448e330ccc38c47f3826e0d9a15cc13b05721b4c1854315862a19ec26444118c9610443f9408b819a022a1b2c5c507fe02ea132c1c304ca051c36886c306c9235e1d28918845f171c11781469187086430088b58cee19ec15747c38f8622d463d46b79186307a277c6fd09dd16b62d686b686270b2c1668313055d14462bf838282a3054471485111c4523561ff84e901191abe32586ae91a7234c78247ad899a132225fc4bf0f59234e78e87271e41072e0e580c6918f0e2c53448c587ba009a424c0a31091230e5e283a116bd22fe228848083731b7c0dc8f6c91770e3c1ca8b748283050445d47198dfa1c6245ec32f0662009a199c333066a009a40ac6df1029110e36f844291772dcc1d68b2e916b15ac62b48b38932050c19780268c5b2cac3328b288a4718b456a417b8a4605ea446cbbf0cca2ee200fc01f111915ee37e84f1066a1b520eac1d50b16161c0e9857a91570e941d38b0a914f3b9476a83cd1d41224e1d08932903f207c4b4857312b922464b5856712cd0d065b183ad163d05061d383a5163103ce0a0834081e303c407986d4911f0cd41b146b78dc231aa286c6b70a1922364468bda803f223c299888f0a8224e200ac015003e015c20a8432911f2f3c29d8936911b2fac29a89448fc70e9c30987e29117196460a40db8a56036c2924887965625040958be690fb18bc77d487b8c1e184c57f48698b7618da433c12b1ced215e372841c90a3172c03940c18182018a250c65b07961282427c3e7096d212e3188f2a8e631bcc3988f7e9093029c2c748018a6e30f2004c64d080200222e6c5cd1001210629d89768fcb1f9428f44218dbe10822bac5750bad1d8e8378763108920fe29b853d14fd172e1148239004d15be37d8261078b172c30242f78ae215bc41d42f3878a0bdc179852e907b01bc2194575830615d20d5c2d1035520ee065869305ae3e2a156c6e5055920e619c88378e063d1c22448318a8214cc4ae48258ffe0e8c224882509fd1f1e317828e8f431f1c3d0482f89c60cac413482983da14fc2ce482581fa08840a1414b8dea052a411c39515392086110807280bf0dec02f481f8ad215ac4ad46bd8d7a20762dd8638903303f428141c98a3a072240bc0a70b19205679f870690232f9c1ca8a8c901f0e5444e44a981fa050a230c4a908c1203611d809e89df13bc36a480b872a21ba404c4dd0ace30e2403c65b0e550bfe17f8698900712a422f480184b618123fec20b00261fee3d590888ff31bec30247f78c9602da3facc330e0d1fce31287f1847a02da3f6c3fd01390fce1f987048fd31b842de85470e911f8e32d8f408fc31b7c37286e116b11f762de86590c711f6e524839515951f6630285ff04be1a1a3ebc7d715ea159c57647d78ad615a457247cf8f9e244429d8ae68fa3293c1ca8ad68f9f150c29b890e8f9b1b943718b208687192c1a147cb87ba117a3e4c6610c221a5a236c65108d91f1e1cc839314dd1f162b58f788f8715cc2b48c628f83327c38347b587ce10723d8cf470e051ebe2e3822b028d0a7e2738559053d1eb625584c88f2f0e6c4f8441d883a12923c9c7931f421e8a3c7c4db09b2315a3c6c78d07260e6c3c7478d8f1a1e5a3d4c39b132d1e9e569839514991e863d08ace8f4719943738728855b0c8c41382ac86a30fb41a847a1872a292a3cfc79f07260e6453c479f94a20e5456c431d8abe) (ReplayFast.packedGroup 6 0xf2005c00b05e5024e049809b10361f7c3478253097212f40d881a50c66119c235856d07a23bcc4018ef8831f1ccc18e414f829e07940f689f4829f1d944a0410d82320b92071c3cf0dd903261d08a5c807304ac4a6401d993e154200ac4d90dc614f43838015105a20ac41a83a30fd606340d18c2f0a3e038c2cd80390366053c08680c9031e0072531c6570a19297e190882694bb0c9c22240bb8c5202ea52dc3f701210f2e1e587048d0f12b43434a5988061a7e314869e877b04141de4a5586c211cc15148678a76219a2f0c1050bc2068a528c7d9094e1db21c3c6db070d29365268ca90cca32ba526c65b0cc23292405ccad196a196465940bd84120af405e80331015292e2de86650bed07ce0f982d88687100c1a14a49988e15044b34a47825a02041788688948314ac07680da945f0c9c413498f91ae18024c6c629172119462018650812b02544c7838b131902561ca8094839f0e741cb8a6e833b0e741c88a6681c306640ce81cf01c1287e00c8021023d1196245855b08ca120a2d2c5a500c10aae1558241132527fe12088b28eff010c3bf49a1808602221afc2410e4626841af81428c3318644ebc1ff1d4126ce4558b2093631f0c64949a780de188414a42698c8e09a24d2c4b30d2d1fc632687331e890e1e39983868ebb193c11a875c817702ec3d782ab007e1fc24bac8bd0285111e223809e92cb0fb42ea4145865a0dbc08a814485b70cb41b782da92af0984340494d8e1205843c0883483b30c6432781d8912308cc10841f983f2094229fc53f16cd1e461cb838b13ad14fe1c889ec8a7314e429f85410a8630ea17ac05b05ea1e42444c889112114fe29c853f18c5081626282048a7f14e429f8c448cdf314c2b58c768a6319bc4ba89570a622592337c66f10622532337c53d0cdd1ade71d8e3f0e4e38ca0aac1550d6d26861ff84130a0e22ca0dfc401037d264e329809c920b0de448241b9875a0c9c095853b03711dbe299876e86930f9c1a449898b760ab211fc23f0236050a46bc6d10d860d8a2e0c653046e1702449c8d711260e9c1d68926848f0bac12343098a6e14f45e741f585620c2209ac2d3092217ac09a87df203e2a540fa41f1892207c24c3c6490599128e06f84a292ef119422f855b025d128e1759040818b03140314135819604d2239c473094525ae2a08543189125a6327831911711a6e34d8bbb07422d624adcb55181a0e845d9494b92962c9c1d68b6a92970e9c1d28b10928f1a6c1d383a51625224e46b8893128d24e648589258736239a46bc8d712491ade7508e2902b2398a0a0c1410d6d24ce59283ad16d124665ee8c050a7a307a484c38b14b517661cb89928b5317644938393121102e62d48c98805702e401541238096048a2ebc6770bad24460fb825091af235c48d490f874a0e9c58748f996862e2c1d08bdc91bb2e545a683a117d91816302829291a3098414948cf8966167a0d1c4d90a6613fa0d0c1a10345233620382129197157417e47c181961ee2302c233063d17fe36386d10bfd176e36385da8af3098430286d106c510362b0840d0af20b8a137c02309e609bc3e080e08f631ec425248c9859623060688088917308cc16348b787da12920e6c62f06320732454cfa30ba909fe13f8064819b10cc21a80cd08fb11f43ea489d82720a2a448cc4b0a862542444c53d0a8225ba43fc37311b91d863b08ade819b034c066843490ef207c448897681cf032c073436b8df60daa437cebb1cf60d3c77443f38b7a196430883f28f170a5c3c5486385f6060a2d2c5a501c1214e3918090828f08dc32981468e331c6401346ab8c961aaa40ec28d051e01bc1bf42d181860b44105802f05660c142a782228fcb139437e813b0a551cb637487e50e59022e26c86e920de15ac29887e4807b00f4045480f8cb618e2405c79d152a05ac3d990d48ca3194405b421186da08420cfc2df033d0f1637c85cd078a009a34dcc1516da0eb4594429f8c4a06ea0dfc5610131068e7208e51034639520afc49f04120f4c0df4157853e1a6a0aac15702be055473b42a984360aa23e5cfc50609128e25187ca8f83073c0cc42d783a60362073c2d701cd1ee610582b3001901d603a82d105663e320e5ca2911e207b44f940f581ea072a30cc619180a251c0f289fa8c33186451781e312ed18660f681e711f117062e0861880a30144029835688ab1154137416d82da1d8e07680d48deb074406c417f827605fa351c11900f507be37081ee8d3b30bc3a785508c7f134c30fc06d086917c629b87628bd322f4013810f00f90f8e367812f01d20f8c40145d78b921802278c6111151124e278852a8313032c2498f8c830716ec0c18189103a175a294c7150a51169e02688c4869314cc1a48f6c892f17cc2f48ef082e7032c18484b902e61ee20d7c49707ae06ba2c9c63d0c7d0a763228629053915d632486290b861a722a4c5590b4d09ae05c826a8a13016c34043c7802222bc0b886f5116215ac44b40e381c6138428f424d849a17da179c49f041206fa101c05b00b23b1c1a78e86802b14f43e040118a92080c45c82f310fe004446783c71196005446686110dc21c1444e882b1e76154c46842f38dfa0bca00ac2031172016c02b862f0aea10d428484c7051e22741c9887704760cfc2be80148aeb18bc02d80570526))))) (q (q (q (ReplayFast.packedGroup 6 0xd6201cc53b0071087612082cc811b02340a141298252070410e42f985f2050a17fc535185d0be636985ae853b15641a342698cb20bfa0a5c61102950236369808c840707b400e417584760a720b8c53b03c600e20a5c6e10cb20f2a055c537003902862b385e280b714cc34e401180220e5c1c5885a80b315443a781a280af03f40d1401180b222b4008805b00ae05c445280a10c1618c431488af113e1b843cc84b704420f9c14582fb02e9028630b8059002202ac050805b00ae18140a54175885e12c40ab417180b2004405580a100b6015c310814b05260c7c119861680b30164452861b00b614bc008805705261a9421a414b8022016c02b829080cf193c16c40598c5e0164008805b00ae0a44149831900ce016c243406790d6052c033405980ce004402d805900ae05c41cf81c310f218bc1488293063221ac0ba814b8c1e227c11d814a82eb0e7c0ba41718cae05c40338f41116105c6008806700b6015c305860f05220a4c44f8319047605c20bac05b00b221ba033c8af0e5e00443158149078e019a0b8c86b02970e6443941338c96101c4c64011802222c2056c6590d2d02a613486cf057d00460a58133002202b4054805b00b205d444b86170b1a15ac0b888af0be214dc221839f0406198443c836b114905d602c841b0a8a15941bb82f9078d04ce0a581750266225a1b5c32d06d505d60ba814b06de22bc36f8707105a0e8c34680ad015601641b8837d06ea179433086891e4a1474745437d80ae182c3098433113e0f9c2038c2f11290dd602c83751d12147479143758c4222921b8c17502960dbc45786df0e0e20ac79d866306ea1ca21b7c68d015a02ac02d8731114a1a243308f251d9617ac425417582961a3405680ab00b204cc44b8175115e1cc41b788a50d12145428b854c82eb052c099889700ae14cc44a81750c16184c2198407113d05d60a58133112e14ec4268533112a0dc437480590e0a20ac79d837d0ae6145428b889b1d020d641b08175084a09421bec14b0a1a198c1bac6570a1222921b8c14b0266225c05680a90aca163c1b788af0a6614ec44a884d06b2046430b436f829604cc44b868d015a02ac02b8731114a1a24331884307460dbc305860d0866227c203837d06f6225442685dd10e50dbe33080590c623c9c28c8e8e8267016420d85450aca0be409988ae85f30be43a588a485f3016c2bb86090c16298a178c5b90c1a17520a5c8ad05e2225c0a588af0dbe0dbc00882f90962106c2b286170fea14f42a18895109a04642be42f9829622bc02b82f886df052c4578057099e0be621a842f0c46186c1f3889f096e2292178c8ad05e20dbc267837105f20dfc3178f6886e3133c02b862b08690be626780a90142015c457837903f60be42fc834911290dbe05488ad05e221e428980ad002216342b58171115e17c429b820285e30bc41ba88ae85e30bc441a818d105a0e8c43080a90142185c1b781fb109a14ec27d889505f21f1400842f98aba0be2178c61706de0dc442688af0a763db2154c99b0736293a096c081025a0bc415442ef85de086a234c65908d21a5a27dc10503450c2e19a830a89eb20fc54485331501125e10c82c6892b1f5c24b8aee81cf125407344bd8dfa14ac2a286cb0da612f2279c39706190b0637182c089df157404c44d19e62023225ec4ef0e3112e629c8530893f13d42798026840b195410242b38e0a20b440983cb056618e20f7c6e10cb21dc41f981ef079620cc3dc874d01961a5a1f9c6e107e50f5e3b9839307ad0f6e1768f9b06c5098e061850f04c50c3618683db13c9125e57b857315cd11a6234863689233cdc79e872a84f71d2413d87dc890f3c0424b8eba833b06744f1838f133909fe13f8487124614cc48f44878a6a15045a5427f923a2cf429d8b40817b0fd405e4031893a00c2003cefd1d563bdc77680071d6d07f6526880a806307f4018827e854f1ccc2af84cb0d6a121c06882a688fb0fb43be8964854f121c6ba8480843f0a9c10f430b82760dcc185447793de14f44f44215846e0c643fb821501a60b32186c3db061911ae1138235004d0f6e1ed89fb075a26ea233c4e5070911465c3861117050f6e1d283a11399066607c8f63033102fe05f859e87b307b40f189d887af0e6c4f3414f829e300451581e312e10c9611b8674863b189411b87f68627252c4ad42e196d60e5c4ed421b8d8e1afc36686d30c6903a636886c70d9a1b4c10d821911021802015c46b0055038607080e885831b9436f8b4c85471f0c648426f8222045c01342538ab22952123c6e7149508563258788841f1ba43cd41f988a209ba0fac65514b107c626881f883ab12440fe41bd8caa14a206fc0df048d06ce255859281371c0404d41b18ab20a8a0d2c645041d034e069847c82f3193c18940cf895a075205fc495107502f62ad88be81371b7c2d640938a7a20c2024c0cf0fa9011e024821480170474090804b06c1001e10484fb1ede1d5454a87b30f4a05e484e879d02d640b42f982e1093e088412481f11dd6002c72480470362069400383d707b60f640628ef31c6211dc214809b007a3bec16082b10d1e1854766822321121b8c2a883250a8d002e005820909f63dbc3aa87a5213a2a542f982e1093e00cc05f80c5037a38c40498efb017a0a1c76a409b9daa0a2c065869303ea) (q (ReplayFast.packedGroup 6 0xb3207ac0a3102d03ce1cb89d481df130c26980b4819f0f9c61740c79002312204ac095072e0e741c88a5681831adc46982630e35024e08d82e8809b158427480fb04de103c04c40298e6619341e040158e461c84356400b80160054305826112ae00a42ed867b009a024c31f80b48127160c2c280ce809b255c33d860b0b561b3c13080290e1e03cc1e280b5042e01a4269828f009a10c200ac60b001600540ec80930f19022e52485330a762562014c6790a5d0056060800b002a031c014809301162b3a049c2610df60cb41b68367033e0d8a045c2610c162b2c3e7808a802b0304305800b0df609842eb80c701260054573895d18be0cb41b6889103fe28541b18f9b15122e3c0f182991d31005604980c700520304305800b0df609842eb8701002a1f3c25c853b065a0db4448897112020d9c1b18f9b1ee224b407a82990a92207c7674015818200a40638093002a1bec130870b065a0db4077836706c63dc41008a2101ea15245044093818e024c0e8854304070e5c47641d18182024c093836d0402070e1c589d4824f0e5c4d44093812600a609380290d760db430c41278ade182c00586fb04c20dcc19a806f11a20a4418c83770f3d03061c980470e4a19b4049c60b04c214dc045cf6d10563cec10786570a5d00a60148c650a86259a014c537108100764f8839d14e1005606380930182070c014836d12162b2c5678ad90ad600740f280148053070c06080c70126098437d860b00520e7c0e88203065a0d9c100812713d6022c4f742039596080c56741d195b208044fd4029818e00a20e1c0c1018e024c02385df1249030606380c106da0e4c04986bb0e163db441a818d071616a42358aba8183031c00586fb04c200a4060832d06ce067e0e883c30cf6255a060c00b018e024c1c981ff01823a841e78ed48053024c01440c787c6002a060c60b04c20c643ed879f04061e82014c2611d6e15bc37d85e506963b941b1888f0386067c19980c71ede00a403481c50eaa38c40608ea087c715bc13086fb0c160dcc037833511a20a441bb83190f19011e1c68b648017011c00586130c1e3044309860f072621ec44883db872a2a82175c39315c503b630986710c261ce202cc39b13ed011e175800b0c1e184c023805910f62244550839d14750166005861309ce011e00586130aee15e402383e315d5011e023857904c21bec005861300b20f6c338832d06da0d8c1b381d1018e03b407b85ae87b7011c2bc85770016184c1f183da8af30e6c2bbc00b0c2615dc4da8891032d15de3098736808f011c02cc00b0c1e184c02c8a3b0aee21ec448839d154115de005861309cf183c1c98c1080b30164005861307361b041f1c89114ed0f6e57185e1122d080e37d87f90da2235c1b3839f024e022a02cc3e30016184c02c83db145a287447a89f70ad6080a235c56b10510f8e005861314850f6e1ed8c610a7625ca1edc5430a6e258a02cc00b0c261bec1308373066a15bc305806f05220ddc4da846b0732266a005c1450c22002c02c800b0c2228c2005c00b05d71bf430582610ade16ac4ab85cd0b9204fc3a380270d0e01a41758433009a0a3a1acc57f0f0d0ba608980268017002c0a2cc0b072e28d2005c611001628c41cd8af911220f6a02cc397180d002e0058a17072e2f8a023c04700b103be2b984dd06c60d9c1cf81270e59002e0a2800b00b203bc174831f84b227c2174c00b028a016407781f187261a2a077c2610df60cb41b6836309ce0d9a02cc56f04c21bec305837300de0cd4468829108d6016418f884903e1016637d82e880171bec0a280470aee01643b085570e2a1b6c1b48359001603bc07885c907c5016627b8533020601622bbc04704c21bec196836d06ce15dc273c1d1018e03b47b940478ade098437d860b06e601bc4688291008e0cd41bb846b0ba606047a882e985d20bac4c74335866a1fca023c7150db6139c1ac8111008d15de37d860b0af115361c78a7087b70e7454d4259872e0e6c568422998120e0460641458a9a15dc51a89db144e28cc3088a310ade1bec13089f104520cb41b6889106ce26541ed8145053207fc47781ed1d3108a61c689ae828b182c0378145045108062b782610df6182c196889106c60d9c7da825503a208047d388d1051a3eec1bb80ed034108a61148137004d08a612c82290521051611c81448a9b182c79a86110a9a17242d5457787220b822a8c2e1071a1a2a2a6cc07072e28c22a3c0ef023d15163e08696877b15041de453987da1072298c3e708cd14a639984cb0abe16d228fc65b06e1147633e867f0169146678c8f051d7e3abc0af8f088a2f1c8c16641c99ce638bc7738ee31cae3b7c01681c883f702947aa40a7814e02c40fd44d1943e050a008c01109a1143e00885ec897b004425e449f8022127a023c011008d11ae008846a84df004413742178022085a286c01113fd0d7e008835e8a1300444ba42ab80220aaa251c0110b4d121e00884a2878b00441e2441b802217a205dc01101750f2e00888c4878f004445e437d802222ca199c01106650dde00885ca807f004401f42a180220a8206ec01101b908c60088230816b004405a40278022009a07dc0111e6103ae07d80ea86df184c1b7437586a21a521b8c74d10c61a620cac44103290dbe1a8873a86d7004442843478232) (ReplayFast.packedGroup 6 0x1c0406384b90df200640d280ef0d9e230a077c6f90eb214ac0e9850f01dd031e04a83190c9e182c03086dd12d208cc074819f0285018630580950e020c64327800b06fe1de411086bb0dbe3db441687ff0d060f5c32081a70206096419d89ae800b0254305806f120a076438083190c9e002c0028123025e1bfc0208019034a08d40a982af0d5a005405787170e3a1634030817b058a031c184860f02fb0e4c570417b8d76190c0be412f812a048c18c864f0032069445a82190c1614ba060c6bb066a2052030c49f033204ba020c497051d005e18c864f059a0b2411388b4800b0254305806f120a076438083190c9e002c0208123003206940a982af043202bc16781fb103a011400283630722144423b40058e02025418c860b001601bc482881d0c9e1ab438e812309920d2400a81d900820efc158868d000201840cd858b000a005c06086ba800b0efc2e981a1061a3c247198ebf1dae3c642f3800480c313b412a80610b4a05ec0cc41238c1601bc26384348083182c037890503b20c643278f69098e20f4066801702461d74166804104ce0f1200cc019044e244a1b6c8dd0a6623e21b3c9470d35031e3ca80c686c70b841b1860f0a7a2e0a1b1cba50c1e2e9a108c6e104210d664a384210cde15a438842179112183c10b434988e610ca19ac00b0626183c4a3432597aa150449f420f841e265c1ca89f2841f0e5c107431796520e5c4e3421792d6085a12ac38304aa149a03ec12500f90b9620483f7078d0aa637c84e514820b92153c39509e909e6369833101b5099645d88c714f103be305852f0992097c077407f8df201fa11ec23d14d5097647d838f124d08f61c78b6284570cbc2684215898e100421642118dc61b945a340d18c9e0c6406883248377193c10a41a5854e0b1a033c06712d234c4001418186721bc2070c55701c1037636e823306f225a40748072814f029c128409b8eee0a3a035c31700d60a52043c0f1023d002e005809b01ba101c09b813f03020694005809b080e04fc04380dd026e1f4209fc23b07c5037604d800b0456184420381370302097205dc4071079026e04d800b0176184406e83670375037600583670176184404d80dd00160cd409f40bb8136021c00580bb06ce2b8a05dc00b06ce002c04380dd01362c0c57580bb0fa106ee0c08ae0827f2ba458087a701770d2409b409b817608ac30880dd00160cd43bd814d06c6026c383882d07460e6428d85dd07ce2a2c09bc6530d3d02ee1158611001602ec1c9818117a902ee115861101ba002c3058399072602ec2e18147030229ca05dc3930c22002c3058181013624fc1b98be50a6609e4422825d0ca608dc05d8377026e0994607839f0702305209dcbd9025b0e5c50841078b6e1d1206ec08700160604096859901ba04ec08381bb0c2208f41548541027e0d9c1ac864116022b6c578865b08823ca423082108553002c0c08107037618441b38ae0847b0d9c48a41bb8016021c083813b025a03740c0859906ce190457f8ae31606245c38f8541027e0d640dd87931e521594108c46307c2126a083c13b001603740c081070c220e4c49f835917e6305436f875f17a9041e06e80870726250c083854117b1041e043800b01ba0e4c0c083991822250c1c6860b08a21b84383882d0746041c28d833b07ce088405b865314c904fe30584108277002c0438181027608ec11b813f0fa2069630887a6827f002c09d82370476021c0c081a50c22097209dc00b030204ec11e8611055208443d38653027e02ea154c00b0302182c11e861101ba22241c9825d0ca602dc1f3893f17aa146c0c588351eda305212ec3990f5108f610880870e7d08ae043873883772b74320844115e506961cc82a88277002c3058211028e1e32096c6fd0db2182c38985c30c8a06ec0d2836d028e1ebc21384a307be04b206ec13b00161b6406e823d045612f206ec3730c1601bc148825d01b9109e11e822b004d104620184c508590cee383882d07461eec3a1833a843b194c10e409f813e02dc367885287c7182c1e7c09f088e0f0e2e285c701250f06049850c86ef01bc1b9829486db1b6438985c30af5021e19a800b010e192c305836d064a0c642ba80d1846e0b3406980d086db002c3c68367847608421a1cabd074a2b3a19ac00b0303182c37b417d81361c1c4158f3b0c82125422184210f46148c1d28ac081a31f5406887ac8083134c213818102fa07ec02043098a7a0e5c0f342c586122f842998bd083cf1da450440878c16192c201846d0686194426381a50b8a1a7c20880870c96120c232848b09561c843554087810e0b143d641cb8396078c0f3896e854f0114164415b9c62396c0ad8ea0805300a43268335054d0076196801c86c70d8c61f853b12a10d8e2a0853312bd0d2e2678f68866b195c25d4333872e2832196c397072a2652185c39711dd0ba61c889f085b70e5c27e42b9981a0e5c51b4299872e285a131c3971415085e4b6853d129d002e005821707260e2c55f8891072a298210bcb6b071a2b44448854c8017085c307800b07260e541cb87511122265a130c3971431085e307800b13e6183c005839b15a62244107c39d14e508065ff853717c907461cb838b13b905fe5b6839113e5037603783730c161f9443f817f0ea60b6c18582b901ba048c15b419f9342))) (q (ReplayFast.packedGroup 6 0xde42e0823301ba11fc35183b102f63cd408a836f0372085c07a40c18182025206dc3951211030611981f501b60ec4115854103e63cd430e80c081b7224411980a30932036a0b3c0fd02cd07d61678397071623920f9c3b1036e17040bd800506de06e432a81f503e61c2441983710cae1a02137c39711d5028e051809484cf099c0d3853b04b909661ce88fa839f26ec1ce8a528353073c4f741a794da0e744f540a384b2028a07dc5bb04dd028e2f280fb0b8208cc44880a3000a0b04381882d02f606dc1d881ff048a07d40f986210bb6050c41280fd09b20a3415440a3800a0b04381882b0fd620b440987ff02f606dc252844900ee16ec1f3803b05260aa416482cf05c220240d380a303510b86582839113750b3e4738391124d069e38188350f0220ac416812b0072058c0f2804f034e273a164c9ef07222da2154c5b316c90a4e1cb838b13b226e44ea88e510120f643c880a300710a361d18397051a068c50489bf11d607b401c428d872e23b450a81ed0c423a9a07dc0fb012909be26c86f31049099e1ca839711be14ec4c8426184c229d41ce89f484c30e541cb899884bf097c29985411255097e494853b16fd09661298259072216cc29d88e684b3249c29d8b6484a70e5c1c588e50a762752127c38b161509160dc8375076106e611a8b610722279a0dbc22916de0e444fa40fb91220b042e0800502f606dc07d83b10c42076479a82450e0606e441688330caa07d428f81f30b62176c26c8824848b1c04045827f0fc6007a0dcc375048906de114894118362dbc5f381b9165503ee11985c102f622441608005036e0be408d824f0f6a0e1407d86c50c421732127c229128214ec5f34229872e0e2c4ef41b784660be4002889105821c0c41687ff0466126406a82290b8205ec44883bf04660ac419b85e5094a0f9c3108385036e13a412d8092848b08d45e6818b163908d61cb838b13a108a600283bf0c423a2478b84f3110d085e310806f07ea10ca0fdc25f06220a2a06ec61d01b907d632a823308fe0e24197820d010a420a060c96901820c5415741b79d923c5c7598f1f04120b7c01d82230b2a06da0f9c233043209b400740db8df2139406d41d780160e120e9c8f906820e9c0e6c38b1611072675383cd1e2d06a63728bdf16ce24ec44c81a7864e28bc270815081cb3a4c7308ea701ca38f20d0c6210df229447b44199894e1f620c5c6e50e0620cc3a6882d102620dc2dd86d70cb6128440783ad0a8904f6189822881eb0de41e3813c801710241fb809301f616ba004c6f909ca290418040058012001430881990476182c01f814301fa048c07a800b0342083c09b83e70762062c2a08325034b0e5c478418b8762140c0c588350e0e1b9418b41a18b8202520cfc4a906a9066e076886683330664002c0051e690666309817b85c20e2c17441598aba0aa20a8c7bd025611141ab820905be06dc3ce815d0b7e137c0b4413f8cb6124209ec41b00420daa097c1190895048e11d803f06f201ca08ecc9d192e3284081c665092100fe368832f066200fc40640f5880e04fa078cc0b0c1e3042053c57f049e094c053845e81db03543b184eb0b5d02ce0d4846e801302cc3088017001217043c640b3800a19c40028738814703f414e4045872e271200cc407026d00260028008802f1d441cd8774802b09845f240119ce60564717400981da1542002c60b00160254002801700220c644b4809b098e040c00440118c16025400b87010016193c0028319002a1ad426480b300c208d411384cd0e421c5c01385cf002222040d240118db6081c20086ff01e2004200ac0950c9e005c18c84c7002a134c2618153034900563058095098e005c06884d30632001436d864f00161c0435680150e2e018400c81a5046a03ec0138035026204bc2e7837f01e20a4c12286fe80830efc0ff81d6802f00143058215012a0c64327860b0246132400b80450466095c0204045812a048c18c860b0992005c32786b50e421c5c0ec800500161c040638235044e03ec097837f01f604bc15483bf0bca1b6c305804504ae009c0ff80a301ea0a4c06c85fb0bfa03c40a888930391009e07d812f023a009c1fb8010825f04f40984123812a182c060800b012a134c305870102460114097413d94b609ba097c4d30632193c00b81a5043214ba091c3190c9e031a081c4c9097e054a077c60f06cd0306327831904660b344b486dd043203a4297814312621a840f940b38632193c2e0823700c3207401a82c6800b0014269860b0c3d0016030800b000a02cc04a864f0c16130c18c81d9016a073425f84c90e42120433c83f5080a03bc0608f69042d03be18c860b12d208cc2848035051a0de450f82ae8183130c30580950632132433c8657016a0302030c0950c16001426180b51ed20182002c60b012a02d4002409b8632193c04d8968816b17040fa80d0800b025430581d90e02001403084c701de085c25c842d062a1be41fa8405016a1734013813d092503be04a83190c16001403084c7099203bc4b4823304562202077c00500c2131c04a83190c16132432b81d90d760484005870106fe07fc40a8443061a224c2b2839b06860e5c2cb81050681031e24b881c80c3182c04a81d9018e085c18c864f00160694030809b806a08cc04d40c78c1602540ec83190c9e) (q (ReplayFast.packedGroup 6 0xcdc3e6870310661d340c2882d074606440ad8eb2832308ec5ec814f807e067a03ac0050e0620b41d1807517aa24fc27d89f280eb001438188330e9a061441685bd029e06441f98659029602b42fb80cb049601d45e984d9145e0ad400640758e0620cc0c285bd0cb217dc029874d015a052c06583f302a220ac3de883703de01d41d58a5c83230014381882d07462f6427d89f681ef035406c80d705ae008401180f7015e02c415789770d0a105a0adc5bd01fe0fcc32c814b015a082c15980cb060a153c112414f8b7a001449b8943127a13640a74007807a0014380837f1df618a40038be517c62b2c5f4838d03dd001e002870106fe3bec027815b10ce02d406c842b04ee0a0405780b10d0a001a0adc9371216250c26c83230fd224fa05ac86701b21d8c0e2815a807b18bc3e680050e0620b41d1804f0e023bec1bf803d0c962e441f38071016a3a240d3812b185e24da05ac23b0d5e1b440b6814280e318bc05a403d8e0218bc002804f1df60dfc3e68703105a0e8c3ff8071007a0f9c252893d17c60bfc5e94071905620b45ea8c0701f62f9201ec701000a18bc78f8efb06fe1f343818833030a03fc0c881a7000a18bc3808efb06fe3c7c3e687031066061407f8191105a0e8c027862f085a10cc263828304fa00f476d8eb31c9a0af40388a6b09f623ea0c8c3370d1a0ac4119831912d23acc76d803500760c1c76487b304960642076c6250fed013e076804f03b70e5c1c589b8830f0e5c1ca898a82e30e4c1cb899e81db013c17040678e1a2ac2031c64f063218bc030404f809e18a420381370f1a08ec1e7404f85d208440028067009e018c0b881a7003a1c0c419818502a203fc41a878110561fac41688130ffe11242528077044200ec1f380ed030e09643818833030a054407f88350f0220ac3f581db03d5061e0ef88e681db1c0c41687ff094a0f9c224803b102601dc419818502a203fc2de88350f020e1427780ed09ae03f451781ef03c6061c12c41e391ce27dc09581e282e3018c027806705d200140cd81710039078e3178e8882e30844381882b0fd620b43ff84a507ce0a4c381882d0ffe12941f384490076204c03b8833030a054407f88350f0213bc07e817103970e5c1ca88de83370e5c1ca899080c70984027c06705d208440028703106a1e0441587eb1066061441688130ffe018c2de80ff009e078c22484a500ee072c01d83e703d205440cd893903d7077c1cd8187159e03f4404829d1599066e380837f03360d0c48541e9808e2b2a0f1c00505d2019c031804f0aa1072e380800505d2019c031804f06fe0e4c09381cb03fe0b3c75041cb83360e5c47041278726049a027c2110e0620d43c082330932035402780f303c624f409581cb04660cdc00182f91cd2302c07e83f302960b440b141e384660844381882d10261ffc22484a500ee0f9c01d81e303ea076e3818833030a054407f88350f0220ac3f581df030e03f40a1829d064216241c884dd16cd061e095803902c6076c0f0818683bf04ac4f7880913da0a7407e803902c607ac0ef818683c71ffc25283e70b7a0844001838509ae28bc0e1c1ef16e1053e51781ee809f08cc10887031066061407f814f02a2013c185849901aa1c0c41a87810256070c0e5c1ff061239920e1c12b05f239a407e803902c6078c0ee81e9005e21940c3404f84221c0c41587eb105a1ffc25283e7009e0a4a0d2c00f11d105c6095803902c607740f4818682a316f433384190be9013e381882d0ffe1124252803b07ce204c03b838509de135c07e858906560ca402781f4829f0e5c0e140ff8b7a19a412640638c8208cc24c833b01aa023411489f51282221c03181ff029e3992031c23309320354158806705d208440028703106a1e040cd82f91cd23a2407e828504ea12dc01c81631ce239b401d81e100c60b4c3e5408d94360e5c5f3406785d2005c033820e809f1c0c41a878110561fac09580390a42058c0f483d3009d019e15882e904220014381882d0ffe20ac1ab829b106a1e0419b82330932035400a806713e624fc4518c07089212941f3803b01fe00e404681e503362ffa07fc0fd01fe050c1908150811b04ac01c816303c2017403184330eae09d40b5843f1cd9019e00282e904221c0c416882b0f7a0d5c00a87eb069202342ac855d072e019a046c2330ffe08442dd84a507ce023407e8171039600e40d24171870a135c517892f02e227721abca39072e303a1aac39312290d264bc8c6701922eb2171c2e3078610321a1c2ad09ae025c3b1839b072639dc4f5812b11cd019e5148a1911e2202451140038c9e08cc18c82cd0e6615741c383bf0006019c822423f89320aac4c986d1047d02de3298365045e02dc20983c086130c243b3869117f90cee604833587162eba091c629024500fe314803e837718940dd40e98d7e03a20ecc62f03b10cc62c1891083f3156c0fc432580aa40ea027c04f07750c56380837f000a3bea184c9f111de07b451342e981820014310870106fe3bea167c28d1346242c0f28ace851b0e5c33989ac8457268c4da813f136d085e57e8ab715f604fc56841e783ce14f429b8a0683e7012c10640dd8ec6240c06a40c18182037404a837904660e2435183b10da614cc310806f134e03cc21a807f090e17fa079c5b301e60aa206ec0950182) (ReplayFast.packedGroup 6 0x26c27b86e50e0620cc12286551e6a062c445837081371c0c031c83700ea1ec201cc0030dca0014380837f0e0620b43ff84a5007213dc09086211cbe042c27c890b077a268a01cc0050dca1c0c41687ff08920884001870100c61b94381883306ea005c1eb865501960052001c0030072036c11e4039800600e404d82631e6e03043728005106e1ec403a8397027604fc509409b800600e406086e5000a2f4c4f48703105a1ffc22484a517aa01d45ec839103dd01d6416881310660c644b4864f0c5e0a5c01a818304e20f5476482f31e45000e01c80030129016632c89a48007016400180c1000e081c0298397146a017609f82b880b3000c002800701821b94381882d0ffe12941f38833040e084c0298723072e015e02b813f13060dc202bca43020628ea001c0050dca1c0c419874d030a08cc0608337000e015c6038059000630342cc8c0b0cc2056c75a405983fe0c2460386e50e0620cc3a6818504660cdc1038e9500a6056c6054057800e001438180c1105a1ffc25283e708ce16ec41a818d10661d34409820700a60b240dc8f3508d2233c4f981e503e9014e317809a807f1b1c13c40398d0600fc01c404f8726085a01fc00709ca0014380837f03e21b94381882d0ffe12941f38393070a0a344eb40398e020dfc00380050dca1c0c419874d105a204c1038efb0c4218bc00b855107ae16f43d88469002b016456b4007802a001c5a4804f167e24842f089c8802b001c01f8811007e00e400a8005014608440038703105a0e8c027805707f500fe003808d009e001c01c80a3000a0844381882b0f7a005401f882d0746033c09b403f92a6014c5eb4015800e098402780070072028c00282110e0600fc4158f3b002a01746348c6d0aa631ba02ec04f000e00e4051800504221c0c01f801510563cec02e897d1302154c4c2405d809e001c01c80a3000a0844381803f00ea20ac3de882d0746032427d89de802b01d400282110e0620d43c0882d04660c644b481d90c5e00d41478ec900ba0054744834d069e3c5c05782ef12c2317c0a181ed02cd02be26c812b104e25f42dc897a80eb0014108870310561ef44a98053988203245c2403f905a0e8c5eb894117ce13ec4fa4039800e1902010c0350515005606a80d9004202bc1574007800e00540c38053007e001c0028039014608443818833002a031432a8075072e0c5c4e580cb13890316108870310661d34416881307460e5c18b89c111c6272c4de85bd08d20bfa03ac62900e9014e01f8007000a00e4051801500a6061a03ac23b0ca1014e3178211066e0ac4119831912d200d47598ec91db6082416981b50f3a05ac112822307e21ec201fc007002a013c0e64039802a001c01c8393156900e600a8007007200fc48382c311c500fe2f08393133d00e60038015009e0e4c559402985ce04e200ac0070072080c01c80071e6e20cc3a6882d10261ffc027800500a6028c0148075002a066c79b882d074604dc01f83e710320d1200ac0a3066e3cdc419874d030a20b43728005018a035c00a8397143a09a44c840d78caa0e5c50e8a19142e032e32c8370818b001414c8813106e16ec3d8835107e2309c612826907e61964247820b0bea06bc05ac22302de1f4a03acc43187e16f413483f3029629fc14b82fb0466003c45c8c210ca611a42528c3c805300a403880948053013c003803900ea3cdc4168005016a0a6431788130b760e5c06281d90051031650a81ff03da3a9a05ac397142e0d444fe4075872e281a029c039024e001a01ec6291df500e60038f3710661d34416881307461ffc0278005007a028c01c805300ea02d4314823b185e068c1f380fd088d02d679b88330e9a20b43728005072e23d447888ef04d20fcc0a5883706a2237c14b82fb0442069202bc23b007e015c0a1407592a225542de826907e6052c47e829705f608cc00788b91292194c23484a5129d014e79b882d07460014317826f018a3cdc416882b0dca03ec1854039807a028c0038f3710561ef406480b50bc2277402980b509b200f479b882d074600142c48039064208ec0cf4039800e001401c81450dca01d479b40c5819e032a05ac007007a028c027800500a604b401c833280a704ac01e8337000e001431780531d12036406b86f502da07140e480e505063b6a029c0dd1cf500f6003870106fe014c26c803d016a0ba479b8833030a0014062814f0c5203dc73d83550dca16f432c8589069a17da0a7c397029e24544c48978829f16f415688e0818b25fc48b83230b1102d601e870106fe001c174812b000a02d407b8e7a816b219c05a80d90dea071414388a680a70ba4003804f000a00f402983931219014e175817d007304ac79b882b0f7a032441a878110661d340c286e50b7a03fc0a8826907e619640a580ad0bee0c0c029824b035642240ee87ab007205942f7802d0189032e3258b90800f00140038b21009e2c7c48d87cd0e0620b41d184fb137501d641580fb105900f63178314800f0ba43e680050e0620cc3a68185105a204c01e800717ca2fa42de80ff07e61964247814b015a17d40d780cb0fa61edc15a8304800f001c01e87cd000a1c0c41683a3009e01d411d819117aa053c49f41918c5208ec32887cd0e0620cc3a6882d10260e8c2de8191126e250c49a8469185d0646314823b0ba2)))) (q (q (ReplayFast.packedGroup 6 0x240138407026e1e32013c6e5000a1c1441a818d105a0e8c4198027058a01143c6804f13462b3c565887510e22b44564803d15ae042402d81010b76136432a83eb104e06b419483710156167c0ae865f0cba15b425a9094804f1b940028705105a009c3df84d7063e16ec01c8826804f1b943828835031a20b43ff83d7004e019c1cd866d0a6e27aa013c5510b7612941f38361004e2b3c565867101422b32013c2ad073627ac26e89ec8013000400280090c46009c37282c50e0620b4325804715962b2402d83e7063a1e32023c2c50dca0c8c03c8049008d009e31180ba80131b940028009004e0b14381882d008a189c027c04f0f2d01161d1831f0b76029c0228ace814f0c8c1cd88270d0600b626c89ea804f00141b487bf042a135c30d80390b1208041ac8c1480131b9400080050f1a009c01682c50e0620b41d1803d00121b943cb82c51071026e416804f8ffe0ce4224402d85621a340a6806f0c5e0c64016804f00ce1b94191873d011b16ec3ff8827094a135c23a402d9cc238f476d802d00ca030c3ad87b7061d009e372800501fa009c16280098e0620b41d1831f000e002403cc39b13d1019e56785371595013e5fe853717c5009e3c683190c5e000403781170222193c3808027044e031a013c0270a0e10ca024c3a309b230bc0838826801713bc005822d05f1011656483a9159500f60038ad080131c0c41683a306ea068c5e3400397962ff45f1845b17e10006004800112820e5c4794001801200042a0800317ae0e5c5074003807a00042a180090006011423383e70aba05644668049096e0cd2022c3971455000e0048c0102b215742338c0f119a000a01ec0010a760234004c03d0012246c1cb88e2807b00240008541007a073458f403d8002150c29d8009007a01e4027804500cd01e65908b25008b1574466403d8002150c29d8009000a00f4027806708ce0f9c0ac87e1083a0112033c3971385013e29d824e807b2c845928b2708ce081c0ac83e707ee2c7402780a7032a2c8a004c009007a072c01e800904b900f6000854100ce00f400480da80cf00042a0803d001208f201ec03d0012072c004825d007b00240008543007a019c03c855d119a026a033c03d0002150c29d80090352157446681a6807b002437280050e0a20b43ff8067007a026e000800904cd019e00080670a86002403cc3950bb1019e00085430a76002437280050e0a20b43ff81a9034e00f623383e7094a0072004c1f5001200042a083b0801301e401e8067072e1b9400280670e0a20b43ff838b0012026c23383e7094a276a04dc06704a60002033c079007a1b94000853b001200140338705105a1ffc1c88b6508ce0f9c2528b6a80cf27ac03389f0801300042a18541001228241cb8bd0801300042a1800900a70e2c1cb89d8801300042a1853b00f21b940028be1007a2ff410389ef072210741f3800917fe014c0e140798b5200042a0868300f2000429d809b00321b940028705105a1ffc09380a388ce0f9c25281f0813701e4000853b0136157446681e8813701e4000853b000a1b940f48067063d01e600085430cd501d61cb878480e31e0c4f74039864600e2033c5310839018e382882d0b76107441383e709ae0e1202bc64f014a0c6c10d82c6800f2b2c563876f1591000600088ff000201c4002800100c6015c0608233000e194c0338317072e272c13d878b0295019e5948b2d0e92196413d8833052e1d3424482c6800f000403180570182001c00283370562144c0338b2716522cb42dd86e10e9219643d8882d10660dc4409874d0caa11a458e4071830e073a033c709105a20cc3ff81850e9a0e5c18b89c513961b842de82f101460eba031c05701820004002807100ce1c2418b83970dc2018c4e24067818201c40028b29164e1b8403184ae80af00040b88066809f18b45984049872e28e201ec2330c5202da001c84f181100060db80950002000c01e86e50ca618a40a38b910da20f9c1a280fd0de20ec2000c0030ca600f400286e500ae1c0c4158f3b0476030438082e3047e02dc20983ff09320df41e3836b0a0e0a14144800105b2087445c87350092034c14b82510aca013c1c5860700bb0e5c4f2404f8dca1c0c41688131e6a1f7402740578dca00f4001823b01da0f9c35786d100e20174099805701b5017601e8003047603b41f386af0da201c409986e5047a015e0a180fd0de1013e60a83670dad00f6380837f000a00f40014039864e2ae2001c0950072000c02780c100ae017408e4057809e08cc060800300720c644b4864f059a00d403c829706321a3479b882b1e7620b440981930562001431781d900ae01d426381ff0612132474e8e971d46054c169848d02e501d661881031855015e02b8657099212c42388ec91d66057c79140578e5618e42de8c9a809f000c01c8005009e1c041bf887c800700e479b88330e9a061400382b100061b9428980050b760dd441b87b1072e0e4c04d80c100ea02bc32a8056815f280450180a3807619641f980ad0bea082c05a81d481370e4c1cb870106fe21f4115403980061b940038513000a00e449e88a10e0620b4419882b106a0e8c0c28f3b0f020c7c0608c070b7a03fc4f8810509fe1ae460687a30cca091c094843b0bea0d3c24e816102c60784192403980061b9400280390182) (q (ReplayFast.packedGroup 6 0x3c3538436802f0ec400ac561021900363c68007001a00e400a846d004e005a01cc007001a000400286e5063e005432a8705083a20cc1f383710cb2113c00b402d883a0f9c102401980722f4a006c78d001a00040468006801b000c003864d0dca0004002800d0a521ccc265818f03ee15942c082a10d62195c18f86bb0e52060c423400d801a001c3728001000a01c418f86830a7a1ec41f384c7009900360018207000f02540018007001a006401686e5000a1c14416838b008a20ac79d8813072e011c01e8a04808f201c4f0403d9486289422085c1091e28f2016c01900f2001a00cc00d000a00643728705105a1ffc01682348033000400c8003000e04bc1d840198dca00340028705105a001c00180190ffe028a00cc68307ae1b94382882d0ffe22dc0f8400d803200f400640458aae15fc12a400d801a1b94002873d0ffe0ec40dc802d916e05ea00cc00d000e0f5c00c831f0b82005c0ec8015004f194c1f9814b052e0bec3b540198d061b940028538801b001c001846707ce0004097800510ae101c18f4007812a0034003800100320e5c1c5804913b214f41d840198032009629e82c88033011c1d8400d8562001c00283d7001a0e5c1c9838b00ea14f43418025003226ba012c6e50e0a20b440987ff10aa17442dd841d0892013c1f783e90059003600380710a7a1a0c0068019063d003600380710a7a1a0c0018001000a1b9438288330e9a20ac41683b9083a0f9c18083610ffe1124409822107ae0fa401d83e70b760ac4227806f002e11a400680270ce100362dd87bd06460e6c3778051001a27b2003c095004a1b94022838b072e27640dc8005000e025c79a404580ce00943728045000a0e4c03a83d7000e025c3384045856200940028044809f1b941b083e70726107434540459e6e20b440986e5072e0e4c1c583d70aa221542dd80450f6220dc1f3803b07d20d84016c9ab088220bc03b402580020094091878d0002009402c804f0dca0014381802d1059016637280050e06009400c80250b82005c1eb88330e9a1b940028683046e025c09b86291d660f9c0c08acf00b22b5a012c095004a019e000800502f61b940238244804b1e343728005004a0c7c022c68306ea0f5a012c2b10dca00141eb85510f620f9c1b086e50f620fa441b803b0e0620b440985bb105600941cd839110e22b34220807709c60cac0b440258dca1ec41f4883700761c0c41688130b76217c4d189ed071a0ab4006c44109c601da005c3b10a6603ca001c0010006019c022800b01320e5c1c583b10a662752005c003008a026c0008067001a002c0128397072a036c2998990804b0464465400d8136011400182a70016019c01280008017026c02280670dca000c0028705105a0004006800b01b61ffc1cb809c801b0a9c37280050e0a20b408c82db0b7600347a4409b8002019c091809a809f0464027409b80ce01143728003000a1c1441687ff0002026c00583970716274c04ec533013a27f2005c00502320be40058221083d027645b8a1681370114033800300020e5c02381e680270de4009406386f2018c3668388808b00040338045024600140bd86e50e0a20ac41683b101f603ca03bc07710d209c416e87fc80170464005832c808b019c0008119008a025204cc119037d025e2e0862501a102363118403098e0ada003c4b3000d019e2888002800f038c0ab4003800e00f400140618482142c03983f908160f1a016c37900cd000e0468007000a000c38086290f1a194c2e08237002e018417d814b005a19c2001c0010006001c2ae840705fa18a41c28111013e13a4213408d8002000c0038625069501e639981ba80c71b74327847f04660c641c487f1022a0b3402b8088809b18bc15b40138b761ffc413844906422082003c04d17c6004c5e980050dca14cc381882d0746068c07e80070002011400e403980722f62026c0070dca16ec0028f4904421c14416801300c6050c1908827009a0aa2031c2a90dca004c0028705105a16ec07e804d145e0014382882d0746068c5b1404d89b20ec201cc51f17b9004e0038003000204642ae813101320d1c37283e709d2135c08c80050e0a107441689f117e2004c207804d003a08b428440138fde064c5e584410166152a003c0390006001418f878d05621b94382882d10260e8c3ff882b0b7601dc20e844907ce00ec031807913462b2c4388007159204042af84c50caa13641f58481072205a421c832904e221a400982dd0ff501e6372809b0e09018e1d186e5014e2b2c0d18ac88073000c00286e5063e00e4031406787460904285807b07ce03f428183b0809f0d7c120823f068a235420983c680930004023c119008b0de423f400980de18bc48240038006002401ec1230001009608c840705fa025c01287230d9e13ac118809c80070024000800501e61b94001817b058a1b94382882d105603ec1d840278c9e10bc21986a90efe0b32001c705105a1fbc3ff8119068e06fc0018449001b0234110832102850026372800500121c14419874d004e00f4162804508da00b44d18acf15962b2456b8ad309b20e74056827b029616241c884b506520032016c3230d06005c1cd802d0b11011616286e50e0a20d40c6882d07460f5c3c686830ca601144d18acf15962b5c1d481ad119d01163148046807b) (ReplayFast.packedGroup 6 0x4636e84010ac2191c00884810916114c00b8fba8037001400a8283067e006c12b802080370054034800506f21b7438985c9010e1be4362854704e601b4310845500361314020805080371b7400283790e26172400a8069010e1b142a384550df209cc141806d0c420dec00d83e700a20efc01280410b22007c03e401b8c4210b200ac005067a0cfc2e487130c421b74011801b0226046c22683f70a0a1b5400a8017802e024a008c4c50e6a004200dc023000a0de41bd86dd003611340258415098a11ec39a8074803f007c1c5825f00e22e4c29a8b88804b074c003805b0281008e31084348043261c04a40178b92096c10f4015802e005414740178b92096c17685fd0796020a00ac0df0a5d00462b08074801f003c1d683a716c1003e58383a5163900364468bc480172eac60283a116a5001e46e89b3075a22ac5b24005812a018404a83890d8e017c003800f000a002c07a806f098a0fd4217400b800a02541c4832f0466001c005831900c6193c4b48779059a0a9430e82571139002e04a823305620efc003814d066e01bc0058001028200a403780590711002e003800500de025411986a308fe03f41c4832f0da21b1c36686d305620efc00786dd0c92002407a8011002e008400680350c160a2c460800b002a0f9c1ee8039010212b4292802302f614b41d888050f1e1402011cbb90716304a00ac03507a2053421783e50b4206cc2928519004a02e478d801500461984026400b877e053401383dd0072109404084ad0a4a002c7258f131e1e00ac7194027806a0efc21783e50b4206cc292800b0a3100967818ead1d7a0bcc78340239c6e3c3428a80308043001c04a838904661a8c23f80fd000a003c07a832f0022005c03783bf0bca269c02b88c1004e391c7178ea91dbe3b84019826a802f0c8418683130282074c00b836700ce1f842dc81b9072e0e441f68b6709b622a200bc1d302820c3403786d30c42269c02b806b05f6195c28e843300fe0f9c011836d0a6622ac1c88b64801323241634005812a001c0048007001e025400280f507120cbc36886cd0da608cc15883bf029a0cdc39a84c100de0fd40108001002e050402b81fd1d623c1c71b803b004900861fa86d10da600b41f240178caa2204165847907c90016003809504660e2419782b1077e003c0a68337002e0004002814100de0084014c1fd0b323ac471b802f004b01943ab816b044610fc1058ec3006a3b4a010c007077e0254119801700020e24197800f000a050403786d1034218844d381fb00d60a4407488c105961c8c02b88d90d0e0bd40758045002601e40dc84411e21005e04a82330c92005c18c89690ef20b3430e82570041005e003800f012a192407a82330d460e2436886cd0da61cd416c856308b202040128a47016212b400b8036804b01bc32480810cfa18840358046804705040e985030fce1d343a08f34802303d424f8023009d003e11c843c801b0a540148290800f07d4039803d001a0254119847f004a01a41c483bf000e050401f87630021001e039803d001a0254119800f08fe0094021820500d203f41c486cd03b201841df86dd0002192401f876300220554189807b0b4610dc31083671e6a0ec400381b880fb3c5c76b8ebf1e2604d4784407b803e09fc1d3808a802300447724073876e01ca020c76320a2161c0204073807a009403481f500f601cc0ff8155007e1d8a03cc79117f1019e18980ef028100f61db80730da60cbc3df809500ce075c01e40678c5e0c643278778807b01cc17280730da60254368807b007e1d8c03387bf04ae01e4036832f01221c8c3bc82cb01260c44157803d07c901e621482870a2e0242033c1ff077e0554172889306c2019a03bc001033901d638981c680e323dc1cb894480cf161c43b8ee680b31b44363862100ae066421a40578c4217fa028c51d0a5d013e22c80e0809b29141c88bc480931b44363808e808f135421a40458f8626c4151856718e900f61ee845709aa10b201cc45d148d00b622980f4804f19240d984531191006e011801b023d0096106807a803302240528634802b31c464685731969004e51f8391177d003e0f9807a801b18c40a440078c1a16e423e40018002000a002c057011205e2001c1db05c100060db8001001a0014372870510563cec1cb838b1e6a201c4f240018002001c0468095001a000400180630a21000e00280010006001c0068511002a0ec43728705105a1444009817b083a0f9c00740138dca0e5c1c5817b0f22276426d853d0049003604a8001000e00340098019022a043c15583fd01e9006612086550286006436887ec803309040a185090da2090a00bc0f900f9004e00180070002005c006800500c61b94382882b1e76004c09e8c0a80271b943828833105a1ffc00a8655003200b422484c50662004c2628221010a195426d8027090a02f4092850880331b945ec801917ba211c1a08380802f00140008003000e003400a8017076205ec37287010e0a20cc00a86550e6a06f401384db004a246429e851f1805009e5fb851f17f5005e0008003000e005c00640258e06009c4164017800a005c0bd86e50e0a20b420e83e7004a003c01384db0a7d009e2dd8a5f1049003e3ff84490442204c32a855b037a07e4263848b0902021421c8509078e09c4039829702ee))) (q (ReplayFast.packedGroup 4 0x15c441a818d072e0e2c0ff81f510ba21640f680bf1d35006e00e8003000a0de404a8011063208cc4c3842103ea3db441a818d10561ef42b886df102a006c1df81ff04ae007c193835304921f1a00fc9cf110a220c0f28e9b01ce167a00dc2b1077e07fc0fa80030a863cdc41588351e76063400d838b072e07b442e89e510b23a6c2ce859f05ee205200dc01d0842205446d85650cae02a429f400b8016243c49940198cee17243b6401180360004008800506f6050400f859903fa0d6c03b8009847618a432886dd0ca604dc0a3822f08161b3c36190830032002200fc011000a0dec00d80010b82067200dc175002300141bd80150022006c79a801f05620084308866109e21d2c7a0883303820c4c186874d0e820e443e4839705aa220c4428188804307440bf4017802e2dca00fc01d0716017200ecb75072227ea00dc01104ca007c3f08705105a20cc41587ff030a1d3479d8197003a083c00d83ae803f007c309860f07b603c200fc4230c22208c078401b8b721d2c33085550f921acc0e087410bee015416f82bb079221b40c44011800a0dec0088001002b00541c58017872227e200ac9e3072e2dca008c09504661884002801104da09cc06689868023025411980110092050a008c005067e0cf400a801b06f6004412b82830041) (q (ReplayFast.packedGroup 3 0xa7c00440038022000c0ec809480070044002837b000600040a08013033a25a414b8219000e0e2c58c8bb1178a1bac35e86570c060032003c003000a0dec000801680070054279801500062dd41c8830c800700141bc801106f6025418c8969002a001c1d68002800f0ac458283b50766220c44281410dbe0c4c00588930a86006441a818d03fe0c340f287c51ef2167c1ae80070aca1c9c0c48b671d3e13b433b863d057e019c0d8800f06ea074a00cc7070e121f84160860b0031005600a805305910056002837b002a00141bc801b0a8607d200dc00506f202540088319077e006c1c5839713ca0ac421088151eda) (ReplayFast.packedGroup 0 0x18ec04a8891000a0dec008800304760a7c000819d000608ec00886af0d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42018 : (runProg 6 (evenMask 217) (s42018,get4 s42018 0) p42018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h93 h96 h99 h100 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s42018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z5007 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u100 Z1749 100),(R Z5634 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2661,(R Z6648 u99 99),Z2661,Z2661⟩⟩,⟨⟨Z270,(R Z4367 u127 127),Z270,Z270⟩,⟨(R u84 Z1012 84),Z5270,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1971,Z5828,Z1971,Z1971⟩,⟨(R Z2872 u127 127),(R Z7276 u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z447,Z4777,Z447,Z447⟩,⟨Z1198,(R Z5411 u127 127),Z1198,Z1198⟩,⟨(R (R Z2161 u46 46) u58 58),Z6112,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,(R Z7768 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z598 u108 108),Z4898,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u30 Z1449 30),(R Z5543 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2432,Z6384,Z2432,Z2432⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5029 u78 78),Z864,Z864⟩,⟨(R Z1790 u36 36),Z5708,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6712,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4447 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1047,Z5304,Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z5861 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2912,(R (R Z7449 u28 28) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z489 u78 78),Z4809,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1235,(R Z5434 u96 96),Z1235,Z1235⟩,⟨Z2213,Z6188,Z2213,Z2213⟩,⟨(R u126 Z3202 126),(R Z7814 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z653,(R (R Z4938 u78 78) u93 93),Z653,Z653⟩,⟨Z1554,(R Z5564 u93 93),Z1554,Z1554⟩,⟨Z2482,Z6448,Z2482,Z2482⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R (R Z5053 u78 78) u127 127),Z908,Z908⟩,⟨Z1879,Z5757,Z1879,Z1879⟩,⟨Z2770,(R Z6897 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z339 7),Z4622,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z5335 u93 93),Z1105,Z1105⟩,⟨(R u100 Z2061 100),Z5976,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2954 121),Z7602,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z538,(R Z4834 u96 96),Z538,Z538⟩,⟨(R Z1336 u94 94),Z5471,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2258,Z6252,Z2258,Z2258⟩,Z3322⟩,⟨⟨(R u7 Z725 7),(R Z4957 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5583 u93 93) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3608⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4070 u78 78) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z952 84),(R Z5229 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1921 u69 69),Z5799,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2830,(R Z7168 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z387,(R Z4735 u78 78),Z387,Z387⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z6040,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R Z7735 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4872,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1388,(R (R Z5510 u93 93) u96 96),Z1388,Z1388⟩,⟨(R u126 Z2391 126),Z6316,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3375⟩,⟨⟨Z769,(R (R Z4976 u78 78) u93 93),Z769,Z769⟩,⟨(R u65 Z1703 65),(R Z5618 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6580,Z2611,Z2611⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z5014 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1753 100),(R Z5639 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2665 u99 99),Z6664,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4394 u93 93),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u84 Z1016 84),Z5278,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1975,Z5833,Z1975,Z1975⟩,⟨(R Z2876 u127 127),(R Z7288 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z458,(R Z4785 u93 93),Z458,Z458⟩,⟨(R Z1205 u20 20),(R Z5421 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2183 u108 108),Z6128,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7778 u99 99) u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z606,(R Z4921 u78 78),Z606,Z606⟩,⟨Z1461,(R Z5549 u93 93),Z1461,Z1461⟩,⟨(R Z2450 u127 127),Z6400,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3447⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u84 Z892 84),(R Z5037 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1860 100),(R Z5731 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6783 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4455 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5308,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u71 Z2018 71),Z5866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2923,(R Z7522 u28 28),Z2923,Z2923⟩⟩,⟨⟨Z499,(R Z4816 u93 93),Z499,Z499⟩,⟨(R u57 Z1250 57),(R Z5438 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2238 u108 108),Z6204,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7839 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4943 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1564,(R Z5568 u93 93),Z1564,Z1564⟩,⟨Z2500,Z6464,Z2500,Z2500⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5199,Z917,Z917⟩,⟨Z1893,Z5768,Z1893,Z1893⟩,⟨(R u126 Z2807 126),(R (R Z6997 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4650,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),(R Z5342 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2069 100),(R Z5992 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2958 121),(R Z7628 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z544,Z4849,Z544,Z544⟩,⟨(R Z1340 u94 94),Z5477,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6268 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3328⟩,⟨⟨(R u71 Z740 71),(R Z4962 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u30 Z1608 30),(R Z5601 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2544 121),Z6528,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4197 u93 93),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z999 84),(R (R Z5234 u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,Z5807,Z1925,Z1925⟩,⟨Z2838,(R Z7211 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z404 1),(R Z4740 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),Z5385,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6056,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),(R Z7739 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z573,Z4876,Z573,Z573⟩,⟨Z1392,(R (R Z5514 u93 93) u96 96),Z1392,Z1392⟩,⟨Z2404,Z6332,Z2404,Z2404⟩,Z3382⟩,⟨⟨Z775,(R (R Z4981 u78 78) u96 96),Z775,Z775⟩,⟨Z1718,(R Z5622 u96 96),Z1718,Z1718⟩,⟨Z2620,Z6596,Z2620,Z2620⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5018 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5644 u96 96),Z1757,Z1757⟩,⟨Z2671,Z6680,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z303 7),(R Z4409 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1020 84),Z5286,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1984 7),(R Z5837 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2885,(R Z7303 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z470,Z4792,Z470,Z470⟩,⟨(R u84 Z1209 84),(R Z5425 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2188 u108 108),Z6148,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3123 u108 108),Z7784,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z620,(R Z4928 u78 78),Z620,Z620⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5555 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z5042 u78 78),Z899,Z899⟩,⟨(R u100 (R Z1867 u99 99) 100),(R Z5742 u127 127),(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R (R Z6844 u28 28) u108 108),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4466 u96 96) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,(R Z5314 u96 96),Z1076,Z1076⟩,⟨Z2030,(R Z5870 u127 127),Z2030,Z2030⟩,⟨Z2928,Z7538,Z2928,Z2928⟩⟩,⟨⟨Z515,(R Z4822 u93 93),Z515,Z515⟩,⟨(R u121 Z1271 121),(R (R Z5442 u96 96) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,(R Z6220 u108 108),Z2243,Z2243⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z707 7),(R Z4947 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1569,(R Z5575 u93 93),Z1569,Z1569⟩,⟨Z2504,(R Z6480 u108 108),Z2504,Z2504⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R Z5207 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,Z5781,Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R Z7064 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4670 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5346 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2074 100),Z6008,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2962 121),(R Z7650 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,Z4863,Z548,Z548⟩,⟨Z1361,(R Z5487 u127 127),Z1361,Z1361⟩,⟨Z2345,Z6284,Z2345,Z2345⟩,Z3339⟩,⟨⟨(R u71 Z748 71),(R (R Z4968 u78 78) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R Z5610 u96 96),Z1659,Z1659⟩,⟨Z2560,(R Z6548 u28 28),Z2560,Z2560⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4261 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5241 u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5814,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2848,(R Z7244 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),(R Z4746 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5392,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z6072,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),(R (R Z7752 u28 28) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z578,Z4885,Z578,Z578⟩,⟨Z1424,(R (R Z5518 u93 93) u96 96),Z1424,Z1424⟩,⟨Z2411,Z6348,Z2411,Z2411⟩,Z3388⟩,⟨⟨Z780,(R (R Z4985 u78 78) u96 96),Z780,Z780⟩,⟨Z1732,(R Z5626 u96 96),Z1732,Z1732⟩,⟨Z2629,(R Z6616 u108 108),Z2629,Z2629⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5024 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5648 u96 96),Z1782,Z1782⟩,⟨(R u84 Z2696 84),(R Z6696 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4437 u96 96),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1032,(R Z5291 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7424 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z482,(R Z4799 u93 93),Z482,Z482⟩,⟨(R u84 Z1221 84),(R Z5429 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨(R u126 Z3197 126),(R Z7793 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R Z4933 u78 78),(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5560 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2472,Z6432,Z2472,Z2472⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z5047 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6866 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4594,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R (R Z5327 u93 93) u96 96),Z1082,Z1082⟩,⟨(R Z2053 u36 36),Z5960,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2947 57),(R Z7594 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z526,(R Z4829 u96 96),Z526,Z526⟩,⟨(R u30 Z1305 30),Z5460,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2249,Z6236,Z2249,Z2249⟩,Z3318⟩,⟨⟨(R u7 Z719 7),(R (R Z4952 u78 78) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1577,(R Z5579 u93 93),Z1577,Z1577⟩,⟨(R u57 Z2509 57),(R Z6496 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4065 u78 78) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z5224 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1914,(R Z5795 u127 127),Z1914,Z1914⟩,⟨Z2826,(R Z7132 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),(R Z4707 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R (R Z5351 u96 96) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6024,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7727 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z555,(R Z4867 u127 127),Z555,Z555⟩,⟨Z1372,(R Z5502 u127 127),Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z6300,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3353⟩,⟨⟨Z758,(R (R Z4972 u78 78) u93 93),Z758,Z758⟩,⟨(R u1 Z1674 1),(R Z5614 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6564 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3672⟩⟩,⟨⟨⟨Z247,(R Z4318 u96 96),Z247,Z247⟩,⟨(R u84 Z1007 84),(R (R Z5246 u96 96) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1959,Z5819,Z1959,Z1959⟩,⟨Z2857,(R Z7254 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4750 u78 78) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,Z5403,Z1177,Z1177⟩,⟨Z2145,Z6092,Z2145,Z2145⟩,⟨(R u121 Z3058 121),(R (R Z7763 u28 28) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z589,Z4889,Z589,Z589⟩,⟨(R u84 Z1434 84),(R Z5537 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2423,(R Z6364 u28 28),Z2423,Z2423⟩,Z3422⟩,⟨⟨Z802,(R (R Z4989 u78 78) u96 96),Z802,Z802⟩,⟨(R u100 Z1741 100),(R Z5630 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2646,(R Z6632 u99 99),Z2646,Z2646⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u96 96),(R Z5009 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1750 100),(R Z5635 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2662 u99 99),(R Z6652 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z271,(R (R Z4369 u93 93) u96 96),Z271,Z271⟩,⟨(R u84 Z1013 84),Z5273,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1972,Z5829,Z1972,Z1972⟩,⟨(R Z2873 u127 127),(R Z7277 u99 99),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z452,Z4780,Z452,Z452⟩,⟨Z1202,(R Z5416 u127 127),Z1202,Z1202⟩,⟨(R (R Z2162 u46 46) u58 58),Z6116,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7769 u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4899,Z599,Z599⟩,⟨(R u30 Z1450 30),(R Z5546 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2434,(R Z6388 u108 108),Z2434,Z2434⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z5031 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,Z5717,Z1791,Z1791⟩,⟨(R u100 Z2704 100),(R Z6738 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4449 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,Z5305,Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z5863,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2913,Z7481,Z2913,Z2913⟩⟩,⟨⟨(R Z491 u78 78),Z4811,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5435 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,Z6192,Z2234,Z2234⟩,⟨(R u126 Z3207 126),(R (R Z7828 u99 99) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z654,(R (R Z4939 u78 78) u96 96),Z654,Z654⟩,⟨Z1556,(R (R Z5565 u93 93) u127 127),Z1556,Z1556⟩,⟨Z2488,Z6452,Z2488,Z2488⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R (R Z5055 u78 78) u127 127),Z909,Z909⟩,⟨Z1883,Z5758,Z1883,Z1883⟩,⟨Z2771,(R Z6928 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z340 7),Z4630,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z5336 u93 93),Z1108,Z1108⟩,⟨(R u100 Z2062 100),Z5980,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2955 121),Z7604,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z540,(R Z4835 u96 96),Z540,Z540⟩,⟨(R Z1337 u94 94),(R Z5472 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2261,(R Z6256 u28 28),Z2261,Z2261⟩,Z3324⟩,⟨⟨(R u71 Z733 71),(R Z4959 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5585 u93 93) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z6516,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4094 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z969,(R Z5231 u93 93),Z969,Z969⟩,⟨(R Z1922 u69 69),Z5800,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2833,(R Z7192 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z389 1),(R Z4736 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5379,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),Z6044,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3021 57),(R Z7736 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4873,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1389,(R (R Z5511 u93 93) u96 96),Z1389,Z1389⟩,⟨(R Z2396 u78 78),Z6320,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3376⟩,⟨⟨Z770,(R (R Z4977 u78 78) u93 93),Z770,Z770⟩,⟨(R u65 Z1704 65),(R Z5619 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2612,Z6584,Z2612,Z2612⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z5015 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1754 100),(R Z5640 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2666,Z6668,Z2666,Z2666⟩⟩,⟨⟨(R Z296 u69 69),(R Z4402 u93 93),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1017 84),Z5280,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1976,(R Z5834 u127 127),Z1976,Z1976⟩,⟨(R Z2877 u127 127),(R Z7289 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z459,(R Z4786 u96 96),Z459,Z459⟩,⟨Z1206,(R Z5422 u93 93),Z1206,Z1206⟩,⟨(R Z2185 u108 108),Z6136,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7779 u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z609,(R Z4922 u78 78),Z609,Z609⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5550 u93 93) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2451 u127 127),Z6404,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5038 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1863 100),Z5738,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2709 100),Z6790,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4457 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1073 u69 69) u93 93),(R Z5309 u127 127),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u71 Z2019 71),(R Z5867 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2925,(R (R Z7527 u28 28) u108 108),Z2925,Z2925⟩⟩,⟨⟨Z503,(R Z4817 u93 93),Z503,Z503⟩,⟨(R u57 Z1251 57),(R Z5439 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6208 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7851 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R Z4944 u78 78),Z663,Z663⟩,⟨Z1565,(R (R Z5571 u93 93) u127 127),Z1565,Z1565⟩,⟨(R Z2501 u108 108),(R Z6468 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,Z5201,Z932,Z932⟩,⟨Z1894,Z5769,Z1894,Z1894⟩,⟨(R u126 Z2809 126),(R Z7005 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4654,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R Z5343 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,Z5996,Z2070,Z2070⟩,⟨(R u121 Z2959 121),(R Z7629 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z545,Z4859,Z545,Z545⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6272,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3331⟩,⟨⟨(R u71 Z742 71),(R Z4963 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1609 30),(R Z5602 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4202 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1000 84),(R Z5237 u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1928,(R Z5810 u127 127),Z1928,Z1928⟩,⟨Z2839,(R Z7220 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z405 1),(R Z4741 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5387,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6060,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R (R Z7744 u28 28) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,(R Z4882 u127 127),Z574,Z574⟩,⟨Z1393,(R (R Z5515 u93 93) u96 96),Z1393,Z1393⟩,⟨Z2407,(R Z6336 u108 108),Z2407,Z2407⟩,Z3384⟩,⟨⟨Z776,(R (R Z4982 u78 78) u96 96),Z776,Z776⟩,⟨Z1720,(R Z5623 u96 96),Z1720,Z1720⟩,⟨Z2623,Z6600,Z2623,Z2623⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5020 u78 78) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5645 u96 96),Z1758,Z1758⟩,⟨Z2677,Z6684,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4418 u93 93) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1021 84),Z5287,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1986 7),(R Z5852 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,(R Z7393 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z476,Z4793,Z476,Z476⟩,⟨Z1212,(R Z5426 u93 93),Z1212,Z1212⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7787 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z621,(R Z4930 u78 78),Z621,Z621⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5557 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2459,Z6420,Z2459,Z2459⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R Z5043 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u108 108),Z5744,(R (R u100 (R Z1868 u99 99) 100) u108 108),(R (R u100 (R Z1868 u99 99) 100) u108 108)⟩,⟨Z2719,(R Z6852 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4467 u96 96) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,Z5317,Z1077,Z1077⟩,⟨Z2044,(R Z5871 u127 127),Z2044,Z2044⟩,⟨Z2929,(R Z7562 u108 108),Z2929,Z2929⟩⟩,⟨⟨Z517,(R (R Z4825 u93 93) u127 127),Z517,Z517⟩,⟨(R u121 Z1276 121),Z5455,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6224,Z2245,Z2245⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z710 7),(R Z4948 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1571,(R (R Z5576 u93 93) u127 127),Z1571,Z1571⟩,⟨(R Z2505 u108 108),Z6484,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),(R Z5209 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1903,Z5791,Z1903,Z1903⟩,⟨(R u126 Z2816 126),(R Z7072 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4695,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5347 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2075 100),Z6012,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2963 121),Z7659,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z550,Z4864,Z550,Z550⟩,⟨(R Z1363 u28 28),(R Z5493 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,Z6288,Z2346,Z2346⟩,Z3341⟩,⟨⟨(R u71 Z749 71),(R (R Z4969 u78 78) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5611 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6552 u28 28),Z2576,Z2576⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4262 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5242 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1951,(R Z5815 u127 127),Z1951,Z1951⟩,⟨Z2849,(R Z7248 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z422 65),(R Z4747 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5394,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6076 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),(R (R Z7755 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z580,Z4886,Z580,Z580⟩,⟨(R u84 Z1428 84),(R (R Z5519 u93 93) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2413,Z6352,Z2413,Z2413⟩,Z3390⟩,⟨⟨Z782,(R (R Z4986 u78 78) u96 96),Z782,Z782⟩,⟨(R Z1734 u36 36),(R Z5627 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2632,Z6620,Z2632,Z2632⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5025 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),(R (R Z5649 u96 96) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2698 100),(R Z6700 u108 108),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4438 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,Z5298,Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z5856 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7435,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z486,(R Z4800 u96 96),Z486,Z486⟩,⟨Z1224,(R (R Z5430 u93 93) u127 127),Z1224,Z1224⟩,⟨Z2206,Z6176,Z2206,Z2206⟩,⟨(R u126 Z3198 126),Z7795,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R Z4934 u78 78),(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5561 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6436 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R Z5048 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1873,Z5754,Z1873,Z1873⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6878 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4595,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1087 30),(R Z5331 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2054,Z5964,Z2054,Z2054⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7595 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z529,(R Z4830 u96 96),Z529,Z529⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5463 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2252,Z6240,Z2252,Z2252⟩,Z3319⟩,⟨⟨(R u7 Z720 7),(R (R Z4953 u78 78) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1578,(R (R Z5580 u93 93) u127 127),Z1578,Z1578⟩,⟨(R u57 Z2512 57),Z6500,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4066 u78 78) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),(R Z5225 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1918,Z5796,Z1918,Z1918⟩,⟨Z2827,(R (R Z7133 u28 28) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z368 71),(R Z4719 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z5368,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6028,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7728 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z557,Z4868,Z557,Z557⟩,⟨Z1373,(R Z5505 u127 127),Z1373,Z1373⟩,⟨(R u126 Z2382 126),Z6304,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3357⟩,⟨⟨Z759,(R (R Z4973 u78 78) u93 93),Z759,Z759⟩,⟨(R u1 Z1675 1),(R Z5615 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2607,(R Z6568 u28 28),Z2607,Z2607⟩,Z3689⟩⟩,⟨⟨⟨Z267,(R Z4319 u96 96),Z267,Z267⟩,⟨(R u84 Z1008 84),Z5260,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1961,Z5821,Z1961,Z1961⟩,⟨Z2858,(R Z7255 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z431 65),(R Z4771 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5405,Z1182,Z1182⟩,⟨Z2151,Z6100,Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R (R Z7764 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4890,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1435 84),(R Z5538 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2425,Z6368,Z2425,Z2425⟩,Z3425⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4990 u78 78) u96 96) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1743,(R (R Z5631 u96 96) u127 127),Z1743,Z1743⟩,⟨Z2652,(R Z6636 u99 99),Z2652,Z2652⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z5011 u78 78) u127 127),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u100 Z1751 100),(R (R Z5637 u96 96) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2663 u99 99),Z6656,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z292,(R (R Z4371 u93 93) u96 96),Z292,Z292⟩,⟨(R u84 Z1014 84),Z5275,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1973,(R Z5831 u127 127),Z1973,Z1973⟩,⟨Z2874,Z7284,Z2874,Z2874⟩⟩,⟨⟨Z453,(R Z4783 u127 127),Z453,Z453⟩,⟨(R Z1203 u20 20),(R (R Z5418 u93 93) u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7772 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z603,(R Z4900 u127 127),Z603,Z603⟩,⟨(R u30 Z1452 30),(R Z5547 u93 93),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2440,Z6392,Z2440,Z2440⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z886 u20 20),(R (R Z5035 u78 78) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u100 Z1856 100),Z5720,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u84 Z2705 84),(R Z6754 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4450 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1053,(R Z5306 u127 127),Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z5864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,(R Z7483 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R Z492 u78 78),(R Z4812 u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5436 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6196 u28 28),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R Z7829 u99 99) u108 108),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4941 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1557,(R Z5566 u93 93),Z1557,Z1557⟩,⟨Z2489,(R Z6456 u28 28),Z2489,Z2489⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R (R Z5056 u78 78) u127 127),Z910,Z910⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨(R u126 Z2803 126),(R Z6942 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4645 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R Z5337 u93 93),Z1114,Z1114⟩,⟨(R u100 Z2067 100),Z5984,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),(R Z7615 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z541,(R Z4836 u96 96),Z541,Z541⟩,⟨Z1338,Z5473,Z1338,Z1338⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,Z3325⟩,⟨⟨(R u71 Z736 71),(R Z4960 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5586 u93 93) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6520 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4099 u78 78),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z997 84),(R Z5232 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1923 u69 69),(R Z5801 u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2836,(R Z7198 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u78 78) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5382,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z6048,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),(R (R Z7737 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4874,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1390,(R (R Z5512 u93 93) u96 96),Z1390,Z1390⟩,⟨Z2401,(R Z6324 u99 99),Z2401,Z2401⟩,Z3378⟩,⟨⟨Z771,(R (R (R Z4978 u78 78) u93 93) u127 127),Z771,Z771⟩,⟨(R Z1706 u99 99),(R Z5620 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2613,(R Z6588 u108 108),Z2613,Z2613⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5016 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R (R Z5642 u96 96) u127 127),Z1755,Z1755⟩,⟨Z2667,Z6672,Z2667,Z2667⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4405 u93 93),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u84 Z1018 84),Z5281,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨Z2878,Z7290,Z2878,Z2878⟩⟩,⟨⟨Z461,Z4789,Z461,Z461⟩,⟨(R Z1207 u20 20),(R Z5423 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2186 u108 108),Z6140,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3119,(R Z7781 u99 99),Z3119,Z3119⟩⟩,⟨⟨Z615,(R (R Z4923 u78 78) u93 93),Z615,Z615⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5551 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2452 u127 127),Z6408,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R Z5039 u78 78),Z895,Z895⟩,⟨(R (R u100 (R Z1865 u99 99) 100) u108 108),Z5740,(R (R u100 (R Z1865 u99 99) 100) u108 108),(R (R u100 (R Z1865 u99 99) 100) u108 108)⟩,⟨(R u84 Z2710 84),Z6815,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4458 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5311 u127 127),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u71 Z2023 71),(R Z5868 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2926,Z7531,Z2926,Z2926⟩⟩,⟨⟨Z509,(R Z4819 u93 93),Z509,Z509⟩,⟨(R u121 Z1265 121),(R Z5440 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6212,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u30 Z664 30),(R Z4945 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1566,(R Z5572 u93 93),Z1566,Z1566⟩,⟨(R Z2502 u108 108),Z6472,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,Z5203,Z935,Z935⟩,⟨Z1895,Z5772,Z1895,Z1895⟩,⟨(R u126 Z2812 126),(R Z7032 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4662,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R Z5344 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z6000,Z2072,Z2072⟩,⟨(R u121 Z2960 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z546,Z4861,Z546,Z546⟩,⟨Z1355,(R Z5480 u127 127),Z1355,Z1355⟩,⟨Z2342,Z6276,Z2342,Z2342⟩,Z3335⟩,⟨⟨(R u71 Z745 71),(R (R Z4965 u78 78) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R (R Z5607 u96 96) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6536 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4203 u96 96),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1001 84),(R Z5238 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,Z5811,Z1931,Z1931⟩,⟨Z2840,(R Z7223 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z415 65),(R Z4742 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5389 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z6064 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z575,Z4883,Z575,Z575⟩,⟨(R u84 Z1422 84),(R (R Z5516 u93 93) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2408,Z6340,Z2408,Z2408⟩,Z3385⟩,⟨⟨Z777,(R (R Z4983 u78 78) u96 96),Z777,Z777⟩,⟨Z1729,(R (R Z5624 u96 96) u127 127),Z1729,Z1729⟩,⟨Z2625,(R Z6604 u99 99),Z2625,Z2625⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5022 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R (R Z5646 u96 96) u127 127),Z1763,Z1763⟩,⟨(R (R Z2691 u20 20) u36 36),Z6688,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4430 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1022 84),Z5288,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1987 7),Z5853,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2897,(R Z7407 u108 108),Z2897,Z2897⟩⟩,⟨⟨Z480,Z4794,Z480,Z480⟩,⟨(R u84 Z1215 84),(R Z5427 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2194,Z6160,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7791 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z623,(R Z4931 u78 78),Z623,Z623⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5558 u93 93) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2461,(R Z6424 u99 99),Z2461,Z2461⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z5044 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 (R Z1869 u99 99) 100) u108 108),Z5745,(R (R u100 (R Z1869 u99 99) 100) u108 108),(R (R u100 (R Z1869 u99 99) 100) u108 108)⟩,⟨Z2735,Z6853,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4554,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u30 Z1078 30),Z5318,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2050,(R Z5872 u127 127),Z2050,Z2050⟩,⟨Z2930,(R Z7563 u108 108),Z2930,Z2930⟩⟩,⟨⟨Z519,(R Z4827 u96 96),Z519,Z519⟩,⟨(R u121 Z1277 121),Z5456,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6228,Z2246,Z2246⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z4949 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1572,(R Z5577 u93 93),Z1572,Z1572⟩,⟨(R Z2506 u108 108),Z6488,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4057 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R Z5221 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1905,Z5792,Z1905,Z1905⟩,⟨(R u126 Z2818 126),(R Z7078 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4699,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5348 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2080,(R Z6016 u108 108),Z2080,Z2080⟩,⟨(R u121 Z2964 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z551,Z4865,Z551,Z551⟩,⟨(R Z1364 u28 28),(R Z5498 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,Z3351⟩,⟨⟨(R u71 Z751 71),(R (R Z4970 u78 78) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z5612 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6556 u28 28) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4263 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1005 84),(R Z5243 u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1954,(R Z5816 u127 127),Z1954,Z1954⟩,⟨Z2850,(R (R Z7250 u28 28) u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z424 65),(R Z4748 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5396 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6080,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),(R Z7757 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z584,Z4887,Z584,Z584⟩,⟨(R u84 Z1429 84),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2415,Z6356,Z2415,Z2415⟩,Z3413⟩,⟨⟨Z783,(R (R Z4987 u78 78) u96 96),Z783,Z783⟩,⟨(R u100 Z1739 100),(R Z5628 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2634,Z6624,Z2634,Z2634⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5026 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),(R (R Z5651 u96 96) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2699 84),Z6704,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4442 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5300,Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5857,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2910,Z7442,Z2910,Z2910⟩⟩,⟨⟨(R Z487 u78 78),Z4803,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1227 84),(R Z5432 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,Z6180,Z2207,Z2207⟩,⟨(R u126 Z3200 126),(R Z7812 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R Z4935 u78 78),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5562 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6440,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R (R Z5050 u78 78) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1874,Z5755,Z1874,Z1874⟩,⟨Z2761,(R Z6879 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),Z4602,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R Z5333 u93 93),Z1088,Z1088⟩,⟨(R Z2055 u36 36),Z5968,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2950 121),Z7597,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z532,(R Z4832 u96 96),Z532,Z532⟩,⟨Z1317,Z5464,Z1317,Z1317⟩,⟨Z2254,Z6244,Z2254,Z2254⟩,Z3320⟩,⟨⟨(R u7 Z722 7),(R Z4955 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1579,(R Z5581 u93 93),Z1579,Z1579⟩,⟨(R u57 Z2518 57),Z6504,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩⟩,⟨⟨⟨Z141,(R (R Z4067 u78 78) u93 93),Z141,Z141⟩,⟨(R u84 Z948 84),(R Z5226 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1919 u69 69),Z5797,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2828,(R Z7134 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z369 71),(R Z4725 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5370,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6032,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7729 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z561,Z4869,Z561,Z561⟩,⟨Z1375,(R Z5507 u127 127),Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z6308,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3372⟩,⟨⟨Z764,(R (R Z4974 u78 78) u93 93),Z764,Z764⟩,⟨(R u65 Z1692 65),(R (R Z5616 u96 96) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z6572,Z2608,Z2608⟩,Z3690⟩⟩,⟨⟨⟨Z268,Z4334,Z268,Z268⟩,⟨(R u84 Z1010 84),Z5266,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1963,(R Z5822 u127 127),Z1963,Z1963⟩,⟨Z2863,Z7262,Z2863,Z2863⟩⟩,⟨⟨Z440,Z4774,Z440,Z440⟩,⟨Z1196,(R Z5407 u127 127),Z1196,Z1196⟩,⟨(R (R Z2157 u46 46) u58 58),Z6104,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R (R Z7765 u28 28) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4894,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1440 84),(R (R Z5541 u93 93) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2427,(R Z6376 u99 99),Z2427,Z2427⟩,Z3427⟩,⟨⟨(R Z806 u78 78),(R Z5003 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1744,(R Z5632 u96 96),Z1744,Z1744⟩,⟨Z2657,(R (R Z6640 u99 99) u108 108),Z2657,Z2657⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z5012 u78 78),Z811,Z811⟩,⟨(R u100 Z1752 100),(R Z5638 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2664 u99 99),(R Z6660 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4390 u93 93),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u84 Z1015 84),Z5277,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1974,Z5832,Z1974,Z1974⟩,⟨(R Z2875 u127 127),(R Z7287 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z456,Z4784,Z456,Z456⟩,⟨(R Z1204 u20 20),(R Z5420 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7775,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z605,(R Z4902 u127 127),Z605,Z605⟩,⟨(R u30 Z1455 30),(R Z5548 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2448 u127 127),Z6396,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3445⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z891 84),(R Z5036 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1857 100),Z5722,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2706 100),Z6761,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4451 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,Z5307,Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R Z5865 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2922,(R Z7484 u108 108),Z2922,Z2922⟩⟩,⟨⟨Z493,(R (R Z4813 u93 93) u96 96),Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5437 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6200,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3231,(R Z7832 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z657,(R Z4942 u78 78),Z657,Z657⟩,⟨Z1560,(R Z5567 u93 93),Z1560,Z1560⟩,⟨Z2495,Z6460,Z2495,Z2495⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z5195 u96 96),Z915,Z915⟩,⟨Z1888,(R Z5760 u127 127),Z1888,Z1888⟩,⟨(R u126 Z2806 126),(R Z6992 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4646 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R Z5341 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2068 100),Z5988,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2957 121),(R Z7627 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z543,(R (R Z4837 u96 96) u127 127),Z543,Z543⟩,⟨(R Z1339 u94 94),Z5476,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2310,Z6264,Z2310,Z2310⟩,Z3326⟩,⟨⟨(R u71 Z739 71),(R Z4961 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5599 u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6524,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4103 u78 78),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z998 84),(R Z5233 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨Z2837,Z7199,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4738 u78 78) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5383,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6052,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),(R Z7738 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4875 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1391,(R (R Z5513 u93 93) u96 96),Z1391,Z1391⟩,⟨Z2402,Z6328,Z2402,Z2402⟩,Z3380⟩,⟨⟨Z774,(R (R Z4980 u78 78) u96 96),Z774,Z774⟩,⟨Z1712,(R Z5621 u96 96),Z1712,Z1712⟩,⟨Z2619,Z6592,Z2619,Z2619⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z5017 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,(R Z5643 u96 96),Z1756,Z1756⟩,⟨Z2668,(R Z6676 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),(R Z4407 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1019 84),(R Z5284 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),(R Z5836 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,Z7292,Z2884,Z2884⟩⟩,⟨⟨Z469,Z4790,Z469,Z469⟩,⟨(R Z1208 u20 20),(R Z5424 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2187,(R Z6144 u99 99),Z2187,Z2187⟩,⟨(R Z3121 u108 108),(R Z7783 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z618,(R (R Z4924 u78 78) u96 96),Z618,Z618⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5552 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2453 u127 127),(R Z6412 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R (R Z5041 u78 78) u127 127),Z897,Z897⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u108 108),Z5741,(R (R u100 (R Z1866 u99 99) 100) u108 108),(R (R u100 (R Z1866 u99 99) 100) u108 108)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R Z6839 u28 28),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4462 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z5312 u127 127),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R Z2024 u99 99),Z5869,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2927,(R Z7535 u108 108),Z2927,Z2927⟩⟩,⟨⟨Z514,(R Z4821 u93 93),Z514,Z514⟩,⟨(R u121 Z1270 121),(R Z5441 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u99 99),Z6216,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u126 Z3301 126)⟩,⟨⟨Z705,(R Z4946 u78 78),Z705,Z705⟩,⟨Z1568,(R Z5573 u93 93),Z1568,Z1568⟩,⟨(R Z2503 u108 108),Z6476,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z5205,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5780,Z1897,Z1897⟩,⟨(R u126 Z2813 126),(R Z7043 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4666,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5345 u96 96),Z1129,Z1129⟩,⟨(R u100 Z2073 100),(R Z6004 u99 99),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2961 121),(R Z7649 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,Z4862,Z547,Z547⟩,⟨Z1358,Z5483,Z1358,Z1358⟩,⟨Z2344,(R Z6280 u108 108),Z2344,Z2344⟩,Z3337⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u30 Z1620 30),(R Z5608 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2556,(R (R Z6544 u28 28) u99 99),Z2556,Z2556⟩,Z3645⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4226,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1002 84),(R Z5240 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5813 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2842,Z7224,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R Z4745 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5390,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6068,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),(R (R Z7751 u28 28) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z577,Z4884,Z577,Z577⟩,⟨Z1423,(R (R Z5517 u93 93) u96 96),Z1423,Z1423⟩,⟨Z2409,Z6344,Z2409,Z2409⟩,Z3386⟩,⟨⟨Z779,(R (R Z4984 u78 78) u96 96),Z779,Z779⟩,⟨Z1731,(R Z5625 u96 96),Z1731,Z1731⟩,⟨Z2626,Z6612,Z2626,Z2626⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z5023 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z5647 u96 96),Z1779,Z1779⟩,⟨(R u100 Z2695 100),(R Z6692 u108 108),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4434 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,Z5290,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5854,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7421,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z481,Z4796,Z481,Z481⟩,⟨(R u84 Z1220 84),(R Z5428 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2196,Z6168,Z2196,Z2196⟩,⟨(R u126 Z3195 126),(R Z7792 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z625,(R Z4932 u78 78),Z625,Z625⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5559 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2463,Z6428,Z2463,Z2463⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R (R Z5046 u78 78) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5746 u127 127),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6855,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4562,Z334,Z334⟩,⟨Z1079,Z5321,Z1079,Z1079⟩,⟨(R Z2052 u36 36),Z5956,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2945 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z522,(R Z4828 u96 96),Z522,Z522⟩,⟨Z1288,Z5459,Z1288,Z1288⟩,⟨Z2248,Z6232,Z2248,Z2248⟩,Z3317⟩,⟨⟨(R u7 Z716 7),(R (R Z4951 u78 78) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R Z5578 u93 93),Z1574,Z1574⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4058 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z5222 u93 93) u96 96),Z943,Z943⟩,⟨Z1909,Z5794,Z1909,Z1909⟩,⟨Z2825,(R Z7128 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R Z4706 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5349 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7701 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z553,Z4866,Z553,Z553⟩,⟨(R Z1365 u28 28),Z5499,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z6296,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3352⟩,⟨⟨Z754,(R (R Z4971 u78 78) u93 93),Z754,Z754⟩,⟨(R u1 Z1672 1),(R Z5613 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6560 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4286,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1006 84),(R Z5244 u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1957,Z5818,Z1957,Z1957⟩,⟨Z2852,(R (R Z7253 u28 28) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),(R Z4749 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5402 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6084,Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R (R Z7759 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z586,(R Z4888 u127 127),Z586,Z586⟩,⟨Z1430,(R Z5534 u93 93),Z1430,Z1430⟩,⟨Z2418,Z6360,Z2418,Z2418⟩,Z3415⟩,⟨⟨Z791,(R (R Z4988 u78 78) u96 96),Z791,Z791⟩,⟨(R u100 Z1740 100),(R Z5629 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2635,Z6628,Z2635,Z2635⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R (R Z5028 u78 78) u127 127),Z859,Z859⟩,⟨(R Z1789 u36 36),(R (R Z5652 u96 96) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2700 100),Z6708,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4446 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,Z5303,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5859 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2911,Z7443,Z2911,Z2911⟩⟩,⟨⟨(R Z488 u78 78),Z4804,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1232 u96 96),(R Z5433 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2212,Z6184,Z2212,Z2212⟩,⟨(R u126 Z3201 126),(R Z7813 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4937 u78 78),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1553,(R Z5563 u93 93),Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z6444,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R Z5052 u78 78),Z907,Z907⟩,⟨Z1876,Z5756,Z1876,Z1876⟩,⟨Z2766,(R Z6880 u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z338 7),(R Z4618 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R Z5334 u93 93),Z1103,Z1103⟩,⟨Z2059,Z5972,Z2059,Z2059⟩,⟨(R u121 Z2953 121),(R Z7601 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,(R Z4833 u96 96),Z535,Z535⟩,⟨Z1328,Z5469,Z1328,Z1328⟩,⟨Z2255,Z6248,Z2255,Z2255⟩,Z3321⟩,⟨⟨(R u7 Z723 7),(R Z4956 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5582 u93 93),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2524 57),(R Z6508 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4069 u78 78) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),(R Z5227 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1920 u69 69),Z5798,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2829,(R Z7135 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z370 71),(R Z4734 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5376,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z6036,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),(R (R Z7734 u28 28) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z564,Z4871,Z564,Z564⟩,⟨Z1384,(R Z5508 u127 127),Z1384,Z1384⟩,⟨(R u126 Z2388 126),(R Z6312 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3373⟩,⟨⟨Z765,(R (R Z4975 u78 78) u93 93),Z765,Z765⟩,⟨(R u65 Z1694 65),(R Z5617 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R Z6576 u99 99),Z2610,Z2610⟩,Z3691⟩⟩,⟨⟨⟨Z269,Z4342,Z269,Z269⟩,⟨(R u84 Z1011 84),Z5268,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1965,Z5824,Z1965,Z1965⟩,⟨Z2864,(R Z7275 u99 99),Z2864,Z2864⟩⟩,⟨⟨Z441,Z4776,Z441,Z441⟩,⟨Z1197,Z5409,Z1197,Z1197⟩,⟨(R (R Z2159 u46 46) u58 58),Z6108,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),(R Z7766 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z597 u108 108),Z4895,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1443 u96 96),(R Z5542 u93 93),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2428,Z6380,Z2428,Z2428⟩,Z3428⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5005 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1746,(R Z5633 u96 96),Z1746,Z1746⟩,⟨(R Z2660 u99 99),(R Z6644 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42018 ok42018)
