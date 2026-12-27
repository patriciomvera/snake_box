import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s27902 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105948) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 1117012562409111580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302214727) (lf 1008926169741606976) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 7674539170375017906196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 106507) (lf 981884783653765174) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 119860458373196) (lf 11879702699) (lf 11879702699)) (node (lf 135254024700054) (lf 9371954915616207143002) (lf 135254024700054) (lf 135254024700054)) (node (lf 1693419988264583272) (lf 891813892027105312) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1204243) (lf 819738698689249304) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 112155286831148) (lf 16711622839) (lf 16711622839)) (node (lf 15101313232) (lf 8191020976244990836744) (lf 15101313232) (lf 15101313232)) (node (lf 3490077) (lf 1044939579503476798) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635278484) (lf 13690830876) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15503777987) (lf 1144014369366474806) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 828743704692031500) (lf 66528037642341) (lf 66528037642341)) (lf 3342687))) (node (node (node (lf 1204359) (lf 12214255627) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1117024657037197340) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 8265096220299510841420) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 7674728321559367811092) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112159649513604) (lf 136348502523962) (lf 112159649513604) (lf 112159649513604)) (node (lf 11216124826914795126800) (lf 123159932829786) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033349713947) (lf 9150666047623862812768) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544365527102) (lf 7010555471708161441828) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10182728842672787832836) (lf 123155503644696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96114251527134608588390430) (lf 1117004865827602476) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772442819) (lf 6493974564656153624584) (lf 15772442819) (lf 15772442819)) (node (lf 3326251) (lf 8560181067388035842110) (lf 3326251) (lf 3326251))) (node (node (lf 18143888236557) (lf 128649974349852) (lf 18143888236557) (lf 18143888236557)) (node (lf 860229) (lf 8634103147273783115830) (lf 860229) (lf 860229)) (node (lf 59930565173291) (lf 5903651734897633214476) (lf 59930565173291) (lf 59930565173291)) (lf 3408241))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 12214288438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1080987069898670224) (lf 8634103159368411021388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007715) (lf 855785094336987158) (lf 1007715) (lf 1007715))) (node (node (lf 1695889) (lf 1053954472319729740) (lf 1695889) (lf 1695889)) (node (lf 1466517) (lf 136354743648356) (lf 1466517) (lf 1466517)) (node (lf 6510321749) (lf 666609718516678668) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 999900283486847014) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856673923078) (lf 8412535036313332006936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4765294659) (lf 1035951066443415596) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8560054936911655288840) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 6375596059) (lf 131948912001052) (lf 6375596059) (lf 6375596059)) (node (lf 129206375243971) (lf 131948912050234) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194667) (lf 8560027917512914272268) (lf 7584194667) (lf 7584194667)) (lf 3375485))) (node (node (node (lf 188423) (lf 9328607276) (lf 188423) (lf 188423)) (node (lf 59926403964965) (lf 15301640250) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 9150593983432754987092) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 7674566195271317061658) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1026920777309929516) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114603743) (lf 6051162634893771505672) (lf 17114603743) (lf 17114603743)) (node (lf 3326223) (lf 855785096081817648) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 8265096191712208519192) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289283) (lf 918834384642457654) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 7305793433487435923464) (lf 135805726941383) (lf 135805726941383)) (lf 3342663)) (node (node (lf 35736342749213) (lf 1053954470104891420) (lf 35736342749213) (lf 35736342749213)) (node (lf 100344827939109294114947084) (lf 1053967664244621370) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110621361578709332567834670) (lf 7674701295563557027852) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 10201653272)))) (node (node (node (node (lf 155655) (lf 100064886702108) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 1053965465221333020) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 1026943867054456896) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 7231844334202947633172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155211) (lf 1080963973643681803) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 128656551526476) (lf 11745452199) (lf 11745452199)) (node (lf 8120967253) (lf 8855473103149164445786) (lf 8120967253) (lf 8120967253)) (node (lf 1040507) (lf 8191210140623480274976) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 981868287690506264) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 125351036977196) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101198496) (lf 6493929528659879837704) (lf 15101198496) (lf 15101198496)) (node (lf 3244321) (lf 1044942878038360132) (lf 3244321) (lf 3244321))) (node (node (lf 32437673631771) (lf 15301640220) (lf 32437673631771) (lf 32437673631771)) (node (lf 581701) (lf 8043735279319965663286) (lf 581701) (lf 581701)) (node (lf 132506789404901) (lf 7453151215494289850380) (lf 132506789404901) (lf 132506789404901)) (lf 3457381))) (node (node (node (lf 1335435) (lf 524299) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 475180) (lf 15369281669) (lf 15369281669)) (node (lf 7584096337) (lf 9150539935839179931724) (lf 7584096337) (lf 7584096337)) (node (lf 132506789224625) (lf 7305604289999667413014) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 647185) (lf 116557292929088) (lf 647185) (lf 647185)) (node (lf 131953275027600) (lf 131956025983066) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245066907) (lf 9150639028225121796196) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243271902) (lf 1071957877390688292) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015575691422) (lf 1026937269984591916) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076773038304280644) (lf 7674566185375712411656) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 8781695118660283990078) (lf 3244337) (lf 3244337))) (node (node (lf 51129505521685) (lf 100059853537308) (lf 51129505521685) (lf 51129505521685)) (node (lf 663561) (lf 9371981917422762115126) (lf 663561) (lf 663561)) (node (lf 109412288176133265261412394) (lf 7231817308207136849932) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 16107044871) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 119858981978166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 8855473095452583051340) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 7305793441184017317910) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 1008922874092453972) (lf 1302663) (lf 1302663)) (node (lf 1351829) (lf 136354877866086) (lf 1351829) (lf 1351829)) (node (lf 6241820701) (lf 792721503199559712) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 8560145025396877279270) (lf 3260681) (lf 3260681))) (node (node (lf 12282175639) (lf 1026904284635545624) (lf 12282175639) (lf 12282175639)) (node (lf 13624713411) (lf 1144037459110920236) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 882806691161735176) (lf 61029808136231) (lf 61029808136231)) (lf 3309887)) (node (node (lf 10805829787) (lf 116553870213148) (lf 10805829787) (lf 10805829787)) (node (lf 8043708269824413548682) (lf 1144026463994478650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194661) (lf 828755799320117260) (lf 7584194661) (lf 7584194661)) (lf 3473789))) (node (node (node (lf 1237127) (lf 119856096297004) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 16643981370) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 117112082825364) (lf 9150611997831264501844) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986798647) (lf 8560054946807259938842) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 1144039658134208523) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 1116992771199516716) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587355) (lf 7305541231908302716936) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 1044936280431722544) (lf 3293461) (lf 3293461))) (node (node (lf 88520954929301) (lf 8412724187497681911832) (lf 88520954929301) (lf 88520954929301)) (node (lf 117111747289221) (lf 1026920777309962294) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 8781532959386884407304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391821)) (node (node (lf 53330676293661) (lf 981901273039798300) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724082829) (lf 1117021358502264890) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090855) (lf 8191246158425383026700) (lf 132507192090855) (lf 132507192090855)) (lf 83572212318232)))) (node (node (node (node (lf 286739) (lf 116557561364508) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1053967664244621340) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 1080989262411497536) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 6272631656766815633428) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 112159514787898) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (node (lf 8120868889) (lf 9150666044325327929434) (lf 8120868889) (lf 8120868889)) (node (lf 1007725) (lf 8560181050895361425440) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 1116976278524887064) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 136347495432236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 16643981340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7047094343) (lf 9371900852629469298742) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621465828) (lf 8781316788803793485836) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3441003))) (node (node (node (lf 1597603) (lf 14227767307) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 14630469676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132506252353743) (lf 8855419052257054507084) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507124760752) (lf 8560009908611962896406) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 385055) (lf 123154631229504) (lf 385055) (lf 385055)) (node (lf 1499315) (lf 126458870415456) (lf 1499315) (lf 1499315)) (node (lf 122060489244826) (lf 8855491124144743727206) (lf 122060489244826) (lf 122060489244826)) (node (lf 1148553160883421374) (lf 828755801064947750) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14295441557) (lf 918817891967926296) (lf 14295441557) (lf 14295441557)) (node (lf 1144019320927797406) (lf 1144030862041055276) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 128108474425509) (lf 7674584199774221926408) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408183) (lf 8560226106682844512324) (lf 3408183) (lf 3408183))) (node (node (lf 10478164982626875768844) (lf 1008906378532012060) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 58829979623499) (lf 9372026953419035902006) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 828750301761896460) (lf 131407411962027) (lf 131407411962027)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 131953610063926) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728707) (lf 9371999943915899535436) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 8560181045397803286550) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 1008926172627337306) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 139654083887216) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 855775196517744678) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244301) (lf 828759099868315690) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 1053925882802470936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14161600707) (lf 1144039658134208556) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 999900281473581064) (lf 128108608643239) (lf 128108608643239)) (lf 3440961)) (node (node (lf 10671579287) (lf 126450682822684) (lf 10671579287) (lf 10671579287)) (node (lf 8634058124478159274122) (lf 1144030862041055290) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 7010555458514021908492) (lf 7315693613) (lf 7315693613)) (lf 3383707))) (node (node (node (lf 1677860873) (lf 128652189450284) (lf 1677860873) (lf 1677860873)) (node (lf 4228259887) (lf 14630469696) (lf 4228259887) (lf 4228259887)) (node (lf 14161600663) (lf 9371999948313946046548) (lf 14161600663) (lf 14161600663)) (node (lf 16712130743) (lf 7305793443383040573466) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940557) (lf 1080992562489983082) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 116553870164012) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 6051198663690790535176) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349911) (lf 9150593950447406153752) (lf 101715631349911) (lf 101715631349911)) (node (lf 954875284410613892) (lf 1144014369366425654) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 8781587002582412951560) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133)) (node (node (lf 87046200935750735069642768) (lf 1080980466318344220) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114362968260748) (lf 1144050653250650170) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735783) (lf 6493929535256949604372) (lf 140203907735783) (lf 140203907735783)) (lf 981868290979348504)))) (node (node (node (node (lf 1138821) (lf 128652189450268) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1144040757645852700) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 1080992560946430016) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 855785094202769428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017446539126980612) (lf 125353654517818) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 128657088397396) (lf 35737416622125) (lf 35737416622125)) (node (lf 991257) (lf 8855473106447699329120) (lf 991257) (lf 991257)) (node (lf 69826438225983) (lf 828755800930730020) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 10201071640) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 1008918473160097836) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 828747002958528520) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 1071984267011932264) (lf 3326247) (lf 3326247))) (node (node (lf 119857371897994) (lf 116553870049308) (lf 119857371897994) (lf 119857371897994)) (node (lf 7047012361) (lf 8855419040162426601526) (lf 7047012361) (lf 7047012361)) (node (lf 136355549880548) (lf 7231799293808627335180) (lf 136355549880548) (lf 136355549880548)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 15033171975) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 15704342572) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353681) (lf 8634085144969901506636) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007735) (lf 828753600967917590) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 139647305891904) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 9150666053121420951658) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 1116976278525018136) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028256) (lf 1080983764853276716) (lf 175926223028256) (lf 175926223028256)) (node (lf 127558718603428) (lf 7305658325498614562824) (lf 127558718603428) (lf 127558718603428)) (lf 3391803)) (node (node (lf 4228128799) (lf 116553870163996) (lf 4228128799) (lf 4228128799)) (node (lf 99740291233317385855918090) (lf 119852807749690) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139946) (lf 7453205258689818394636) (lf 130857656139946) (lf 130857656139946)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 17046790270) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 13690830906) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8855419056655101018196) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 7010483408616565243930) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 1117012563415990362) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 918834384642424876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 5460866824533992112136) (lf 15101321435) (lf 15101321435)) (node (lf 3211535) (lf 1044936280029069354) (lf 3211535) (lf 3211535))) (node (node (lf 1677910037) (lf 8412634115505134338072) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 1144042956669141036) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7305766411889671651336) (lf 128108608413863) (lf 128108608413863)) (lf 3211591)) (node (node (lf 14966579351) (lf 954875276826345500) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1117012562409111610) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 891813890684928012) (lf 69826572574827) (lf 69826572574827)) (lf 3539327))) (node (node (node (lf 79174032212100) (lf 139646432804875) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 16107044928) (lf 7449468971) (lf 7449468971)) (node (lf 16577519767) (lf 8486511200076538052698) (lf 16577519767) (lf 16577519767)) (node (lf 2023655) (lf 828755800662294560) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 1144046255204073483) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 128649974464556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 7231790284410349322248) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 882809992917844030) (lf 3195163) (lf 3195163))) (node (node (lf 101715094446217) (lf 360476) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026937276964839556) (lf 1008906378532094006) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274597) (lf 6051198665889813790732) (lf 7047274597) (lf 7047274597)) (lf 3162463)) (node (node (lf 88521290481808) (lf 1026940568519524380) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436465227) (lf 981901273039798336) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735727) (lf 828747003763834900) (lf 140203907735727) (lf 140203907735727)) (lf 1053925885017407512))))) (node (node (node (node (node (lf 155653) (lf 229387) (lf 155653) (lf 155653)) (node (lf 123156108083344) (lf 1144034160575987740) (lf 123156108083344) (lf 123156108083344)) (node (lf 6375989323) (lf 1026940568519524416) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 6493974571253223391252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221195) (lf 1008906381418037302) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 123158993305676) (lf 11879702695) (lf 11879702695)) (node (lf 135254830006422) (lf 8634103167064992415834) (lf 135254830006422) (lf 135254830006422)) (node (lf 16712122600) (lf 936849888300892192) (lf 16712122600) (lf 16712122600))) (node (node (lf 1543675923) (lf 83566776254488) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 116553870213164) (lf 16711622809) (lf 16711622809)) (node (lf 15101313184) (lf 8559955857719852957704) (lf 15101313184) (lf 15101313184)) (node (lf 3522845) (lf 1071961177267748926) (lf 3522845) (lf 3522845))) (node (node (lf 828746454143238280) (lf 14227767324) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15503843527) (lf 7822338321638029361206) (lf 15503843527) (lf 15503843527)) (node (lf 7584161893) (lf 7010429357724455305228) (lf 7584161893) (lf 7584161893)) (lf 3514795))) (node (node (node (lf 1335431) (lf 12214951990) (lf 1335431) (lf 1335431)) (node (lf 1315075282931302404) (lf 1144046255204073500) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6510223437) (lf 8412670172889455689804) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 7674737328758622568468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 139275) (lf 136348770959418) (lf 139275) (lf 139275)) (node (lf 11216124835161333678096) (lf 125358956118106) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 104576584825608357357961242) (lf 9372026976508780085344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388959) (lf 7305703376888051138596) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 83418980732527781374738436) (lf 125354526933016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96114251522628260181950494) (lf 1144026463994478636) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 828750301493461000) (lf 15772442787) (lf 15772442787)) (node (lf 3391789) (lf 8781541996272953114686) (lf 3391789) (lf 3391789))) (node (node (lf 51129505521691) (lf 131948911886364) (lf 51129505521691) (lf 51129505521691)) (node (lf 565257) (lf 8855464076158700388406) (lf 565257) (lf 565257)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 12214337590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898653840) (lf 8855464088253328293964) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811091) (lf 891813891356016662) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1117004867103031372) (lf 1302667) (lf 1302667)) (node (lf 1515685) (lf 139653278580836) (lf 1515685) (lf 1515685)) (node (lf 6510321741) (lf 666609718919331852) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 1044936279760633894) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 8633895965198249279512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 1053965465221333036) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 828759097586614280) (lf 61029942616135) (lf 61029942616135)) (lf 3162431)) (node (node (lf 4228112407) (lf 136347495383068) (lf 4228112407) (lf 4228112407)) (node (lf 129207314784459) (lf 136347495432250) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742821) (lf 828753600296828940) (lf 7315742821) (lf 7315742821)) (lf 3391869))) (node (node (node (lf 319495) (lf 9328656428) (lf 319495) (lf 319495)) (node (lf 59926403964941) (lf 15435874362) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295908548) (lf 9371954912317672259668) (lf 14295908548) (lf 14295908548)) (node (lf 8121147447) (lf 828753601236353050) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 1035927976698888236) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321375) (lf 6272523563778688778248) (lf 15101321375) (lf 15101321375)) (node (lf 3178773) (lf 882806693846089776) (lf 3178773) (lf 3178773))) (node (node (lf 2214797333) (lf 8634031073187070640152) (lf 2214797333) (lf 2214797333)) (node (lf 125907840311491) (lf 954863182198292534) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7453367386077380771848) (lf 131407143297191) (lf 131407143297191)) (lf 3195211)) (node (node (lf 35736342732825) (lf 1080976068271767580) (lf 35736342732825) (lf 35736342732825)) (node (lf 100344827939107644646129676) (lf 1080989262411497530) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110620845065368920025317422) (lf 7453367388276404027404) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 10200743947)))) (node (node (node (node (lf 155659) (lf 9328607260) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1080987063388209180) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 1117015860944044096) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 7305631310497920057364) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269899) (lf 1116992772475125814) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 131955086458956) (lf 12819226795) (lf 12819226795)) (node (lf 6510256153) (lf 8855491117547673960538) (lf 6510256153) (lf 6510256153)) (node (lf 1007723) (lf 8560145022098342395936) (lf 1007723) (lf 1007723))) (node (node (lf 10403094675) (lf 1008889885857382424) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 126450682822700) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 828744803935240200) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 936857586492899398) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 15435874332) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047012421) (lf 8265096208204882935862) (lf 7047012421) (lf 7047012421)) (node (lf 136904835916005) (lf 7674512144379207122956) (lf 136904835916005) (lf 136904835916005)) (lf 3457383))) (node (node (node (lf 1597579) (lf 1138752) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 524332) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901350691461298487312) (lf 9371900864724097204300) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507124957392) (lf 6493974572352735019030) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 253963) (lf 116557561364544) (lf 253963) (lf 253963)) (node (lf 131953275027600) (lf 136354072559706) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245001371) (lf 9371999957110039068772) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243271870) (lf 7305766427282834440228) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14295408787) (lf 136349643374616) (lf 14295408787) (lf 14295408787)) (node (lf 139650796011694) (lf 1053958868151468076) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076773038304280612) (lf 8560009900915381501960) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260721) (lf 7674737355146901635140) (lf 3260721) (lf 3260721))) (node (node (lf 10477894764999764770828) (lf 918834384642424860) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7047094281) (lf 8855491097756464660534) (lf 7047094281) (lf 7047094281)) (node (lf 109412288167125515646877738) (lf 7305604284502109274124) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 16107044875) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 123157516910646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 9371981929517390020684) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 1117009264881107028) (lf 1433735) (lf 1433735)) (node (lf 101167016476820) (lf 139653412798566) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241755165) (lf 792721503602212896) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 7305793449980110340134) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 1116976278525132824) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161584323) (lf 1053967664244621356) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 891813890416492552) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 10805829783) (lf 119852807749660) (lf 10805829783) (lf 10805829783)) (node (lf 8634004080183119200394) (lf 981901273039798330) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194637) (lf 7010528436916257636364) (lf 7584194637) (lf 7584194637)) (lf 3506557))) (node (node (node (lf 1368199) (lf 125351036813323) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 17046683706) (lf 1433647) (lf 1433647)) (node (lf 14295793812) (lf 9150621005030519259220) (lf 14295793812) (lf 14295793812)) (node (lf 17114800375) (lf 7305703371390492999706) (lf 17114800375) (lf 17114800375))) (node (node (lf 9731940489) (lf 1080990363466727526) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 1144014369366392876) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587343) (lf 5534689829625983565832) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 1071957878195994672) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 8486511163792654336024) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311429) (lf 1035927976698921014) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 7674737322161552801800) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457357)) (node (node (lf 35736342700049) (lf 1008922871206674460) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912724033677) (lf 1144042956669141050) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735787) (lf 8560181039900245147660) (lf 140203907735787) (lf 140203907735787)) (lf 918817896196046872)))) (node (node (node (node (lf 548899) (lf 119856096296988) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1080989262411497500) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 1144039658134208576) (lf 16040730831) (lf 16040730831)) (node (lf 62129856946225) (lf 6493992585651732906004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 42334217805837) (lf 119856096297018) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (node (lf 991329) (lf 9372026973210245202010) (lf 991329) (lf 991329)) (node (lf 893021) (lf 8560226086891635212320) (lf 893021) (lf 893021))) (node (node (lf 12013723795) (lf 10200907800) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 139646432968748) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 7674521149379438624776) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 1044946176573243466) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 17046683676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5436399625) (lf 8265123229802647207990) (lf 5436399625) (lf 5436399625)) (node (lf 131957033582820) (lf 6051207673089068548108) (lf 131957033582820) (lf 131957033582820)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 14228217940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 15033172012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 132506252353741) (lf 9150566957436944203852) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506722107568) (lf 6272631657866327261206) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 647199) (lf 128652189450304) (lf 647199) (lf 647199)) (node (lf 1466531) (lf 128657893703776) (lf 1466531) (lf 1466531)) (node (lf 122060489179290) (lf 9150639029324633423974) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 14295408773) (lf 954846689523761176) (lf 14295408773) (lf 14295408773)) (node (lf 1144019320927797406) (lf 1008926169741606956) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 125909316706469) (lf 8560027915313891016712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 8560199086184591867974) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 1080963973643681820) (lf 1302559) (lf 1302559)) (node (lf 58829979639883) (lf 9372062982216054931510) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 7010483400919983849484) (lf 131407411765419) (lf 131407411765419)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 16643981323) (lf 13221601413) (lf 13221601413)) (node (lf 128654538793098) (lf 136351656640566) (lf 128654538793098) (lf 128654538793098)) (node (lf 1728659) (lf 9150666036628746534988) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 7674755344256643710998) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 1026940571136852058) (lf 1695919) (lf 1695919)) (node (lf 65425170161703) (lf 139654620758136) (lf 65425170161703) (lf 65425170161703)) (node (lf 12913288357932669026334) (lf 855780694075883568) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3260685) (lf 7010555475006696325162) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 1116976278525181976) (lf 1253401) (lf 1253401)) (node (lf 15235342531) (lf 1080990361923141676) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1044936277747367944) (lf 131407277777095) (lf 131407277777095)) (lf 3506497)) (node (node (lf 12819095707) (lf 131948912050204) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 1008926169741606970) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7305703363693911605260) (lf 7315497005) (lf 7315497005)) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 131950455947308) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 15033172032) (lf 7449485359) (lf 7449485359)) (node (lf 16577716423) (lf 9150666041026793046100) (lf 16577716423) (lf 16577716423)) (node (lf 17114783975) (lf 7674737332057157451802) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715081) (lf 1080992562758418538) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 123151745237036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338141) (lf 6124985639985762959368) (lf 6510338141) (lf 6510338141)) (node (lf 3293463) (lf 8560172052492199690288) (lf 3293463) (lf 3293463))) (node (node (lf 101715094462601) (lf 9150638986443679940632) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026932878448541828) (lf 918834384642506806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 5534689831825006821388) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 87046201075363972919787536) (lf 1117009263874179100) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713499443340) (lf 954875276826345536) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192058063) (lf 7010438369321756573716) (lf 132507192058063) (lf 132507192058063)) (lf 1008889888475185176)))) (node (node (node (node (lf 1204357) (lf 136348502523932) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1080992560946429980) (lf 12013887651) (lf 12013887651)) (node (lf 14966972615) (lf 1144042956669141056) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 8560145015501272629268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174300680324) (lf 128649974464523) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416605713) (lf 131955623329876) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 9371981940512506298464) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 7010528450110397169700) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 112160387203096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956079) (lf 1026932871938015276) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772475619) (lf 7231817306008113594376) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 7305793463174249873470) (lf 3195179) (lf 3195179))) (node (node (lf 119857170497674) (lf 119852807585820) (lf 119857170497674) (lf 119857170497674)) (node (lf 663621) (lf 9371927874227233570870) (lf 663621) (lf 663621)) (node (lf 1925227) (lf 7305586270103599759372) (lf 1925227) (lf 1925227)) (lf 3309935))) (node (node (node (lf 2483101701) (lf 15033491552) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 16107044908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1080987069898670284) (lf 8855446073854818779212) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974947) (lf 7305658333195195957270) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 954875280517398604) (lf 1187975) (lf 1187975)) (node (lf 1515699) (lf 126459138850916) (lf 1515699) (lf 1515699)) (node (lf 6241869909) (lf 9372026982006338224234) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 7527091320773662916632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047604256) (lf 1117012562409111596) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1044961022799544484) (lf 7674593206973476683784) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440955)) (node (node (lf 6375612447) (lf 119852807700508) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385788735498) (lf 123151745286202) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857655943338) (lf 7674566187574735667212) (lf 130857655943338) (lf 130857655943338)) (lf 3539321))) (node (node (node (lf 7231862348606289805445) (lf 100064886702124) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 14227767354) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995625029) (lf 9371927890719907987540) (lf 51132995625029) (lf 51132995625029)) (node (lf 958549) (lf 7231844337501482516506) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 954863182198259756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195727) (lf 5534653800828964536328) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 1071957877793341482) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 8855355973274968883224) (lf 18143619768329) (lf 18143619768329)) (node (lf 6778626117) (lf 1144046255204073516) (lf 6778626117) (lf 6778626117)) (node (lf 131407143526599) (lf 7674701293364533772296) (lf 131407143526599) (lf 131407143526599)) (lf 3227975)) (node (node (lf 14966841503) (lf 981896874993221660) (lf 14966841503) (lf 14966841503)) (node (lf 59928551710733) (lf 1144034160575987770) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574823) (lf 1044936278015803404) (lf 69826572574823) (lf 69826572574823)) (lf 9328361479))) (node (node (node (lf 83572078723204) (lf 100064886734902) (lf 83572078723204) (lf 83572078723204)) (node (lf 4228243495) (lf 16643981376) (lf 4228243495) (lf 4228243495)) (node (lf 135254830104774) (lf 8634085152666482901082) (lf 135254830104774) (lf 135254830104774)) (node (lf 16577781943) (lf 828759099197227040) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027071633) (lf 1144050654123114616) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 131948912001068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321697) (lf 7305577260705321746440) (lf 6510321697) (lf 6510321697)) (node (lf 3244315) (lf 891817192172601406) (lf 3244315) (lf 3244315))) (node (node (lf 101715631349897) (lf 12214255644) (lf 101715631349897) (lf 101715631349897)) (node (lf 6912860231) (lf 1026920777310011446) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642343) (lf 6124985642184786214924) (lf 66528037642343) (lf 66528037642343)) (lf 3211615)) (node (node (lf 1008894837821472912) (lf 1035947767908483100) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436465223) (lf 1008922871206674496) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485287) (lf 7010456383720266088468) (lf 140203773485287) (lf 140203773485287)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 286725) (lf 1138716) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1026943867054456860) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 1080983764853276736) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017742) (lf 828750302298767380) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 352267) (lf 1026920779927552054) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 125358016593996) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568218308758) (lf 8855464095949909688410) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 136905708339384) (lf 1044936279357980704) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1812111379) (lf 918817891967795224) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475160) (lf 119852807749676) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709957996704) (lf 8781316786604770230280) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178785) (lf 891820490707484740) (lf 3178785) (lf 3178785))) (node (node (lf 828750302635278472) (lf 14630469660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1035941177349128326) (lf 8043699250522946633782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 7231790286609372577804) (lf 8121032805) (lf 8121032805)) (lf 3391845))) (node (node (node (lf 1597575) (lf 475147) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1144050653250650140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583965261) (lf 8634031101774372962380) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 8191246162823429537812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 253969) (lf 139647305891898) (lf 253969) (lf 253969)) (node (lf 11879694480) (lf 126458467762266) (lf 11879694480) (lf 11879694480)) (node (lf 104576584816600607743361050) (lf 9372063005305799114848) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310388927) (lf 8560081973902582349860) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10182981044251920580612) (lf 126454038577176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200551833775) (lf 981901273039798316) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 7231844327605877866504) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 8191291221909447508030) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 136347495268380) (lf 15944730714125) (lf 15944730714125)) (node (lf 7046995977) (lf 9371972910223507357750) (lf 7046995977) (lf 7046995977)) (node (lf 109412288176133265261609034) (lf 828747003226963980) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 15436177510) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 909828289865531414) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1144026463994478603) (lf 1433739) (lf 1433739)) (node (lf 1515669) (lf 128658296356966) (lf 1515669) (lf 1515669)) (node (lf 6510321693) (lf 855760902866583564) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834835) (lf 9371765728147973521432) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033746499) (lf 1080987063388209196) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 8560081958509419560968) (lf 61029942616103) (lf 61029942616103)) (lf 3244351)) (node (node (lf 6375596055) (lf 139646432919580) (lf 6375596055) (lf 6375596055)) (node (lf 129207314800843) (lf 1053954470104891450) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742797) (lf 7305658327697637818380) (lf 7315742797) (lf 7315742797)) (lf 3416479))) (node (node (node (lf 581639) (lf 116557561364524) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 15704342586) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295908500) (lf 8634103163766457532500) (lf 14295908500) (lf 14295908500)) (node (lf 8523800679) (lf 7010528444612839030810) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 1144037459110920203) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1053942375476805676) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862863) (lf 6493884492663606050824) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 936849889374634032) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 8855392002071987912728) (lf 1677893641) (lf 1677893641)) (node (lf 125908377182403) (lf 981884780365168694) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 7674728314962298044424) (lf 135805189808295) (lf 135805189808295)) (lf 3244363)) (node (node (lf 53328528777241) (lf 1117004865827602460) (lf 53328528777241) (lf 53328528777241)) (node (lf 100344827939109294114897932) (lf 1144039658134208570) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110621361578709332299202606) (lf 7453376395475658784780) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 10201686040)))) (node (node (node (node (lf 286731) (lf 9328656412) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1117015860944044060) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 1144037459110920256) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762097385646) (lf 7674566191972782178324) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1400971) (lf 1144014370239397942) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 136353133035596) (lf 16040452267) (lf 16040452267)) (node (lf 991317) (lf 9150639022727563657306) (lf 991317) (lf 991317)) (node (lf 1007707) (lf 7674728328156437577760) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 1026904284635299864) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 128649974513708) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 7010438362724686807048) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 999907981276201030) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 15704342556) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294601) (lf 8855392018564662329398) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803303) (lf 8191020978444014092300) (lf 136905372803303) (lf 136905372803303)) (lf 3359083))) (node (node (node (lf 1335443) (lf 13691347020) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 13690830892) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 8412697194487219961932) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507124957360) (lf 828750302432985110) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 385035) (lf 119855827861568) (lf 385035) (lf 385035)) (node (lf 16107577488) (lf 139652607492186) (lf 16107577488) (lf 16107577488)) (node (lf 120410684874907) (lf 9150666049822886068324) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243140798) (lf 8560145024297365651492) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10268876933) (lf 139648178307096) (lf 10268876933) (lf 10268876933)) (node (lf 139650796011678) (lf 1080980466318344236) (lf 139650796011678) (lf 139650796011678)) (node (lf 107598678076773038304034852) (lf 6272631650169745866760) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309873) (lf 8191246189211708604484) (lf 3309873) (lf 3309873))) (node (node (lf 10478164982626875818004) (lf 954863182198259740) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 860169) (lf 9371999931821271629878) (lf 860169) (lf 860169)) (node (lf 109412288176132714901618730) (lf 7674539165976971395084) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3424627))) (node (node (node (lf 13221568645) (lf 16107266160) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 125356540198966) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 8855491109851092566092) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 7674728322658879438870) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 1144030862645379156) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 136355146301546) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 101165808132128) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7674737338654227218470) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 954846689523925016) (lf 12282159251) (lf 12282159251)) (node (lf 15235326147) (lf 1080989262411497516) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 909828288926007304) (lf 131407277777123) (lf 131407277777123)) (lf 3375425)) (node (node (lf 12819112095) (lf 123151745286172) (lf 12819112095) (lf 12819112095)) (node (lf 8634058124478226456714) (lf 1008922871206674490) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584194605) (lf 7453250294686092181516) (lf 7584194605) (lf 7584194605)) (lf 3539325))) (node (node (node (lf 1630343) (lf 125353654517804) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 13690830912) (lf 3288719403) (lf 3288719403)) (node (lf 14967005383) (lf 8855491114249139077204) (lf 14967005383) (lf 14967005383)) (node (lf 16712130791) (lf 855785094605422618) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1080990363735162982) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 4295442476) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587295) (lf 5682263782215928414216) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 7305766433879904206896) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462613) (lf 8634085116382599184408) (lf 101715094462613) (lf 101715094462613)) (node (lf 125908377182341) (lf 1080963973643714614) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 8560181037701221892104) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125)) (node (node (lf 53330676293657) (lf 1026937269984591900) (lf 53330676293657) (lf 53330676293657)) (node (lf 114362968260804) (lf 1117024657037197370) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192090831) (lf 8560199054298754662412) (lf 132507192090831) (lf 132507192090831)) (lf 954846692946640920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1144039658134208540) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 1053968763756265536) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 828753600833699860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 80999653353768227677749252) (lf 123154631229498) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 125358553464916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 794649) (lf 9150612004428334268512) (lf 794649) (lf 794649)) (node (lf 1711434936395595868) (lf 828753601907441700) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 954875276826345516) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 8559964864919107715080) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 1044949475108126800) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 4295327772) (lf 86871821664394) (lf 86871821664394)) (node (lf 860231) (lf 8412697182392592056374) (lf 860231) (lf 860231)) (node (lf 136355080093924) (lf 6272568601973985820684) (lf 136355080093924) (lf 136355080093924)) (lf 3506539))) (node (node (node (lf 1089541) (lf 14630469643) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 15301640236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085556881) (lf 9371927886321861476428) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 6493992586751244533782) (lf 974965) (lf 974965))) (node (node (lf 647215) (lf 131948912050187) (lf 647215) (lf 647215)) (node (lf 1466515) (lf 131956428636256) (lf 1466515) (lf 1466515)) (node (lf 120410617757850) (lf 9150666050922397696102) (lf 120410617757850) (lf 120410617757850)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619))) (node (node (lf 954846693886673028) (lf 1008889885857513496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356162593) (lf 1035947767908483116) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474179749) (lf 828753600028393480) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 8560226107782356140102) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 1144014369366392860) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 112155286831162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 7231844329804901122060) (lf 129207851638955) (lf 129207851638955)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 16644137080) (lf 11074183301) (lf 11074183301)) (node (lf 128654337392778) (lf 139650191573046) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569923) (lf 8265123246295321624660) (lf 14698569923) (lf 14698569923)) (node (lf 135255098540210) (lf 6272613645666841002010) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7600842271574581133446) (lf 1053962168632688730) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437260579116744491030) (lf 100059450884140) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12913288357932668928030) (lf 891817187676307518) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293453) (lf 8560081977201117233194) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 8043699234030272217112) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 1080992560946429996) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1071957875511640072) (lf 131407277777063) (lf 131407277777063)) (lf 3522881)) (node (node (lf 14966579355) (lf 136347495432220) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 1035947767908483130) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 8560081960708442816524) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 684626317392527492) (lf 131950724382764) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468903) (lf 15301640256) (lf 3154468903) (lf 3154468903)) (node (lf 14966907031) (lf 9372026969911710318676) (lf 14966907031) (lf 14966907031)) (node (lf 2089207) (lf 828753601639006240) (lf 2089207) (lf 2089207))) (node (node (lf 11879456905) (lf 1117021359777448042) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 125351036928044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338129) (lf 6493920521460625080328) (lf 6510338129) (lf 6510338129)) (node (lf 3326231) (lf 7674737344151785357360) (lf 3326231) (lf 3326231))) (node (node (lf 88520954912905) (lf 9371999915328597213208) (lf 88520954912905) (lf 88520954912905)) (node (lf 1026937276495052932) (lf 954863182198341686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243941) (lf 5682263784414951669772) (lf 62129454243941) (lf 62129454243941)) (lf 3473755)) (node (node (lf 123705863954585) (lf 1144030862041055260) (lf 123705863954585) (lf 123705863954585)) (node (lf 114362968211596) (lf 981896874993221696) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192058031) (lf 7305586274501646270484) (lf 132507192058031) (lf 132507192058031)) (lf 1008889888743620632)))) (node (node (node (node (lf 1335429) (lf 136348770959388) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1117021358502264860) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 1117024657037197376) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992464) (lf 7305793440084505690132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 128652189450298) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (node (lf 51133398212635) (lf 8855491120846208843872) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902529086) (lf 7305676355290286866468) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 1053954470104891436) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 7305604282303086018568) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 7674728344649111994430) (lf 3244331) (lf 3244331))) (node (node (lf 981871590588432522) (lf 123151745122332) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7047094341) (lf 9150593966940080570422) (lf 7047094341) (lf 7047094341)) (node (lf 61030211084387) (lf 7453160222693544607756) (lf 61030211084387) (lf 61030211084387)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 15033171979) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 16643981356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322190992) (lf 9150593979034708475980) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 6494019608349008805910) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 981896878281670732) (lf 1302673) (lf 1302673)) (node (lf 12416606373) (lf 128658162139236) (lf 12416606373) (lf 12416606373)) (node (lf 6241869901) (lf 9372063010803357253738) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 10256524826167014998022) (lf 7822239225953552613400) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926222913568) (lf 1144034160575987756) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909249589412) (lf 6494019600652427411464) (lf 125909249589412) (lf 125909249589412)) (lf 3473723)) (node (node (lf 2080595991) (lf 123151745237020) (lf 2080595991) (lf 2080595991)) (node (lf 113813212455107) (lf 125351036977210) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207784521898) (lf 828752500785184780) (lf 129207784521898) (lf 129207784521898)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3892674567) (lf 1105927) (lf 1105927)) (node (lf 59926672416811) (lf 14630469690) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704818709) (lf 8412724220483030745172) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 7305631313796454940698) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1144034160575987723) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 981884780365135916) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862875) (lf 5682227753418909384712) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260687) (lf 7453340383171314171946) (lf 3260687) (lf 3260687))) (node (node (lf 2214797335) (lf 9150503878454858579992) (lf 2214797335) (lf 2214797335)) (node (lf 6778691653) (lf 1144050653250650156) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526567) (lf 8560145008904202862600) (lf 131407143526567) (lf 131407143526567)) (lf 3260743)) (node (node (lf 8191210140627843104918) (lf 1008918473160097820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388872717) (lf 1053965465221333050) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 1071957875780075532) (lf 69826438324327) (lf 69826438324327)) (lf 83571943637016))) (node (node (node (lf 83572548509830) (lf 100064886784054) (lf 83572548509830) (lf 83572548509830)) (node (lf 7449468967) (lf 17046683712) (lf 7449468967) (lf 7449468967)) (node (lf 122059885166742) (lf 8855446081551400173658) (lf 122059885166742) (lf 122059885166742)) (node (lf 2023607) (lf 7305703374689027883040) (lf 2023607) (lf 2023607))) (node (node (lf 14027202705) (lf 10200776728) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 136347495383084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510223393) (lf 7453151213295266594824) (lf 6510223393) (lf 6510223393)) (node (lf 3277083) (lf 909831590682116158) (lf 3277083) (lf 3277083))) (node (node (lf 6789122479188201341064) (lf 475164) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12027736546106338197510) (lf 1080963973643763766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161895) (lf 6272559594774731063308) (lf 7584161895) (lf 7584161895)) (lf 3277151)) (node (node (lf 123156108132504) (lf 1053962166686400540) (lf 123156108132504) (lf 123156108132504)) (node (lf 6376005711) (lf 1053958868151468096) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 7231817312605183361044) (lf 131407411994799) (lf 131407411994799)) (lf 1143997877296545816))))) (node (node (node (node (node (lf 548869) (lf 9328492572) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1035951066443415580) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 1144034160575987776) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 7010483405318030360596) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 614411) (lf 1053942377691824182) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 126457528238156) (lf 16040468655) (lf 16040468655)) (node (lf 794709) (lf 8634112174264247173210) (lf 794709) (lf 794709)) (node (lf 16712122552) (lf 7674701306558673305632) (lf 16712122552) (lf 16712122552))) (node (node (lf 1812127763) (lf 954846689523630104) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 123151745286188) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709957996704) (lf 5903633718300100444168) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211553) (lf 936856486981271620) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 15033171996) (lf 1269787) (lf 1269787)) (node (lf 5436399685) (lf 9371864823832450269238) (lf 5436399685) (lf 5436399685)) (node (lf 8121098345) (lf 7305577262904345001996) (lf 8121098345) (lf 8121098345)) (lf 3424613))) (node (node (node (lf 1204363) (lf 1138746) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 12214255660) (lf 15369281699) (lf 15369281699)) (node (lf 62128917192781) (lf 8855392030659290234956) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 7674755343157132083220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385041) (lf 112159514787904) (lf 385041) (lf 385041)) (node (lf 16107577518) (lf 128657491050586) (lf 16107577518) (lf 16107577518)) (node (lf 122610245066955) (lf 8855491123045232099428) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203773386943) (lf 1044936279626416164) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268876947) (lf 128653061865496) (lf 10268876947) (lf 10268876947)) (node (lf 140200551833759) (lf 1008922871206674476) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139018789) (lf 7305631303900850290696) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 8560226103384309628990) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 100059450884124) (lf 18143888187405) (lf 18143888187405)) (node (lf 860241) (lf 8855473083357955145782) (lf 860241) (lf 860241)) (node (lf 109412288176133265261609002) (lf 7010456379322219577356) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539313))) (node (node (node (lf 9463472261) (lf 15704612970) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 116560447045686) (lf 58827831877675) (lf 58827831877675)) (node (lf 1745107) (lf 9371972922318135263308) (lf 1745107) (lf 1745107)) (node (lf 111830139851395718072385586) (lf 936849887629803542) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 1695883) (lf 1695883)) (node (lf 12416491669) (lf 131956831289446) (lf 12416491669) (lf 12416491669)) (node (lf 6241820749) (lf 1071933684980760588) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 7305766428382346068006) (lf 3227913) (lf 3227913))) (node (node (lf 100615985504407) (lf 954846689523875864) (lf 100615985504407) (lf 100615985504407)) (node (lf 13356277955) (lf 1117015860944044076) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 855785093397463048) (lf 57731273252903) (lf 57731273252903)) (lf 3277119)) (node (node (lf 6375858207) (lf 112155286831132) (lf 6375858207) (lf 6375858207)) (node (lf 129207314768067) (lf 1117004865827602490) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 7453232280287582666764) (lf 7315742765) (lf 7315742765)) (lf 3441021))) (node (node (node (lf 1122439) (lf 119852807585803) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 16107044922) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112082825364) (lf 8855464092651374805076) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800631) (lf 7453250302382673575962) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 1053967666459263076) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 1080963973643681836) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862815) (lf 7231754255613330292744) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227925) (lf 999900284157935664) (lf 3227925) (lf 3227925))) (node (node (lf 2214797321) (lf 9150539907251877609496) (lf 2214797321) (lf 2214797321)) (node (lf 125908377247941) (lf 1008906378532044854) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 8560172030501967134728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342667)) (node (node (lf 35736342732817) (lf 1144026463994478620) (lf 35736342732817) (lf 35736342732817)) (node (lf 114912724082885) (lf 1080992560946430010) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361574202983892762670) (lf 7674737324360576057356) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 83572212203544)))) (node (node (node (node (lf 548875) (lf 112159514787868) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 1144037459110920220) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 1053967664244621376) (lf 14027448519) (lf 14027448519)) (node (lf 9372022478413690945710) (lf 8560009907512451268628) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1663115) (lf 9328656442) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 139651667968076) (lf 12819226791) (lf 12819226791)) (node (lf 696345) (lf 9371999951612480929882) (lf 696345) (lf 696345)) (node (lf 1007675) (lf 7674737335355692335136) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 1035911484024258584) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 131948912050220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 7231799291609604079624) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 1044943977549987910) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 16107044892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 663623) (lf 9150539923744552026166) (lf 663623) (lf 663623)) (node (lf 136905372803301) (lf 8559955859918876213260) (lf 136905372803301) (lf 136905372803301)) (lf 3391851))) (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 14227767340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132505178595533) (lf 8634058123372137234508) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367650955440) (lf 7305631311597431685142) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 647179) (lf 119856096297024) (lf 647179) (lf 647179)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244874) (lf 9372026978707803340900) (lf 122060489244874) (lf 122060489244874)) (node (lf 140203706269886) (lf 7674737337554715590692) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 117108257235077) (lf 83567179038744) (lf 117108257235077) (lf 117108257235077)) (node (lf 139650795946142) (lf 1117009263874179116) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108474425541) (lf 6493992579054663139336) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 8560181070686570725444) (lf 3359031) (lf 3359031))) (node (node (lf 10478164982626875817996) (lf 981884780365135900) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 6272613637970259607564) (lf 131407411962059) (lf 131407411962059)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 16643981319) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 128655075131446) (lf 95668988559498) (lf 95668988559498)) (node (lf 1794259) (lf 9150639015030982262860) (lf 1794259) (lf 1794259)) (node (lf 1859795) (lf 7674737329858134196246) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 1144030862041055243) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 136355548954736) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701915) (lf 936836691275677728) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 8560181054193896308774) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 1026904284635594776) (lf 12282224791) (lf 12282224791)) (node (lf 13624729795) (lf 1117018059967332396) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 936849886690279432) (lf 128108608643271) (lf 128108608643271)) (lf 3408193)) (node (node (lf 14966595743) (lf 125351036977180) (lf 14966595743) (lf 14966595743)) (node (lf 8634058123378647646346) (lf 1080980466318344250) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315693645) (lf 8560054939110678544396) (lf 7315693645) (lf 7315693645)) (lf 3359103))) (node (node (node (lf 1122313) (lf 126450682658823) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 14227767360) (lf 3288719399) (lf 3288719399)) (node (lf 14967005335) (lf 9150639019429028773972) (lf 14967005335) (lf 14967005335)) (node (lf 2040055) (lf 1044936278955327514) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 1117019160754192486) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 112155286781996) (lf 105015642742935) (lf 105015642742935)) (node (lf 9371954918371161129118) (lf 5903624711100845686792) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227927) (lf 8560145030894435418160) (lf 3227927) (lf 3227927))) (node (node (lf 88520954929289) (lf 8855446045267516456984) (lf 88520954929289) (lf 88520954929289)) (node (lf 1026937276964839618) (lf 1116992771199549494) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870068535266164902) (lf 8560226073697495678984) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342673)) (node (node (lf 87045020344130017658339344) (lf 1053958868151468060) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 936861435992506508) (lf 1144046255204073530) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090799) (lf 5903633724897170210836) (lf 132507192090799) (lf 132507192090799)) (lf 954846693215076376)))) (node (node (node (node (lf 1106053) (lf 125353654517788) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1080990361923141660) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 1080990361923141696) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 6494019607249497178132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000833945388945089052676) (lf 125351036928011) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (node (lf 8120967193) (lf 8634112177562782056544) (lf 8120967193) (lf 8120967193)) (node (lf 2089087) (lf 7305658340891777351716) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 10201022488) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 981896874993221676) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 5903651732698609958920) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 1044957171689521246) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 112155286667292) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 581641) (lf 8634058111277509328950) (lf 581641) (lf 581641)) (node (lf 136355549880550) (lf 6493929530858903093260) (lf 136355549880550) (lf 136355549880550)) (lf 3162479))) (node (node (node (lf 872488965) (lf 14630871130) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 15435874348) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178579089) (lf 8412724216084984234060) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 7305649325995941199894) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044590002182) (lf 136348770959424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 136354475212896) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 9372063008604333998182) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1026904284635430936) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 1053962166686400556) (lf 175926223028272) (lf 175926223028272)) (node (lf 127558718603460) (lf 7231871349203642138632) (lf 127558718603460) (lf 127558718603460)) (node (lf 3359035) (lf 8560289158177139441734) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 4295442460) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 116553870213178) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139978) (lf 7305631306099873546252) (lf 130857656139978) (lf 130857656139978)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 17046683659) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 524346) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 8486484175180238897236) (lf 14698569875) (lf 14698569875)) (node (lf 991349) (lf 828750302701420570) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 1053962168901124186) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 100059853537324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357382577569822) (lf 1044939575007182910) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162383) (lf 855785095679164458) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 8265060162915189489688) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 1117021358502264876) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 7231979435594699227144) (lf 135805324288199) (lf 135805324288199)) (lf 3547567)) (node (node (lf 12819095703) (lf 139646432968732) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921869) (lf 1053962166686400570) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 855785093665898508) (lf 62129856929895) (lf 62129856929895)) (lf 3473791))) (node (node (node (lf 684626317392527492) (lf 136348770959404) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243499) (lf 15704342592) (lf 4228243499) (lf 4228243499)) (node (lf 16577716375) (lf 9372062998708729348180) (lf 16577716375) (lf 16577716375)) (node (lf 17114783927) (lf 7305658338692754096160) (lf 17114783927) (lf 17114783927))) (node (node (lf 14026940553) (lf 1144042956669141003) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 126450682773548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338081) (lf 7010429355525432049672) (lf 6510338081) (lf 6510338081)) (node (lf 3162395) (lf 8560181059691454447664) (lf 3162395) (lf 3162395))) (node (node (lf 101715631349909) (lf 9372062965723380514840) (lf 101715631349909) (lf 101715631349909)) (node (lf 8412670172895966150788) (lf 981884780365217846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 5903624713299868942348) (lf 66527500755045) (lf 66527500755045)) (lf 3490139)) (node (node (lf 123705863905425) (lf 1008926169741606940) (lf 123705863905425) (lf 123705863905425)) (node (lf 1695823) (lf 1053954470104891456) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 8559964871516177481748) (lf 140203907735759) (lf 140203907735759)) (lf 1035911486239457304)))) (node (node (node (node (lf 1597573) (lf 1138732) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1144042956669141020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040845519) (lf 1144050653250650176) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510992432) (lf 7453367392674450538516) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112159850864778) (lf 131948912001035) (lf 112159850864778) (lf 112159850864778)) (node (lf 11215908654132681342992) (lf 139652204838996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 9150639026026098540640) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 8560054952304818077732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46731190542357) (lf 119856968712216) (lf 46731190542357) (lf 46731190542357)) (node (lf 96111964126363120197550110) (lf 1080976068271767596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 7674539163777948139528) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 7674737351848366751806) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 125351036813340) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436383241) (lf 9371954895824997842998) (lf 5436383241) (lf 5436383241)) (node (lf 61030211084331) (lf 7674521151578461880332) (lf 61030211084331) (lf 61030211084331)) (lf 3375473))) (node (node (node (lf 1409392645) (lf 15301959780) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 17046683692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1080978823360118928) (lf 9371954907919625748556) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974899) (lf 7305703369191469744150) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 1026932874555457612) (lf 1433745) (lf 1433745)) (node (lf 1466533) (lf 131956697071716) (lf 1466533) (lf 1466533)) (node (lf 6241869853) (lf 9372063014101892137072) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567))) (node (node (lf 10256632912558071889926) (lf 8043600154838469885976) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1597507) (lf 1026943867054456876) (lf 1597507) (lf 1597507)) (node (lf 127558718357668) (lf 7453250292487068925960) (lf 127558718357668) (lf 127558718357668)) (lf 3506491)) (node (node (lf 4228112411) (lf 128649974464540) (lf 4228112411) (lf 4228112411)) (node (lf 120410282221763) (lf 128649974513722) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 7010501415318493364236) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3219847))) (node (node (node (lf 73735) (lf 3892674571) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 15033172026) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726246480931749908) (lf 8634085149367948017748) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 7453205266386399789082) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 1026943869403299936) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 1008906378532012076) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321423) (lf 5903588682303826657288) (lf 15101321423) (lf 15101321423)) (node (lf 3293455) (lf 8560199070791429079082) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 9371864807339775852568) (lf 1677910025) (lf 1677910025)) (node (lf 55531042086981) (lf 100059853570102) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 8781505937789120135176) (lf 127008828350631) (lf 127008828350631)) (lf 3293511)) (node (node (lf 1318945) (lf 1026932871938015260) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947140) (lf 1144037459110920250) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324303) (lf 7305766414088694906892) (lf 69826438324303) (lf 69826438324303)) (lf 10200743943))) (node (node (node (lf 1138699) (lf 954863185889493046) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 116561923440716) (lf 7449600047) (lf 7449600047)) (node (lf 135254830104726) (lf 9150593986731289870426) (lf 135254830104726) (lf 135254830104726)) (node (lf 2039929) (lf 855785095008075808) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 83565836730392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 139646432919596) (lf 12416639129) (lf 12416639129)) (node (lf 123710025113761) (lf 7674512142180183867400) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 936853188446388286) (lf 3293467) (lf 3293467))) (node (node (lf 720660063086346376) (lf 524316) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893165251) (lf 1116992771199598646) (lf 13893165251) (lf 13893165251)) (node (lf 8121032807) (lf 6493920523659648335884) (lf 8121032807) (lf 8121032807)) (lf 3318163)) (node (node (lf 123156108132496) (lf 1080983764853276700) (lf 123156108132496) (lf 123156108132496)) (node (lf 7449747535) (lf 1144030862041055296) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485263) (lf 7305604288900155785236) (lf 140203773485263) (lf 140203773485263)) (lf 1143997876691730443))))))
set_option maxRecDepth 524288 in
private def p27902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b404d422384b2088a82bc44f09693f3680087498efe1d22389c27b00c606fc82b87131f99422613d81bf060e3f3419187138e261ebc3a24e459d7a0b4472247678e961d9a37bc7bd0ded421e08181550275421604581d520b5420e0e580d49e9f0834115471b8e3609327a6c08d1e991b760268f568943128424e8f4e816f1b7405b508181fa41fe20780d4a0b703f44d3c41101a91bbe4d38319136d1b6e02f80b700be1b6c3d786ef20b604ea0f7c33503dd41f65158a29062e28fa83dc0851fed41e61a2905c9feb3fd405b507784ea3f3283ac0fd20e51d663ac87638f7e1d8a839c08d050203521e6c08f079941c634c84d6a0df0bbc19943d1811e0f42836cac5158e1764565506b80d60a0c06a506985a21c5a833c2d11fed419606082aaa0c700dc04c46e18dc202da830c6990645417e02f815b027941762d183baa0b70b3411d46d78dae02da7e8cfd104611eae3e287ab0c8d290618b8a40a0b3017c01d8072a0af0c1c18f50558d8e1ca2829c15b01be09bc38b505185fe0bda827c3350545413605e80cf0d3217947efc61105551c5e02f90010efe1c5c1178011000a3f7a800c05f0d961bcc8004ff59fea08ca825c31716c91d1e3cc8746a09318a415450479ff21bea38fc77f0e3d095e0468256a08b0a1c30747618e961d82821c62505551b6636c80b6a0830a1c31546e58dca04827edc20d1fb540fe36386d0a07b041c09d4249860e09227e1c06b1f8540ee142832ea0730214124502f8cae40ba81bc317066d40d63e987398f8a1ce236ac71f0efe1b52809c08901de404a3b7c7b50ea11ae635c876ea0670a0c11d50318d021a543d987c50f853f0e1418fc2a05f197c34047738f8a1dca3a6cff90e391cde39b87d10e991ed63db87b48dbf1b7c05b46c1866e1b0439b502d886618c2815c5771e9140a6157831d0619409e0768fc68f9f1f443e78fb28dcb1b943df86c4a04b104c06a5023883e13ba804c0eb20113fa603481d705c6054238dc0b71fd21c6a810c04b00f5407e3d787128d8f1ebc363501b80c6406a7fbc061016e3fdc0a1501d8fa21cda393c71b0e4e0a8203bc04900ed406e01c80728d9f1efc36750199f960a827a7c6470d2a3d3c3d450178cae3ecc80ac6951e9e1f3a809c05101354016042806304164014125871120231efc38d4ff59fea1c4a807c063200940360da81a1016e025c36b87bd0d99402e06e826505414026044804701351ae605b86b90dc1401e36d80b68eb71ebc3ad5005841608c2801c34506f94006039800302753ffe0258f6c8e4f1efc3934ffd811e103406a4ffb9fee02da396c72d016d3fe63d786ee9fef1bbc7fac7af0db51cb636e8f8502751ade35b872c9f8f02247e346eb8f7a1baa7f1c0611fc53fce030803b01be056c7e4c073016e3f243614fdb851e01ac170823a8dfb1e6437e470f9fb61c3a7f8c1bd02753fbe14782f89fdb1ef4387407580ce01d237cc7bf0df1095e10782569fd702dc37c8fe98f7e1b627f3c70503e1066604581989fcb02f41524fe3820e1ad605b86db0d6a1bbc09e4fe182120542378c6f10f321c527efc13b00e63f763758fdb8f7a1b0a7ecc7071faf1efc3724fcf811a3f3a7bec08f1ef93f5635b87169fa71f4c3c7c7c50f1d3f4638b80b70d6e1b7a7e7c28b04a50676045819c9f9b082c117419d822206727e5c0b70e4a3f263de86d69f8f013c04d4fc5817a02fc1994fc3841a08ea7e0c3010d091e8e30f86bd8d7a1e8a7dfc04d1ebd3ef6045819c9e83197c7a0432d88361402195c32d019e0caa7ddc0d1065d1cd62f886aa8d7f1afc39a4fb9842e086432a474d8e9a0ce27dbc14905f13ed60c581ac9f67197c7d346bb8f6a1aec3a883369f6303ec0ff4faf8ce20c043434fad8ea60ce27d5c21100651b06360874c8d3f199c34f4fa986720b643a6872f8fa21cba7d3c6890d3d1eb63d686469f4b19ac3554fa38eee1e0c39f4fa18b1a1a0a7cfc0f905493e7635d873305b13e6e10e828d04a13e66145824e9f2f0a24128444387860fb221dc43b0182110a7cac01b005e0dc27c9c20f049d3e4623a846d023501ee033807a9ed30d3c7b44f8f811e10541a783d09f1b3e2c6b783951ad51d0e3de87429f170e9c1c78d6c9f1301b433c838480ef019c079817500ed3e1e3ae8f858f321bc27c1c3850aaf153c2ab86549f03031c06680329eff196429682138d2a1e1c3db87c684230844109865488fb19e423e806d082a0e127bec41707a13dee20f80d49ef31924327847e83f703cc0e5816f03f51de63de8778840702ec06481fe83fb080c05e81fc9eef19ac3434f7589fe3dce20884409ee3164c33686869edf019c07a80789edb019c03c4f6b850e18327b4c08f082a0f22241c4830c9611f27b3c47f08fa19e47b24f55811e0d247aa4f65881e3d8e036834707093d8620784409ebf019c07b80789ebb073c27f8f5b882213ba7acc067081e0e127abc06701ee01da7aac3e7081a0f227a9c695066e1f0c3e2874e9ea308a411380329e9f1f443e04f4d851a094a7a5c215049d3d2632b86810a563d1e3d987858f8a1e127a2c68d097a0ec42524f438ac63cea7a0c6810d3a1ec479fc7d10f9d065e08c8196889b112c22680328c43173414e86209e7b1a3c157831506153cee10a82890485099e14e85cd04cd3ce621284291879) (ReplayFast.packedGroup 6 0xca213c28b065d0f8621385cb07c145ce28c8517006545c622484aea2df077c281516d83a606528aac4bb22a945ae2fc80d4a2d31dbc19c516783be1412134c29d04d145961498608a2c71e4c3d4516186260ce28afc5150a714576043808522ad456e3da8790a2b3104421c80d4a2af143c2d55155888a12928a9c6750d614546031875f0eb63f54803800d0461453e04384050dad453604480ed01a90276029809ca2970c1c1915149879a0f441a483f4a16f03ec85b49a7839e03ec4d347c980c21f247c38142a28f069c04a431f84e20cd418f51458a3616da778c39707463bc2023c0470139450e0108fbca283113c257513f83a204440ca44a98952065a89ec0f5227701347b6513983860b4409d5137889e13642575135821607240ca5133832a066408c84ae8e4f09641048726a26303e4866504d84ea082c18382d1209944be3138440a25b0a1c15545618ab6158432a512b82a644a607c81f8a24f033c0fc42ab8c4e0aaa892c4e10a01448e07c81f9019e0a921a8c35306a2195238dc08504ee0c1c38d512185a240f4378822ea23f1df426a4e459c8a3bf288ed07106e1446e2078384a233111c231474d8e9a093288bc5f70d513f960678fe48e1f081c82c870f045d44560b9807ca09303f4824511380d2075c06a5111806e01ca887c67509c21ab2866c1cb219944360ec8150a21716f440c5109802e026a7f3c6eb1fcd441e28a8536a20b17ac2dd510380923db2880c287054943fe1439042a10701a484150fd868e154c1c250fb83b60ca287cc307037e063a87bc28503b6416a87ac1db1ef543ce306860b21e3146c2de50ef8bda0352876c285054943ae3a58718a1d301641b8509f83ae01a484f50e78a820e12872c1f1012e1b3c38350e3a0e20dd2870c4c70d29437e1758654a1bb09bc2a286170bc53dee1498f7aa1b714542de50d98dce1b42863c6f1046504868638120a1af3fe409e508781ca069c01f9086a1ab012403d508784b6421a869c1a50241434627e81f0a19f103c21e50cd82e207e2865c03106e54326108822aa18f1bac37150c58dae3f9a861c45d0245411e09e9047032142e685c8328a1831a9c19550bf82ee07e285ec41d1ec542ee19583290cea42e614986a8a16f13fc0ff50b58cea1aa2859c10902a142c63aa86948e4f09b4393824aa15f14d41ba50ad868e0dca855c0f107d60272854c53521130d1c1ba5087812a1b5412550818d2a41e63aa8338a0e30d341a58654a0c701cc7ee8ff0a0bf07340fc505d8cea414e27086a8a09f012403a504d849a1c7480f822ea053056c7f8501781e2026a17dc67d05e90bce179864d05f5403607681f88db701ac36d500588164132801c1c11fc53f460318fd09feb018c7fa4ff381b640327c1c06d1f053e360db8ff288fb11f423f4f8b80c64222124c08504913d06138904e8fa3021c82e47cd810e41e23e5c40b20e11f2620190028f8b1a2480b47c38d123d023dfc5731f191ef60db908680f301b403c47b780da42023d7c1b720bd1eb60db90528f4b0204831479d84ea40123cdc68f20511a7e344869e8f330ea47c5407380be01ca2d6c68b0b5916a634585a88b571a2c2d545a78d16169a2d2c68b0b49063e041818e845f018c117409981020262125c0850495064604181908327020c0c94095810202521dbc087076d0df6032837c846b018c11a423180c608c2119c0630465050e0308142827b018409e413f80c204fa0a0c061028104ee030813a876b021c1da43b9810e0ee204bc081012d117e32d845e849b021412643bb810e0eea340c6570d011a6e344869a86171a3c18544a58d1a1292251c68d09450c463478310861f1a3c187430d8d1e0c3234ec6890d391a8634486a08a5b196429645298cb214a2295c6590a551e5e3db87ac8e671edc39947878f6e1e1a3c1c7c50f851da63e287688e471f1439140158f5e0052373c7af0dcd1b5e3de86d68eaf1ef43cb47558eae1d523a0c7570e811c0e3ab87028eef1e0c3bb47718f061dc23b6c7830ed91c063c187008f271e943c9478b8f4a1e2a3b5c7a50ed51e263d287888c8f1f44323478d8fa21e323a5c74b0f391e063a587808eff1dfc3cd477d8f321df2385c7990e151c363df870c8d2b1f3434a47c78f961a523e1c7c30d291f063e086948f531f2434a46b38f8e1a52323c7a90c8d00563598014a14f0c1c0df8277063d41de03190769fe3041c0308ff0a03706d480d50a581d6011c03a503380d640ca851c66f0d0d3e6e0468f9a9f2f02347cb4f99811a3e627c9c08d1f253e8602c8f6c9ec303dc7b04f7581f63dd21e4c08f0791028604480a09e8701ac7a1423b80d608ea1e5c08f07950f3e04783ce848701ac121423f80d608fa11ec06b047909060358240849f02341274251811a0942129c08d04a53d2e0468f4a84ab023412a438580da0e120a8c06902a101f6033807c813b022404e409f8112027a0cbc08b032d065604581948337022c0cd466d8cda3e827b7c04b1edd428607b8ffe9e7701ac79d509f8526409284ec16703e1426e03481cb02e205427f0c1cb00d205a47f0501b810604140cf818e8dcb00e407086e520354266070901aa12f072c0fc409b8112026a84ac17300f5424e3378682a12309c40728335053d423e0a9807aa07b06fc03182d120794236028908b8112)) (q (ReplayFast.packedGroup 6 0x1e4c2d247758f261dd25e0d05d0baa305c2fd8c191782169c1238b0ea41741742ea8ba7173217ec89b8bab075e1692904c06b047a00a406a52078f661e1429452058be219cc35443df8ba60f7a901c44723ff19f432a51a38ce2164c34151638a1e14a2885c44f095e46942425105839a470a878c3c307e53e7629c853700b2468a77ec5d301261dae3d4876b07c93b5e33e847a9d430c6419c4e6d80a60282733c08f011a43c272ccd351d720e3475d48a59d623af42d18ec490ff1a2434588a510fe2272726ced91bb6096c77447358ce61cd270cc3130d5537261328dc890f7171443d4d9f884a18726ccce191b3e0f546cc4e1987ae0f647264e078c461102702c44709c219d423f4dfb9e7e1a7222fc11d08bd22062e988809bf317a43164dd79c0a37e40d08d8090db023c04685cf0b8a21b486d88709ba3132c25f88bc9b7f1dfc36f4da78cae0c743e148bf84be09646e848b99b7e096c75048b7811e022421983f09107023c04584dd096506b60c581ac9103023c04685c70ba2220a404c08f0116202243dc50f048e0ec42d54809889212d20d6c2470762399a0b6c8b7035a21ec01380c302a203141948809110205b4181881c9117163c3414881a1462074157808f011622043a0830d0316415c46d488181161f6444088db031639b2440c08f0116113c44084b711f6133434f4809804e030c0a888091116428c0b6c17102da216a45bc1ad10f6009c061815106f2222c18a88b691631ea435e861c911b1e4c39e47a38f461ea23c4c7a90f1214a2443d1630b4d221680a869c9107230486d88be9103023c045844f09d212da43fc08f011a441243ec68f23e5216e044808b0b4321fc42d41ada41a06b42d0887c90ff480c70381a51b6521f643d88131102198c1578137018a030c0448329115e0c5470c82d924060c3439c87308b43030c01381ad231621ec062808901160ca42d0880910fa062c905910f111a0c5c6fd8da7034e396484d8e6c8b43168418a831d10fe481a2d0c1370b42062c044808b1bf6369c0d38e19091a22aa2d0c663055e195c347808f011a2044406844509760c5416c87310e721eac3c18f3d0a161684885485ba40a39620d6c0c3018a0ca40d6426389c2140a0d6d20d241e098c0d6885b011e02342e385d1110a221a131c027018605447f0816d10f604dc13191ff0316022c7368493063a22c443fd10f117106b60618027035a0542399c44107e1098e4068663055e195c347808f0112023404583151cda0b6476b8dd71dfa1ccc24e86b304c6201a0d6c1310186009c906920f1fc205440b6811d0cae21ec3478f9d101221fc43e84bf031611143e387010eee06b425181e9099a140c4414f9d8cae1a3c09b82af0cc64824408880d09760c547ce86b2a41347fc25f9209221e140c45c84cd063a1f12907cfe1004e030c0a8816d1102204c8ff88aea41b023c0459056910b436c442520b90fe12244415209915612244585207a40e1224455831510fd481e45883151105386633182af062a3ea243dc80b10f638626d6c1a7033e36b2900c5eb0c6122563c287830c8214aa43dc027018605440b6817110f60314044808b0606228c194888f240207a444a910f114a0c6490192059bf6069c6d35203833e06846c15201911e02240458493112a443c45283191b6639640d28e069c33386485188a29c33223c43d80c3018a0ca48ff888f10f6030c0628329017202240458fe103fe443c45283191cda375c0d28e18a3ff02248ff9203062a4802901cdd7034239fa900c319114a443c2498894a3ff022c72b8e6d03d20c5418c8895221e22928fec289042a08f28fdcfdd027547e614191eca3ef106c7c151f58d12171c2ee87830fa647728f9c5c7048e1f0480e830aa3e3086c10e8654a3df021413686dea3db083411e475988020d141be8759077547ae20283450a920df28f4d1ab07a1479e04384030dad479613d81c7200d478e0af8140a3c313d426a51df8b3609428eec6650d39476e0e680d4a3b318a415351d781f2073c06a51d585023e4a3e7c7cf0f613d1e7a38680a3a7114423983530ca9472603491c8a3a3016487151cf87ae0f546c2420184020c128e6c29d1ea508063378200a397057c6b951c980da120a81cc41d0d510b6e07d80ed1b150b5616a863f05b51b5612d80950daa40e28e3c563048508060e6832920a602fc10051c58b460eda861c0452185470e046828b01a947062dc8f8ea37f040c0838d74a37b02fc19446b580c21ad28ddc0590065414e194832b0526414a8dcc4e1065546de28e91b58cf61952125c26d0412096412551b381a6030411e91b1803a3db28d7c6190545469620a91a49ff706dc7fd8140a35b074c1458328855b0a0c15442a7855a02fc15351ab889e12c28d4c64f0a6d469e2248462a34b0d3c1c243798cde1a1a1b7c36f003e0de28d1c34906e146863248538a33f0b0c29c519d8596194429e468786061a1a8cdc44908c946661e19136a2bb170c8ae517d8b8245f28cbc44908d1465618b830ea32719f424251918cfa0bda8c7c44708cd46363d487930b550d2e32785390a6e01641a58370a317111c232518986ce11aa8c3c2b1059546161b3853ca307042c0ca5181886614228bfc67d02920bda8bec5d90b5145ee28a85b6a2f30f0c25751778cfa052423f51758a32) (ReplayFast.packedGroup 6 0xc648ee4dc59b8a352c1d18f049b8b0e5c1c48d489adb03841378d398dae1ad4361800300e505de0bb84cd239133ce1ca83a11ac1237e1cb83a91e1521460368067072e1efc1c78d6e8ffb0e8c1d68f2e82ef1ff41cb81768fc3082c7e8417791be21443fe806d00d233cc1d48f0b1c9e057c28481770fc133e613a900e99e7214446f8cf909fe01a40338cf3030a390a682c0e100da01ac74b8dc50076099491087a499f301b467c47fd91be1ff41628d048f9f1f3c8174d0580da019c67ecd4b071e353a3fec8df10a233f4036806b00d2019c27f8cf31a9634d40c29167072a138485187fd0ff6197c817848d0f621fb479f856f0d3615243fb4d0180da019c67fcd6d0712359a341c66b0d0533f60338d51019202ec85f850299f716cc1284cf9858a3c32679c2c511bd33c6036806b1a723b32676c3a91d5d23861d483ad1e69237e46f806d00ce33ec47083a91c452386033806d11be33ec712885107463874033806d19f601a46fa815f09fe05fc7058025002e462c26c837119be0fac6ff88e11b0d2146428883a91bf0e5c46f48e183421f7246fc0671a02237c417866f0d060e3c1c4904319fe33b467c48df80ce01ac6798d0110a2033405d8cf11a0a238c67e920f1a0633fc2a385850882238483788de99fb21440338d0119e2341467e923e9a0b01a4033924102fd33f6033806b19e601b40348e071a0a152447086790ae2193c2404cf180ce0e3c1ca838919fe340c67c904319da1fcc24c88e299db019c02e8025002e13648c592411eaa42bc1b88cef19fa33c41e983eb19be021c2008cd91fe633b2821c06700d633cc06580bb04fa09bc682904319e9490627f923f871e33fa91ec75d0eb63e14803800b02792146278882f0926214291dc50f0b8614aa91cc5130a713fce0208ff2a46f193c3248480a46b032c05d82a4a46716642cb85130a7948c62558fbca45f020c7f9522d8a1a14a28f9c27b20d115be33c91f28ad715bc324856aa45735dc0db8d72a4530e5c787522789261fea912c38d1e0d42be0128017215d450e0368067071e450c1d48d4aa0c314d483052239c6e14d411552218da2487e3638072a21302ec88450d9895e3ef272ec1a721b136de0ca8dab9b5639740d28db69b57069c0cf8daaa43b1bac09d51438752450a90dc06d00d238bc0ab8e0aa0df162433c906ea433197c34d5217878616da90ac2d104f63fea8a1c38f105e01b40338493090e125427e88cb0ff6349c0bb918aa1bf081c7d44fe38ce6437a7d9c3171f650ed61a283b49a2f06f47f14cdf8192450a66eccdd19be069468b4cdd834e067c66e50d9812e43640914e439c861f82909d20b1a95483e03680671a060e4467d520b87260e7c7824d3980da01ac033838f075234e2417d0a306061f84337882f23e701b4034916f888e1202417c83b091620ba420c5491081459e8b3806900ce342e0ae8d0aa2cf019c691514d846a1bc40a15113866e442e3aa87d8a1bf01b403585f10add0aae06580bb0555390e036806900ce390c6a5815b1d0141be036806b0a2615b2830c017004608aa703c0cd0176381a829c01d04750c7e0dc831ea08f019c7b6807d003207d406a4fa984de3f426dfc1bd037e3ea2658c207191309f41184c49809a01ea233c44d08cd30667c08384982f10741c24bc18a3616fa5d5c55923d92e9e147906e942f0d241e446ff820a06940c846d58cee1aaa369c27301ba401a0c7cfb904750256183825b012a063c00180110da9025637f86fd0e3e1b4c1248005012923ce24f819291e3071c13f90608dab09b436a48ed837a041c0a148eb80c2071436f487588a20d5c32a487384ea08d239fc49b0316066468f473d8386050a2ffc1bd020e067c0aa904687b736fc2f142eb8cba0bac2ad848d179d0bae33088f1142e443c82e82930cc223c4476866310e62e9c19388eb196217fc06a82eb19121cf418984e10c7e18f431c865703160c3439f87410e021ddc34a84a5075e0f6c43a8c4891e3443c331866120ba21cc5d3832705d61cf4189863f0c7a18e432b86010bf6322c50d818b061a1cfc3a087010eee1a5425283af221e417414988f111e6035427083db189a21d621a8505229a0fc21edc3db22de06ba439c73d221e0c4c331863f0c72195c8f98ae7221e18fc32b863906261cf48f9905d0cc221cc3008b5290e7443c31f86570c720c4c39e91f310ea197488784e120ba0a4c175859b064e18245d5863f0cae18e4189873d23e617544398b39241e2c7a439cbc1086a21cc06a4bc18a0a0fc4439914c97570f447c7851d08a2437c24242eb8e7a443c82e82930626138431f86390cae46ac0c381d3061a1ce43a78bab23e60ca4175850503be0ce45874baba0ba19845e08c16974f2e9c2fd8baa982f305c2fd8c189783443c27091ab03a60c4c32e910b20a51cf6887831309c21984331863f0cba18ec349855b18b2126c8d58187061a1cf439c87930e9e2f04905910b85d6459c19c42eb8cba220c22784e12356417489b8419221e074c14982eb090a442c036834f0bf6035421a83ca85d7417420c910f052619741759113086a1954908c4190b5e0d5c1e54e05a27e11fa2adc4e120ba443c8c582631c0a14047f082eb088e11ec2318f650ab6195262ccc59097612fc4f84c5998b213244ff520f8c7218ec1d885c50f52))) (q (q (ReplayFast.packedGroup 6 0xc6a2a5c6650a9522fe0799046917322fc45c46d381021b4a6efc0e9235d374e03191e49b8f037c84e4d9b87fa47823e4c1c50f9135c613b914a9ad309ec8904d6384da421a400c089100134ee0828f348083010470e47fd872e1ff2479c1c111e534de01f9146849309dc1244d3181ca3d0268fc4050fa11f3620087cc8f97071c3e547c38cae1f0a66dc21719b515be0ea856e9a3b07549184d1b807e34722adc6750ab52e9e0eb8ba6855b03d41564d138522471a687c3190d3d34160e790b680f303d403c47a581b21e92680c28b1f2521b62e9886c90ff1a3c43f44a983aa12a2678c5b11f3533b61448f4a99d31ed43404ce7841a08ea66fc28304813376084801b005e462c1ba4cdb85ba08fa644c20d047d276e0ad91f291c7194c17c48e181e2027a46cc2592121233620f81db0d4e13ba439c20b10e5232e33a844f09d211ea463c4e92355228625d88a091533c4c78c85a31db1228626484c713b521462c1881a908319ec28985668f7f21043df479990821e646b74841872e2382417c67d08ea0be240dc5871581200603380eb1ef51fee37881408fef081c13d822e808f03ac02347f3841e08aa3f6c44909611f760ea91828f7b12fc7da473f8a3e00ca372c553182d181e10a8f968c0b03cc03e456f882e12ac277437b8a420f042db42258c0a034c303420380a6026a0bbc04d00e901a6330850d240e1a02011c5491911001e0bb8023000e0e5c0348067023a0e3c1c48d131a1e377c66d8225239201a4033811d09fe05fc683816304050c6e01f8ecc854306dc07286b4819b0b348d640259f0e0df200bc081010e371a003c023072e05dc08e822500460e241c78067000e35944288177023a0a8418d850100d6019c69d80cd0196009400b918b09c20dd42c7858b0c1a21046b8431b80ce032403680690906136440d88d90e7e2282150c02307120e3c03380071aca01ac69d885102ee05641ca811d019201b40348021091a232c241918b09c2133485788cd1a621f3c4548fbd040e0c6c8908d1e800f05dc011811d000e089427f91c8844b462c41788c7090e1234471400782b20e24081811d00da01a4033817f09060dec26c82a11a4a06dc09e86ed0dea3fe436787610e12089400342a19bbe337c150437b8fe620bc91342a180ce33743ee400780d201b424183950712047406680cb00d6019c680918f1a6e1fb4243848d0fe61fec27080070fee152474b8d68800f033405d80670a8216341be843f000e0d141e98d1d1ac60fa4673422580d201b42418389019201ac0338025002e02a41bd87f70ade19e43f68481090e123432781f10ff615b40cf858b09520dd468d4203834e1f7204cc103027901760e2813c80471b946748177023a01b401280170f7a080c011816507520eb477a8ef7107601b46ef8dd301b20f4c02e86c520b24184751405d81b201b40348e3f020601ac75a803900421b3c7eb80971b3606947518e6b10021c3c8b682d11dd9008e10186e502ee33a488482a102ae038408e80c900da01ac02e802311c202641d68ecf1e6609bc84c86c3216e37ac79b4099804a005c1f38f5523360dc2011c2a10206055c070803900da026467890990d861b1437586cf1fae1c346cd8ced00460ea46f34023840e009400b802304ca0f4c112852506e5026608e8025002e026441dd18b06e102661f383d30206055c0708039019201cc36186c50dd61b3c7eb8d9b1a0a09bc01190b71bc9008e03680230132387412d883b1f323a726f2c06d00ba37a46f28deb838a479a6cdd0af08b20492150c0e1007201b4034801700460ea40b283ad1c9e01cc72886c50d961b3c35b8ddf1b360a841e9809904ca488a150c06900da01ac71d826f019a02ec0128017087e0dcc30885350542099471b4ddf802e42aa41dc06d00d238dc75581032271080e674806d02ee1b94101883a9b6f0a7419e42038f7a01b4778806d00d601a40b283a31c923b2c08190990d861bac101806d00d2392427f8f0d1e5a39c40e0813c90770ea41d18f2a8f7b032c7cf46e580da1ef437292351cf91b960bb806d0f7a33a406480211b6e01b40348e2f0206047490d806b0dca39da400c06d004209bc13d916d1dd91ef63de85090f7a3c340bb8801228620ea400c06d1ce6067c40047bd819201b403480210f7a06dc0da81951c511ef606680bb1e0a10f41e9844119d205dc8848deb0c5218440b080df0072032c064806d00d2017403986c30d8a1b2c37586cf0d6e34746cd8dd30f7a3d0416683291bbd37ae88480cd01763c1421e83d319d205dc0b080df007201b403986c50d9e34741d68dea9e0b3c14674817702c2037c01c921f0e113c162788ce902ee058406f80c900da00840f88db7a21236da674cce902ed34760d380db012d344633e82fc99d3019c03680691a220564033806d019200847828d1d00ce01b40348d11020604f43768fd7002e02ec6748103007e434a465c06d00d2466c24184d9105e231e4638493119533a604d8ce89e6b00fc0d281229e5f1b9c37d4f0d819200840ca4f0580ce01b40348d11019200840de8d1d832a3472766c1a721c9397601f80db1cb93abe29b864f08d11ae61b386b89d2f188c3064e43886648ca712c2d10f59388e33c84849c3b099404c46b98a2614da215c6b90855381e1238f3c8a97176c2a54df58bb6) (ReplayFast.packedGroup 6 0x83c936528d856247fa1e3c3c722f54a2e1838916a513446c60b862ea50f114c08d52858ba62a3a941ca9d090e2ada940cab708462a3292ec67b24ce19527b3d25d1ecd49fe15a8654a4fb0c545f551f58cb647d293dc103036e1ad2931ca5514d60c5453e4a41a4c62904521527984aa49b48bd527785f2045432a5275817e02f419751f5862e47d2939ccbd048e2fc2938c3910756352a937c67d0f7d3a7632b8e9ca4db16f42f7824e856b0acc15a8032a4cf0adc93350ab80a642aa935cb47090e2cba934c0bf0182183a933c2b900654996208843ca4c70c6418e8a56a4c30a4411e4d6d80c635b27b3cbc3063a2dfa4b3cf6712ce12546304d118cfa114c15c8654994b13343ea4c63994a123463148cd919a13bc0ec8d109f6f19f47db4deb8ca60bd25cec3171bd60c3a5c7cb9d171d329663b84871949497e18b830a96eb2edc18e8b74a4bb0c6418b8b6ea4b704340878654a4b3073419752578226120292ac20b0e35494e18b8e6aa433138c0a784848fab1f5490c43bd87e245241de8f7ca4a3176418c87c29267123424c893292c7123424c896284270d74109524f8cf215a2926c481221a11ea925c4cd1a1d492633d8568a48f0c6419b524589c24812921d10b0d3910d618c90151cd510b621a842d01a9490633c86550e7f147439f523fa28e00ca91ac0592191489e0a983049ce7160414e86ba9bf717c4902862d21ee18aa651c5d10b862caa3cfcdfb0f3d326e05b877d09a1326664c8c9b1945329e65385c10b8e170c5a64c419ce6143c2d342138d16084c8b14775a2aa1dd42d24c2198423102911c291031d488634585c70f8d487e068843ca43711447a8520f88a23c12903c29d14e10f3620b83cca3cb114432a47a3853a1e8a8f0c5d91d950a6e14e861e85330a6c14c80b69937175c64d469b8f061f4c34d51dd8d121a2c65e51c9882e0f2a8e3c68b0f0546d6289853aa35f46bc2e985c5165546be61285c71629463600e803106e1460e2378654a2fb144c8da4c4d8d1631327f0cfe10b8a171c58c4fe19872174c5a14fd98afe2a5a7b3c48f12cd3c967c7847a98c7124c6314b9d890e2e72744cfe11ecd2e2e2468b8a92cf25c424389668e67022404780b9018e1cca5d4c65f0cc619845d443df8eda0f7a743c4471e0913d627a8f2509fa3a2227ac4f709ea3a1a77acef507e5322e14082508247048c7ec81f098a30d241e54c4f989e17142e38b22989f2d642e98c50963b2c742e285c70b822c7a59ccc4f1916171c59c4c4f8b82173459b4b5796ae17142e38b2096af2d5c2e98c4ea2eb171c2e08ae6a2cf14642898c18a2c3176c2bd861ca2273b2c18c9112991f17642d2863b0d393136344868d191d2d561ab8536963b2c7462685d316a9456e26284c313c12c762e585cd1639329e65385cd0b922d2a653cca70ba22d528abc4c5097227f28a5ca110ba226828a3c67b0a3e195263fd14718fe12fc50651478972131450051358c9e192c89a51438972261289cc9cb0972273289ac2370ae144861ac8468a2131124231919b0692434e02b8372a17f144c2c48536a16f197c3308c4aa15f19e432a499f8b86171c4cf50918b8642427d6c7011f5930f661e89e50986283261ec4cb098a30f227dc31909f613cc19c910b0d3d30de61b84c3098a277a84cc4cb130d30de61b84cb140930fe84c8c3f0996283a84cc4c3098a279a62ac44900b2015423449eb98aa12e425f89ea98ab315426289e88d771aec3404fd78baa0a5c3184f478b863d1c8b14fd39fae3f4c84c509d8ba21e0a4fbc4c9097613044fb50998bba199434d50918b8e2c2279ad0411e69421e00e9032a0f3077c8b0502b8a1a1984815506f8a7e14e41b59174a08341043195045a08a18ca830c67b05f1222e337888aa08f10cc28250438866140281ac4330c55403e33586a89ff701440504ff38f521e4c7eb4c218b8630827ebc5110bba16927dac62b0c5a0a0c7cdc0fd0549310662085d10b9e2c72620cb4b0ba63102610c5c70b8a2c6a1f1c0930f8e1db41f149dd86e214f24ecc9dd1842276426189ea984313142658c2093bb131c26084c913b930a64f984cb18512fce5f984cb13913e5e0f490809f0f0c648404f7b8a26162429c4f4b881a10643184f41881a0f2a79bc34f082a0f2a79ac4190c1d3cce83c87d89d3b111474e4f2d842614aa786c2930c613c1633a86549dfb10342204ef78afe2aea4b4c1e903c625a277ac3d1081a0fd24a7c94f139d3bc689a85029ddb48cc29f4ee783a60cba767c45100653b362e191569d97199c18c869c9d6b0d5c1e84eab8cf211ea74ec68b0a2219843d58e9c9ce30d5c1a485368fab39c43ea4ea38c9e192423d419d83a20672727c6891c9d3a763d9868090eb21d41e84e7b9dca39ec27c8ee6993317642ee8c988f7f114c32a47998f7e1e6274bc453029a464a73ed0b1067539de28885dd0b591e5e3cb87910b55032e06580329ce71e4c3eb869c9ce31ed48174e6b8bb64772728c1c901a9393e3c187b3205d39260308ffa9c7f1704656494f83ca253a71dd15b22f9379e32c8de69c6f0a343164e2f817e02f4128802d032938a633586ac9c3b07240ff4deba06a1a726f4c5c10b86319a6f3c68b0b86143c8c64ca999721724654409584e202526f2c4cb1df91c6e0df871a80d315dc034431b81b6)) (q (ReplayFast.packedGroup 6 0x22e606280c3065220ac411831501720a9445c881e8d0b15cc33786849127224c12388d699c736ac6ff4ce199c634bc670825919c934be12d825f1a5d22e6044808d11714d9e12388768a4f35e42938d84a6cb02e400c8f6c9a5b19c46964d3d811e02342de41f1834207c2696c5731f81338e6718d2d04ca34f29b1c0c501860cba684c8450af220fa5e6d1a522360fc24dec68b0b8a132c3c149b9979a26f426089b8979b13142648bcc896b12d468484ae93a3274c4eb8e6b13a12fee5fd84c5139127ce4f984c114192f2e26284c113d926ee4dd84bf097626e24ddc9bb09922f2a9b0d36117a613144dd5361897e12e44de4c81940613146405139a272131425f8c00a6bf023404790daa2af455c50484bf18f5490e27490b4a07f0c5c92192908f4b40fc3d2535d820604fa9adc6cf1a350c6e0dd831aa6b31b0c039535787d6027204bc6cf012d4d560e18098a6a714343c4535183ea138c28151698cc645a29a7c4eb222d3256634848719294d36246849318b94b8e2e7876aa3af475c3154ddf8bea4b8a074c0e91bbd4d2e33d82fca693166492753478cce1a2418e8884a68b146c2dc4cdfa64e337c31653438a3617ec2dc473b99d21cea9a0c68f1ea5495e92b924c8fbb112423284b50fba12ba70cc3370baa3862865c01d21954cf61b38462a5a34b4401952e98be21624974862aa3af107c8eb510b8cea13b43565015889e0d5274ccb13161639ac587429f853e4162091c103036e048a734d18b00ae118a72dc31d055e0c2a6d2c51b1d31323e647933d1b4937ae2f49144991f069c6d247d79df6151c75b423384f608ca31bc64b1bd518d604280831cd1169634585c10c6a1e4c2d28c8f0c6e405231ac7d70f5218d434e46c19e7a0c543604e0ba2163a82704c50101f6140a6dac65b09921e0a6d4cda9034a067c6da4da99b52069c72d4dff9bfe361a6fecdfd034238226ffce0b034237fa99fcd851b630e246c34da59b62067c6d2533d834a395a2bad33d15822b3c2ba8ac8a67b4cf455f857b15754cf62bb8581158d342e0b38d0aa677090411e82e71f714ce60158372a66f041c09e5335a3e2093a82ac2150aaa08f27e5c4d10202126c7de429fa0aa0a7a628c40d18a137c60498938861b0abc1864d0983aa065267acdf11a1233d26efc2731f96377a826cd831ae635d46bd904d1af94cce13682a2a66303dc03e490f940e243c0f689d09eb707647ad50d181ce4342997c5130b1614e2996c215051208ea98dc00f20cb004c7e84f6b850e41947b5453ba63612d4258853b06924722995c3c309694ca626e84b0a64f0a44120532582920612991c3010ce21a12990c4c9132d4c7e289929d1ef54c7628e83810ad94b0e17f82b125863e8a98dc64f096212d41ab91c8a63319d435484e9262f105c1e453158ca6193423f477b89a2064437c877aa627176c2bd8da69e973d2c2f685b6a62312fc3c1530f8cae132c7274f259efa3c9294cc05925413e8e17f929889473e8c251530d8a921514787530b9f7208fa984c5591ec54c1e0e28098a60b03cc2845303811a0a2406a5301820a06d40c8421d84a6093c10e85b69b8f13dc0dd8dc69a3b044468e52ff838a050a6f8c16102b637c297ec5150b714bee2f5862ca5f317ac2dc52f782ae055469552f5855e0c5416b52f38ac649826efc2731bbd35c60df8d7093ef055497949eb93ee27aa8b1c5c322c520060ed8800808303740204d3781b634da74dc6891d353b463448ed089431a3425050d782b2435a802c27f2009485603192148e5b01843964dbf836a36fa801c083200548f6030923ca5e706dc04c52f18e2a1b24039800504614bbe0418d16a5db10cc2f483caa13b196484e48958cb22252975c4bd0d6538a633586a9052638a2974d2050be21cd42c490f70c594b9e02b8370a5cb19ac34352e381f64092970c1cd217145ae18181f8a2d345a434045f78bee45aa8ebc28723ad4b7e26e8504a08b411431552dd89b212342498c5ea5b702fc060860aa5b316e46768570a5af022404783f2a5ab0534240929508fd4b4e0a682f8a5a3499c93752cf829245dc966c65323214b2e325864d02354b2628b83650a6d025606e8094819703140654d0982c2055468447f5892612643fa46c58df21b12963c1db065d05f692c817c971f19ec2b64b8b97162e3a962c1c91f794a4e9498c1e93bb14644ee51e58cfa4792961c20d1f6d4b0615891b6a57f0ba432a52bd8bde4acc318529b89b246aa753cea71bb6097c76c4ed384b20cda768c68f0d162faa74dc68d0d1e2f6a5e2c5d30b8e2f1274cc5e90b712fde2e985c717ed1efe33c87be9b97091494d4dc99da2372474c48b991723b4c6e582651d354a8604792a095ab0c6418b8ad4a5770c5c18652b9a4ce47fa95bc0b9018a0a9295ac57f159547fe22791fea553034c95452b385020a1c2dc52b18a2a3dec2f491d50b714abe123830aa43f02f490f52ad80b214da6fcc5891bf13f662468fd8a55749d48765101a4d24402954c0c105494a9e1078254a54b07440888150a54710f431852a1869200ca94fc4cd0f9d277600e803113b90d561aa83c89717124c5c5529da51a486e937921aa53717542dc529982923edc8c8828f04794a5e149860ea52b106c1c25273a4e62d72949cbf1062a2eca948c31706714a3e28a917b0b7a) (ReplayFast.packedGroup 6 0x348a64c639b2202fc1ff8409081610146c58d871b1a36249a28f8f231613642748f730cda318c2ef92dd193e121c63742ef836e06e46b982ef1b0547362b18d8716ce336407b8b7b871e362a5b3c56316cd1c3e06b80f519b203f46c580f91aee1c3c6bd80bf239a361c5bd823ca39b03d466c80fd23770e4c6c54b7b806203041c2470f810a056c0db82750e1e3e348f982cd07fa0ffc6c18b7b1b1945ae0a9815b1c5f05446b94b679b0e15543afc3991b1d12a6036875f0952106c0ed91c3011a45b471791ad003600bc28d925c8ebf4a54017916c844703dc3af8d87081e088c8b585410e1b2d9c7ac422380ce1c4438a870d1f0a050409e82d1000646fc6c1808b1ffe074c8e18d7901aa35f414282231afd45ae65891319ffe35e23afc27d0a9210243af91eb15aa0df46c48d85067e445e1f3883b809a20ea3afc75d0ebe3e147ea813d21e7004411850eb8ab246cc1c250af80ce03d406a509b873e3612843c1b904e21b5a83ac1951ae941a60428277200d415613782751afe41d46be50538752362a827d07123753f6e035905900e635e401a820d007a00cc8388d849ecf36041728d729dbb09ac136826f04e635f46bd90551b21399612c8d7c9cbf0e3c16d4e55841a35e471691b09c6b35f46bc8d7f04b228d2716c0f301ee03d46bf82151afa09646c58d7709fa22cc2838a329c4f1a646cd4e2199b205ee079807d02f63602709c2e51b0137fe8298f6c9bdf421c7b64de799ce35e26ebc14705ed37361708d809b730d0c89d8d849b5f018c3708fd10ece004c1dd47e1810a1f826d5cd7d235a35d26d1c38f2142362a628c3e718a1094e07281bb04a536860ed841100ce03dc8e182930d4e43d404783df1b1e188c8794d939b2635f467c87190e96178c2cd85a31b12365e2558f8e9b27106c0ed8067238603cc6bb81b7227e35ca69fc2cd0661094e30b854504de3404042800d1afa08c4145871904a61d2c2cd85e29a0309bc7e890df041635e46808d7c9a1335cc8e5906899cb43ac1184c8f83ae2f5c0a8801b071e0e5c6c58f5719b12f5e5eb8d8097cb2f946bb909b02e204446ba81bf0402360a5f2c1b5037635d46c684751b0e4a945ebc17317770e5c66c4b7ba18236425bcd1311aed2da6591807c96cf007c7af4b2382e6360256bc3df0c2a185c6c58d7f050a1eda56ac549068210241be42238412088a434c68b10d1259e4b38961891a126424989608337066c2b18291083a46941c2803106a6090c2de83270c1d239e2e885cf164523462448b3e9193323c6eb48c1974a304c18a8be4917b22f45bd831d177922f618c831716d122ee45d8ad715da0c7458948bb95aa2bac18a8afe916711b42398fb8908f348c0af8e2c8337066c00e92f283370a442b18847083a442c30785af00d6066c12048a79ece4a4a44ecb79063a2eea44cc15f02ca059c6f7419b869e030c15a814f251a4ae48c8926f08da405417f904303fa066c0ee48939126097c12c8d969127364c12d8e34912311e432a488fa4ce464243fc14f0cfa11fa434c68d0d1e2f5a431d1cf1c4121864308e2707b2362a430c3dd07aa3622423c291108d21660ad8140908f158c20e92f3221608642de860e908b06dc0a0483f803e0e12272c4e5222d20de20586d69057102c7c6481990562062419c31706322d9a416c4c1098a260a415c82b03da07944bf482b94e6078c4c34819924224640f488fc902b0a0c1524811847a0bf2407c0f7209d202e5c88bd1062a2ffa403d2b30fd317bc31647a99f3a0dba342c2c508c90f7e413882b103e15cc34283df1b561fa440387a90a4a0314061808f011a022c70988450b8e091c3fc8859065e0c5c76e8e65093a127c3e247f9a48a1fe2403c57f0d091fe628985f1240a19cc67285668fe3111c85747eb8936234425e880e8fd31a142c2883e8f271e4c43147e785fe461a3d4d20d106d0f7e6d583df0fca1a14404849110651e4e40688b3115e229c3f4888e87bf204440a83df0fce207c3c988131016205c4078819048e0ec46f3479390fe1a1432b886d0f521e4c40f882d0fd6234c44c87e911cd1fae41b884710f6209a3f4c24710d11f9e0468da51a110f7e9af88151bfe1fc43f3880f10320ec4046808f100e4d7c40c880b048e204434286570172006403a8d3f24420eac1d283de8fcf37fc047808b0fd228b443887e710c20ec40c58e5f03c6218a3f4cdff011e02243f5889101261fe43f4889d076236e40f1888e8ff337fc044808b0316091c6d087f903c622ca448c891048e23023f5c08d011621a444887eb031639540f188a690d3023c044808d0116024c6e68da30762062c44e47f1811202343f88813117a21a404988931b5e078c4574815916e1fd434248119022234440984bd09722052408c8091022132426584c5117622dc46448119022131c2608815901e22dc40a48d1898a12fc6e888b711a1384e423935f107d22061b392d690db22044368a2c9bff030c05c81f89b571a142c3884c9a5f009c00c813491474d9c4514d2d8262462a672c6730a2615a406180b90e6a3dec3168fdb08ea3dbc0ff81849783097c12d8e129173023c0468bc090b719343288566904717348e643e581260f92402d01d1e791a1642a8d2d104e1a144028823105603140618315065222e467282c710b5339606180b922d5)))) (q (q (q (ReplayFast.packedGroup 6 0x29c6c780251af606cc06784071ada09da064c0a71b1e033c064827683370d3c37240c99f1a03246b981cb1aee037c0e88d75010607646c680a71b1e06cc06880bd066a066c0f984f1088200946bd827b00c606cc30886231a62364441b872483373e340648d73039635dc06f81d11aea020c0ec8d8d004a35ec13d806303661c1438586d725e2101c2a087431b0d0386067904881933e340128d7b014e363c0d980cf23e6038413b40a7804a35ec05380df1aee072c0e481cd1ae635d46c182d11f1a03246b486f31f0a00147ea86c90336150411940a7a0c63e3405346f7839a075c6bb815b1ae5029e5d58d89010e00946bd882b1b1a276c0d993591b22029c1d2905900e636146bc80051eca15047e88fa904ea3daa053c087004a35ec03181b301a202f436186c90d8e1bac37b91e70e16374c13a826f1b0635fc0e681d703a6029c3138d771ae635d422091bf093e13c40c986c103e52eae2b98bab19870e946c24baba34a0f9c79b918b0a361ea24edc0d1017a02a44ed8d911056363420384031b0e36241a783a5234a36141f3921f25da10fa415c0251af606cc0ec81db039e35cc4158d8293b702a405a80251af606cc2058d8d03b2076c6848d82908b33ec6c4482b93b635da3a1c403064346946c442a981ca0384120ce211aed06c60709058833701cc07183a50732362c0a5cd851eca361a064c1cb039235cc7f88d74814f07340eb81d31aee4db46b94025804a029c66c8e131bfd029e7c680a7004a072c6bb80df00be07646c681d71b0606cc05e80cf00e61b2c36386b7019208ec996820d1afa35e446c90691afe102c1fe82a91b22189c6c540c99c260092053c025019e0324061803b007a35e46c2820d047a08ec33d82ed0296413a012cd73014e36440128cd903363e3412081b0804b02f4190900500490c8605e83211b0e401441543219b1e37fc0538d91019e395411e88150cf6157c6bf86171b023644139817b1aee0b340d982e105ba360c32a83351a621c943a183210d3211b46c6482b9bfe0b340bd8d77014e36446b988151afe039488287039b9a360a012cdff014e36446b98703004a361a381c0cf1caa1b6e2ac823c833735cc0d980cf19b23e340d880df23c63e143648073075a0e5c01d8d8f1b0e2eac6bc40a7833602f400e80a7108a01d2053ccd90db633646b981df02b605fc05346db841a08546be80bd1aee07240e68d751b060c1c1309327225a4d9c6c742619afa35e46bf8259145106c66bb81cd1b06073c6c681c91aea033c0d8823d0476066c2a082cd1b223fc4205827f0de61b6c3bf80e1105506c66bb81cd1b0607246ba8cc11986083410a8d791afa0c1c48b81f514be25f426281b10e061a541308a289ed735fc8ea8d7c908b054c6b98dff059a05ec6bb81b303020b8416e82e71b06211472a8351033643ac6c88d8f102a09fc6bf80e50c2e0cd415187291ff20502422c17b0302054c6b98dff059a35dc42286ed0de61be43a484831b0e37fc17382e1059a05ec6bb80cf03aa46fc7b5821523fa09440cd851b1b2200942b34f6b83aa35d46c18d7d060e429c87c81e909c6297a6ffc0bd019e37fa591cb2300e9009620480bd22763614166817b1aee033c1c38d8b004a360c88280e504ef41246bf419b819e08f42aa8d8f25e60e546c340a799b206cc1068d790076029c6c181cd03ae074c6bb8d73237e037c0398fdd0279029e10a8d7d014e35dc0e4928b1ae9029e10a8d7d04ee0c4c66c820d010a35e401d805f0366037c0398fc90d961adc46c8d7f03364c9c6c68d8f03b2029c6b9419b89ee24842038d870ac6066c8878f6a8ebb1df43ae500582a601f27c6d1cb02ce072c6bb482ba00a35fa120c2cd017a033c11d932d041a35f46bc808504f2090441591b119b10906166932d1afa09e404280cf047608346bc801d048202f47b68cd9014e3e346c784090ab2361a993c0bd21fd44160d9827f0812392691e8e49010a40060078d7d06fa15048fe40a7814e364466c9105059a4004993510599b2037c0d991051af200ec03986c30dd62162882c0a71b2233648829062a6db40a46ba50018ac6418a0eeccd91b060cd413880df19ce35e414f82591afa3d0c83140a799b2037c6c181b3019e029c0ee8d7503aa363434c90011afe185c7e68d31059a1ca467386c720b235e2800ccd901be07746ba81d5014e36342059001059a3f0c6bc8f8d26d74cb40428d7ca003360c6c686990816175406f81b320021dfc80285410d5e47e442b8f8d1af13f3606f83351f9a0c82882c0cf0ac647b20eeccd903ba418e1cc8d8683bb077c09b818703ba22cc05380cf19b21b6c1ff84051b163624831834f019e03241ef8cd919ce0e946c280591eca4a84933855f24dd1b6e08380830366033c36d40a781a202f406780c919b2029c13c827f04e635f46c18d7f042a44140eb81d31aee35cc6ba815b23aa418e6bc803b20c64da6166823aa6b3017c13e85451fa21b5c0029358a6cf0eac6c5482b839a076c6bb882b1b191c3e13c8d9104da35fc8e6870ea5bb09c413f8d7f1b2203f4209906aa5274cb46be481581ea2052910c0f92105009614780f702f635dc0db8fbf1eda361400e8341047a15040128140a18f431c0a0514d86a20e127b9c307032508d60e1806105a2327c8038ff7203e004411a4c9f8016) (ReplayFast.packedGroup 6 0x361c6c58549068a178c21283b6859f0fdc017801b07760ee41a183d306e63612151c3f7005a107420f84191b0e36346c4849f068a3682124c7031af6018c0888d75010609ec080802d037e1d746cd82a30dfa09241fb841d083e10643708d871b1a36243b3849f11e60d141838e210775092615186fd0eba366c0888d75037e1c0c6bd8083022a044c13d802d049215042b08d8705a635f412882cf0b3616cc6c68d89080e127c6d742d3837e09ec080802f04160c1c3f08cf903261004388849b1b1240441e8859b04990b3e12885b11c6909260138021004a035415186fd0eba366c0888d75037e1c0c6bd811502260404017802d0c123e341248d891ec209447be8d7d09363dca124c02f0eba3e346cd81111aea020c13d81bf0e0635ec0318113022a009c010802501aa182436f871f05461d1c37e8101005a33045d582510c1e35f434b86a304160c1c6b882490caa1c6c0c982d3059e142c2e384a09757018c2cd84770caa16c45d54f8d8eba366c0888d75010609ec0df87031af6018c0178113022a009c010802501aa1824370876705461bf4080802d1b1a3e346c4849f11e60c1c6be82510b62166c32a83bb068a11e46c34f8d9aea3d847b5c4b107a13d86031859b0b662eae92a8d7c8c1318246c684070806361c6c4889197562242304c4751b0e0fec6c5860908023622304c609086e484471ac4770ca90a8e3ae8d9b022235d40df87031af6018c0418115022609ec01780b71ec2363415183fb0e5711d46c342a3805e044c08a875d022235d40df808304f61c0c6bd80631b3602dc0138021004a0fdc06a8f611b1a1cac38a802d1b160b6c82d8d771afe0cd415186111c6a361c2008d890c12150467c8cfb1af91826304860d0b5e1a8c32a4f61880e361c71ac561182d366e0108027004a035c05380d50826362a3aec1111aea1c0c6bd8021004e00946c88d9b01ae029c06a8d8b081e10442068d871b1a362424f875c9c43166c1288d7c8ebb47ac3ae87ca9b3736440888d75037e1c0c6bd8063010609ec7108dff016e401c3be875b1b36361c2a4906506f9366e0888d75037e00bc23a8d8d0d32366c88d8d8a9c4319e42a08d91022235d40df87031af60454089827b005a195428d82511afa1f846ffc1130222102c2048d8d1f22361a381ce130e05374e2af85650ca936868ef83ba8ebf19e432a85510ebd35a6010802701ee41fa381c02d047509ee13d826b005a08ec13d8d691b2209fc3814d699ad2104c20e84a89ad309ec1358021004e00b401280d5239a08f213dcd7b04f6360c13a8d7d005a3e6268bc27d1b2200942099054975710642d791e896f3071c5f282e31b05276e018801d070a03041d488379eda3362415c2b7226a451a40ac3ff081210146c58d871b12023c3db406f8d2e35dc0db82cd017235fc012806f02b603fc6c082e11b064b747e647fb820206548df400b83861b1c03080a720d235f4361800b0dae09ec1388d7b1afe205466c91fd0ac604ee1c98d868003070c03080a70002000c01d813b1af23fe48fc83931b0e158c6c883ff04fe401a3fbcd83038635cc0dc8b788e870ae408a92be8e0b10740128287215e006403c46f782ba018c04381bb07fa13f4053802504de1b8468b86b50f023f2c6ba424189361342103cd7b040e361c0118719203e1d8412044a99b160ab61c78d868483102413e854902a6018c56a837d1b0a003c02682411b1a06cc5bd424182f635dc0dd900701ae3db2119c17b1aee03f403e8153036636340dd802500ce4d941118d91081644f46c290a11af218a42a082331af6081c13e83891b0e1edc7b0828509e208c46c187150d32447a119c6290559088e143902483673efc99f80e381c6007c7af819b868e3614073c39b1b15038e20d929501c635ec2ac8d8f074e039c6c54141804a09ac139819a81cf363c1ef8067004a03dc7df8fff260641ac8da85271c69038e94a817b1aee038c6c581410366363c2a98d9104fa039a0d9c14101c6362c20d817b1aee00941ef80e704d609bc0cdd0af1afd039e94a854108ea35cc0db80e71b06029c3f092ef1afa12a46ba414181c6362c0bd8d7708ea35cc0db92950a82009405a83ff1b22039c6c186a7052634fc86340e785a21fec11940e382f635dc20d84751ae606dc94a854100ce009407b80c91b221b946d08d8f1b060f7c16880d502820a343798d7d01c33f5443940c982f635dc6b981b7044500960648cd9004a362c05e913b07363612064c02520a5029e07180e7048100960128d8f014e33647df83a11b0900960538cd902f635dc0128d7b01c235fc13780e5014e336405e9005004a35ec3828d8d033606cc041800b1aea07440e98d731b06032416886f68e0b1c140ec8d728e0b07546ba81db1b0600946bd82d1207a1bde37886f68337101c0cd8d868def360c0128d7b014e336485087f71af106ce0538cd9004a35ec03181b3016e3e1438286f71ae51c1605e8b688def029c66c817b1aee00946bd80c9237e074c90a8d82819306cc09e40a78192360c0e681d703a635dc6b991bf014e09de7c287ae814f029c6c780c91b06076c6c681d3039a35dc06f86f71b0e066c6ba8083004a35ec03181b304ee02da0cdc40b080636440cd8d8884ef00946bd80cf04de09da37bc0c91b06074c6ba808303b636340eb8d730dee)) (q (ReplayFast.packedGroup 6 0x318a103c0131ae6081c6c68261059f0ea466c426182f6038c0ae8d76840f029c01783850a82114c0098d7304f604040e283fd1fee020c64f8d751af6045c6e94193a612363a09fc0131ae604048e5813e8223004c6b98101005e04441418285050235ec6c18d7d070a150439e81138de221ca088c0131ae609ec080802f0042009c01280d50f6e42bc06b80f91b1633646bb815b036e1cb40418d75022e04641d58f831b1d02de04280131ae609ec0808027005a00940e181111afe044c6bd8283016e41ac85780f919b235dc0ad81930e5a20546c885630479064e141802d26d102de0888d7f022635ec14180131ae6070c042806104f600b41fb841b082a107405b86df1b1a36246c887470efe168c4788699059a179c2a082428227004c6b981c3010a018413d82d102260fdc20d841d016e36346c8874711e1044e0098d7305a2082c0888d7f03860214030827b02020084013802502261c743a29007049a0c8c2ef8d91050e1c1406a8cd901f235dc0ad87168223004c6b981c3010a018413d8101032636240888d7b05a2044c3a29007063e0fe42018d771b1634146c64111822235d408c8117002635cc0e18061005a374c10380d307ee106c20e824323de36346c882cd0e9223c2103c1111aea045c08c8dd3096d064e0888d750232045c0178415032635ec6e983848327004c6b9810105a241dc38a8f850e79044e7fc81428223004c6b981c30626091408081870222064c24d8113040e36247c7859b2099081e08080131ae6070c088819304f6021424d81131af60b441058ff711da0ecc3a64113810a09ec0098d73038601841228187040e02dc7c291ef0efe00b40898d9104c215042af85592382363c6c486170b46178a130c0131ae6070c124c27b020200b47fb822f859a08fa089c2910ac6044a103c013005a081c68982b9250d081e6c8840b080a36346c491c10ca23e42088c0131ae6070c122808500c209ec01786fb0dfa3fe405b83f7022235ec10383850522318a103c3f7002635cc0808021004e00b401280d50226158c6c883ff1b160b6c6b48d770f5e3362089c243059a23b2088c6fb203e082c011c2d1045d004e13d8101005e044408981151aea020c12482cf002636441438293051a0a446bf8d831afa35ec154830700c6008c6c384751b1a22446c488f308063faa011c24900263644143829302220a346ba8d831afa0c1c00d80bf052235ec13080231b02082c13d82310a8e363c1038cd9005a08ac29a838d1b09081e0b98074804709240098d91052235ec03181111aea0a4c6c1828d1afa0c1c10582871afe0aa416780d3010609ec080802f0e22407c80886f9200e09340c984010b36081a009c249002635fc14082831afa35ec25087110046150467c402389421c4412480131afe0a0c6bd82811afa082c26b80231b0d135e12480d3096f00bc1c244a1822235d412480131afe0a146c182811afa0c1c1418d7b04160b3c069827b020200bc80886f9049a064c2cd85a3040f126c1e88d8880270454089802d002635ec1038d871ba6053411f4207802635ec1038cd91b02044c08a802d05ca1d7c11f4207849202fc00d8b2280270aa4167824901a604446ba8083005e081c6c6840b002633642508d8721ce0aa405f90df22611286154854921be368c6bc4013859e018c0888d75010609ec803875b0dbe3f542508d870a92008c009837c894309240698115022600bc1ddcf8305470eb46c74207840e10243954207845a018c15482cf0492034c0888d7501060454089827b005e006c36f86b71faa0eec6c182a319b205ec6bb8d310c2e18646c78d8b21423d5c6bc8f83040d0eee1458d7d0416008c39542cf822235d40e081b51b1a35dc0bd8cd9054711d41cb8d86849304446ba84a11b0e09240e084751b1909260138021004a0a8c06a83bb1aee0b6c1678d91244235fc1ff80d70492360c3818d7b022235d404184d71a010eee1678d911bfe04446ba81b509ae0b3c6c880270042009415180d501ae1c0c6bd8063010609ec01686df0efe0eec3f084b689af12846c382a3005e439a1ddc1111aea06d415184a11b0e00bc34b90e70e0635ec0888d75010609ec0138021004a0a8c06a80d704920eec6c144a1859e36440138021004a0a8c06a80d70492360c3818d7b022235d413d85490812128225bcd7d23be179a167c0250492360c167814d0665128625081b51cbe35da250c0831fea0b3464743bb9a7e3fd2167c0270042009415180d501ae09246c187031af6018c0888d7501060454089827b005e1a5c35286a70caa36340e082cf1b12100c24f80b70efa135a167c5af1ed50a8e3818d7b07760a8c6be81111aea04542508d870836105420e8d8d096e36246c881c1093e168c1678aa689432dec1dd82a31afa0fdc06082491b061c0c6bd81111aea09ec013840f213e10446c38d911b1a15240e087e087771c0c0888115014e366c6c5840f082210346c384b7177635d40538d8b081a36242088d8d093e103c6c8817b1aee03946bf83bb046615aa1ddcd7b014e362c2078d870a922a92151c2491b060a8c6c082e317c90a8e1518415081a12a2169cfdf0bc50a8e0888d75010609ec1fb87031af6018c3708767054600b412882cf9b1236441fb808304f6018c37087670dbe1dfc2cd917b059e127c6c6841b0822) (ReplayFast.packedGroup 6 0x4c05983f7004a13bc052867d089e35d442c8fb90de61d248538d7d04a216c48ff82dd1b0102a66c1833519b2004c0ad80a9016a07746738d8f1af2155414f8f3b1cc9028e6bb8cd90042028c6bd40a58ade36242008d870ac622cc11e40a3804a1a9c0098dcd066500863d68e25059a0c7a009c291052635ec7128d82801f00940138021005e004c6b980b71b0e0eec6ba81170232003c1fb8409080e10041fd8d911b1a36246c584ab07a20f242d786550d463d742b78d77085a0a44143829302ba35ec6bf8d830366389466c400f877635d40098d7304f604040108027004a003c6c680a501463644304841f01aa03846c582db210a03dc6bb8d7f19b2056c15040e1816e0ab2051c0b71b0e044c6bd8549001e363405280a3002635cc13d8021004e12840db8d7702f6269c8dd8cd8814b044c6bd80b71b0e004c6b9827b049202941788d910a9208d46c1828b1afa0e3c67c8d8b0e321d848f58ad51b123d546c240a581a6044c6bd800f1b1a02dc6c380131ae6040405280a70552362c6bf8201050e0a040a18d911afa1bcc2a480e085e3044c6bd80131ae609ec0808293051a360c6be81c305a241ea124c1131af6003c6c683bb1aea004c6b9827b020212ac6c4808704920bc46c882931b06070c83342f184920eec6ba800f1b1a12ac6c4849b022635ec05b8d87002635cc13d8549046a1d646c185a3051635f2124c0d3001e36340098d730202029405382a91b1635fc10082870502050c6c88d7d0dda1d8c1784113822635dc0bd8cd904920eec6ba8119022e02dc3af8d868227044c1448d7d010a09ec1418d7f0552004c6b98061051e360c0e190071ff2040400d86b50f5e054c03d8cd885e30eec6ba80b71b0e126c25587cd1b11092608982831afe0aa40098d73051e360c0e182891afa0214124411382260eec6ba8119016e361c017801b0042009c016823b047a49742a882238722363a089c00f1b1a028c0098d730042009c0128d8b134e10446bb80d5036e03dc66c815b001e36341dd8d75016e361c0098d7304f6040435a8087071a36246c284ab1ea9028e0108027004a035c05380d50822362a007c02d014635ec089828f26d2028c6bd8113051e004c6b981c5016e361c1dd8d750232045c13d8101005a4bfc37a876104463fdc0428087001e35f46c4837d0a82181c12185b505e21952111c02d0445044e0518d7b005a044c19882a91afe0a0c111c2230a8208f2198cd83066202dc6c38101002635cc08992ff0dea1d847fc80a31af607141dd8d75022e018413d802d1fee41a40078d7d06fa0a242a0919104850cc605b8d870202004c6b9811325fe1bd43b08ff9014635ec0e2806104f60cc47fb906920010cc61dd8d7502320aa46bf8283267615041114113814635ec1668013016e13341dd8d75023200b4711823e8147004c6b9811305a2028c6c14113896e35fc05b8d870d4a36442a48113002635cc0e2827b0202088c64f8ff68147028c6bb84b71afe02dc6c386a51b22152408984cd077635d40098d7304f6040400d8025059a36048d683311afa403c04283b301ae037c41b43b3838a489c35a40a3896e35fc05b8d870d4a36442a48113002635cc0e2827b004a0ecc0518c9f046a0b3419143b3896e35fc05b8d870d4a36442a48113002635cc01286fd0766088a089c0131ae6040414082851afa360c168811325fd1bf625b8d7f002635cc0e2827b0202009489586b48d4b12dc6bf80131ae6071413d8101004a0a1c6cd86091fee0ece16683b28c1300b40428087108a35f225bc0131ae6071413d810100360aa425b8cd90d4a3644304908f0d69182601686088d4b0aa40098d73038a02dc6c3827b0a92128225bc2a9002635cc0e280b71b0e09ec01684a10a92364425b8609810a021c6be8d8909af0a3467d44b7802635cc13d81c50202472c35a44a1a2a24c6c1be43bb8026061c96580b708a612021d9c2d106470ca46c14223816e361c0098d7302020084013802501ae029c06a8d8b082210346c687c91b1104fe14781119b9a08ea05bc32319b2004c6b9802f016e07140de8d8d1aea106c08b8119077502de0098d73022202dc6bd82d11b06088c09f8541059a09ec0128329050a0a2c6bf8d7d05521f8205bc223027e044416680131ae6018401685630ab240cc996823b1b22363c6bf8d7d051e185c1548d83038602dc8f783150d6e4cca191c323002600bc00d80e31eda03047c4845308fd088e00d822319b212846c1908f0765128609f8111059a004c6b9802d05a235ec2b1932d18c608ea1d9c22319b20fdc09f8021004e00941d980d523860a4c63143b381ee038c6c583fd1b190c8e00d908e8447004c8e580a9016604fc2a080131ae609ec080822302790c7e8608d82840f360c8e18d7c8403004c6b98021004e0094100413f805e04fc1c24201a1ee03f46c1906b05a235ea09fc111059a004c6b9827b0202006c01680d301820fdc20d8415081e090c6c68d891b1635ec0e28087014e0b446c18d810d6a054c03a820119b2056c6bb41118222106c6c680131ae60fdc0e2840f1b16029c080827b082a36240438ff68223006c1038d8b02223d7c66c4111822235fc154802f070a1504009827b239604fc111cf8525e235ec2ac82a28223081c6c5802f070a00840138025022203f43db822320e6))) (q (q (ReplayFast.packedGroup 6 0x46941a98d890b7e168c0f58c8923ca336c6c041eb83d635f2102c2311b4a31420f5cd7904b228e20bdc2bd209d03a6074822f1b0d03a60748d8b00d6009420780d500560f7c6c78559223503a603c8cd904f60ab42ac8248814f01e466c8d7f01d2363c11182051b16029c6bd82830ab20a7a053c2051b1635fc111806d004a094c05383ff07f236446c48287011e0352053cd7f01d2363c05390ff1b21029e6bf817b046635f413a82051b16029c03c8cd900be07ac0429007203e21cc370878104a6088c03680250482362404780d5050a360c1688d7308ea389c6c642419afe05ec1198d7d04ea08146c580a700f2336402f81eb010a401c80f88730dbe1c7c370874b041609042d182850bce093418e8d8283d736040f58d7e84a708cc6be827500f233646c082051b16029c6bf822302f6017c06983f70836105420e8d8d1b1236441208b79038a35ca120c5a3010a1b843a582d2846706cc6bf42059afe03a4102423187ce10fa117c0791775088e07484a9040b47646c741eba1da1fda0bdc0e91b1e05ec8ec8d8a83670a04152419ba2d635da0bdc0e91b1e43fc6c8817b1af615246c3854100f233641cf8d8525523d8a0bdc541004a0a0c954920881d301e41d68cd881cf054c0a840a99f7208f203cc0a91b0e01e46c780e701d2362a054c0a901ee039c6c540a9815236443828d7f083a01e46c783df02f635dc033802501aa09ac148828d052635ec6be8d830416066c2a08231203e1ca446c9130833705ec6bb80a91b220a4c6c181b9051a35f404287051afe01e46c782911af6018c13582a90e1a362c30d8d310e521c9480f86d720ee0ff416881419b1a11d46b940a980f2363c05485410a8a150c6bd8d87028235e48f680bf027d050603c8d8f0152150c6c385451af615040a080bf1c5a08f20a0c0791b1e02a42a085431b0e15146bd813f9eda46cc41f40e384e6401a054c0e31b1601e46c780a91b0e03a67df838b1b09038e0548d8700f2088a054c0a901c635fc0bd8d77083636342078d8b09f203a42828ab081d310546c4840f1b16030403c8d8f1ede44ec29383ef239e46d454240e3815210546c4808702f635dc20d8d8d0376103c6c584f900f2363c30a80a707ee03042ea829704e618bc424842b2276473a054c0791b1e0f7c01280a91af6038c6bf80f520d5038e0548d7b1caa05ec6bb80e31b1a04fc6c181b9066a05046c583ff01d1050607b807d02a606ca074c0791b1e185c14b85d51b1618bc425884901d1038e03c8d8f0c2e0f7c0a0817b1aee038c09f8d8281c7102c34c8d310bca1d5c39240a980f2363c1ef814102f635dc0548d8d0376066c6c181eb1afe0aa430b80e31a6107ae0548d8d0336360c34c817b1aee06ec20580791b1e0f7c0a08067004a03d48398d7d19f21f8438a8719014e1df43a58d8b0bca184422084f109a9066e20580791b1e0f7c0bd8d77004a094c6bf8285215d02a603c8d8f07be05040bd8d77004a02a405981b9036a360c6ba8ad71b2502a603c8d8f07be05040548d7f0552185c071819b04c235ca071c06300f2363c1ef8067001e1ca4392901f229e08c46588d89040a35e41a7804b006502a603c8d8f07be0504033802501ea41cc8578d7d050a33e46c187150efa038c1688d811ae605cc05440e399f21c443b180f5001e009411980e31f1608ba071ccf90e224044105817b1aee0c5c12685df0fc207ac0714233801e0094389822f9aea3ef424d84ab1b1210146dc87d0833705ec6bb800f1a62360c6c081731fd1039e03c80c9874e363a03cc079019236440738d8703361b92073c07916f5032603c8d8b055a01e46c583ff019235fc76e80a702f635dc1198d73036e36040738d7b045e021404380831afa36246ba91a50a82327c11a80cd1b0508be1198d73045e09846c6422f80f2362c05383ff046635cc03080c91afe3b740bd8d77036e1b843c08d8101ce35ec30c84f908560f4c1178d8904823da2117c0c91afe01e46c582331ae605ec37b8d7681cf01e46c5855921d6336c4ed835323ca08fa064d13d1b0a039c03cc0c91afe44f403c933e819308bc2b980e11b2208cc07b90051eda007c87580c8845f3b74154857301c236441198d7302f635dc07b90050366363420581b71b0e3d7c00e804d247a361456a83411af60df42a0822f1c9108ce1508d8b01ee2da203cc40f046620fc03c42ab88320a1c85742a1801e00941508d871b0205cc88a815100f6030423882df003e3e0a150c3871b0a013484a8d80853f092413dc3ab1b1d09264ed86da8403080417782cd1afe0aa400780251b9a09246c082e505ce0b746b98fdb0ff647ea124cd831afa022c6ba8307104d08060ad8f6683bb0b84194414b9ae6070c6844143872e0e8c0a541139eca3612064c0c91af5044628a853c81c3044407b8cd901c2363a088cd8f02223d7c89d801f1b0a1b946d8411199b2038620983a3072e361487e8d86816f0d1c37240a9801e00940a88475059a363434c87cb1f16126c05140a585060442051cfbd1ae900860dd91e6802735dc66c801300420aac6bf401380de0094009828720b501be0078029003200ac04783df1b12363c2008d870aa63062010c06b004235ea009cd7719b235fc00983f7004a03540108d7b0146360c054806f014a45645b3860c814b0b346bb833519b2) (ReplayFast.packedGroup 6 0x3f0c6bc870f2525002e03c8cd90022000c0058004800301e466c801100060014000800b9afe03fc139800f1b2203a46c34001802635ec00180211ae600140008d83001635f43878d79041a0292005c0011b06004c6bd82151f31000600280fd1b16004c6bd80211ae601e466c80111aee056c00180b50162035c13f80011b2201cc361800b2439004e009800304de0a9c6bf401380f23364002800304fa364405d8d171b1609bc6bf862504f5004601d8004801f000c1388d8304da35f41398d9104de35ec6e68f428007001401d800f00f200d400280ff002236246bb80131b0e00846b98cd9004a35ec00186c30dd63fb48d2854121e61eba008c0211ae601e420284030021000e6bb80251af600846b9807919b2056c01a800501fe008c00780131b0e035c039803d000636147b2854104ee4bc2012c023000a02fc6f380211ae601e466c815b006a35fc011800501ae02fc01290590d961adc0368d7d11b20c8a036c6cb0d6e1b0c3ab80351afe008c00780131b0e001479d8f430a8215646c88d8f0c2e34c46c18fc50c0e1a5c2cd85e08047003c16680231af602cc0108d73000a035c03c8cd923961c5a011c00500f233640368d8b05b603f46bb8ced0401004e0108d73000a01e41fd8409080e362c16d80119b22004c6c6400f802235ec0078005017e00940ee8d808023008403c8cd92396003c0118011000a00846b981b71aee00ee03682da802300446bf80211ae601e46b68cd8804700846b9800501ae01e466c8085010602ac6be8d75019a1c5a008c00f004235cc00280d700f2336407c8d77036e1c5c1668011010a020c6d54011804235cc00280f91aee06dc06b807919b2017c69c400f800a035c03c8cd900be00846b98d8303860324803901f1ff2003c6bd82d10046004439e400f814e01e466c800f007635e41068005014702fc11d400f814e00846b98d83038601e466c805f000a035c06486d70d8600f46c2800f004a3f248b58d7701460b6a01ec07919b200f400280d700f233640078025073e01cc16d819a8193029c0108d731b0603246bd82d1104103269b580a7814e360a051c07919b2001406080a2814f029c0418d75001e00940ca40a7859a00846b981c3000a035c03c8cd900be401c7fc806d004235cc002807919b2003c01282db1aee40a483a40a39cbe361c1d5819280df08348274035806a0012010c005004200d607e806e804301e466c822f1b0e11c423c80210d86414c00280d7017602e403c8cd9001e03ec6bb816720b201cc0a18d79006a0e047d540219afe028c6bd826f00f2336400280d70752362c16d80211aee050c38581670a824bc2010c779045e361c23a8d8d1afe028c6bd826f00f2336400280d700be03ec6bb8167037613dc01081f31b12360419a8d8305c63f1434b84d509a6102c24d8d91234a17ec7c740a3801e00940518e1302a1028e00280bf02922f5c6c3847108f2063a002c00500df362c036c079059d0016037822f1b0e01b405380c91af609bc03c8cd905520094207800501c20f7c06a828d1afa028c3f08541074a044a051c005045e361c036840f004a03841ef80d505260502002c22f1b0e103c036807919b2029c0648d7b055200940028141238635f407385411eca361401e80a30eca1b1c80f8073027241da051c22f1b0e103c0738541070a0cfc09d8d891b22009403680050282470c6be85a300de003c68f83b709360f4c867814b1b1a0704051414b88ea13fc91540e7827636246c8822f1b0e103c012806d000a05048e18d7d0b4603246bd820b00de029c137800f19f21c4438c90110ec61d2c12685e30c2210fc1e983b909360634051400582763624043822f1b0e103c037806d014e03246bd826f0552009407387e1000a081a073c07919b215040a1400580de029c0648d7b04de01e466c82a900be003c0128fd11fea001416682d11f92039c6b941419b06070c0e38140827708bc6c391a50a820324012822f1b0e01b47fe80a7052e364409d82951b060d3c047840f00de35ec137807919b20aa40078f89046a35cc238847523e21ac40198035054604ec6c1822f1b0e01bc05382a9019235ec13782351ae611d46c68699038e11c41a7840f00f2336402f8f830296215c7e4414b801e00940a9815105be360209dc22f1b0e103c036807919b200948e191a5040a0e8c6c2406f845e361c09d8d8b00de088c6c88405064104ee0f58d8d014e03246bd826f055201e466c813b0296360c1178d8700da0ffc1fc8d911b12023c87a4223804a08bc6c3806d00de36442028d891ffa0fdc05380c91af609bc154807919b204ec0a58d832386318a037c1eb1b1a029c0648d7b04de0aa403c8cd90276052c6c1822f1b0e01b403790f483d7029c0648d7b04de0aa403c8cd90276052c6c1822f1b0e01b401283fd0816100c6c58d911b120a4c7fe413b845e361c03c8cd908ea36341fe840b1b1636441d680e082730b34007802502a604e471740e987320382064c07919b207ac6c5813b03d6362c07480d300f233640649309213503260f580c91b1507ae07482891afa0a446c880a7055201e466c81eb1b1e185c1118d790e4e166c2d18d8918a2330a111c1eb1b1e083403c8cd901d20314035800f074a361402c8033068e418a0f5c0e9051235f41488d91014e08bc6c385592236)) (q (ReplayFast.packedGroup 6 0xa744bc47ab898e0d7c97147a7a3ca4b423cfc2b120a10f765d78c1d062a2fb2137cd9904de36741ee8e528f032b3c51e829d14f51de6851866f0cda44648c584471a5a0c047b182a88edf1bdc23f41cf8a12073c28047618a2a17f416e475f8d5a140c1a085008ebb130c84c475b887218c23acc6890d1e2fc2362c5af0d8a01ca3abc657206104fe8758559006204fc05f823c8ddf3de492746a38dde1a8c4e246ff8dfe3de2051c0a31ed91d36227847e8e933c649868ec28e8f30a426484c713c90bc65e0800080e700e406f816100e50bbe17882ee81df10cc31983f101de1cf23a2cf331cd51cf61f8820307d91cde39b8c450ba62d3a39bc5d10b9e2c82396c5d10e57173c516472988424b7a393d33d0c9e4612392c1d503311c7e18a87370d49179e33a83470bce0e1238ecfad0f791c6e0798ffe8e33006499c4717862e1c12131c67509c21ab4970826289470c542514715862a45a2389c4e310fd1c4654f848d15a51c3e67b815f1be51c2e0ae8cea865f0cbc1428f0c865b103c196470586721dbc817411b829a046a381c9b7097e2ee237fd295246d1bf67bd851306ca496c20e46f78a0605c40e586d68bfb17f48a244a38992062c22284a306191bd67b4835509011bc606292670de11bce02c90a88ddf1a8c37746dfa37242ea351c6a30dbe275a378c67d1fde223a36fc31d13511b6e06c91108daf38240fc85028d8f153c7b146038c06462a361c4c51f2d1a9618a830c8d470c5c18a89b48c8319bc227929b09b23812317c1e92521189670792f71c610b3e22782ce8c3f2fec26484c1139918762198632859f0b3c257461b89b2410a30ac44f09d2231c33a8e04859f113c16791aa8c1322f44604603a536136477846018b0a284a2f7c30d06160fec3788cf88bcf13ac81c45e5863a1a7a097c129025e00ca0f8c1b503e117862e6829a868303ec1a041938afa064a25bc5890ff106fe25b8734812b06fc04a43b588020ed2175c0fd05d501be278806e81c319e407045df81ea37ba155c08f0555175e33c931c8b6b056498345af833e4c022d3c675269d14ee2238e688a4f0ac490d45058d123e1a27cc10321ad135615c927689a7170c620441f883e233225bcfe31bf512a633e921887c3130c1f044a18a2e459a15bc2b7228d11f62c28ef688af03b404e44558dfe3cbc69d4435888e436220ec0551f5507c606d81f087f706f499b4231881a08c21f7c64b11c50f8e1f18397071e0e246b243e387c60e8c1cd8d6a87c73cac1d48d608777484c78543b38d1e39f21c5c4e911963cdc8b842db8bb60b6a1bec5d50fa9087e11b821e86d3195c7274343a34e31448b843418826003a156c2ad08c50cfe1b390be866b382c68743318892315486443239c1210fc280417f8a123efc0bf432186de0dd402983f0863f324c0c58a2284b73b6c6ee825b1dd50bc61788cb50bba32e2178c5d90bb632ca177ccb7197e175c65e42eb882644ba173c67909010b862e185d116190b7e89984b285bb16f42db828d0c190b6e3cf861c85a7475c319426184c2224c6ca42d18892136494d913706920b3e89f847c855b1404744850285531204084924c854b232c92180b7234d02a617b82f9051e02a2151ceb1060e3ada150c2b125390a7e66590b085071a3c15787aa8503113c8bc427d8d1210d2011c0230c9e4caa13dcf9b0c5509de0b190d084eb058c86142138b86084a138c6010d51000e202800284df366472542618122224c71982651c79094e048825b1b91093600e802d0269092605f9126848300b4018918d20de0dd211ac05721c508ce02990e2845f1a3c3c14223a1721ab20ffc1cd237a07fa10ac0b9018607fa105c5730a7215d2103c6b30c8214a2102c10f1d9d080626f8507081e120a0f9c5a7111a0c2a0f5c537220e145c77a41dd85624b0491f41c788ae11547a841c38bd619d4355419b8afa160c55d41938af22afa0c7c031049e0954146837a831b350c772839f1dc5052e016801b0455050e2f586aa82830c540f19168827717bc877413986d211a2089c6411e9103fe15882ff025a0b2a074c2b105fe45fa052caa100df0294037905c81cf02ec11c80e385620bfc8bf9351065d038628e83810acd033602a804b0305032626585cb0d6502ee15882ff1f6d01be03780a4816b0b7411b926f209d02c67808ed9060e39ba055c2b1263d029e162918a814b197c556406f814e02ac05285f100de02c463d85c10baa18ec05a861f0f421e3c2d38bd3048e2cca05acb33053a3002059c3f507e20d241e840b18c02180c33180b111ae23545cb84e1221e0c9c05940b18c02180c33180b116ee443c2708327115e22b4059ce0901a902c62e085d5224a108430e87a70eaa443c83c8262814b029c3308c79190e19845ea910f0626156c62b863f0cae0292055c0a70cc218fc32b858700de17c463c8c870ab6443c62b831317aa0296052887d1669029e2fd86611549029626489fa80df0bac63e4005800a37546e082591b9d01ae035806e80f3342c423406d888e4cf201ec5d307c500ee2ea92fc806b457c29d4025848e396a011c3c30b7900864f984c9098a3182009d01707e50046328864905e9003e14991da801703940714005800a3b5412f8ea4800b099412d8e9e80070d0c8e2400180020b340098d7b004235cc00180050016) (ReplayFast.packedGroup 6 0x159e240904517a6137c3e44485a20e4402240c67d0866120205ac67d07be15cc85f8f7b0a2617d425485d70702114405a848505624b1c8c844a99ef615cc254863320262e5c85f80590cfa144c2b383df18f222448a480ee895315cc28985f50cfa159c1ef843308720d2c63c80d5070212a2643c5151a2111a6327851908d117b62f68a168beb19ec2fa82390ad131f67f08489235d12061a586ff090214dc1a38c7898f719f496a496b921e078c0f4896a98f314dc8748538815702ac5f24c45893231125f2c49317c931a690f8fb0980319446004c6387be15cc29f853906da22b262bd2611f6931162bf89249883042440a4c2986ce46a499e4c018a320bf493091f90c592fee40a85170541223629f83631119094e964836704a614dc28c812e8dff145c37f4bf1886e10bc06a4be58afe2ac2055c2e707be02aa5ebc513054109c633b832704e12f562e283b11fe52f4e81a84331e6a03ba173c2e708f91dd62e283b103161dd25e0c031003e08aa5ddc4cb18452ee622384848b7747f429185b8843b08742dd4bab830206140248f5e8acf17cc1c18566972f17a431549e98a3e27a25bdc4490ca911a61f68468969311344574b2385ea05cc17e49e98c9e147423283ed82662c8a119c3ed04660fc22aec5630905107e4de833d13d10b9e59a83df0aba2de45bd85f1088e0ac45a482e7083e466c8ff8e6902561cfa5a4c44716912dee5bc857301c20f7c29d918b02561cfc3e880328abb19ec59a857316ce2de41b9851d0bae0e048b782ed0fe10dce29d837285cf158c2ae82e7029e0bb48ff90228e2319fc3884b798b0a123454a4b6787be15cc5b34b699f3e14225b3c433169f410c169918086e70dcc88c4b498ac23b5a5a0c68f21392cd633f813e8ebf13843af4b23825600ca590c64f0ad12bce11b8b8e95af1a244424ad58d121a2c6554abb911e1e9a553cced26852a965e584c9140927ee7658fd7248d055622888cc8247055409142ad888e0ab48c549db89b21d3234fd01f19f10c3618e8f3f203a1a7c26689db061927ce19a871f099a276e0c387ec939b133c19a49a7831612fc47848f3a65a493a478c7c1203a1e6a476d1f104a9238e32c87888f2f091c3cb48d9898a1d5a24ec49d1d99235e22388cc91ab1134232475f8ebe1aa2358c1310fcd19ce2a6920289d719cc2fd86b089cf030406881f884e3139c35642178cea13ac1384007800e085a233c00708cd051600381448ebf001c3af47a7800e1e9a097c007025d1bf600386fc8de3001c3784341800e0d02169c00705a502ae00380aa838f001c0e34241800e090205ac0070169081600382048e7f001c39f48cd800e4902465c00724fd077600381dc8277001c09d48c1800e3ff245ec007209d05ee003817a9167001c94c400f800e003a457c00724b922b600391729153001c9744893800e377a2fbc0070bed149e00385269123001c95c42a1800e0a8215ac007056910b6003842c911f001c933488d800e41ba43fc00720e521ce00391c290e3001c8ac485b800e43d242cc00721ed20560038f5081ab001c06a4033800e00ca226c00708991ca6003866b10290c8e82e84e1224a104c19146219b6e18840ef872890a30a2c0a147e18cee1f82423d2b70c59211639e8845013503b621990430a120ef4076908b0e7a211600f8f7c907f146c96c4837848a16e2413c0532115206e33187568b7f146c2fd85be902b13843af905c8ff70284736805102211fe61a584ae8fef165c29c47e1800e1374441875f09ba1aa201dc24500751f5626e850286c30d8423147d1846e49223e6c0fd20d51f2e670815f04c11f261a591928f7b0bf432984808f6f126c0c846998ca611a22efc3151da63cf219ec68d25d50a7e14f833c8adb0c5419c4565897e08ba27ad2170c9e45e221ac13123351076560857915910cce328864d0ca615b4911885a84b716dc2de828d2669094e1b38eae8487172c6cf420d8c5618b41068f9a842f496c230841c841b02fc069843d2081080628c820d0a7105e6193910a82eb05d40d281a11c1905d6000819f1b7505160458e50812b068404a413f827e161440d8abe827f214456740a3882a4052033c13f009601341a380671eda01ec06081790f6e0e12033c347009a019c0518175040208dc7b6807b0172051401942018bbe028c0ba8347009a04fc02580670aca1edc03a80bd216505d60268347070a11e423880d3018201d40a48fb90485028e0268347027e012c03380a30bbe31243de8f3b252a0e147ac91a5217a4a2406380d301a2090c01682170432090421a85bf088e3c1423f83330cde462c0ba820104a60d9c2ba80b11e2e3c0478c88a90d322faa129c04704a6096c5a08b4715be2bcc5a493131689096e753825b19320bbc2bf8c9684a713d473d88bb04a6372412c8dbc8f7b312405185df009a04fc02580670acb0d1c25385650ac6111c3db81291f7200cc950808d01120f7c45c8005115221c23dbd18b094f48e41ba40a3809a3db41a3804d00ce02e40609267070a08dc2af87a68097019c025820d1eda028c05c80bf23da129c09f855f0f6e0d1c96847b7809614dc11544a780ce012c10680a31eda02e43db804b041a028c0a49020882f042c9184355894e105c1aa45a58bb216923dbc67d090248dc32987a68f5f196432d8c688f5b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253219ec2ed0cc61a0424e87b285a3198c34582ed0cae12644828c030d021ecc3da844700da242440d833d08c60e2c1688c3f121613ec4de89569213171c2e28930920b126433182ed18061a043d987850e72111c231835922c6252219ec33d137a12fc4aa433d92120cf44824c0389322462485c49312152f1651c8bbd8bbe29925dbcaf917a62f9a5cbca471b6a25ea583c1e5160d2abe28987f0939f0d9415a4311939e2ef45578b97055e0c2c1888c130626061c0c58c03265213745a0c64b0d592246448875692eb156c15684cd1a1e25d2590c5c70b822c3a3c7c5c70b8a2c02326c64d164112a6157845a893b1e3c39c8b0314ae2edc1238b411d9a12741d784a8855319e422382a8901f203c1c68d5295b31a2c2eb878312d3171c2e28ad8927f469c49f494f978a2be24a4c9371c0e2522486c90d12d2253c60441398ca604e237fc5130dfd1d7e33a875e883b11f420e41138c72044a120c02904811f4628f87d0915310cc1fa44b7896e22a2193c517064d1ebe32b87ae910f1a2c44342078cb2081a600c68921011dee02f8fc8807b132c01e41c183821dea293c64f0a4d044e3488112848300741204bff81ca421a5ccc2b11f4528165cc926a921b273c48681ed14092eb67848f0f070e3c525ccc48d09262c9a4a6c48d093225325c6d10f09c21b7c0eb931492eb0bb44ba8a1f175a306c0a08bea86ef41c402b8376969f2e643894a1b8caa41c423092e6916f10cc45b8b4e8c1318242e888ba919b0c64780473b888e462c29d812b1199191e176873b1435116e32b850f1e8e116c3234a1b94362e32509cc671b6a284a4b2c48d0932259228ec51d241d27be62f84c513dd2ff611082c7224214b25edc9c5097e2f6a507cc81097212fc5074b89897e1d5a4d6c9ad099212ec4d749ad971212fc4d64bf3939e131460442b38f761d543dc86bd053a38642f0413985660fb409c82b497e3124c24c892097a70a7419b924724f912761578e07048e0c4424e8bf897330bb42eb8ba31576494457049e1973227f425e89e0973312fc2658c2e93ff456c4ff84cb18712cc651d857b146d2cb66388bd117fe381c5984a1b98da31d45968025179d274e25f8b98938326cc50d89a313a6381c4e04b79945e0a74537423b8522080411d49f993f2132c5bc4a5794ae2ffa5d1cba313de131c4f04ba38992132c61247138e262e8a5e5c98909962a125dfc0ab14a12eee887916520b92ee6720815f1a8d2e8e61384cb13e1182e209860a974313b485a4aa58d1e1a2c53249ed954a2eec4f64b83889e46ac257913f1e6e120a572c56b1e6e2b92590c65324ad2c2e0ed81d709052b96257864b16412b8656289f5098e279a562c4c9099630aa55dcbf30992131c4e3475d8eba2a0c2628980954b132426389de94af295c5814a87950e2b842e18ae4950f171c2e88ba094af2edc0128bfc85c30b848488c0e933f267c8a54a0b899a0cd24ffd15b1411262e6518b290b8e31922ebc5d71706132c4d645d78992131c4d545678bae13242b3482d97962a9462e46018daa20b454942ed8c020bb42424797855e1e5a2bfc98b09962a1a176c57f0c020bb22bfcb670c022f92176c3a7074215fc562868b05d9256660a85c716151a9e35389e3097a27fa353c4cb097e30c2300c9590ae61a9c2c285871416180435c83a70742295c32b8aba8c03295c05586571746329c5f1855b223232bc30082d1134e321255dca8b147637944c7431f863e2fba505c57317721a9c28984e912b2161c32b83a1074e124c5a28c9d18762aec5054bb992b22cd25c2d2711a9e0e6478549598d4e0f7c2b98959217e3dec964836d044e0fb446a4ad5899612fc5c242a9a3160dcc1c082a8955f2c2460782471779256635383df0ae62abc0df85850cae2b5469683a109320e9c5b38937121a37944ac49f993f212f44ef4b979612303c0128bbc96f312fc6164aaf8b0a124c5574abb8d163792353c48d0d4e161c54d4a578d1e1a2c5f347138992131c4f146a796f202ac7bd8227217e01641ef85130cf21a9c32a845311791b5626484c1130d1a76520869c8d4f0f7c2b9846986660e0415a432786c614da173c3271bad083692d813482f325fc52b818b14e102ae17384691692121417380ab0cee11a45a484470ab60f7c2b981790b4e0c94964871304222aec29b86d517f60e14106814d1d2e1a9c6004abb86da14cc55d47138ae619dc5a4855b0a7e14e463183670bce194428c814d1772315c38982fc9693111c289928c91231a3c3458bbe88d311a47ec47c988a631ea389c6a704191b561ef857317e218cc80983f4864b0c942fc86d4825f0d9409744e986ce14da254c4e9228102ae0558713095102d622680b48e270b9c1ef84470a761214231851306ca22ba254c0ab0951175e53f84cb1305159e26389808953161c2468a9a890b161c2bf8ac689034a1451f446985ce144c1ef8573054248e2097c51306da2d2205ac12f08c902ae0558573016a41045b48632816b02ac21982e7084215cc05a92c907be120495a868905da0d642348536890310c421c857307be144c2fa80d508a3111c38942ed8cae15fc51b898b1bca2a1a05ac2e7015602d4176814918890bb633e85730a2612a42eb845105da195205ac2e701560f7c2b980b5090218cc3158485217a159c8af8c8717f5) (ReplayFast.packedGroup 6 0x26ba136c2ed05a20094117826d1a5a098c15986930d160a0c81742b3972213244da4283972e1eca136c22f004a0bb4131826d174a2a1c1b4426d845e098c01282ed0b860da452a425d936212fc5c9422f804a19fc5c5817f9a5a0b42083c699059500961688025020e05fc117893d153213244c6422f82fe00941688ba3086a27820bfc2b3020e009433182d105da0a0c34087b30f761ce43aa817f127a0b84117831104da2f4c5db86471da236d465d8f3d04ba40da188c263056508be33182ed0d021ecc39c89a1045e2be4352818703164a6c59c42e185a205fc19182b282ff198c14182ed0d021ed415980250cae05fc58e86b306d21a3c5f58663163a195c17686810f6a1acc51c868f0f761d543dc86bd17ce1884434417f804a05fc17085d315110b86012866305da1a043da86570d660da43478beb09ca0aca0bfc2b305a20094141817f091a2caa117c657045e2be20bfc13108d610d433182ed0d021eec3aa87b10e5e21a440d894f055e0c540bf83388567041c01282d1056627fc49e89ef0982132450442b3804a041c33182d105da0b8414186810f661eec39c8755127a0acc40d833d17ba2d0c18a83111e790cf62448a9885c3009433182ed05c21a043d987bb0e721d54159881b129e3f8418a8f3d06720cdc0f4825d13410b86012866305da2c345fb8890820f009433182d105da195c14186810f661eec39c8755020e28445a582e117c20c5479e822f0623097419b42e1899212fc63284351905041e01281070cc60a0c17686810f761d543d987390f0a0b4419e831105c2107c5d18a990976132413689fd137e137418a8339066e077c14e90471381107e098846b06b22ef4296433d8cc60bb434087bb0eaa1ec479f87b30e721744610899f194e2be421983150d4a27ec19c818b16b2077c96f8b368623009417682b310350b864d084c9097e2cac21a8b36820f0a0c0128abd0cc60bb434087bb0eaa1ec439787b30e720c44170915709360cf415783150d4a3cf497a833905b236fc0d18107134206442ef86fb20561a7a19ec9bf098a2f72188c2ed0ba2267c5a18af9061707a438a42e18cc60bb434087bb0eaa1ecc39c8bc511290ace3478a648507009453b42078d021ecc3da8785040d09b6331802505da1a043dd87550f621cbc79f87b30e720b440a989bf143e1a8c15786a51e7a4a446d38d0f206e0b6413680e50816400a012c02506160b84141806d0622123433182ed0d021ec479f87b30e722a6c8f082b316590c4614182e100da0c2c331802505da1a043dd87550f661ce4345833d08b60c442e08db509122672188c9c115f6107c5a242e18616198c01282ed0d021ec479f87b30d16329c17083111b6a15b48f0881b04c6127425489c48adb198c17686810f661a2c1858ca7062236d439c89c086230b841688025061634b433182ed0d022a6c159831085c30b44012830b1a5a329c176868b05c21b5440d42e185c215b2159c6750ebe0acc43243118cc61a043dd87550f623cfc3d98739062215b63458de910350c4649889410d4a068c188449d88b21a2c6da8a1323c22852185c663004a0bb434087bb0eaa0a0c168830b00da0c8c19e848d08b726645938af1083f07a42b6433d8cc61a043d987390d1624fa188c3391d42202a185c02505061a2c33182d105da0c8c69682e10eae170c2e388d113150b8633186810f661ce43d8868b105a26e415783150d4a381c22d890522d1009634582d105da34b41708b2106161a2c33182ed0eae1a043d98739062213244ca880d136e1d7c01289d6862322ac3af8a568617198c24e42e185da198c16882831a5a0c8c188861f05c21a2c34087570f66171c39c8aed055e0c2c25b8615083d0c2e2e38aed11762c4c3e1859f06150c463458b030b8e1272170c2d11a5a2404170868b0cc60bb434087570f661ec439c8311067a132422d82af136d16762648902893b187c3ab441f85da171c4ac8e9d16090c8e8c084330c36410c0fb884507790a0e3c782830646242a141c78f05a234b433182ed0cae13944a2849d0d021ecc3da88a1083e198c17686810f761d543d88f3f0f661a2c32b881b1212171c2e28c4f162e3b2c92384450baa17742ce829705062bdc2c4862c9143198c17686810f661ed434586571842206c20fc8a1083e29fa24ec2d11a5a2aec24e494589b22e0a20fc5c5083d0c8e1688d2d06462d3a272c67509ca491488784e121762e348a68b0a92873cdc755493b899612f44e5478f8d160b441768d2d127512763c7849c928327c48f089f4927f171c70389b9103524f60989188927731f44ec881a92632f3c8f08bd09217198c176868b163a1d5a484c2ed235e1d5a482c1a3133105fe16c81df026e05fa481c4bb1395240617686631202187c34589029203198c16881310d160bb4480890385c21d5a480d139232e0d647a38bf287170c9c40a888c85a30b441c5849912850e2e16889630cc60b44176849912a21a043d88f3f12ea124c4b642d189320b441c5848d12790e2e168849905da0e2c036893b0b8a2404265836912050e2e168849905da2504480838b0cbe240e4a2855b17e10e2e2e1868b1e8e1d5c1ac84bf127d0b4634582ed0cc60b4424c838b0d021ecc39c89130b8e381c3ab89050992240a482c7391c0e251a24ec2ed0cc61a2c3ab438b85a2)) (q (ReplayFast.packedGroup 6 0x8a415a43b3870217ec98c430b8c2a31fa0ffc30b004a2b3c18589a1004a07fa185c30b159e0c2c18ac26303ff0a9c51e8ab714a629a44c8878114f6173418a84c503d20ecc66481ff19a50c2e131830b14f2299c55a8a51131e07a418a848522d10c2e30a830b12920c8a185c263061617342bd868f12922e2c242881a9293098c6968949060a07f440c841d0b2a3a124a4c51526be25bc4d8457ba6c2298c52e857b0d1a2522185cb31145625e45138a29061628ca4dfc9bf140212f44f249bf899612fc61949bb83d21c7a4acc1e912b1201654c880514fd21ee9af89450221207e002881e900b296c43d8a9086470c8c25f84c91521128e2518a7a804300945528acd14f628f401085c7100926e67c989dd049d128e5558a9d1322294c2518a68900b2b3454e8a5314d2091c32d8804936b227489c87568f5b0c543529169066e068c3d649b3a1420fd24d8c597220d26b698289468d33052c34c48d78266235a36fd10f2536074c36f48519e7e494a3d1c5cd0f4510b621683f0901f32a42e18e3e85cf19dc17346519e1e3c244078bac856b194415a836b0a791aae3558851028517e682e910f09c217e419481cd208d1aa600e809a828717ac3548142900b20143e049ab9b5237f400049a38d1e1a2c5f446ada21a1ab2355cf4d1f9e1aaa4d0cbbb221e138406890ba8d5b3fa4356499f8332074c0ea86ac840b00cc102810908fd1aa687d86a882af33d47018d2102ae38aa4b7c9451d0d25561788e10929b4d8c00848e791ce25ba498c02b06ea4b5a480c5d1132d09c613884e10dad07b60f68930897718ec480441f8b9217445a94311862212ec62c8955083e13244a644bb8976132425f8b249333274c4d9498d931a17242e88afa80471a940118f3c931b2bd42e68be292931d5c40d866116d512ee4cc84bb133524f649e81e9129124c60f1899c913b22742e685d11821227658785c9161120ce4988833113925d62e785d11631008e1228187004507960f2895903da28324b8d2690eb525be62385d316a125b62e785d1160125a634486c292b719649a9495992a607944ea4957853a178481b92470bb62daa4aac6890b9a0a743c190371375254626685d509e9253e34087b30eae42742e48b5a929b12ec50145d795c2175c55d45b7a34a42f42db426184c2055c67047038d4612fc3818c0717b60c545cd4703929a0c6418e8702929b412c5bb4903a61e24fa406c9031221056e0ad880d1a0505866ae8e8b02c2386a485d1a5043a00c44854699917a0b2a323c6470d3125262e885c91689251e0e781f90a11250e4a18f1b072e355a4a2c36d139d250e1d183891ab117f628d85fd1f2616f24a0c30d0f6124fe49f831d06322ed249fcb61062e2dca49ec5c90ba2268a1f9cefd07e524ee49d8f1d071e3c6a49dc38907363c7a1bfc37f05b924e67948f230732357a2a1cc6f18d6177463b43c18a8a150c763418f8a42063c1e0493197be303418a8b9e8c1b02fc060860c921714844794909a69a325234dc6890d352416344868d173516762ce85cf0ba22c521c9cd5d1e4e0e4c790459d9652174c61143118b3a0c42167c4d9059d202e453848d10162dd418b831916c507960f281e31815240e4b881e912a5175e18c85d691bf0ad40c788de92031964796421d870a305c8d280d3043923ce93685b691bf19441e082b491a7059c74242db8cca0b6a468cd3d0f4d0f061e085bc915722ac2e685cb0b922c6a455c8ab169a174c62148ab8b9e174458f4373a23241c41b948a19cce224244ac5350b290cce1c08332908b167c56646259d260e4c748415b8c4a05840ad8df68ffb21141d683a1074e35921d2c7fd19e60e92448c51b02ab1efc0aa803290c7469460b917a90c321844318e1e90cb146c3f842599a66351412c8d40908b21141d1839b1add21166b383a91e6120fe00283ad19c120b64998b2f091e24e240bc02f06e9204e409892b09262482409c499092a2ada406d2f71a291fce2f488f31b491fae2f4883e8f1f132c84e4423884625bc212895688531fcc6d24423884610a44ad473f82be38e238ac7150a8a151c78847159d76150c76246d59b4a4bf42ca428d851a093a34fc05704191a6602b837484bf3a546e1825f1d61191e017801f0269177e21d864707150e963fe8cfe873f48a46a9439d874a0e7c1d5839d1a910e7e6a9839f1e1113065c285de87770eec26092251a9d191e05c80c70881188646f8cfc8c3f0d9c21d45df9aa63c541c98f0e8b3f2a341d88aaa8adb108c62944c1a4160e1c6a442138cb2084a1d2cf151a9e0e9478344a98cfa05244ed449d915a223c901445b8fd63744409441f93ea12fc62d43bf9332132c58a426da30210cc13681cf20190ef61de84cb097a266a1dec997097e2c5a19ec93b17ea12fc4e34323930a12ec4c14311939212fc5fc42d19012205c25f88d284db10cc1de9042845f261c25f8aa082ff46dc39f88ae804b00945278025045e05fc13682d1135a136489b83bf059d0b8604d801b03290b46136802502fe175a136c02504da08bc0bf82ed04c645d41b4848d17210ace26c9137089e250a136c22f02fe009413685d70c3626b2136c2d1045e09b40bf802505da195c272832315b225143d989690d16195c3408369175201bc5758b87136a42fc1d8835900790a0e56a89ab097a) (ReplayFast.packedGroup 6 0x1b6a116c1f503ee04ea10fc62925662da20a3c63919d1049e1e1921705ba1834209873c822319fc050822d0562044433d8513024e0bfc3f3853d22fa41c40a3812d26c603a20a3c237043e418431b8147084d049e116867f014204447bd8513061a0ac41738933024e47fc344865f06461d5c2e68964839f4aa43184195a66226b2093ca9f092224b2088c22d0cfe02840ca853d0222146428b82ff0fce03fc093812d07ba2532088c2e7061a065408882a90a7a258c49989610dfe171c89f929b06460da20cac22d0cfe02840ca81cf06c603fc17f814901d21bc493a9259048344ec0c241cf845a0c340ca918d17310656173830d032a0aa40e7824112c2186c13642418ace0da424691ae839f0c3433f85970482065405082e70cae09540e783630cfe1fdc3278597045a0a9c63d83091119073e1538ed10ace39b458e80050f8228ac51f8a291476214451b41958cfe0c3428a915f0b2e16dc154915f0a2a08b433f8195061e073c95e80a1029203a49638482839f0c3417389612302410c0e78947225213341be875a861f0f9c311917a832b19fc050830d05ce159c1548369032a41f42e98a59062e29b2186d119045a0ac4186851324050c36223822d0cfa0db41b287270562462c63d8a1b093a14bc16cd2b706110b5e3118f5522f508b633f8137004a145439382e705ae40bc3d987b10e723cfc32f802514821a742ea85b9242e091416c8e5b061e08b44bd42d9891a296a16bc67f026e1c9c154c67f01421c42116c18b149105069af8024826f050409b41798ba228b209bc0a1064a04dc3498567179634b488c835900d20aa42bf41379482197c344865706ee08643e288850d2a1f0426687550d7e1d0421b8179061a17542b982af05ae0b641168545026e17bc3778491152d05e6520865f02f20c362c28a4c82f31e6c157830d05ae0b640bc85450bde057494844378b0a298210cc72d04310dde32f8689205e1d5c3d98219213a1caa192c8e71586264c5478a5514d6132c331868f0b0a1d5a173c57322be0bb20a0c14101420c941734195a2be15cc0ca42e7804a457c2b982e7032b1f0c3e785d5099a4bf408889dd1372050c7ca80cf089e0652192c02522be15cc088851501420cac696887b10ca0c1462485b705ce0c566a383971df50b9e45d86a3127e174c481414181420504570802522be15cc535868f14aa120440d41419a5a00940a0915e84e3028456942338ace0da210cca350ba62a120cac1950961085618282ca828302842b9892d132629f452a814114d5082e4c984bf155908063478a6a835b16045684143a5fa45ec12780d3142d03364ee8254814300841388201014202ec11b82b10a3a12dc92285a702920bfc6968143019a3d3a0a1c5f1096e1f9c07f820b0259028613880210402169c0a480bb05fe34b419282b105ce19dc5cc92c323fa482405482190fce113c97c8875042a028421b82328143008413882ff040234b405d85a717324b0c19282b105ce48240a4867701521f9c0168195005247f410c92f9089e21d43af8215003a02841bb81430f5e30844f58869062a1f043c68445091206b452f4445945e201454a4215889e277421b84e50165082e05c92b712624a8a100c2710402008405d8149046e0bfc1058215019a08aa10ac0210562080413880bb05fe052422282370a3a1f9c07f812d017208547b6818484170084158820104e202ec0a4844505fe45f4105804b0a4e08549924445a0ba13842ae420b8a2602ec11b82b10a3a34b433b87e701fe14e409685550a7a4174399911c8403008413882ff1a5a02ec5cc92c323fa00a410c87e704160a9c10085910ebe1114272d009204e4c92251c489165111160028a048403165c10043dd843222b4062823c861302341844271804209c42ad881286130f7c18443b38562480c29183ec84e309c44b3438184f618b20dfc5f1108e06fa185cbc707622f62184c089103d0c1e2ca862c856b0e9488d87fc832f065c0ce847e83ff26445468093147904b6093812d0065050e54e8a3d13222a344228ac101260d7c6f1402182860ad469681ff09ca00820a1c1ff0cea050c0e183090516369215ac61503fe0ad490284ed099a1cd418383290516369401284a2856b0c1c0ff8309056a17e401042b586120c1c0128b5705690c260ff86750286070c2f5828505164bf42ca92fa860f185418341ad95062a8455981ad14650c1e33a81ff133e156c18286ab070200941858ab714d226440fe89591cae39e4666818b060e0c24646887d16750e0633a8143038617ac14286d50c590c564c3848913050ad64d18ac914a629a45668a9d1556211451e86690a22196c222879683ff07fc18a82b509d600944d1880f07ba288460e8cad0cb21b0c1318ca0856b0c5415a8baf17da288460e82630af50ad60ff83810a2619d401285fb154e4bf415a857087030c540ff83b3183a00941c084ea87670c540ff83b309d600944d1880f19720f745f68a2118a632b432c850f0d86328482e855b0dbe17546398775192115ee65089bb030e062c4638c9087670c540ff8381004a2b3a1c0c5130cea17ec553917b076615c218ac381062913ae28d85fb154e4d221c0c1ff0cea009428d85fb154e15c49a492fd22f60ecc15ac2b505162e8419442b5870217ec45c851b0cea13ac2368f051196))) (q (q (ReplayFast.packedGroup 6 0x26d40ea831922d20ecc49e82d106450756034825d0465049e3448ba9004a0f0c093864f22f24cac26681d50f9e0b7c41988d90d4506a60348525067a13c4344867f00422ea434087bb0eaa1ec479f859102260094195818f043a0a0c18c92471a1e3b2c46691691e42101c2ea8273060a06ec07280650556054c76483bd083e210c86f881b218a3ab40d482c71c350a0e19e82830cfe00840348ba90d021eec3aa87b90d7a08cc349899912ae0ec4571433d85061a2433f802100d22ea42928591113a290c15386810f623cfc012832b0eae1c0c1ed83bf1dde12fc9038c048507044c8cc802480d3161403440ef82722192034c0690c22009408980ef0a3636943f9824505060cf412280250a36150433f802106f60df450786810f661ce42148f3d15fe3a6c84e4429920a4274575437b804a166c344902f0f661ec43dd8f3f0eaa0dec92381370632343c76582730672102c0dd85e301ca1d2c1d9885d10be1b821d9c22f21390dee344825d213a0eca19ed1390cfe00841bd8c0716260df4346833c86f744e481783690f66174439c83b31cb62bb2141c51b0bd210cc10f863081df01a433f802117521a043d980ef050619fc0108a0f1d36427451f428380d203bc214867f00422ea434087b305061eec3aa87b11e7e14942ca8611004a166c08986890632343c76592470e0a102c0dd85d504e60a5c072837b25120aac21a884312d6178c696874b13d61b8484e886e886b19fc010832b077b3c842a48ec8855716ec11f42838cfe00841418a2a81df149433f85950226009421990350c3a03bc4858fe505561e62034c67f0042009408983c31bd62ea421a8069086a009408983c30cfe37ac0108ba90d021ec479f8a2b077a28fa034c3c30a4a19fc6f5859501de1744141806908862b2c34488d91561110e50c8a0709f60da2034c3c300d20d6422190f1202e007400d88f30c9e12d2141c5d114fa29cc141897e886b009408983c30a4a19fc6f5859501de10a61d9867f0042174452a8a4b050625ea103c023242e1d042ea8206877f198c34087b11e7e275c4db83bf13a1109e74d8b6d16e22d942e4865f17110f6e5898aed1d320efe28d8136877b3b2c4a88d0e8767124c56f42df8c124a7c16f437d8cc629521b9c6910d26253a19ec5d10ead0a0e262836884bb09742628282845f08bc262914285a30b4425c84bf13390b4659984c513350a0e25c89ae846740bc3d98689213a0da42e48ae6843311240bcd21722f217546524137a05e1ecc39c8da71b96396a089c67f0a4a00841ed8113026e16042bb872d05da2a3c52289810eba166c2868a6c826f19fc292802107b6044c547875d0e5a0da2089c58507b619fc0508a8f01ce088408988ab0902009433f80a10cbe40bc3d98785026e05e419e83bd0d4e0a0c18c8e7282f308842968359178219fc1be8449066210d48cb8bfd1f121664328413795760efc38985d71ce5044e1ed80e70442044c012867f0142086409b8b8713ce206c56284bf205630d46258c55085104de0738221205e0da43d987850a5a0b241ac8981046612fc8cb8a8081cf04dc08880e7150904de09b837302f204440738025076627e43018c3682f3039c08889ed06e604dc1d98024826f039c0888373026e109c1d982b1240614841688178884f039c08889ed026e0ece055867f01420da4561437382220ecc09b82b10cfa0dca1d9c3b30ba6039c08884268767174c0738111026e038c2ce8491126d081e3ec8eca826f19fc09b41a38bd64172071c0e901c60a3c05d40e78cfe02841038981151e039c0d186b1040e02ac5368a590e2e078c48d41798766462a0a3c6570e9e1d440a3878281cf039c4ec867f0142081c0d180ab02f20da454741798cfe028408888e701ce27640bc81a3015640bc3dd875501ce081c4b685d115de18bc4ba41798cfe02840d182070156279c480836881cf081c0d181790cfe0284055823318562b845e4868f0eae124485b80e712bd05e60bc82078a32081c265867f0142264c0d180ab205e1ecc3c284bd09960ac42e7898506b601a4294850b16f619ec2bf42078a32068c2e780ab040e0d6488c45198346159c2e780ab06b6081a0d1c58507b61464522866314da1a043dd87550f661ce44c0867f00422a3c1b48ea103461e6c52c4519822208621edc58507b5143632b850503d220e441e82e687b719fc1ed8567099612f44bd89850042198c4c9897d12821a021edc5cf0cfe0da40108a550402206a173c6570d12141418c8f5303c2079c17387c504e6102c1ed42078cae081c31d86390f110ec681787b90d7a1e2c286806922c20e1c2a5409381260ec46f644eb8bf641721dfc3bf098e4c82071c4eb01c513b6158864c889700bc3e4436188960d82275d2e5014113963458bd489b71a3c4d344bb8dfa42fa25bc65b0f55128e0698760835b06b4561449d9926288c2b28bee8903044c25d87568487176c1214445946a160451d43238cae0da41918782886f007411f442789462cfa1eec8090892469c15b812e878b202422488ae81530534054437d89b60f148b8437796f22a6a192c5150b7a17b497e43238d1a2cf2187c0d31f750c3611b82fc84ab111c1b28c7b06da0d9424e421b8cf63f3c30382551e9a23b410d882b061311c49a542e78cae197c44242dd8cfa460c8c842a98f4a) (ReplayFast.packedGroup 6 0x3b1430c84fd04e6035c760832903763e0c1fe847100c238e206bc0371d7e0ea469a80f51d660e3c75d83a71d860e6c75c80b71d8a09cc1ff80f31cea13f40758dc30102186406b80bd08ea38e4030815d036e10ac21a90c507ae38540d08ebc865300dc75f839b1d720ea469a804d071e3aec1a380b9111e03cc73a84fd074e3b0c05b850706523adc8a9883287fb00dc75f83fd0102035c2158c9b07a60f5c24d8f691d7910d60d38fe713ed0ca605e80bf0172223c1944037806e3b1407b82611a69105e8b68e6284c30e8c1d683971d723b0c05b8eba8343068420b8e62806f00dc75c80f7032f0e8c69a403781ee34d401b80fd872e3aea01bc0c1068e3e247b280fd1d6609cc2ea80f71a6a03c46e18037010203ec73a8167032e11d471c8435080a3af41f38f5518a2098424d84d90a36398c21d85690bfe16248698e14886b06dc06b877a832f03dc69a80fb1cea059c07e8eb304e6017c0788dc30102035c05e8ec109ee102c0dd90c51936068424d81971cc507ce287869309a618fc0f94429902a0442213c0df2189107e29a836e872319a41c843f5929625dc81f8952872319945d9437387ea0dca130c4ab262d0006130800112a90df61c8837c87570eac1cb838f1a510eae74783a91a4d0e461d58399072234a21d5ce8f0756349a1fac3a9072e3c7a0e0c49f03810f3e7548eeb04ca3772199c02b0666055214ec29d08c90f268af910700b2089c23488a081ff3db407f807c86af0b0c0884355854e3aca186c31d03e50a763258686842f0a7453a41758ca6192c186413b81e644ea01ac08f042e39c401a83cf07920304068813a806b085c3198e7101f205d404780350ade12b41aa8357217e144c02c88af1f864ac41e5841915c90df63128d2a86af0d5410b862b242214dc85e8f6f058613021aac2170a724844315403586aa14e40478035038e12c21aace710c9e14548e484b0806b12ac1aa8035042e023c31592110a6e0d2402c88cb0592205423b92ca81f3085c3159211083214dc50b8f9d0c5610648208633011e142407c82d3028a1fb210bc21704dd084632a8211022e22ca137cf4118a22d5210bc40d220e285c28a87a923360b248af41c394f629a418b8ad282eb070c0ba41bf835a14f47df913d0c6106b68508f6f0c6105d60ba834906ae14dc2c780a082eb0f2c8e484190d5d056633e87bc82a30c0c009892d122e0dec0d689130606246448a932f11fa248c32c85d10d86136c4908641123d004e00980a100f60c0c1318615062101ee7bb80a0802702840df932f080e462c30a807b00263dda03dc66b133e085c2b98153214a4cc403d807d18920fd400e80190036007c05f80bd06fa03cc39483c9049e05447d289eb0b7e17542a9886902ea107c430815904dd107e4ef89e30cb2265c3d189c6837f16340df40138576054c050932f0cd6101c8c58263042e18540fe816302da1ab4016801b063e1efc448854f1d6a004c1f144078d060282188c91f122e0c440c588fc84bb0c048c3414384ba050a1f9cacd1592167c7e943dd9aa2127c68c43db982e446c31543bf841e093c8ea87e9254d0ece86d84a31f250ec625e84e486fb02fc05e832882c722641be815902c6341a1bec8990e1633ba1bdca4124c50dce6ac838f1ab50dae1d583911ab10d8e3358222867b0b1423541658e1e05940ac8d0c864705640b28d14863f006c40b419b91fa132448e41938326066c5634311922a246448b88fd13762482178c0d52106073496642e781561f0a054c8a311e901561738055044e02a415042e785620b2c113822901521e9a14eca35053a2afa16fc92912260a7448c42d1953a29ec5698a69159228f48fa8acc8027004c21d41759356338c1c381751cc205d46d68e008153193c28b867d111e02a4019418f8cfa063a155c0b5089a0d94231411b8572046a12ac2552231090e2be8242850732f49398cb70a22221a12ecf4d0b62135c93c4233a34e0f7412a420b86ce3bb2100c36306d6223a095c12b11ad04ee09d862a83ab2adc2628990835b1a2410041a987e610ea000c00105e2099470b418f85724b4a0bcc5db0d3504e634485db116104de79c856d1941049e47e84bf123d046e229811a822740244d94011a6c6154400840cf819e03443074069883a008e28d87f28043044c33f8525004a166c0108069004616042bb81ad177e29e4424884b131e049c55484bf05ce174422241278cfe14942ba851b035a16045df820714cd008e33f8021026e049c1be8022824f19fc010813700d2196474d81270272198c34087b30e7205e42e4820b0f0505e65f7831f0d4904e609b867f00422952093c67f004229f2011c67f004201a434087b90d7a1ecc39c8113004a049c28d92170baa04dc09c802314f904e65d88b810bc22baa09bc179205e1eec3aa87b3004a049c28d81131cce19fc01080690cb214940c781a9026e26341b4831102721cea0d4c179205e1ecc32f80690352075411989991ce6289a0bcc025024e146c089844f02f1049e33f8021024e01a45d486810f761d543d98739004a044c32c8a7d06e6295412e8e9b093a253c3d68bda84bb1a043d987390047008c53542338cfe008403486a3062e109a0eac65916ee2df45af89a90b9215920d4c0690465049e0d486890cfe00840348ba90d021ecc0898525024e)) (q (ReplayFast.packedGroup 6 0x7c400b8e1501b6002475c80031d6e09fc0dc8ec103be002c75e8087006e013403a818108ea3aec03286d90d9e42840d98d368123002475c8ec103be043469a809101af42ac75f400980163af400b8e1500fa11741d18d3501ae002406f80a881eb067473140df87b2397206bc00b1d7a021c0018eb7037209fc1d18d35002e38548048dc301b60f649ad86d88007035c75c8197002e385406b8eb908ba3b040058ebd00fa00dc0018ec51002216c6e1808b07b239740828e628007005c70a80d71d72011476081db006e07c420888731d62077c0058ebd04f2000c42c808b0112398c4648dc30fb60f64917400380163af475885a31d72005c70a8eb321423a54104824b1ac61c846e1876700060f4c02340d783e20ee476081db006e07c420888731d62002c75e8087002e385403e80df072e098475d8ec508ea09e493d8e388123005c1c790a51d76018623a81808017002c6e183af2012042a01fc3e911c1002e00b8e1500fa00fc0308e7501b6069c0d881f11d8210340058e6309563d5475c845d1a3a38e408181231cba13c41e9856f0cea1bd2005c0611cea06c476080171c2a069c0f88105036a043c0ec800b0dce09d407a8eb90e0e3d5437c87b680171c24005406180c234d407e80611a6a0e8c0948eb880c3005c70a807d01ae07bc75c845d03e202440308e39022e398c0808d3a822f4b141a784151f124694047802d0036046408b847f1122365a06bc0171d76035c75c813d02cd01860b7806083630ebc08580171c2a00fc03e803701b606ec0d384f721ca07c41e9813d1d720e240d88eba8123005c70a803703620f9c75c845d07a60d3c20a8f89234a02441d7807d089e06f4760874d235608c422084f10216099418d8e7484cb07440b786d684633b0400b8e151d7211748c588a90cda42fc4b3890922ee008463083a309ee34d40b78e74837b126c00b8e1500fa11d42558e391cc606f422a41b1869e10547b482cf0879042e75e8d35021634d401b840d036208c421e425f9c3a398a0d8cd35036208c61f38210836334d40d8821187463ae20d8c0171eaa31448cd81b1013a1ea428a836e836300dc11841a1881e03f204ecd3503423a5403e80370c2218a421986231d663b1413981b10d961adc805809c8343005c02c8535034210cc1b78719219623520d0c5351ee206820d9ce9504ca3acc048825f006e06ca0f8cebf03e20e6c75c41f19d7e00dc1d4838a83df00dc89d4129806e07bc89d812883df0d2420a8f89234a005c01b81ef1e6e028c28d821103e23afc1188f7b04d7462c1b741f18842005c41d835483df00dc1f3913b06a9064604080171c2a01f401b8103038a1ad404c826b0dda05143678d1b1ce904a669a812903220f9c1aa4191a3563da2094c03707523afc7aa83e709564a6c9324121802e385408181a7007e01f409089f681eb005c70a819f020a01f409490c31a6a04f475c400b806e230420680171c2a1bec80d800b1d6621fc14282a28017005c70a8105036a1bec0c8849b006e23040f78ec500fa03d475b828b00163aec1a78f8f2382146c88d400b836a020c0328409001507be03e828705263acc07a8eb6827b0d2488b4129802e38540da82771d7e043c6e38ec108ea03f2087c1b5002e38540828e39021e34d427c83a30df63ae40c8849b1ea9043e0ef8017030238e470a810500fa1b7475c90c302031b8c37583fa81eb03940f740a9a012370a00bc12901523afc00b8ebb1f7e03aa054c017071e3aea00bc01701ea34d200bc101002e0ea475f90a3015211840878433267a0682087c101015211847b28679081e015c01b90ad087e162425d83df1d85040601b81011b860e2c086d0ab02170ea475f4101868e042471c810b1cc606f4087810d0202005c278807d027a3fe438481f11cea01dc69a83a9075a3afc76183f7881e3e0a1dccfbf1a690e2e89d8d3486ab3afc1d48d3486533b141398eb28553184431486231d663b14139900a848309ac06a41b7a156370a0d0c599027e3b0a00bc01702533ae4094819682ef0e6c75f4167871e3afa00bc0f51a6a005c07e409d813a370a07ac057006e3db200bc057002e42241a3837107a603d473180a9005a04340848e3902ce144c3df4167868e01f48d28385252a42f44318ebd01a60fdc76083fb093e1bb43b183b904a22292054c0a900ae42241a38371006e0e2c2148fc7179a162c2c4878106a902a602b8347211200a4046802707be34bc9af8c191d623b0c2c580bb004a02a207ac037002e387489f810b00ae090409a4017802e03d475f4129806e440a07ac03707360ea475c8d3500ae3db200bc037002e03d475c90cf01ad03d600b8037219e3aec02b83971eda34d200bc03707a60d8400b8ebb081e44641f5805708c20d9c6e18f89088243247b680419d2a01f469a80410c523acc13282a8808334d41d68ec2802f446400b80eb02d61b7200bc3e71d7a10041f580171b8603d403283d3006e01041cb81771a69010673a8e3900fa00dc09481851f4244f474a8eb300821b443668ff917fe0fec20b8eb681eb01dc075c3971a69035e1c48eba80fb00dc0a980d71cea01f40758d3481e700dc84b40eba12e1cfa06bc1671a6a01f60a9806180fa00de01b8ebf01820ea41cd838f074e34d475c8ebb1d8603d407580f3068e02dc7598dc31cea) (ReplayFast.packedGroup 6 0x254a04cc0a11b8a0c5429788a705620b72049c58f035a024a04ac5890b1e1c3404980b6800701042ea862d0b1e16243ad8ac900060246316858f008218c44df88710142162402180910cfa0254171916f05a1025614a815908de23b2048c62d0082163c050804306560c1414a8d2d05860332001c09f000615240ff8dd880834604005c091001614d404a80410016024438d888b0086024e29a85310b12028416182bf059211ac6e2911b23ca009404c40418082002c31880910e3614d416182bf07761b948e985008083140400580910e3614c489182c3057e0b240c1846f1c69002e00584ff05a64adc319400b8086410c280826f0152002c020834106260244846888b03be010c22d83df10da022c3c981470671022e1ef8877103a23d4461809311b501060058e0921da18b2017c0b11e260c2c5f4400b8016022c06b92ce8017022c06b80432086222c04880db0d5e18b47b78fc3256e089c11482bf05920aac1a5800b005e3e5485f82b4801700944538183102a03840208ac908f2002a06dc08b1116010c8218501015207d406b80f91c1200944df823b14a62b3442a859f112617dc722816901b3462c168408b8122382444581f9018602841138229057e448c316808b0a26055206bc2c3012102a61a180a88123222c04840cf87e62b4a048c0d71ef6028404881f501b2140419780db0836033a06dc93b02760dca06ccf7b01b202de88d8f65016d036604884ff01b205c424140d98122035c0fb80d91eda44ec024919c81b3028418a80e30655035e08880a10385033e94a8f63016f0d4c29e40a984de1fe204ec5dd0cca17141d88885062e2f62048d1230121025e06280c70c1d0246048863109fe1d6c0fc81cd03961abc219811126623dec0218097060a114404cc74705a1025e08880970562464204bc8a7177224aa048cf7b0142022e0218971019e07e2021d35f0a2a010c21992bd0116077c048861d1e9637e431892010b1e22fc2ea822d012e16dc413853507e216cc8218111159213b492c809900ca0b143104065842a4a3423787cb00ca059204cc9770cca0fd204bc08b0086145429e8095a11a22a2048c08b0086145421992bd1f3d022e8c0804280fb132c2e986b280eb25746f889108087010c03a90a10e36142203ac1a300ea010c28a935f0542242c947832b01f214d41bd8942808701f428a853d0a72010c31182d7078e0b3a03ec5150a7a0ac48ff9203064a27740a140438a2a01d44458111159214e40d183910a12087c0ef80430c6101d69588df880e73c047378e851db23ba404a8dda80cb2bf45ae83171621018638a874880bb083c1288c8b1c6d013628d8836808f0e4c1b58f1f0732356a022c24703e5010e2ea8ad314f640fc534404186a211ea01cc31705cd00de28885dd0b8e091c157830c802f2b24453800a802b19841c8400b8fae3c02004c8a71cfd000e00a8d35042207c40218015001200dc2078003219e027421f4003806e00249ab8dc3081e002c75e8043016e3b1420280171c2a0f4c0018e3908ea11c4760918b095e1bcc01c844109e203d408281a5038100e600a8040800700dc00493571b86103c0058ebd008602dc7628405002a34d40018e7500723b0427f80468073005469a80d9002e385401c807d038a064404c8e630dda069404b40439d8600541d68d34802b07bc75c81771f7e000c73a800b002e385403e8eb908ba005471c816f03f6429423591371b86241c0ce81a51cc5005675c8037002a3ffc74a80a9002e385422e80450206000c73a807d024a1b8c37486eb0d6e16d41548f751d81005675c83a11d8500260048ebb000639d400a816f01d5005600180f31ce90026004800b1d7a3aec00a86ed0ec60ed424d80431d82127c73180031cea07240cc40439d76000c73a8d0502cd00560058ebd1d7638e400483450802013400b8e1502060194043807d006e4d7402e83fb26aa0b347608e631d6e3ffc74a804300c20edc3b28015041246b47584061806e022c42d800b235a2292026c0fd1a69011e0018e7500fa00dc03a8f7507d601846e180d925de097a004c00b1d7a0f4c0048eb907b2370c0238e58801338e40048ebf07a63aec0018e75006e01346e183971a6a01d476081c500e6037489e8eb280eb13fc9324073872e34d400b8e150206002c75e840100ca021c03e803701321ad47fc83951d8644f40308eb3087e1b4c2098ec4809b035c004c3d300163af40018e7507ae0f546e184571d71000e0f880171c2a002c75e800300123ae40398e63074634d489f804c80e704140cf849f04ea3cbc2d740618c52188c1944009802e38540048e3913ee3e143648fbf00e634d2004c0091f7e34d40308e630116074402f800b1d7a000c20181bb010e01f401b84f70342090421340619a6a005c70a800b1d7a000c24f86c48013005c70a81a7036d000e0ef800b1d7a3b04001840107f2101475d8ebf00123b12026c0171c2a11740ef800b1d7a01f471c81810206429406f8dc28013005c01b82611a6a002475c83a11d861b9423a801f030201d2004c0610db9000e0f880031d8a098469a80091f7e3ae2004c0031d8a098469a8ec107123aec8048dc308ea048471c4003802e38540488dc301b6000c75b827f03723b040058ebd010e002469a805f072e401c75d84f908ea38e2004c0911b86)))) (q (q (q (ReplayFast.packedGroup 6 0x162c7d78f770cd60b1c81081630d5a00b4013801b19ba119c03a4091814207f404f80430016206404886830b2602a40368074815312545414091813e0f4c212843b00ea02441d58d290bce029e1d18e8c813f028403d8303080e169c04f800b0ef201d204fc4e120ba188c280409d813a23fc49781e9126902760f68b071329024662490d5231d022e055868080eb12542478a9280731334280400b8016024433680390336022c491892b0142008449680ab00e9024601c819b0116248c4928091125602842bb892d00eb01d41b44091924a00e448e87e5012224b424387291241024604589230af200e448e835d03361a2403a895a8017022c4918043001620640fe89190b9200e40cd865905be0a9c14f400b9232022c49180430b9200e40cd891d012224ac005892d0d1202741ae90a31f5e160c32c87c70ee23dfc47182210c86117c0a8409d8072066c02180911256022c49185c90cb224948d1827d1229002e021808b1246160c02180390336022c49185c9123a022c491800b123e1a341ae821312b6249c27589248123022c49185c90cfe16040508369125900e647e808b12461964048867f0b0a028449686890cbe40bc3da80390086172435988d9024e180c49040398116248c04885850cfe0284496902f0f761d543d88f3f0f661a2448c802111fa1f8c3ef8611013a245c01c8fb30e2e40dc266840b03be07840f38273208e40643c7891a813b022c4918585205e1eec3aa891911fa2484317891681230124495408b8116000c02187e5012201b42ad891b125a10942e5809d1256424c2b9858b124a0b6c48b831d04aa245204ec08b22320d942ad892d00da246c8c5800300861f9408885870a6640bc3dc80070d7a19e4121892481232474048848d1255024648e865b0116000c021819b0122022c849858b124a000c02187e5013a10843948501125a13343328178813b022c849858b124a15cc0018043027224b4005905d123e175434688b0811724840458487123902462e689128117204c045892d0d060a947d7831081171a24409892100da246c44580430b96130c211843b1f5e245448c881903fa0c64667908080eb17444894049814e428a021c043156a012424a8928809301240988075153501260248acf00ea0a7454d40758086121c55a405597ae0152024c04309262ad2021c84d012229e4528807501162b3c494866300422afc050811115a2089c114831905562a6c02183370ea21ed4024868080eb01d4568884d0e5101d60488a5114f201d41bc8928812b132c04a40998a3e2bca04bc88104a502562e983e48127173413440918122024c254892881273ebc045409181222b447d780a08123263c5548a7914ce0c5c049871d023a02540484093931e29e40f18092812b263c08f809381c624a2048d18b1535022e567808b09222a6a045c0a115a22b3c0458acf01422b440488049205d024651d8111044e08a456886890cae263c42687b500fa2a2c1b382c908cd022e4c78abf004202ac53c81e30e2e299a03ac07503c6263a03ac08b156a01d454d8a67066a27cc2678aa88117282c045848f1535022e16682ac80eb122c55a406980d204fa032c0ab205d01762c4802280771a043d987b90e461af4133803b0bc101262b983df01560bb424283c9027d010e2468780805f056c1718160801f3c64030906c80171f543f084dd001612cc25781c90c96088a005c4dd216a137420c800b001e02f41b180a0801f220c26e8145001e2d04994400b89ba38a405040038006002c017404182c60b1403c402f89b2140a00bd2ad0a71000e001800b0a05000e04e80410086005c31180930116025405b8003002e00bc31180491aaa0e5c7884049809214f41ac804301160104445811116ae13844df8095016e000c00b802f0c4610e4314809f09c621c42108c4d05760b14048918b05120a3c8c6823f01c601944ae8075198e1daa024c08b012a044405b8003002e00bc311862909c6193c324852f0dfe371404882e5261500be31486230872010404f888b00164cc43868fff1ebe06fc91b8173022201240ce88c9079e269200bc4390082022c44584e10086025426f84cd002e145c1c2802f1ffe44ec29f402f805e14cc1d2402f82222d5c06740178872022c44584e109c621c4021809509be14e429b805d1eca005c316809921da1f34161802e802f14e4148929705420b0c0128016812b19e485f85131ef61624020809523164b24003409580b2144c1b8834b231a4a34199408b808601041e6888b09c24adc04580970c5a18c404a88548117022401580190b1242fc045837116920092001c003018a00a42ea80431116138495b862d0b1208f40548111057e0b0c9b182fb028102a647788fb0bba23d2001c003013b002c28440038baa000c04c888b0c5221647f28431087221fc835802f008213844df804305860b147bd80d8805f010402183cd0e4a00bc236847308ea1bfc29c82bf0ca900be2b58ac90e2a00ba04cc043004a0264088844b17f502662c485130bea09ea001c4e30005025604981108007175431680430006044401285310541000e2ea863110e218b42c7875b00821624021800b159226fc04a8003051e024c04c8f6d01fe10da04cc58f014231342c48099058a462c4ee8543047e196c07482e502c625744bb8973013a) (ReplayFast.packedGroup 6 0x7c0a98029068e0ac4015803109ce1cec1c24031868e463433e82b10026209c32a8249179a49640ba402b8082007e00f867d00260c3c3cf800a803f0d1c1c282370176002a00dc01b00620ac4015801f06a61e9a01fc57d083a000c021401b80fe00fc028801b06020bfc158808d01a207340ed8f830a0e111c4b3408d80fe00fc028801b05c619f4158808d23ee11fa046c07f007e0144009801b26c60c04229808d0b322054776408d807e006c009832e803700fc03f830105fe0144046805b018e0e0c2ca85970896000c273801b102a0444050408d806a030402dc05b0709014618082ff0ffa181486a846b0a12259a01fc67d0562446c01f80af00b6014411c934b08e24a342b0851b11da0a5202dc2b10aae1564184405180fe0c0417f805100fe446c02d82ff081e024401f80af06020ac488c82c3058a02348da80d5029e4d2c2b18ced0c5a04fc4168259016e0e8c16f8ef2811b4464014808d00320224906808b0456000c0f5843e815f00fc03f911b05623e6c11c934b08ea1bdc18082ff00a344644b3403f80264aac03f805b05fe024482f803f058e014201fc05b00264d8c03f803f05fe417c171911b01220c041588051025609340058f99013f1f2c416409b94f62b4c4c881e31801014617182ff012500fe01f81d305c1013e0aa8513045500fe7e382ff06020244009911b05c6013c3549363023600cc02888e1007e451482b809b0c5a14fc09f905f00e9026e8c7923301da259a027c01326c60d0404d804f0127058c005405ba2360ac4009809300b6053493a934a80b702e488d82b10026016c019817f08e249d40ba405b80fe0b0c078809100b601fa049c0f10172024488d807f056208dc2af81550586016e162805a811720fc416407f8cfa004c045911b00fe49d4009867d223601fc9b1809f056202bc830809308e20774028804f230d02be33e911b012201fc0099363081e0ac411c8dd3174e0bc45d580ad80f2002a049c67d223601fc0099363056241844178fb7213e075c238903b07ee18b40fc85030351024607b8034811719f4009808b006a03041c2927500ff0ac48c8807f05e9022e158839d011602442ab855908e20fba048c6e5039e0e12045cfaf073a19f415880130b2e1664289917d0ab2135431b82a726c606342148780810f4d1456440858d1223c2041c515234a0dfc4314007869e023c1f38c510106015c05884a1000e457a041c3e725cd020607d90cc80ff11c46e9406185d60182037ca21143a176451240658cb6438201acfff01fd003606d806f0f66003403280dc801b037403787b301b620948178573001a020c042882901b6197c5ce85d500de1d3c81b82970c2e18b4444400d8106021441480db0cbe2e7403787b30e6200d42cd800d015e02b497a86c1019a40ba037c013104a1ce44148083010a465442b4035806a036c01282ed0106021c03f915d0f221e543da87870eee0194045916306b2446404080e1119e4554248806f09521ffa040c0db01b2122400988e480ff020c042801311ee20a406d807f004900d606d8829004a00d40418085002623dc03fc0650f661ce406740358026036c0128083010e020403f87910f2a1ed43b6877700ca022c474863d0cc2210c04888c5006a3d1447c88dd07c20acc472409181b601b424688ce80ff004c06d8829004a021c040808500fe037c2e085ab0c76022c3d98723012621e203fc0db1052009400980e91086020c042807f012200d447480650f661ce48ca8896806b036c01285131ef616242fa80db05da021c04282571dbe18d477380348123036c0128013012101fe06d8025002601fc048c8f900ca1ecc39c80d680ff036c012801301d2210c03f8083010e0214075850b0c76190c322808b0f661ce43b980f3067e000c7bd85890122180400b83270baa129445785a90b8e071c43340f390520214474925f112d03ae00980e91086021c04285ab0b5a171c2ea886b0123036c012807f0a263dec2c490bf002e1f4404840e9810e02142888e770b56171c43c40e38b82471a070c07f0ebd037e06d8087010a38ec03240db9052200c06d81e30fc60de442940db9006020c04080db035e06ac25f84c9023a20d48cd883081b71c043a980db10423a8406ec01310ad036e7d7885281b3004c46740d78106021444f91951169033e8ca889a819b43742a28ce4817b3cf43ce92f4814b02f400980a5132502f601085d10cbe02ac3448757014a25fc01080650f623cfc052898712fa13cc7d940a58042174405280ab044202f41b480cd0026122454f86b1092e002a066c013157102f60558601098a004c3588ab9103229cc38b8a5e814b149405280210156174424084c50026039c05e87b30f0a48ec295850b0c0202ac1178ab904322aca05ec013205e2ae2052c5d1004202ac24084c5097e18048158bc1017a1a0432e8331014902f626285d10f661e14295850b0c0208bc5588c55078902c61a390d2803702c41cd801a816302c469240098656002205bc32302be37da007c225001d02c61d4801a815329ec4c881e9156d029e53d899115a625a455b40a183ca203204fc4530572374c0c74091840214cc3d3407b8a6a4742009c0a100f60c0413180a125ca004a03ac15b0015006e0538d28802702847bb81fd1f5e002c048801b058a004a00dc0a10d06)) (q (ReplayFast.packedGroup 6 0xcac453801f004e2b5c141402799ae33442a38cd48013000400981fd060a0284004401f87820ef200ec0010041006e88491368033124c549400d801a0a6200bc00d11d5004600686e0800b003480c40018022001417f8195000a0b1400d8001002e0e94008800506020bfc009846b003a48cc073800300161d1c39b87af0031007616180048037000400b83a507c6004400283010586390a008c00506020bfc4b3800500020cf2002c001002e00146e2400f8b2a000c2cb4005800a408402580ba800b0ac40099187000a00d486a816b24ea4642002c001002e3712000c0010292001400780170002004428982b122fa0c040a787f108de1b5c4b340118a2619ec158801322fa41c408a8011059614d41138815227e210414680890172030c1ef9363256e07e4039401188c21a7a002c00f0cf6000400b82b10026001400d801d230e015c084823508c21954008817e803b003c002867b05620c042cc801d0a9a007c0638041255218c4217826a803f005c007800506021664158867b20e200742a6851b1892009c1e58c510c62448c8c0801f0755009e007800506021664158867b20e2009c1b783210866259a013c03f003b0ac4007867b002e00041729071000a0c042cc85710c4600743f88320803b00141808599002e0004172800f0cf615c42f485f3056241c48ff83d08037016433d82b100f619cc415822a800b003c33d8c49002e0ac404c8005073e0f7c01380290d3100660e1809a800b003c00b800105ca15ac5c78005003231243cc8627058633c48558031011500160078019002e026433d8c4900020ac4009813f073e0b945c7856b0a364b6c3cc860b018a00a43278013054e48d4678800b0056080c002907c803319ec7e0400f8032003c2c993230032003c2c981931892000400b801300360074005802b0932070a015c2e3008e0204017401d8032003c2c981930065006e00c800f0b26064c6248017058a0e7a007c019189200740009323001e0b8c00b801b002614cc28a8111044a0bbc0e189388037006400e919f001f19f415880510596089c29980590032312400b801d09820004991801320e2195408a85df0056006c468800e80a300646248017003a130400093230212177c00d839e803b3ebc2cb401980020ac400c80570212014400e852f240604d2028c0191892004c00b800100a20ac43cc805308661c64865867d0051014e00980170002312402882b10cfa191c2308c490f32004c838865521a60f9c3ee8f5b1d4501460848057000604d43cc846106ce487c33e847b0822499427780b9046500666248001002e00649918051000607f4029822700aa130489f90ab11920efc62b805b1d0a348c1cc8e8080b7028404e890f01560184726405585d2089c299932300060ac43a188bd0fea2152029c1fd0562004c165811105c644fc050837d2156070c2d0899080a300649918c49002e462c1b7896708661e62019cc49002e0e7a00cc019003b3ebc2ca40198b1e14bc00189670562480a000c019189200741808033000216542cb8003001607f41628162805341c401440418a3e0d34014c3ed0469000600e82c50066007418080191892005c15880130002448c95592a9256e3f94153934b0f9a16241d58509003f0104050400180a2007c33d8033003a0c0400c8c49002e004c000927520be014c00581570f021fac10d802880a7004c93a905f26c60444073859900a6411c42d902c80830274052890c8003014400f82b100660074180801918924d2c6768555000218c402080e70866014e8c589668003007c0198ced046e014400e8301003231242cc811100162154000812f10590146158803300260224029820324ea4d2c11b85510f4d00fe3278684806700741628017003231243cc84831a0a024a015c0cb0479007e161801d80320ac4009801d0cf6418417b823726c6007c013d0710596015c1f6820d0066144c18f401f846e19ec158806b003e015418f401f825e052a00ec0191892005c158801d05ee0bcc338801f23da0924056401f9892007c2ca85970006002c0fe8078803f468420e839e803b0064624801324ea002c82f8078803319f400c401b815600fc56440198f3e0bfc15882f9051e004c93a9259006a061200bc2b10026006c1a3867d0056007400c801705fe1e7c17c9363051e04b40be40178032007400d802b068e19f41588013003e009c1c2801726c649d445e803300a6015c12e905f1f324aac02886c70fe2027c005405180ea02ac020c00b0053000451e401780360d1c00982b10cfa007400c8027070a007c01582fd05ee016c2af92f304720c048ff87f1002e05ec42a8499091a1fba00bc347070a129c0298017049e0dbc2dc80b31f36022a00fc67d0562004c00f802781a60c3c1c18810803f0d1c688802705620e14289873b063d006600c8471251900660a4801b003a05340a7801f0d8e4c8c1a383850a36144c32784750cfa01041ba836f0052006402980bf227e3dac21689668083144c327923500630b644f44029a64607e42818966803f193c1a3867d0562004c06380c1082a103c1c18f81117a3ebc196821d0e7a39a430080e705a1007600d8347003a00a4016801f0a3e22b48d283852236432c060873c803f00ac33e82b1003e11c432a402b8cfa0ac40098c49006a019c93a8b22803f) (ReplayFast.packedGroup 6 0xa423182c7000f07f404d8e85000e0e9c03140298052007a023c06d009204c4005801f22320d941638047000e01441d3805680a30f7c62040478a6a0b1c023843b011a3c5200fc13100b2000c02880490002435400f40598092082c098805100b1018e18281fd01363a0a02dc32b010e3bfa02cc0490016000418280590ab60cac0438e41177201dc0ae8e7e80b310ec04680579c8e057c0ae8d4f00ee3a0a028c13300a20b045574051809200040b68109115a14e42cb8f7b0029013e2ed8098805b01642e680568023018c2e6805a800f0044003836d027d001e1ef805106ca000400380b5005a089c6314007809e15cc182800680a3004409f404f8022187c09f401f801607f418280788023007c004865900260044210835900d61a240278041007e379403e404f8026002432c83e7086637ac01785c30067025c04e401f8022027c01d8b49006e017418c801e8023013c04c841d00660042027c573212500462be8042800f1b7402383df00160eb41ca8d4b081e0d1c7b18f89231614ec223804f00f211d40848205000e0adc0088d4d254a0f72027c4470a76462c27f82ad056e0812023c00b008e1b746a988d309fe000415640479e2a00741d48d52802b222c00a4045808a005e2598016808b0f0c00b402b89b2005a00dc44f002d003e05180910ab6006c3018017097e011c0158009001e013c03d8081005e014403a8317008a01bc696826c810319e4223851b04b501ee05180910036180c00b84bf01020d840078679088e03bc792401b8056028c048801b011d00ae051809122320d9c1b282cf011d003e00784cb00f9003e020801301460264048806d2232180c0048359002e12fc03a8047005601ec00788b680571a4c2bc922d0f0a1e840158050814701f4264803481430c0c0054015802a00ea004c0091581008e004802280670024019401f8012007a04fc00904e10056004801480df0024037409d8012029a04dc009014102660048ac8812f00240e1409580124a02049c00903fd024600481d4811f00244df408d801204da045c0090eb102260048780810f0024453408380124772040c009103901fe0048bc280fb00244c8407b8012288203ac009134901ce0048b7e80d7002456940698012213a033c0091621018e0048b5c80c3002460f405b801232fa02cc00915f9015e0048bec80ab00245b7405380122ba2028c00913a9013e00489c280970024534404780122892020c009151900fe0048a3c8077002453d40378012294a01ac009153900be0048acc80330a0400b4011895e005a004c001002200bc00c8009022200a629a9118801300bc00c8011005214540a09107001213a44a28013022205041148227006a1a043da82210cae010c01f803714fa28ac536868900fa25fa01bc043006a1a043d8872f1e7e1ecc39c82210b3600dc01d8df5017a28a201fca430076289a017c029002215cc2c380090085006600c803f00220444014802f0a2a004c7ce83b2805f0044017803f807e010401f82a7091a011c1bb8ee8808f19fc00880290282044411488df044e013c2cb4041802200a4088867f00ba002444a890b0226371200cc019002100fe1ab8010806f010c01d8a3e806b013c5d4401980060062010c013153d004601080111499009e2b98068804b19642e88c00804717542ed8086802f005c555837900922a44247800a803b408486a8c49020d005e0008021002e00445ca4017802e0074014804300262ab432f80010b0e008c5ca8b770222088401d8adc8047161c0098aad0cbe0044088822114e200ec51840178006124c5504011859a008453a82cd004200440098ac280230b3401280110ae619fc59a841d059a008a008c03506320b3401080250cc6195c34087c30f9e1ecc3d887bb0f6a1cbc3aa8337131209cc266840b0baa0c64344859b1d4206ec07280110bc6184c0648027150a13d455140118e961dfc008801700c60b5201ac3190cfe150401b8297007e00d43e185d5060d00fe01b82cd0042085a01bc3190cc61aec01ac54108f900ce000801514f500c618b9080805f044433f8019005e003c000802526be089c11482bd009d00be000801900060444009867f06560094405802f006a00cc0188082806b00bc77d4033811e3bec8d2834f0146144c1148679119500c62fe8110805f107c77c8387071a3bfc8508d468057176c14d402980020092004c0010046002200cc48d0031009e3469310803f007c32d8589004e1ae454e40279ef63fec34b82cd065607fc662401f8b12000c013801f0c021ae461e402796ae1ae456685c71409007e013801f1599009e3448003168e1b0c4d2401f8d121f0480e8e0714d100560018ac900262b4c5298319015228f400a8aab065629a401b8acd0a2a081c94081ff0ff637846348db2802b02a40098ad3139a2ada004c009002a000c2498a72801300540048515100e0e042ea8001003e000c01384931495009e18c8be50f85007e00980150006124c55c40158012145440383810baa441c1ac888b00260054569888b000600045298991015228f418c8ecb0fa61f643b4875506760a5c3198421012a4a0c6148a8c802b222c53d40098006002422c860111160004009802505a10026000802519be222c0018009153a222c0008013004a2b2400a80032592025c1ed8b57187a))) (q (q (ReplayFast.packedGroup 4 0x199c004804f15ad0026333868f0f822b5c80e85d50bb2396c026802e8007004c035803f003a000c3d7800d0076001c009808b00060024007909d0f821f4c80e8001001e021c025807d006e492c00a401d806a004c003865b006500660008072801b004c0358689006a196c003803b007e010426387830fa601943aa8069012601f4025809700624d04317809d03c2000c004835f096e00f41fc800d0efa000401b85e509b6134200ac2af010a4abc26d8187008a00ba003c0070012174401f4007800e000400a802f0b8e00fa003c0070085005602e8014802313342678018800f184400980110112173403385c1005e0004029911300460914360802c800b012400f8009000a001c020835b000200dc009806b0cce009c041802f007e196401d807d137a0c646f287d31f4e108401c8094800f01240028001003e04fc2b9844708c62d9c6968006800b004c00280490002021c1958d2d060a00741d48d46800b012400f8009000200a400980870656011c696861100260cac043800b060a4cc47808d47001e18a4311805f00e23b84781807d00d600dc01d804b04e6078c19a871f031200942058004808f007c02480010b3234b41828f008053012400080131a5a0c1402d401f803e462a003c305000d007e0248001088e007c09880470006) (ReplayFast.packedGroup 3 0x29bc8c0904303be133419a8ada801b0084000868914de07a432c800d0a0a00c45b1400d8a4a29bc2e8898b0b3a2b6c00883348013428c00140078b9e001a001c0050005001e1ad895a8007000c021803500fa003c003800d0cb6004c030807f0002021c0048072801b004c32d800d0b36003c003808b1b6a1a5439887d30e8200040458087104601ac02580371cd6199c05e400d802600bc0068061006a196c00385d9001e01fc9a38018801b01f401a802f0cb600342ec806a801b01ac00780e30fa63b2c006800100a9003600780070d161a543a080e30fa60c5c2d28ad70d420ebc31f84cd2576061c0c580168013)) (q (ReplayFast.packedGroup 2 0x1c0008a46800f001c00180a12145001e0038a95000e00240018a6f03c6008418c8745152e162c849400980062a544458042800f000c5378659001a2a4c009800906020c0c0058a9f148e078c34483192126141401285730b92010c0078003008629fc3368007152d004600190a30cde006c015876e801f) (ReplayFast.packedGroup 0 0x280030016123c000898280070de400140018002180425f80108003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27902 : (runProg 6 (evenMask 217) (s27902,get4 s27902 0) p27902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h36 h44 h64 h84 h90 h94 h100 h107 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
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
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s27902 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4050 u20 20) u78 78) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z809 u96 96),(R Z5034 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1990 7),(R Z5625 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,Z7063,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4340,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5140 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5822,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7446 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4736 u78 78),Z387,Z387⟩,⟨(R u90 Z1424 90),(R (R Z5236 u86 86) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6745,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3456,(R Z7739 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4910 u20 20) u78 78) u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u107 Z1805 107),(R Z5442 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2677,(R Z6891 u28 28),Z2677,Z2677⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4131 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5054 u78 78),Z864,Z864⟩,⟨Z2030,Z5710,Z2030,Z2030⟩,⟨(R Z2904 u64 64),Z7147,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4414 u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1205 u20 20),(R (R Z5165 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2313,Z5850,Z2313,Z2313⟩,⟨(R Z3235 u64 64),Z7513,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4761 u20 20) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1578,(R Z5266 u86 86),Z1578,Z1578⟩,⟨(R u121 Z2550 121),Z6782,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3525,Z7780,Z3525,Z3525⟩⟩,⟨⟨Z654,(R (R Z4933 u78 78) u86 86),Z654,Z654⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5495,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2726,Z6917,Z2726,Z2726⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4170 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2081 u100 100),Z5739,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2942 57),(R Z7248 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4540,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5181 u20 20) u84 84),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u62 Z2360 62),Z6029,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,(R Z7594 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z518 u43 43),Z4807,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1663 1),(R Z5293 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6827,Z2613,Z2613⟩,Z3596⟩,⟨⟨(R u7 Z720 7),(R (R Z4976 u78 78) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1903,(R (R Z5518 u93 93) u96 96),Z1903,Z1903⟩,⟨(R u62 Z2774 62),Z6957,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4200 u86 86) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1083,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1083,Z1083⟩,⟨Z2171,Z5772,Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z7302,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5216 u86 86),Z1372,Z1372⟩,⟨(R u107 Z2433 107),Z6717,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3390,(R Z7688 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z557,Z4861,Z557,Z557⟩,⟨Z1743,(R Z5420 u93 93),Z1743,Z1743⟩,⟨Z2656,Z6856,Z2656,Z2656⟩,Z3651⟩,⟨⟨Z761,(R Z5008 u78 78),Z761,Z761⟩,⟨Z1948,(R Z5573 u93 93),Z1948,Z1948⟩,⟨Z2847,Z7004,Z2847,Z2847⟩,(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4064 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R Z5038 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),(R Z5632 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,Z7074,Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4359,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5144 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2254 44),Z5829,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7458,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4743 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,(R (R Z5241 u86 86) u96 96),Z1464,Z1464⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6753,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3471,(R Z7746 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z602,(R (R (R Z4915 u20 20) u78 78) u84 84),Z602,Z602⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5465,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2693,Z6895,Z2693,Z2693⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u36 Z2047 36),Z5715,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2923,Z7181,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z306 7),(R Z4430 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5169 u20 20) u84 84),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2334,Z5858,Z2334,Z2334⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7530 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z470,(R (R Z4765 u20 20) u84 84),Z470,Z470⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5271 u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2581,Z6788,Z2581,Z2581⟩,⟨Z3547,Z7796,Z3547,Z3547⟩⟩,⟨⟨Z665,(R (R Z4953 u78 78) u96 96),Z665,Z665⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5502,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2743,Z6924,Z2743,Z2743⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4177 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R (R Z5094 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z5744,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z7265,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4564,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5185 u20 20) u84 84),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u62 Z2367 62),Z6305,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3355,Z7603,Z3355,Z3355⟩⟩,⟨⟨(R u107 Z529 107),(R Z4820 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1692 65),(R Z5297 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6840 u28 28),Z2632,Z2632⟩,Z3611⟩,⟨⟨(R u71 Z733 71),(R (R Z4981 u78 78) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1919,(R Z5541 u93 93),Z1919,Z1919⟩,⟨(R u62 Z2783 62),(R Z6972 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4224 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5777,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3033 57),Z7341,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4691,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,(R Z5220 u86 86),Z1377,Z1377⟩,⟨(R u107 Z2439 107),Z6724,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3418,(R Z7695 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z573,Z4883,Z573,Z573⟩,⟨Z1756,(R Z5425 u93 93),Z1756,Z1756⟩,⟨Z2661,Z6862,Z2661,Z2661⟩,Z3672⟩,⟨⟨Z774,(R Z5013 u78 78),Z774,Z774⟩,⟨Z1954,(R Z5582 u93 93),Z1954,Z1954⟩,⟨Z2852,Z7019,Z2852,Z2852⟩,(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4084 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5043 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),(R Z5640 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z7083,Z2878,Z2878⟩⟩,⟨⟨Z247,(R Z4380 u93 93),Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R Z5149 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2258 44),Z5835,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u62 Z3181 62),Z7472,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),(R (R Z5245 u86 86) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z621,(R (R (R Z4919 u20 20) u78 78) u84 84),Z621,Z621⟩,⟨(R u36 Z1824 36),Z5472,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2714 u84 84),Z6900,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4151 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5065 u20 20) u84 84) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2064,Z5729,Z2064,Z2064⟩,⟨(R (R Z2928 u118 118) u128 128),Z7200,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4444 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5173 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5863,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),(R Z7568 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4773 u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1604 u96 96),(R Z5276 u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2590,Z6801,Z2590,Z2590⟩,⟨Z3574,Z7810,Z3574,Z3574⟩⟩,⟨⟨(R Z678 u30 30),(R Z4959 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1879,Z5507,Z1879,Z1879⟩,⟨Z2758,(R Z6936 u28 28),Z2758,Z2758⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4182 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R (R Z5099 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5749,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2962 121),Z7276,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4624,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R (R Z5191 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2423 u43 43),Z6413,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3375,(R Z7633 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z540,(R Z4834 u96 96),Z540,Z540⟩,⟨(R u65 Z1700 65),(R Z5302 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,(R Z6845 u28 28),Z2643,Z2643⟩,Z3616⟩,⟨⟨(R u71 Z742 71),(R (R Z4986 u78 78) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1923,(R Z5550 u93 93),Z1923,Z1923⟩,⟨(R u62 Z2790 62),Z6983,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4240 u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u7 Z1137 7),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2230 107),Z5785,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z3048 121),Z7370,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4710,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,(R (R Z5225 u86 86) u93 93),Z1385,Z1385⟩,⟨Z2454,Z6734,Z2454,Z2454⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩,⟨⟨Z578,Z4887,Z578,Z578⟩,⟨(R Z1760 u100 100),(R Z5430 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,Z6877,Z2665,Z2665⟩,Z3713⟩,⟨⟨Z780,(R Z5018 u78 78),Z780,Z780⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5586 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2856,Z7042,Z2856,Z2856⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5050 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),(R Z5647 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,(R Z7128 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z270,(R Z4400 u93 93),Z270,Z270⟩,⟨Z1184,(R (R Z5153 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5844,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3231,(R Z7502 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,(R Z5261 u86 86),Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R Z6769 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,(R Z7768 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4927 u78 78) u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u36 Z1828 36),Z5485,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6909,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4161 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R (R (R Z5069 u20 20) u84 84) u86 86),Z961,Z961⟩,⟨Z2076,Z5734,Z2076,Z2076⟩,⟨(R u57 Z2938 57),(R Z7217 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4468 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z5177 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z5869,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z499,(R Z4782 u86 86),Z499,Z499⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5289 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6811,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3591⟩,⟨⟨(R u7 Z713 7),(R (R Z4969 u78 78) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1895,(R (R Z5513 u93 93) u96 96),Z1895,Z1895⟩,⟨(R (R Z2767 u118 118) u125 125),Z6940,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4188 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1077,Z1077⟩,⟨Z2136,Z5765,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7298,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4642,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z5211 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2428 107),Z6713,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3384,(R Z7650 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u44 Z550 44),Z4853,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1712,(R Z5309 u86 86),Z1712,Z1712⟩,⟨Z2649,Z6849,Z2649,Z2649⟩,Z3644⟩,⟨⟨(R u71 Z749 71),(R Z5002 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,(R Z5564 u93 93),Z1931,Z1931⟩,⟨Z2827,(R Z6994 u28 28),Z2827,Z2827⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4251 u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2235 107),Z5818,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7424 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4727,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,(R (R Z5231 u86 86) u93 93),Z1391,Z1391⟩,⟨Z2463,Z6740,Z2463,Z2463⟩,⟨Z3443,(R Z7733 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z586,(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),Z586,Z586⟩,⟨(R Z1764 u100 100),(R Z5436 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2669 36),Z6887,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3750⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5030 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u7 Z1981 7),(R Z5609 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2860,(R Z7058 u28 28),Z2860,Z2860⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4051 u20 20) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z5035 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u7 Z1992 7),(R Z5626 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2869,Z7071,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4344,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 Z2240 107) u108 108),Z5824,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7448 u28 28),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4737 u78 78) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1436 90),(R (R Z5237 u86 86) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6746,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3458,(R Z7740 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4911 u20 20) u78 78) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u107 Z1808 107),Z5454,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u36 Z2678 36),Z6892,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4132 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5055 u78 78),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u36 Z2041 36),Z5711,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2910,Z7153,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z302 7),(R Z4416 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u20 20),(R (R Z5166 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2318,Z5851,Z2318,Z2318⟩,⟨Z3254,Z7515,Z3254,Z3254⟩⟩,⟨⟨Z462,(R (R Z4762 u20 20) u84 84),Z462,Z462⟩,⟨Z1579,(R Z5267 u86 86),Z1579,Z1579⟩,⟨(R u121 Z2551 121),(R Z6783 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3528,Z7781,Z3528,Z3528⟩⟩,⟨⟨Z656,(R (R Z4934 u78 78) u86 86),Z656,Z656⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5496,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4171 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R (R Z5089 u20 20) u84 84) u96 96),Z969,Z969⟩,⟨(R Z2082 u100 100),Z5740,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2945 57),(R Z7250 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4548,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5182 u20 20) u84 84),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u62 Z2362 62),Z6031,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,(R Z7595 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z519 u43 43),Z4809,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1666 1),(R Z5294 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6829 u28 28),Z2619,Z2619⟩,Z3606⟩,⟨⟨(R u7 Z722 7),(R (R Z4977 u78 78) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1905,(R (R Z5519 u93 93) u96 96),Z1905,Z1905⟩,⟨(R u62 Z2777 62),(R Z6961 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4204 u86 86) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1086,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1086,Z1086⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5773,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3022 57),(R Z7322 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4666,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5217 u86 86),Z1373,Z1373⟩,⟨(R u107 Z2434 107),Z6719,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3412,(R Z7689 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u44 Z559 44),Z4864,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1744,(R Z5421 u93 93),Z1744,Z1744⟩,⟨Z2658,Z6857,Z2658,Z2658⟩,Z3663⟩,⟨⟨Z770,(R Z5009 u78 78),Z770,Z770⟩,⟨Z1949,(R Z5574 u93 93),Z1949,Z1949⟩,⟨Z2848,Z7010,Z2848,Z2848⟩,(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4068 u78 78) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5039 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R Z5636 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2875,Z7075,Z2875,Z2875⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4364,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5145 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2255 44),Z5832,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7459,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4744 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R (R Z5242 u86 86) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,(R Z6754 u28 28),Z2507,Z2507⟩,⟨Z3472,(R Z7749 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z609,(R (R (R Z4916 u20 20) u78 78) u84 84),Z609,Z609⟩,⟨(R u36 Z1821 36),Z5466,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2694,Z6896,Z2694,Z2694⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2054,Z5716,Z2054,Z2054⟩,⟨(R (R Z2925 u118 118) u128 128),Z7191,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4432 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5170 u20 20) u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2336,Z5859,Z2336,Z2336⟩,⟨(R (R Z3259 u125 125) u128 128),Z7532,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4766 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5273 u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2582,Z6791,Z2582,Z2582⟩,⟨Z3548,Z7798,Z3548,Z3548⟩⟩,⟨⟨(R Z673 u30 30),(R Z4955 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u36 Z1837 36),Z5503,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2744,Z6925,Z2744,Z2744⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4179 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5095 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z5746,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4582,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5186 u20 20) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2368 62),Z6307,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3357,Z7605,Z3357,Z3357⟩⟩,⟨⟨Z531,(R Z4824 u93 93),Z531,Z531⟩,⟨(R u65 Z1694 65),(R Z5299 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z6841 u28 28),Z2634,Z2634⟩,Z3613⟩,⟨⟨(R u71 Z736 71),(R (R Z4983 u78 78) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1920,(R Z5543 u93 93),Z1920,Z1920⟩,⟨(R u62 Z2786 62),Z6973,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4231 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1129,Z1129⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5781,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3045 121),Z7346,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4698,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R Z5221 u86 86),Z1379,Z1379⟩,⟨(R u107 Z2444 107),Z6731,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3422,(R Z7696 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z574,Z4884,Z574,Z574⟩,⟨Z1757,(R Z5426 u93 93),Z1757,Z1757⟩,⟨Z2662,Z6864,Z2662,Z2662⟩,Z3675⟩,⟨⟨Z775,(R Z5014 u78 78),Z775,Z775⟩,⟨Z1963,(R Z5583 u93 93),Z1963,Z1963⟩,⟨Z2853,Z7020,Z2853,Z2853⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4092 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5044 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),(R Z5642 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2882,Z7084,Z2882,Z2882⟩⟩,⟨⟨Z267,(R Z4392 u93 93),Z267,Z267⟩,⟨(R u71 Z1175 71),(R (R Z5150 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5836,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u62 Z3191 62),Z7481,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z5246 u86 86) u96 96),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6759,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,(R Z7757 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z625,(R (R (R Z4920 u20 20) u78 78) u84 84),Z625,Z625⟩,⟨(R u36 Z1825 36),Z5481,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2715 u84 84) u100 100),Z6903,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4152 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5066 u20 20) u84 84) u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2070,Z5730,Z2070,Z2070⟩,⟨(R (R Z2930 u118 118) u128 128),Z7203,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4456 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5174 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5864,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u90 Z486 90),(R Z4774 u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1605 u93 93),(R Z5285 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2596,Z6804,Z2596,Z2596⟩,⟨Z3575,Z7821,Z3575,Z3575⟩⟩,⟨⟨Z705,(R Z4963 u78 78),Z705,Z705⟩,⟨Z1885,Z5508,Z1885,Z1885⟩,⟨Z2761,Z6937,Z2761,Z2761⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4183 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5100 u20 20) u84 84),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5750,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2963 121),Z7278,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4628,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1359,(R (R Z5192 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2424 u43 43),Z6497,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3376,Z7634,Z3376,Z3376⟩⟩,⟨⟨Z546,(R Z4836 u96 96),Z546,Z546⟩,⟨(R u65 Z1701 65),(R Z5304 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z6846 u28 28),Z2645,Z2645⟩,Z3618⟩,⟨⟨(R u71 Z745 71),(R (R Z4988 u78 78) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,(R Z5559 u93 93),Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z6985,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3882⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4242 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2232 107),Z5786,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3055 121),Z7378,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4712,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,(R (R Z5228 u86 86) u93 93),Z1388,Z1388⟩,⟨(R u44 Z2455 44),Z6735,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3428,Z7710,Z3428,Z3428⟩⟩,⟨⟨Z580,Z4899,Z580,Z580⟩,⟨(R Z1761 u100 100),(R Z5432 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2666,Z6884,Z2666,Z2666⟩,Z3735⟩,⟨⟨Z783,(R Z5019 u78 78),Z783,Z783⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5598 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2857,Z7044,Z2857,Z2857⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4114 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5051 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2021 71),(R Z5649 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2897,Z7143,Z2897,Z2897⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4407 u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1196,(R (R Z5154 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z7503,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4757 u20 20) u84 84),Z436,Z436⟩,⟨Z1562,(R Z5262 u86 86),Z1562,Z1562⟩,⟨(R u121 Z2544 121),Z6771,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,Z7769,Z3519,Z3519⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4929 u78 78) u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5487,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2719,Z6910,Z2719,Z2719⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4162 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5070 u20 20) u84 84) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2077 u100 100),Z5735,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2939 57),Z7220,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4516,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5178 u20 20) u84 84),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u62 Z2354 62),Z5870,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z514,Z4802,Z514,Z514⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5290 u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2610 u122 122),Z6813,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3593⟩,⟨⟨(R u7 Z714 7),(R (R Z4971 u78 78) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1897,(R (R Z5514 u93 93) u96 96),Z1897,Z1897⟩,⟨(R (R Z2769 u118 118) u125 125),Z6941,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨Z87,(R Z4196 u86 86),Z87,Z87⟩,⟨Z1079,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1079,Z1079⟩,⟨Z2141,Z5767,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7299,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),(R Z5212 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2429,Z6714,Z2429,Z2429⟩,⟨Z3385,(R Z7651 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z551,Z4856,Z551,Z551⟩,⟨(R u36 Z1724 36),(R Z5311 u86 86),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2651,Z6851,Z2651,Z2651⟩,Z3645⟩,⟨⟨(R u71 Z751 71),(R Z5004 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1934,(R Z5565 u93 93),Z1934,Z1934⟩,⟨Z2830,(R Z6999 u28 28),Z2830,Z2830⟩,(R Z3898 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4316 u93 93),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5819,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u121 Z3059 121),(R Z7434 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4732,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1392,(R (R Z5232 u86 86) u93 93),Z1392,Z1392⟩,⟨(R u44 Z2467 44),Z6741,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3445,(R Z7734 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z589,(R (R (R Z4906 u20 20) u78 78) u84 84),Z589,Z589⟩,⟨(R u36 Z1771 36),(R Z5437 u96 96),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2671,Z6888,Z2671,Z2671⟩,Z3752⟩,⟨⟨(R Z806 u78 78),(R Z5031 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1984 7),(R Z5610 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2862,Z7059,Z2862,Z2862⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5036 u78 78),Z811,Z811⟩,⟨(R u7 Z1993 7),(R Z5629 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2872,(R Z7072 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4348,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2241 107),Z5825,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7451 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4740 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5239 u86 86) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6747,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3469,(R Z7741 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4913 u20 20) u78 78) u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1814 u100 100),Z5456,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2680 36),Z6893,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R Z5056 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z2042 36),Z5713,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2911,Z7155,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z304 7),(R Z4420 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5167 u20 20) u84 84),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2320,Z5852,Z2320,Z2320⟩,⟨Z3255,Z7520,Z3255,Z3255⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4763 u20 20) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1597,(R Z5269 u86 86),Z1597,Z1597⟩,⟨Z2560,Z6785,Z2560,Z2560⟩,⟨Z3545,Z7788,Z3545,Z3545⟩⟩,⟨⟨Z657,(R (R Z4935 u78 78) u86 86),Z657,Z657⟩,⟨(R u36 Z1834 36),Z5498,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2740,(R Z6922 u28 28),Z2740,Z2740⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4172 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5091 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),(R Z7251 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4551,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5183 u20 20) u84 84),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u62 Z2364 62),Z6065,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z522,Z4812,Z522,Z522⟩,⟨(R u1 Z1672 1),(R Z5295 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6837,Z2620,Z2620⟩,Z3609⟩,⟨⟨(R u7 Z723 7),(R (R Z4978 u78 78) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1911,(R Z5538 u93 93),Z1911,Z1911⟩,⟨(R u62 Z2780 62),Z6964,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4216 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1088,Z1088⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5775,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3029 57),Z7334,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4671,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R Z5218 u86 86),Z1375,Z1375⟩,⟨Z2435,Z6720,Z2435,Z2435⟩,⟨Z3413,(R Z7692 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u44 Z561 44),Z4865,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1746,(R Z5423 u93 93),Z1746,Z1746⟩,⟨Z2659,Z6858,Z2659,Z2659⟩,Z3665⟩,⟨⟨Z771,(R Z5010 u78 78),Z771,Z771⟩,⟨Z1950,(R Z5576 u93 93),Z1950,Z1950⟩,⟨Z2850,Z7016,Z2850,Z2850⟩,(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4072 u78 78) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5040 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),(R Z5637 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2876,Z7077,Z2876,Z2876⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4368,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5833,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7463,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4745 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R (R Z5243 u86 86) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z6755,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,(R Z7751 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z615,(R (R (R Z4917 u20 20) u78 78) u84 84),Z615,Z615⟩,⟨(R u36 Z1822 36),Z5470,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2697,Z6898,Z2697,Z2697⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4148 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R (R Z5062 u20 20) u84 84) u86 86),Z917,Z917⟩,⟨Z2058,Z5726,Z2058,Z2058⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7192 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4438 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5171 u20 20) u84 84),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2339,Z5860,Z2339,Z2339⟩,⟨(R (R Z3260 u125 125) u128 128),Z7537,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4767 u20 20) u84 84),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5274 u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2586,Z6794,Z2586,Z2586⟩,⟨Z3550,Z7800,Z3550,Z3550⟩⟩,⟨⟨(R Z675 u30 30),(R Z4956 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5505,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2745,Z6927,Z2745,Z2745⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4180 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,(R (R Z5096 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z5747,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z7267,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4586,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R (R Z5188 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2401,(R Z6309 u28 28),Z2401,Z2401⟩,⟨Z3372,Z7613,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z535 107),(R Z4828 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1695 65),(R Z5300 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,(R Z6842 u28 28),Z2640,Z2640⟩,Z3614⟩,⟨⟨(R u71 Z739 71),(R (R Z4984 u78 78) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1921,(R Z5544 u93 93),Z1921,Z1921⟩,⟨(R u62 Z2787 62),Z6976,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4232 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2226 107),Z5783,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3046 121),(R Z7353 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4700,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1381,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1381,Z1381⟩,⟨(R u107 Z2446 107),Z6732,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3424,Z7698,Z3424,Z3424⟩⟩,⟨⟨Z575,Z4885,Z575,Z575⟩,⟨Z1758,(R Z5428 u93 93),Z1758,Z1758⟩,⟨Z2663,Z6867,Z2663,Z2663⟩,Z3677⟩,⟨⟨Z777,(R Z5015 u78 78),Z777,Z777⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5584 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2854,Z7025,Z2854,Z2854⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4096 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z5046 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),(R Z5643 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2884,(R Z7097 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z268,(R Z4396 u93 93),Z268,Z268⟩,⟨Z1177,(R (R Z5151 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5841,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7491 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4753 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R Z5258 u86 86),Z1554,Z1554⟩,⟨(R u121 Z2538 121),Z6762,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,(R Z7761 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4924 u78 78) u86 86) u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5482,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6905,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3808⟩⟩,⟨⟨⟨Z35,(R (R Z4159 u20 20) u84 84),Z35,Z35⟩,⟨Z943,(R (R (R Z5067 u20 20) u84 84) u86 86),Z943,Z943⟩,⟨Z2071,Z5731,Z2071,Z2071⟩,⟨(R u57 Z2933 57),Z7204,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4459 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5175 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5866,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3322,Z7581,Z3322,Z3322⟩⟩,⟨⟨(R Z488 u78 78),(R Z4777 u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1614,(R Z5287 u86 86),Z1614,Z1614⟩,⟨Z2602,(R Z6808 u28 28),Z2602,Z2602⟩,⟨Z3579,Z7825,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),(R Z4965 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,(R (R Z5510 u93 93) u96 96),Z1893,Z1893⟩,⟨Z2764,Z6938,Z2764,Z2764⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4184 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5101 u20 20) u84 84),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),Z5761,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7295,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4634,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1362 u28 28),(R (R Z5208 u86 86) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2426 u43 43),Z6573,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3378,Z7641,Z3378,Z3378⟩⟩,⟨⟨Z547,Z4851,Z547,Z547⟩,⟨(R u65 Z1703 65),(R Z5307 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6847 u28 28),Z2646,Z2646⟩,Z3619⟩,⟨⟨(R u71 Z746 71),(R (R Z4989 u78 78) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,(R Z5561 u93 93),Z1925,Z1925⟩,⟨Z2825,Z6990,Z2825,Z2825⟩,Z3883⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4244 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2233 107),Z5787,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7413 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4716,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R Z5229 u86 86) u93 93),Z1389,Z1389⟩,⟨(R u44 Z2459 44),Z6737,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3430,Z7713,Z3430,Z3430⟩⟩,⟨⟨Z583,Z4900,Z583,Z583⟩,⟨(R Z1762 u100 100),(R Z5433 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2667,Z6885,Z2667,Z2667⟩,Z3738⟩,⟨⟨Z791,(R Z5020 u78 78),Z791,Z791⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5600 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2858,Z7046,Z2858,Z2858⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4116 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5052 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),(R Z5650 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2899 u64 64),Z7145,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4408 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1197,(R (R Z5155 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2304,Z5847,Z2304,Z2304⟩,⟨(R Z3233 u64 64),Z7505,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4758 u20 20) u84 84),Z440,Z440⟩,⟨Z1566,(R Z5264 u86 86),Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z6772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,Z7771,Z3521,Z3521⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4930 u78 78) u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1830 36),Z5492,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2720,Z6911,Z2720,Z2720⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4163 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5071 u20 20) u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2078 u100 100),Z5736,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2940 57),Z7227,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4524,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1316 90),(R (R Z5179 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2356 62),Z5871,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z515 u43 43),Z4803,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5291 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6818,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3594⟩,⟨⟨(R u7 Z716 7),(R (R Z4972 u78 78) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1898,(R (R Z5515 u93 93) u96 96),Z1898,Z1898⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6949 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z4197 u86 86) u93 93),Z88,Z88⟩,⟨Z1080,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1080,Z1080⟩,⟨(R u44 Z2151 44),Z5768,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z7300,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4647,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z5214 u86 86),Z1369,Z1369⟩,⟨Z2430,Z6715,Z2430,Z2430⟩,⟨Z3386,Z7654,Z3386,Z3386⟩⟩,⟨⟨(R u44 Z553 44),Z4857,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u36 Z1726 36),(R Z5312 u86 86),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2652,Z6854,Z2652,Z2652⟩,Z3647⟩,⟨⟨Z754,(R Z5005 u78 78),Z754,Z754⟩,⟨Z1937,(R Z5568 u93 93),Z1937,Z1937⟩,⟨Z2836,(R Z7000 u28 28),Z2836,Z2836⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4320 u96 96),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5820,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7437,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4733 u20 20) u78 78) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,(R (R Z5233 u86 86) u93 93),Z1393,Z1393⟩,⟨(R u44 Z2472 44),Z6742,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3446,(R Z7735 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z593,(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),Z593,Z593⟩,⟨(R Z1791 u43 43),(R Z5440 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u36 Z2672 36),Z6889,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3754⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5032 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u7 Z1986 7),(R Z5613 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z7060,Z2864,Z2864⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4056 u78 78) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5037 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),(R Z5631 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2873,Z7073,Z2873,Z2873⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4356,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5828,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7456,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4741 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R (R Z5240 u86 86) u96 96),Z1461,Z1461⟩,⟨(R (R Z2505 u108 108) u128 128),Z6749,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3470,(R Z7743 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z599,(R (R (R Z4914 u20 20) u78 78) u84 84),Z599,Z599⟩,⟨(R u36 Z1819 36),Z5463,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2683 36),Z6894,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z899 90),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2044,Z5714,Z2044,Z2044⟩,⟨Z2914,Z7158,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z305 7),(R Z4428 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5168 u20 20) u84 84),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2332,Z5857,Z2332,Z2332⟩,⟨Z3257,(R Z7529 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4764 u20 20) u84 84),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1598,(R Z5270 u86 86),Z1598,Z1598⟩,⟨Z2576,Z6786,Z2576,Z2576⟩,⟨Z3546,Z7789,Z3546,Z3546⟩⟩,⟨⟨Z663,(R (R Z4952 u78 78) u93 93),Z663,Z663⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5500,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2741,Z6923,Z2741,Z2741⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4176 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5092 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5742,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2948 57),(R Z7252 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4562,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1328 90),(R (R Z5184 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2365 62),Z6097,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,Z7598,Z3353,Z3353⟩⟩,⟨⟨Z525,(R Z4816 u93 93),Z525,Z525⟩,⟨(R u65 Z1689 65),(R Z5296 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z6839 u28 28),Z2623,Z2623⟩,Z3610⟩,⟨⟨(R u7 Z725 7),(R (R Z4980 u78 78) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1914,(R Z5540 u93 93),Z1914,Z1914⟩,⟨(R u62 Z2781 62),Z6965,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4223 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5112 u20 20) u84 84) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5776,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3031 57),Z7337,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4680,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,(R Z5219 u86 86),Z1376,Z1376⟩,⟨Z2437,Z6723,Z2437,Z2437⟩,⟨Z3415,(R Z7694 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u44 Z564 44),Z4866,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1755,(R Z5424 u93 93),Z1755,Z1755⟩,⟨Z2660,Z6861,Z2660,Z2660⟩,Z3670⟩,⟨⟨Z772,(R Z5011 u78 78),Z772,Z772⟩,⟨Z1951,(R Z5581 u93 93),Z1951,Z1951⟩,⟨Z2851,Z7017,Z2851,Z2851⟩,(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4080 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5041 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),(R Z5639 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2877,Z7080,Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4372 u93 93) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5147 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5834,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7469,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4746 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),(R (R Z5244 u86 86) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),Z6756,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,(R Z7752 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z620,(R (R (R Z4918 u20 20) u78 78) u84 84),Z620,Z620⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5471,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2703,Z6899,Z2703,Z2703⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4150 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5063 u20 20) u84 84) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2059,Z5728,Z2059,Z2059⟩,⟨(R Z2927 u118 118),Z7195,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4440 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),(R (R Z5172 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5861,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7547,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z481,(R (R Z4771 u86 86) u96 96),Z481,Z481⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5275 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2589,Z6795,Z2589,Z2589⟩,⟨Z3572,Z7801,Z3572,Z3572⟩⟩,⟨⟨(R Z676 u30 30),(R Z4958 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1871,Z5506,Z1871,Z1871⟩,⟨Z2757,Z6934,Z2757,Z2757⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4181 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5098 u20 20) u84 84),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5748,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2961 121),Z7273,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4587,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R (R Z5190 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2404,Z6329,Z2404,Z2404⟩,⟨Z3373,Z7616,Z3373,Z3373⟩⟩,⟨⟨(R u107 Z538 107),(R Z4832 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1698 65),(R Z5301 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,(R Z6843 u28 28),Z2642,Z2642⟩,Z3615⟩,⟨⟨(R u71 Z740 71),(R (R Z4985 u78 78) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1922,(R Z5548 u93 93),Z1922,Z1922⟩,⟨(R u62 Z2789 62),Z6980,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R Z4233 u86 86),Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2228 107),Z5784,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7360 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4704,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R (R Z5224 u86 86) u93 93),Z1384,Z1384⟩,⟨Z2451,Z6733,Z2451,Z2451⟩,⟨Z3425,Z7703,Z3425,Z3425⟩⟩,⟨⟨Z577,Z4886,Z577,Z577⟩,⟨(R Z1759 u100 100),(R Z5429 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2664,Z6876,Z2664,Z2664⟩,Z3696⟩,⟨⟨Z779,(R Z5017 u78 78),Z779,Z779⟩,⟨(R Z1973 u118 118),(R Z5585 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2855,Z7038,Z2855,Z2855⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4100 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5048 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),(R Z5644 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,Z7107,Z2885,Z2885⟩⟩,⟨⟨Z269,(R Z4399 u93 93),Z269,Z269⟩,⟨Z1182,(R (R Z5152 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u44 Z2261 44),Z5843,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3211,Z7494,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5260 u86 86),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6764,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z7766 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4926 u78 78) u86 86),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5484,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6906,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4160 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R (R (R Z5068 u20 20) u84 84) u86 86),Z958,Z958⟩,⟨Z2072,Z5732,Z2072,Z2072⟩,⟨(R u57 Z2935 57),Z7208,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4464 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5176 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),Z5868,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z4778 u86 86),Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5288 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6810,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3589,Z7830,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,(R (R Z5511 u93 93) u96 96),Z1894,Z1894⟩,⟨(R (R Z2766 u118 118) u125 125),Z6939,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4187 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u93 93),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2128 121),Z5763,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,Z4636,Z334,Z334⟩,⟨(R Z1363 u28 28),(R (R Z5209 u86 86) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2427 u43 43),Z6593,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3382,(R Z7643 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z548,Z4852,Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z5308 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6848,Z2647,Z2647⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R (R Z4990 u78 78) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1928,(R Z5562 u93 93),Z1928,Z1928⟩,⟨Z2826,(R Z6992 u28 28),Z2826,Z2826⟩,Z3884⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4248 u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1143 7),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2234 107),Z5788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z3057 121),Z7416,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4719,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1390,(R (R Z5230 u86 86) u93 93),Z1390,Z1390⟩,⟨(R u44 Z2461 44),Z6739,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3441,Z7716,Z3441,Z3441⟩⟩,⟨⟨Z584,Z4903,Z584,Z584⟩,⟨Z1763,(R Z5435 u96 96),Z1763,Z1763⟩,⟨Z2668,Z6886,Z2668,Z2668⟩,Z3739⟩,⟨⟨Z802,(R Z5029 u78 78),Z802,Z802⟩,⟨Z1977,(R Z5604 u96 96),Z1977,Z1977⟩,⟨Z2859,Z7051,Z2859,Z2859⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4124 u20 20) u84 84) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5053 u78 78),Z859,Z859⟩,⟨(R u71 Z2023 71),(R Z5652 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2900 u64 64),Z7146,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4411 u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1203 u20 20),(R (R Z5156 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,Z5848,Z2310,Z2310⟩,⟨(R Z3234 u64 64),Z7510,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z453,(R (R Z4760 u20 20) u84 84),Z453,Z453⟩,⟨Z1574,(R Z5265 u86 86),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6774,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z7777,Z3524,Z3524⟩⟩,⟨⟨Z653,(R (R Z4931 u78 78) u86 86),Z653,Z653⟩,⟨(R u36 Z1831 36),Z5493,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2723,Z6912,Z2723,Z2723⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4168 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5072 u20 20) u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2079 u100 100),Z5737,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2941 57),Z7241,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4532,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5180 u20 20) u84 84),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u62 Z2358 62),Z5872,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3339,(R Z7592 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z517 u43 43),Z4805,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1659,(R Z5292 u86 86),Z1659,Z1659⟩,⟨(R (R Z2612 u118 118) u122 122),Z6823,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R (R Z4975 u78 78) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1902,(R (R Z5517 u93 93) u96 96),Z1902,Z1902⟩,⟨(R Z2771 u125 125),Z6950,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4199 u86 86) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1082,Z1082⟩,⟨Z2161,Z5770,Z2161,Z2161⟩,⟨(R u57 Z3019 57),Z7301,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4650,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,(R Z5215 u86 86),Z1370,Z1370⟩,⟨(R u107 Z2432 107),Z6716,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3388,Z7676,Z3388,Z3388⟩⟩,⟨⟨(R u44 Z555 44),Z4858,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1729,(R (R Z5418 u93 93) u96 96),Z1729,Z1729⟩,⟨Z2655,Z6855,Z2655,Z2655⟩,Z3649⟩,⟨⟨Z758,(R Z5006 u78 78),Z758,Z758⟩,⟨Z1945,(R Z5571 u93 93),Z1945,Z1945⟩,⟨Z2839,Z7002,Z2839,Z2839⟩,(R (R Z3977 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z4332,Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R Z5138 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5821,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3071,(R Z7444 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z386,(R (R Z4734 u78 78) u86 86),Z386,Z386⟩,⟨(R u90 Z1423 90),(R (R Z5234 u86 86) u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2489,Z6743,Z2489,Z2489⟩,⟨Z3447,(R Z7736 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u107 Z1802 107),(R Z5441 u96 96),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u36 Z2674 36),Z6890,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3756⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5033 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u7 Z1987 7),(R Z5616 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2865,Z7061,Z2865,Z2865⟩,Z4047⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27902 ok27902)
